"""Transitive imports of Lean modules, read from source headers."""
import re, sys, os
roots = {}
def add_root(d):
    roots[d] = True
def find(mod):
    rel = mod.replace('.', '/') + '.lean'
    for d in roots:
        p = os.path.join(d, rel)
        if os.path.exists(p): return p
    return None
IMP = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.«»\-]+)', re.M)
def imports(path):
    src = open(path, encoding='utf-8').read()
    # drop comments crudely
    src = re.sub(r'/-.*?-/', '', src, flags=re.S)
    out = []
    prelude = False
    for line in src.splitlines():
        s = line.strip()
        if not s or s.startswith('--'): continue
        if s == 'module': continue
        if s == 'prelude': prelude = True; continue
        m = IMP.match(line)
        if m: out.append(m.group(1)); continue
        break
    if not prelude and 'Init' not in out: out.append('Init')
    return out
def closure(start):
    seen, order = set(), []
    def go(m):
        if m in seen: return
        seen.add(m)
        p = find(m)
        if p is None: sys.exit('missing ' + m)
        for i in imports(p): go(i)
        order.append((m, p))
    for s in start: go(s)
    return order
from hashlib import sha256

def tree(keys):
    if keys != sorted(set(keys)):
        raise ValueError('noncanonical stdlib block')
    def visit(lo,hi):
        if lo == hi:
            return sha256(b'').digest()
        i = (lo+hi)//2
        return sha256((hi-lo).to_bytes(8,'big') + keys[i] + visit(lo,i) + visit(i+1,hi)).digest()
    return visit(0,len(keys))

def unpack_pages(records):
    if not records or records[len(records)//2][:8] != b'GLBYTE02':
        return [r[:64] for r in records]
    header = records[len(records)//2][:16]
    n = int.from_bytes(header[8:], 'big')
    leaves = 1
    while n//leaves > 112:
        leaves *= 2
    if n < 2 or len(records) != 2*leaves-1 or any(r[:16] != header for r in records):
        raise ValueError('invalid packed rows')
    indices = [tree([])]
    while len(indices) < max(n,8):
        indices.append(tree([indices[-1]+indices[0]]))
    keys = sorted(indices[:n])
    def visit(lo,hi,start,count):
        mid = (lo+hi)//2
        row = records[start+count//2]
        if count == 1:
            for k,b in zip(keys[lo:hi],row[16:]):
                yield k+tree(sorted(indices[i]+indices[(b>>i)&1] for i in range(8)))
        else:
            yield from visit(lo,mid,start,count//2)
            yield keys[mid][:16]+row[16:64]
            yield from visit(mid+1,hi,start+count//2+1,count//2)
    return list(visit(0,n,0,len(records)))

def locate(file, key):
    def page(n):
        file.seek(128*n)
        data = file.read(128)
        if len(data) != 128:
            raise ValueError('short pack page')
        return data
    def footer(pos):
        b = page(pos)
        if (b[88:96] == b'GLPACK01' and int.from_bytes(b[80:88],'big') == pos
                and sha256(b[:96]).digest() == b[96:]):
            return b
    end = file.seek(0,2)//128
    while end and not footer(end-1):
        end -= 1
    pos = end-2
    for digit in key.hex():
        if pos < 0: break
        i = int(digit,16)*8
        ptr = int.from_bytes(page(pos)[i:i+8],'big')
        if ptr % 2:
            b = footer(ptr//2)
            if b and b[:32] == key:
                return 128*int.from_bytes(b[64:72],'big'),128*int.from_bytes(b[72:80],'big')
            break
        pos = ptr//2-1
    raise ValueError('unknown node')

def library_hashes(text):
    hashes = []
    for line in text.splitlines():
        pairs = []
        for item in ([] if line == '-' else line.split()):
            a,b = item.split(':')
            if not a.isdecimal() or not b.isdecimal():
                raise ValueError('bad stdlib row')
            pairs.append(hashes[int(b)] + hashes[int(a)])
        if not line or pairs != sorted(set(pairs)):
            raise ValueError('invalid stdlib block')
        hashes.append(tree(pairs))
    return hashes

def index_wasm(rows, wasm):
    # Relocate the verified closure to CID order. Each entry gives the
    # digest and the start of its rows, whose endpoints are table indices.
    import struct
    from pathlib import Path
    text = Path(rows).read_text()
    hashes = library_hashes(text)
    order = sorted(range(len(hashes)), key=hashes.__getitem__)
    position = {old:new for new,old in enumerate(order)}
    table = bytearray(struct.pack('<II',len(order),position[len(order)-1]))
    edges = bytearray()
    lines = text.splitlines()
    for i in order:
        table.extend(hashes[i] + struct.pack('<I',len(edges)))
        if lines[i] != '-':
            for pair in lines[i].split():
                edges.extend(struct.pack('<II',*(position[int(x)] for x in pair.split(':'))))
    def leb(n):
        return bytes([n]) if n < 128 else bytes([128 | (n & 127)]) + leb(n >> 7)
    name = b'graphlang.stdlib'
    payload = leb(len(name)) + name + table + edges
    with open(wasm,'ab') as out:
        out.write(b'\0' + leb(len(payload)) + payload)

# Follow a native store branch. Only configured members vote. One agreeing
# replica can supply all immutable blocks, each checked against its address.
def sync_stdlib(directory):
    from pathlib import Path
    from hashlib import sha256
    from urllib.request import urlopen
    from urllib.error import URLError
    import configparser, tempfile
    version = Path(__file__).with_name('data.version').read_bytes().strip()
    if not version or not version.isalnum():
        raise ValueError('invalid graph data version')
    base = Path(directory)
    raw = (base / 'stdlib.conf').read_bytes()
    config = configparser.ConfigParser(interpolation=None)
    config.read_string(raw.decode())
    members = list(config['peers'].values())
    tag = version.decode() + '-'
    branch = config['stdlib']['branch']
    if not branch.startswith(tag) or len(branch) != len(tag)+78 or not branch[len(tag):].isdigit():
        raise ValueError('incompatible stdlib branch')
    key = int(branch[len(tag):]).to_bytes(32, 'big')
    if not members or len(set(members)) != len(members):
        raise ValueError('expected distinct stdlib group members')
    build = base / '.lake'
    build.mkdir(exist_ok=True)
    target = build / 'stdlib.rows'
    cache = build / ('stdlib-' + sha256(version + raw).hexdigest())
    def read(peer, name):
        if peer.startswith('https://'):
            r = urlopen(peer.rstrip('/') + '/' + name, timeout=5)
            if r.geturl().split('/')[2] != peer.split('/')[2] or not r.geturl().startswith('https://'):
                r.close()
                raise ValueError('unexpected stdlib peer redirect')
            return r
        if '://' in peer:
            raise ValueError('use a local store directory or HTTPS')
        return (base / peer / name).open('rb')
    def address(data):
        return tag + str(int.from_bytes(data, 'big')).zfill(78)
    def head(peer):
        with read(peer, 'ref-' + address(key)) as f:
            data = f.read(len(version) + 97)
        if (len(data) != len(version) + 96 or not data.startswith(version + key)
                or sha256(data[:-32]).digest() != data[-32:]):
            raise ValueError('invalid stdlib reference')
        return data[-64:-32]
    def fetch(root):
        indices, lines = {}, []
        def visit(h):
            if h in indices:
                return indices[h]
            for peer in members:
                try:
                    remote = peer.startswith('https://')
                    with read(peer, address(h) if remote else 'graph.pack') as f:
                        pairs = []
                        if not remote:
                            start,size = locate(f,h)
                            f.seek(start)
                        while remote or len(pairs)*128 < size:
                            row = f.read(128)
                            if not row and remote: break
                            if len(row) != 128:
                                raise ValueError('partial row')
                            pairs.append(row)
                    pairs = unpack_pages(pairs)
                    if tree(pairs) == h:
                        break
                except (OSError, URLError, ValueError):
                    continue
            else:
                raise OSError('missing or corrupt stdlib block ' + address(h))
            encoded = [f'{visit(p[32:])}:{visit(p[:32])}' for p in pairs]
            indices[h] = len(lines)
            lines.append(' '.join(encoded) or '-')
            return indices[h]
        visit(root)
        return '\n'.join(lines) + '\n'
    def check(text, expected):
        hashes = library_hashes(text)
        if address(hashes[-1]) != expected:
            raise ValueError('invalid stdlib snapshot')
    def install(file,text):
        if file.exists() and file.read_text() == text:
            return
        with tempfile.NamedTemporaryFile('w',dir=build,delete=False) as tmp:
            tmp.write(text)
        os.replace(tmp.name,file)
    try:
        votes = [head(peer) for peer in members]
        if len(set(votes)) != 1:
            raise OSError('stdlib group has not agreed')
        root = address(votes[0])
        text = fetch(votes[0])
        check(text,root)
        install(cache,root+'\n'+text)
        status = 'agreed'
    except (OSError, URLError, ValueError) as exc:
        if cache.exists():
            root, text = cache.read_text().split('\n',1)
            status = 'cached'
        else:
            root, text = config['stdlib']['bootstrap'], (base / 'stdlib.rows').read_text()
            status = 'bootstrap'
        check(text,root)
        print('stdlib sync:',exc,file=sys.stderr)
    install(target,text)
    print('stdlib',status,root)

if __name__ == '__main__':
    if sys.argv[1] == '--index-wasm':
        index_wasm(*sys.argv[2:])
        sys.exit(0)
    if sys.argv[1] == '--stdlib':
        sync_stdlib(sys.argv[2])
        sys.exit(0)
    n = sys.argv.index('--')
    for d in sys.argv[1:n]: add_root(d)
    for m, p in closure(sys.argv[n+1:]): print(m, p)
