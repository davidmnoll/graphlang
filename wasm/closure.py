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
if __name__ == '__main__':
    n = sys.argv.index('--')
    for d in sys.argv[1:n]: add_root(d)
    for m, p in closure(sys.argv[n+1:]): print(m, p)
