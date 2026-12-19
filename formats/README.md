# graphlang formats

Documents as stores: a format reads a file into values the store can query, plus a layout
that keeps the original spelling, and prints changed values back with that layout.
Markdown, HTML, YAML, LaTeX and Lean, with CSV and data blocks. Optional; nothing else in
graphlang depends on it.

Copied from pudding's `core/PuddingCore` on 2026-12-18 with only `import` lines changed.
The copies of `Markdown`, `MarkdownFormat` and `Content` include changes that were not yet
committed in pudding, and `HtmlFormat` was untracked there, so expect to copy them again.
MIT, see `LICENSE.pudding`.

```sh
lake build
lake build formatTests yamlTests latexTests
cd tests/fixtures && for t in formatTests yamlTests latexTests; do ../../.lake/build/bin/$t; done
```

The tests read sample documents by relative path, so they are run from `tests/fixtures`,
which holds the documents they use (copied from pudding). All three pass there.

**As a capability module.** `graphlang-format-module` (in [`../server`](../server/README.md))
is a separate program that connects to an instance and answers for
`cap/<login>/<kind>/parse` and `cap/<login>/<kind>/print`, for markdown, html, yaml, latex
and text. `drivers/python/test_formats.py` runs it against a real instance: every fixture
parses and prints back to the same text, a parsed document is changed and printed, kept in
the store and read back, and the module survives being restarted and the instance being
restarted. Lean files are not offered by the module yet: reading them needs the
`pudding-lean` helper and a Lean project directory.

`Blog.lean` (untracked in pudding when copied) is here. `Files.lean` is in
[`../server`](../server/README.md) because it needs accounts.
