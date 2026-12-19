# graphlang accounts

Accounts, groups, permissions as proofs over one reading of the accounts (`Current σ`),
grants that narrow, password and token login, and Ed25519 signatures. Copied from pudding's
`core/PuddingCore` (`HostState`, `Accounts`, `Signing`, `Auth`; commit `8a060d2`, no local
changes) with only `import` lines changed. MIT, see `LICENSE.pudding`.

```sh
lake build
```

Depends on `../engine`, `lean-jose` and `lean-libcrypto` (which needs OpenSSL through
`pkg-config`).

This is the candidate for the single account authority of an instance. Its `Limits` and
`Grant` are to be restated as the tokens of `formal/Graphlang/Mesh/Grant.lean`; nothing
connects them yet.

`Tokens` joins this to the mesh: a `Limits` is one caveat on a `Graphlang.Mesh.Token`, and `Limits.narrow` is attenuating twice (`narrow_is_attenuate`).
