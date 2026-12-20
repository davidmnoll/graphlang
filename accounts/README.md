# graphlang accounts

Accounts, groups, permissions as proofs over one reading of the accounts (`Current σ`),
grants that narrow, password and token login, and Ed25519 signatures. Copied from pudding's
`core/PuddingCore` (`HostState`, `Accounts`, `Signing`, `Auth`; commit `8a060d2`, no local
changes there). The
accounts are kept as nodes through the engine's capability to persist
(`.pudding/auth/accounts.graph`). MIT, see `LICENSE.pudding`.

```sh
lake build
```

Depends on `../engine`, `lean-jose` and `lean-libcrypto` (which needs OpenSSL through
`pkg-config`).

This is the candidate for the single account authority of an instance.

`Tokens` joins this to the mesh: a `Limits` is one caveat on a `Graphlang.Mesh.Token`, and `Limits.narrow` is attenuating twice (`narrow_is_attenuate`).
