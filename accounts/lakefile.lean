import Lake
open System Lake DSL

package «graphlang-accounts» where
  version := v!"0.1.0"

require «graphlang-engine» from "../engine"

require jose from git
  "https://github.com/paulbutcher/lean-jose" @ "f7ae945bca936381a0385b52278f98774a8715f0"

require «lean-libcrypto» from git
  "https://github.com/paulbutcher/lean-libcrypto" @ "150cad7ae2e0f9ea0241b4320b0fb6ad5e76716b"

@[default_target]
lean_lib GraphlangAccounts
