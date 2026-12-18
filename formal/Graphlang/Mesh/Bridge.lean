import Graphlang.Kernel.Core

/-!
# Registration in the kernel

In the kernel a scope is a node and a registration is a row `(capability, handler)` of it.
Adding a row only extends the scope, so every step and every reachability fact that held
before a handler was registered still holds afterwards: registering is conservative.
-/

namespace Graphlang.Mesh

open Fos Fos.Core

variable [Core]

def registerRow (rows : List (Node × Node)) (cap handler : Node) : Node :=
  ofRows ((cap, handler) :: rows)

theorem registered (rows : List (Node × Node)) (cap handler : Node) :
    Has (registerRow rows cap handler) cap handler :=
  (has_ofRows _ _ _).2 List.mem_cons_self

theorem register_conservative (rows : List (Node × Node)) (cap handler : Node) :
    SubNode (ofRows rows) (registerRow rows cap handler) :=
  fun l r h => (has_ofRows _ l r).2 (List.mem_cons_of_mem _ ((has_ofRows rows l r).1 h))

def step_after_register {rows : List (Node × Node)} {x o : Node} (cap handler : Node)
    (s : Step (ofRows rows) x o) : Step (registerRow rows cap handler) x o :=
  step_mono (register_conservative rows cap handler) s

def reach_after_register {rows : List (Node × Node)} {a b : Node} (cap handler : Node)
    (r : Reach (ofRows rows) a b) : Reach (registerRow rows cap handler) a b :=
  reach_mono (register_conservative rows cap handler) r

/-- The registered row is itself a step of the scope. -/
def registered_step (rows : List (Node × Node)) (cap handler : Node) :
    Step (registerRow rows cap handler) handler cap :=
  .hit (registered rows cap handler)

end Graphlang.Mesh
