# Working on Graphlang

This is an experimental system. It is not in production.

- The executable semantics must come directly from the formal Lean kernel. Compile that code for native and WASM use. Keep bindings limited to transport and representation. Do not add a second interpreter or dispatch graph labels to host implementations of language rules.
- Do not create new modules for the foreseeable future. Gradually consolidate existing code toward a single module as you work. Reuse and simplify the implementation in place. Never build a parallel implementation of an existing feature.
- When an approach is wrong, remove it and replace it directly. Update affected callers and tests in the same change. Do not keep a parallel implementation, fallback, or partial solution for backward compatibility.
- Treat documentation as aspirational. Establish current behavior by inspecting the implementation, tracing execution, and running tests. Keep documentation describing the current implementation to a minimum.
- Before implementing anything, look for an existing operation that does the underlying job. Check the kernel, the runtime, and programs already defined on the graph, including those seeded by host code.
- Implement as much behavior as possible on the graph. Prefer composing and extending existing graph behaviors. Keep hardcoded host functionality to the smallest necessary set of primitives.
- Host code can seed, retrieve, invoke, and combine graph programs directly. Reuse those programs from the host instead of duplicating their logic there.
- Check where the semantics actually live. Storing a name on the graph and branching on it in host code still hardcodes the behavior. Verify that changing the graph can change the behavior without editing the host.
- Consolidate around a small set of expressive primitives. Represent resource use through modalities on evaluation nodes. Keep scheduling and cancellation independent of semantic limits.
