# graphlang

This is a collection of open-ended experiments related to exploring programming langauge concepts such as term rewriting, [Unison](https://www.unison-lang.org/)-style hash-consing the AST, numerical encodings based on the dependency-graph structure of programs etc. 

Some explorations include: 
- in python, using a space-filling curves like Morton ordering and Hilbert to enumerate possible dependecy graphs and assign numbers to each graph for a numeric encoding [Enumerating graphs](./artifacts/FastCounting_corrected.mp4)
- in c++ hash-consing a graph from a yaml document.. an initial attempt before realizing I need more flexibility while hammering things out
- in lean, trying to develop a co-inductive model of the bitstring representation of the dependency graph, allowing potential representations of infinite bitstrings
- in rust, trying to develop a distributed/p2p wasm-based version of the concept with the goal of distributing dependencies via DHT 

Avenues I'm trying to explore: 
- homomorphic encodings of fixpoints to avoid including addresses outside the hierarchically finite hash-consing of the computation tree for cyclic graphs
- using 2-adics/infinite bitstrings and operations as a model for a coinductive language
- using operations such as geometric product for evaluation mechanism to provide clear geometric interpretation of computation

Try the [local database, three replicas and browser module](tools/local/README.md).

## What is here now

A capability mesh runtime derived from a small core, with its proofs.

- [`formal/`](./formal/README.md): the kernel (nodes as sets of rows, a five-rule step
  relation) and what is proved over it.
- [`engine/`](./engine/README.md): the graph of nodes that answers the capability to persist.
- [`accounts/`](./accounts/README.md): who may do what.
- [`server/`](./server/README.md): an instance that speaks [the protocol](./docs/protocol.md).
- [`drivers/`](./drivers): Python, TypeScript and Rust clients. [`wasm/`](./wasm/README.md):
  the evaluator in a browser.
- [`docs/modalities.md`](./docs/modalities.md): what is intended, and where the code is
  short of it.

`py/`, `cpp/`, `js/` and `prove/` are the earlier experiments described above.
