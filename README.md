# Formal Verification of uC/OS-III and uC/OS-II Memory Management

This repository is the artifact of the paper

> **LoCite: Making Fact Citations Local for Automated Formal Verification of Operating System Kernels** (CADE-31).

It contains the Isabelle/HOL developments for the memory partition management of
uC/OS-III and uC/OS-II, together with the complete prompts used by the system
(Appendix A of the paper).

![Operating system kernel formal verification framework](docs/figures/fig1-framework.png)

*Figure 1: Operating system kernel formal verification framework.*

## Contents

| Directory | Description |
| --- | --- |
| [`UCOS-III/`](UCOS-III/) | uC/OS-III memory partition management: abstract model, executable specification, refinement, safety and liveness, C-level refinement, end-to-end properties (215 lemmas) |
| [`UCOS-II/`](UCOS-II/) | uC/OS-II memory partition management, same proof architecture (161 lemmas) |
| [`appendix-A-complete-prompts/`](appendix-A-complete-prompts/) | Complete prompts used by the modules of the system (Appendix A) |

## Proof architecture

Both developments follow the refinement-based architecture shown in Figure 1.
Four Isabelle/HOL layers form the main chain: the abstract specification is
connected by machine-checked refinement proofs to an executable specification
and then to two C-level implementations. The right-hand side of the figure shows
how the lower three layers are constructed from a Haskell prototype, generated C
code, and a slice of the real kernel C code.

### Verification layers

| Isabelle/HOL layer | Theory | Origin and content |
| --- | --- | --- |
| Abstract Specification | `UcosMemAbstract.thy` | Hand-written from the official uC/OS documentation; defines the partition state, the `create`/`get`/`put` operations, error codes, and invariants. It is the trust root of the refinement chain. |
| Executable Specification | `UcosMemModel_H.thy` | Translated from a Haskell prototype by the seL4 `haskell-translator`. The prototype models the kernel's memory control block and operations as an executable specification. |
| Executable Implementation | `c/UcosMem_C_Generated_Translation.thy` | AutoCorres translation of the generated C code, produced through `c-parser` and `AutoCorres`. The generated C code corresponds to the Haskell prototype. |
| Source Implementation | `c/UcosMem_C_Real_Translation.thy` | AutoCorres translation of the real C slice, produced through `c-parser` and `AutoCorres`. The slice is taken from the uC/OS-III or uC/OS-II memory management code. |

### Refinement proofs and properties

On top of the four layers, the following theories establish the refinement chain
and the end-to-end properties.

| Proof layer | Theory | What it establishes |
| --- | --- | --- |
| Refinement I | `UcosMemRefinement.thy` | The Executable Specification refines the Abstract Specification. |
| Safety and liveness | `UcosMem_Safety_Liveness.thy` | Error-code correctness and progress properties on both specification levels. |
| Refinement II | `c/UcosMem_C_Refinement.thy` | The Executable Implementation refines the Executable Specification, and the Source Implementation matches the Executable Implementation (generated C versus real C). |
| End-to-end properties | `c/UcosMem_EndToEnd_Properties.thy` | Composite refinement and transfer of the top-level guarantees to the real C implementation. |
| Shared auxiliary lemmas | `UcosMemRefinement_Helpers.thy`, `UcosMemSupport.thy` (uC/OS-III), `Ucos2MemSupport.thy` (uC/OS-II) | Shared lemmas and supporting definitions used by the refinement and end-to-end proofs. |

Each development is organised as two Isabelle sessions:

| | Specification and refinement | C level |
| --- | --- | --- |
| uC/OS-III | `UcosMemProof` (on top of `HOL`) | `UcosMemCRefinement` (on top of `AutoCorres`) |
| uC/OS-II | `Ucos2MemProof` (on top of `HOL`) | `Ucos2MemCRefinement` (on top of `AutoCorres`) |

## Requirements

- Isabelle2022
- the seL4 proof stack (`l4v`), which provides the `CParser` and `AutoCorres` sessions
- a large stack limit for Poly/ML

## Building

Both developments build in strict mode: there is no `sorry`, and `quick_and_dirty` is not used.

```bash
ulimit -s unlimited
export L4V_ARCH=ARM            # required by the l4v session ROOT files

L4V=/path/to/l4v
ROOTS="-d $L4V/proof -d $L4V/tools/c-parser -d $L4V/tools/autocorres"

# uC/OS-III
isabelle build -b -d UCOS-III/thy $ROOTS UcosMemProof UcosMemCRefinement

# uC/OS-II
isabelle build -b -d UCOS-II/thy $ROOTS Ucos2MemProof Ucos2MemCRefinement
```

The directory layout, the C sources that are verified and the verification status of
each session are documented in [`UCOS-III/README.md`](UCOS-III/README.md) and
[`UCOS-II/README.md`](UCOS-II/README.md).
