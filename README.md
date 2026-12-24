# Formal Verification of uC/OS-III and uC/OS-II Memory Management

This repository is the artifact of the paper

> **LoCite: Making Fact Citations Local for Automated Formal Verification of Operating System Kernels** (CADE-31).

It contains the Isabelle/HOL developments for the memory partition management of
uC/OS-III and uC/OS-II, together with the complete prompts used by the system
(Appendix A of the paper).

## Contents

| Directory | Description |
| --- | --- |
| [`UCOS-III/`](UCOS-III/) | uC/OS-III memory partition management: abstract model, executable specification, refinement, safety and liveness, C-level refinement, end-to-end properties (215 lemmas) |
| [`UCOS-II/`](UCOS-II/) | uC/OS-II memory partition management, same proof architecture (161 lemmas) |
| [`appendix-A-complete-prompts/`](appendix-A-complete-prompts/) | Complete prompts used by the modules of the system (Appendix A) |

## Proof architecture

Both developments follow the same layered architecture:

| Layer | Theory | Content |
| --- | --- | --- |
| Abstract model | `UcosMemAbstract.thy` | Partition state, `create`/`get`/`put` operations, error codes |
| Executable specification | `UcosMemModel_H.thy` | Executable model of the kernel's memory control block and operations |
| Refinement I | `UcosMemRefinement.thy`, `UcosMemRefinement_Helpers.thy`, `UcosMemSupport.thy` / `Ucos2MemSupport.thy` | The executable specification refines the abstract model |
| Safety and liveness | `UcosMem_Safety_Liveness.thy` | Error codes and progress properties on both levels |
| C level | `thy/c/` | AutoCorres translations of the generated and of the real C code, generated C vs. executable specification, generated C vs. real C, composite refinement, end-to-end properties |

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
