# uC/OS-II Memory Management Formal Verification

Isabelle/HOL theory files and proofs for the formal verification of the uC/OS-II memory
partition management, as described in the paper
*LoCite: Making Fact Citations Local for Automated Formal Verification of Operating System Kernels* (CADE-31).

The proof architecture is the same as the one used for uC/OS-III
(see [`../UCOS-III/README.md`](../UCOS-III/README.md)).

## Structure

```
uCOS-II.pdf                            uC/OS-II reference documentation
thy/                                  Isabelle/HOL theory files
  ROOT                                Isabelle session definitions
  Ucos2MemSupport.thy                 Auxiliary definitions (block addresses, pointer size)
  UcosMemAbstract.thy                 Abstract specification layer
  UcosMemModel_H.thy                  Executable specification (from Haskell)
  UcosMemRefinement_Helpers.thy       Refinement helper lemmas
  UcosMemRefinement.thy               Refinement I: abstract vs. executable spec
  UcosMem_Safety_Liveness.thy         Safety and liveness properties
  c/                                  C-level refinement and end-to-end
    UcosMem_C_Generated_Translation.thy      Executable impl. (generated C)
    UcosMem_C_Real_Translation.thy           Source impl. (real C)
    UcosMem_C_Refinement.thy                Refinement II: C-level proofs
    UcosMem_EndToEnd_Properties.thy          End-to-end correctness
c_refine/                             C sources verified at the C level
  c_generated/os_mem_gen.c            Implementation generated from the executable specification
  c_real/os_mem.c                     Memory-management slice of the real uC/OS-II source (os_mem.c V2.93.01)
```

## Sessions

`thy/ROOT` defines two sessions:

- `Ucos2MemProof` (on top of `HOL`): `Ucos2MemSupport`, `UcosMemAbstract`, `UcosMemModel_H`,
  `UcosMemRefinement_Helpers`, `UcosMemRefinement`, `UcosMem_Safety_Liveness`
- `Ucos2MemCRefinement` (on top of `AutoCorres`): `UcosMem_C_Generated_Translation`,
  `UcosMem_C_Real_Translation`, `UcosMem_C_Refinement`, `UcosMem_EndToEnd_Properties`

The C-level theories translate the two C files under `c_refine/` with AutoCorres. They are
the memory-management unit only, rewritten into the strict C subset accepted by the seL4 C
parser (no preprocessor conditionals, no critical-section macros, no `++`/`--`, no `goto`,
no recursion).

## Requirements

- Isabelle2022
- the seL4 proof stack (`l4v`), which provides `CParser` and `AutoCorres`

## Building

```bash
ulimit -s unlimited
export L4V_ARCH=ARM
L4V=/path/to/l4v
isabelle build -b -d UCOS-II/thy \
    -d $L4V/proof -d $L4V/tools/c-parser -d $L4V/tools/autocorres \
    Ucos2MemProof Ucos2MemCRefinement
```

## Verification status

The development builds in strict mode (no `sorry`, no `quick_and_dirty`) with Isabelle2022.

| Session | Lemmas | Build time |
| --- | --- | --- |
| `Ucos2MemProof` | 100 | about 10 s |
| `Ucos2MemCRefinement` | 61 | about 2 min |
