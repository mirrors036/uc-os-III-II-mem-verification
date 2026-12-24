# uC/OS-III Memory Management Formal Verification

Isabelle/HOL theory files and proofs for the formal verification of the uC/OS-III memory
partition management, as described in the paper
*LoCite: Making Fact Citations Local for Automated Formal Verification of Operating System Kernels* (CADE-31).

## Structure

```
micrium-ucos-iii-usersmanual.pdf       uC/OS-III official User's Manual (reference)
thy/                                  Isabelle/HOL theory files
  ROOT                                Isabelle session definitions
  UcosMemAbstract.thy                 Abstract specification layer
  UcosMemModel_H.thy                  Executable specification (from Haskell)
  UcosMemSupport.thy                  Auxiliary definitions
  UcosMemRefinement.thy               Refinement I: abstract vs. executable spec
  UcosMemRefinement_Helpers.thy       Refinement helper lemmas
  UcosMem_Safety_Liveness.thy         Safety and liveness properties
  c/                                  C-level refinement and end-to-end
    UcosMem_C_Generated_Translation.thy      Executable impl. (generated C)
    UcosMem_C_Real_Translation.thy           Source impl. (real C)
    UcosMem_C_Refinement.thy                Refinement II: C-level proofs
    UcosMem_EndToEnd_Properties.thy          End-to-end correctness
c_refine/                             C sources verified at the C level
  c_generated/os_mem_from_hs.c        Implementation generated from the executable specification
  c_real/os_mem_real_slice.c          Memory-management slice of the real uC/OS-III source (os_mem.c, os.h)
  scripts/extract_os_mem_relevant.sh  Regenerates the real-source slice from a uC/OS-III source tree
```

## Sessions

`thy/ROOT` defines two sessions:

- `UcosMemProof` (on top of `HOL`): `UcosMemAbstract`, `UcosMemModel_H`, `UcosMemSupport`,
  `UcosMemRefinement_Helpers`, `UcosMemRefinement`, `UcosMem_Safety_Liveness`
- `UcosMemCRefinement` (on top of `AutoCorres`): `UcosMem_C_Generated_Translation`,
  `UcosMem_C_Real_Translation`, `UcosMem_C_Refinement`, `UcosMem_EndToEnd_Properties`

The C-level theories translate the two C files under `c_refine/` with AutoCorres. They are
the memory-management unit only, rewritten into the strict C subset accepted by the seL4 C
parser (no preprocessor conditionals, no `++`/`--`, no `goto`, no recursion).
`c_refine/scripts/extract_os_mem_relevant.sh` regenerates `os_mem_real_slice.c` from a
uC/OS-III source tree:

```bash
UCOS_III_SOURCE=/path/to/Source c_refine/scripts/extract_os_mem_relevant.sh
```

## Requirements

- Isabelle2022
- the seL4 proof stack (`l4v`), which provides `CParser` and `AutoCorres`

## Building

```bash
ulimit -s unlimited
export L4V_ARCH=ARM
L4V=/path/to/l4v
isabelle build -b -d UCOS-III/thy \
    -d $L4V/proof -d $L4V/tools/c-parser -d $L4V/tools/autocorres \
    UcosMemProof UcosMemCRefinement
```

## Verification status

The development builds in strict mode (no `sorry`, no `quick_and_dirty`) with Isabelle2022.

| Session | Lemmas | Build time |
| --- | --- | --- |
| `UcosMemProof` | 153 | about 10 s |
| `UcosMemCRefinement` | 62 | about 3 min |
