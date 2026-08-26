# uC/OS-III Memory Management Formal Verification

Isabelle/HOL theory files and proofs for the formal verification of the uC/OS-III memory management subsystem, as described in the LBGD paper.

## Structure

```
micrium-ucos-iii-usersmanual.pdf   uC/OS-III official User's Manual (reference)
thy/                              Isabelle/HOL theory files
  ROOT                            Isabelle session definitions
  UcosMemAbstract.thy             Abstract specification layer
  UcosMemModel_H.thy              Executable specification (from Haskell)
  UcosMemSupport.thy              Auxiliary definitions
  UcosMemRefinement.thy           Refinement I: abstract vs. executable spec
  UcosMemRefinement_Helpers.thy   Refinement helper lemmas
  UcosMem_Safety_Liveness.thy     Safety and liveness properties
  c/                              C-level refinement and end-to-end
    UcosMem_C_Generated_Translation.thy      Executable impl. (generated)
    UcosMem_C_Real_Translation.thy           Source impl. (real)
    UcosMem_C_Refinement.thy                Refinement II: C-level proofs
    UcosMem_EndToEnd_Properties.thy          End-to-end correctness
```

## Requirements

- Isabelle2022 (or later)
- AutoCorres (for C-level theories)
- `thy/ROOT` defines two sessions: `UcosMemProof` and `UcosMemCRefinement`
