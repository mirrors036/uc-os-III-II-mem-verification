# uC/OS-III Memory Management Formal Verification

Isabelle/HOL theory files and proofs for the formal verification of the uC/OS-III memory management subsystem, as described in the LBGD paper.

## Structure

- `UcosMemAbstract.thy` — Abstract specification layer
- `UcosMemModel_H.thy` — Executable specification layer (from Haskell prototype)
- `UcosMemSupport.thy` — Auxiliary definitions
- `UcosMemRefinement.thy` — Refinement I: abstract vs. executable specification
- `UcosMemRefinement_Helpers.thy` — Refinement helper lemmas
- `UcosMem_Safety_Liveness.thy` — Safety and liveness properties
- `c/` — C-level refinement and end-to-end properties
  - `UcosMem_C_Generated_Translation.thy` — Executable implementation (generated side)
  - `UcosMem_C_Real_Translation.thy` — Source implementation (real side)
  - `UcosMem_C_Refinement.thy` — Refinement II: C-level refinement proofs
  - `UcosMem_EndToEnd_Properties.thy` — End-to-end correctness properties

## Requirements

- Isabelle2022 (or later)
- AutoCorres (for C-level theories)
- `ROOT` file defines two sessions: `UcosMemProof` and `UcosMemCRefinement`
