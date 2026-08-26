session UcosMemProof = HOL +
  options [quick_and_dirty = true]

  theories
    UcosMemAbstract
    UcosMemModel_H
    UcosMemSupport
    UcosMemRefinement_Helpers
    UcosMemRefinement
    UcosMem_Safety_Liveness

session UcosMemCRefinement in "c" = AutoCorres +
  options [document = false, quick_and_dirty = true]

  sessions
    UcosMemProof

  theories
    UcosMem_C_Generated_Translation
    UcosMem_C_Real_Translation
    UcosMem_C_Refinement
    UcosMem_EndToEnd_Properties