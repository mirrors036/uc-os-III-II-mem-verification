theory UcosMem_C_Generated_Translation
imports "AutoCorres.AutoCorres"
begin

declare [[allow_underscore_idents = true]]

external_file "../../c_refine/c_generated/os_mem_from_hs.c"
install_C_file "../../c_refine/c_generated/os_mem_from_hs.c"
autocorres "../../c_refine/c_generated/os_mem_from_hs.c"

end
