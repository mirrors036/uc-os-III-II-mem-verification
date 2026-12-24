theory UcosMem_C_Real_Translation
imports "AutoCorres.AutoCorres"
begin

declare [[allow_underscore_idents = true]]

external_file "../../c_refine/c_real/os_mem_real_slice.c"
install_C_file "../../c_refine/c_real/os_mem_real_slice.c"
autocorres "../../c_refine/c_real/os_mem_real_slice.c"

end
