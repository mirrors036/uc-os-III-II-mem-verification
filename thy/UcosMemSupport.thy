theory UcosMemSupport
imports Main
begin

abbreviation Nothing :: "'a option" where
  "Nothing \<equiv> None"

abbreviation Just :: "'a => 'a option" where
  "Just \<equiv> Some"

definition addrListLen :: "integer list => integer" where
  "addrListLen xs \<equiv> of_nat (length xs)"

definition blockAddrs :: "integer => integer => integer => integer list" where
  "blockAddrs base n blkSize \<equiv>
  map (%k. base + of_nat k * blkSize) [0..<nat_of_integer n]"

definition pointerSize :: "integer" where
  "pointerSize \<equiv> 4"

definition validCreateAddr :: "integer => bool" where
  "validCreateAddr a \<equiv> a mod pointerSize = 0"

definition validBlockSize :: "integer => bool" where
  "validBlockSize blkSize \<equiv> blkSize \<ge> pointerSize \<and> blkSize mod pointerSize = 0"

end
