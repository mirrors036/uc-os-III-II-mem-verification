theory Ucos2MemSupport
imports Main
begin

text "Support theory for uC/OS-II memory management verification."

abbreviation Nothing :: "'a option" where
  "Nothing \<equiv> None"

abbreviation Just :: "'a => 'a option" where
  "Just \<equiv> Some"

fun head :: "'a list \<Rightarrow> 'a" where
  "head (x # xs) = x"
| "head [] = undefined"

definition addrListLen :: "integer list \<Rightarrow> integer" where
  "addrListLen xs \<equiv> of_nat (length xs)"

definition blockAddrs :: "integer \<Rightarrow> integer \<Rightarrow> integer \<Rightarrow> integer list" where
  "blockAddrs base n blkSize \<equiv>
     map (\<lambda>k. base + of_nat k * blkSize) [0..<nat_of_integer n]"

definition pointerSize :: "integer" where
  "pointerSize \<equiv> 4"

definition validCreateAddr :: "integer \<Rightarrow> bool" where
  "validCreateAddr a \<equiv> a mod pointerSize = 0"

definition validBlockSize :: "integer \<Rightarrow> bool" where
  "validBlockSize blkSize \<equiv> blkSize \<ge> pointerSize \<and> blkSize mod pointerSize = 0"

lemma addrListLen_empty[simp]:
  "addrListLen [] = 0"
  by (simp add: addrListLen_def)

lemma addrListLen_cons[simp]:
  "addrListLen (x # xs) = 1 + addrListLen xs"
  by (simp add: addrListLen_def)

lemma head_cons[simp]:
  "head (x # xs) = x"
  by simp

lemma head_empty[simp]:
  "head [] = undefined"
  by simp

end
