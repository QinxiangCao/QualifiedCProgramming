theory SetsDomain
  imports "./SetElement"
begin

unbundle proper_relation_syntax


setup \<open>Sign.add_path "Sets"\<close>

locale SETS_Core =
  fixes full :: 't
    and empty :: 't
    and prop_inj :: "bool \<Rightarrow> 't"
    and complement :: "'t \<Rightarrow> 't"
    and intersect :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and union :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and equiv :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and included :: "'t \<Rightarrow> 't \<Rightarrow> bool"

locale SETS_Index = SETS_Core full empty prop_inj complement intersect union equiv included
  for full :: 't and empty :: 't and prop_inj :: "bool \<Rightarrow> 't"
    and complement :: "'t \<Rightarrow> 't"
    and intersect :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and union :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and equiv :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and included :: "'t \<Rightarrow> 't \<Rightarrow> bool" +
  fixes indexed_intersect :: "('i \<Rightarrow> 't) \<Rightarrow> 't"
    and indexed_union :: "('i \<Rightarrow> 't) \<Rightarrow> 't"

locale SETS_Aux =
  fixes Qaux :: "('j \<Rightarrow> bool) \<Rightarrow> 'aux"
    and Paux :: "('j \<Rightarrow> 't) \<Rightarrow> 'aux"
    and conj_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'aux"
    and imply_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'aux"
    and forall_aux :: "'aux \<Rightarrow> 't"
    and exists_aux :: "'aux \<Rightarrow> 't"
    and inj_aux :: "'t \<Rightarrow> 'aux"
    and derives_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'j \<Rightarrow> bool"

locale SETS = SETS_Index full empty prop_inj complement intersect union equiv included
      indexed_intersect indexed_union +
    SETS_Aux Qaux Paux conj_aux imply_aux forall_aux exists_aux inj_aux derives_aux
  for full :: 't and empty :: 't and prop_inj :: "bool \<Rightarrow> 't"
    and complement :: "'t \<Rightarrow> 't"
    and intersect :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and union :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and equiv :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and included :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and indexed_intersect :: "('i \<Rightarrow> 't) \<Rightarrow> 't"
    and indexed_union :: "('i \<Rightarrow> 't) \<Rightarrow> 't"
    and Qaux :: "('t \<Rightarrow> bool) \<Rightarrow> 'aux"
    and Paux :: "('t \<Rightarrow> 't) \<Rightarrow> 'aux"
    and conj_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'aux"
    and imply_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'aux"
    and forall_aux :: "'aux \<Rightarrow> 't"
    and exists_aux :: "'aux \<Rightarrow> 't"
    and inj_aux :: "'t \<Rightarrow> 'aux"
    and derives_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 't \<Rightarrow> bool"

setup \<open>Sign.parent_path\<close>

locale Sets = Sets.SETS full empty prop_inj complement intersect union equiv included
      indexed_intersect indexed_union Qaux Paux conj_aux imply_aux forall_aux
      exists_aux inj_aux derives_aux
  for full :: 't and empty :: 't and prop_inj :: "bool \<Rightarrow> 't"
    and complement :: "'t \<Rightarrow> 't"
    and intersect :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and union :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and equiv :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and included :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and indexed_intersect :: "('i \<Rightarrow> 't) \<Rightarrow> 't"
    and indexed_union :: "('i \<Rightarrow> 't) \<Rightarrow> 't"
    and Qaux :: "('t \<Rightarrow> bool) \<Rightarrow> 'aux"
    and Paux :: "('t \<Rightarrow> 't) \<Rightarrow> 'aux"
    and conj_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'aux"
    and imply_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'aux"
    and forall_aux :: "'aux \<Rightarrow> 't"
    and exists_aux :: "'aux \<Rightarrow> 't"
    and inj_aux :: "'t \<Rightarrow> 'aux"
    and derives_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 't \<Rightarrow> bool"
begin

definition general_union :: "('t \<Rightarrow> bool) \<Rightarrow> 't" where
  "general_union P = exists_aux (conj_aux (Qaux P) (Paux id))"

definition general_intersect :: "('t \<Rightarrow> bool) \<Rightarrow> 't" where
  "general_intersect P = forall_aux (imply_aux (Qaux P) (Paux id))"

definition lift_full :: "'a \<Rightarrow> 't" where
  "lift_full a = full"

definition lift_empty :: "'a \<Rightarrow> 't" where
  "lift_empty a = empty"

definition lift_prop_inj :: "bool \<Rightarrow> 'a \<Rightarrow> 't" where
  "lift_prop_inj P a = prop_inj P"

definition lift_complement :: "('a \<Rightarrow> 't) \<Rightarrow> 'a \<Rightarrow> 't" where
  "lift_complement X a = complement (X a)"

definition lift_intersect ::
  "('a \<Rightarrow> 't) \<Rightarrow> ('a \<Rightarrow> 't) \<Rightarrow> 'a \<Rightarrow> 't" where
  "lift_intersect X Y a = intersect (X a) (Y a)"

definition lift_union ::
  "('a \<Rightarrow> 't) \<Rightarrow> ('a \<Rightarrow> 't) \<Rightarrow> 'a \<Rightarrow> 't" where
  "lift_union X Y a = union (X a) (Y a)"

definition lift_indexed_intersect ::
  "('i \<Rightarrow> 'a \<Rightarrow> 't) \<Rightarrow> 'a \<Rightarrow> 't" where
  "lift_indexed_intersect X a = indexed_intersect (\<lambda>i. X i a)"

definition lift_indexed_union ::
  "('i \<Rightarrow> 'a \<Rightarrow> 't) \<Rightarrow> 'a \<Rightarrow> 't" where
  "lift_indexed_union X a = indexed_union (\<lambda>i. X i a)"

definition lift_equiv :: "('a \<Rightarrow> 't) \<Rightarrow> ('a \<Rightarrow> 't) \<Rightarrow> bool" where
  "lift_equiv X Y \<longleftrightarrow> (\<forall>a. equiv (X a) (Y a))"

definition lift_included :: "('a \<Rightarrow> 't) \<Rightarrow> ('a \<Rightarrow> 't) \<Rightarrow> bool" where
  "lift_included X Y \<longleftrightarrow> (\<forall>a. included (X a) (Y a))"

type_synonym ('a, 'b) lift_Taux = "'a \<Rightarrow> 'b"

end

locale lift_SETS_Aux_Context =
  S: Sets full empty prop_inj complement intersect union equiv included
      indexed_intersect indexed_union QauxT PauxT conjT implyT forallT existsT injT derivesT +
  A: SETS_Aux Qaux Paux conj_aux imply_aux forall_aux exists_aux inj_aux derives_aux
  for full :: 't and empty :: 't and prop_inj :: "bool \<Rightarrow> 't"
    and complement :: "'t \<Rightarrow> 't"
    and intersect :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and union :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and equiv :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and included :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and indexed_intersect :: "('i \<Rightarrow> 't) \<Rightarrow> 't"
    and indexed_union :: "('i \<Rightarrow> 't) \<Rightarrow> 't"
    and QauxT :: "('t \<Rightarrow> bool) \<Rightarrow> 'auxT"
    and PauxT :: "('t \<Rightarrow> 't) \<Rightarrow> 'auxT"
    and conjT :: "'auxT \<Rightarrow> 'auxT \<Rightarrow> 'auxT"
    and implyT :: "'auxT \<Rightarrow> 'auxT \<Rightarrow> 'auxT"
    and forallT :: "'auxT \<Rightarrow> 't"
    and existsT :: "'auxT \<Rightarrow> 't"
    and injT :: "'t \<Rightarrow> 'auxT"
    and derivesT :: "'auxT \<Rightarrow> 'auxT \<Rightarrow> 't \<Rightarrow> bool"
    and Qaux :: "('t0 \<Rightarrow> bool) \<Rightarrow> 'aux"
    and Paux :: "('t0 \<Rightarrow> 't) \<Rightarrow> 'aux"
    and conj_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'aux"
    and imply_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'aux"
    and forall_aux :: "'aux \<Rightarrow> 't"
    and exists_aux :: "'aux \<Rightarrow> 't"
    and inj_aux :: "'t \<Rightarrow> 'aux"
    and derives_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 't0 \<Rightarrow> bool"
begin

definition lift_Qaux :: "('t0 \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> 'aux" where
  "lift_Qaux P a = Qaux P"
definition lift_Paux :: "('t0 \<Rightarrow> 'a \<Rightarrow> 't) \<Rightarrow> 'a \<Rightarrow> 'aux" where
  "lift_Paux P a = Paux (\<lambda>x. P x a)"
definition lift_conj_aux where "lift_conj_aux P Q a = conj_aux (P a) (Q a)"
definition lift_imply_aux where "lift_imply_aux P Q a = imply_aux (P a) (Q a)"
definition lift_forall_aux where "lift_forall_aux P a = forall_aux (P a)"
definition lift_exists_aux where "lift_exists_aux P a = exists_aux (P a)"
definition lift_derives_aux where
  "lift_derives_aux P Q x \<longleftrightarrow> (\<forall>a. derives_aux (P a) (Q a) x)"
definition lift_inj_aux where "lift_inj_aux P a = inj_aux (P a)"

end

text \<open>
  Rocq's @{text lift_SETS} instance uses the preceding polymorphic
  definitions at the particular auxiliary index @{typ "'a \<Rightarrow> 't"}.
  Keeping this specialization in a separate locale prevents the definitions
  themselves from fixing the source parameter @{text T0} to a function type.
\<close>

locale lift_SETS_Context =
  lift_SETS_Aux_Context full empty prop_inj complement intersect union equiv included
    indexed_intersect indexed_union QauxT PauxT conjT implyT forallT existsT injT derivesT
    Qaux Paux conj_aux imply_aux forall_aux exists_aux inj_aux derives_aux
  for full :: 't and empty :: 't and prop_inj :: "bool \<Rightarrow> 't"
    and complement :: "'t \<Rightarrow> 't"
    and intersect :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and union :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and equiv :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and included :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and indexed_intersect :: "('i \<Rightarrow> 't) \<Rightarrow> 't"
    and indexed_union :: "('i \<Rightarrow> 't) \<Rightarrow> 't"
    and QauxT :: "('t \<Rightarrow> bool) \<Rightarrow> 'auxT"
    and PauxT :: "('t \<Rightarrow> 't) \<Rightarrow> 'auxT"
    and conjT :: "'auxT \<Rightarrow> 'auxT \<Rightarrow> 'auxT"
    and implyT :: "'auxT \<Rightarrow> 'auxT \<Rightarrow> 'auxT"
    and forallT :: "'auxT \<Rightarrow> 't"
    and existsT :: "'auxT \<Rightarrow> 't"
    and injT :: "'t \<Rightarrow> 'auxT"
    and derivesT :: "'auxT \<Rightarrow> 'auxT \<Rightarrow> 't \<Rightarrow> bool"
    and Qaux :: "(('a \<Rightarrow> 't) \<Rightarrow> bool) \<Rightarrow> 'aux"
    and Paux :: "(('a \<Rightarrow> 't) \<Rightarrow> 't) \<Rightarrow> 'aux"
    and conj_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'aux"
    and imply_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'aux"
    and forall_aux :: "'aux \<Rightarrow> 't"
    and exists_aux :: "'aux \<Rightarrow> 't"
    and inj_aux :: "'t \<Rightarrow> 'aux"
    and derives_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> ('a \<Rightarrow> 't) \<Rightarrow> bool"

context Sets
begin

definition test1 :: "('a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> 't" where
  "test1 P a = prop_inj (P a)"

definition lift1 :: "'t \<Rightarrow> 'a \<Rightarrow> 't" where
  "lift1 X a = X"

definition filter1 :: "('a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> 't) \<Rightarrow> 'a \<Rightarrow> 't" where
  "filter1 P X a = intersect (prop_inj (P a)) (X a)"

definition lift_general_union :: "(('a \<Rightarrow> 't) \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> 't" where
  "lift_general_union P a = general_union (\<lambda>x. \<exists>X. P X \<and> X a = x)"

definition lift_general_intersect :: "(('a \<Rightarrow> 't) \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> 't" where
  "lift_general_intersect P a = general_intersect (\<lambda>x. \<exists>X. P X \<and> X a = x)"

end

context Sets
begin

definition projB :: "('a \<times> 'b) set \<Rightarrow> 'b set" where
  "projB S = {b. \<exists>a. (a, b) \<in> S}"

definition singleton :: "'a \<Rightarrow> 'a set" where
  "singleton a = {a}"

end

interpretation Prop_SETS: Sets True False id Not "(\<and>)" "(\<or>)"
  "(\<longleftrightarrow>)" "(\<longrightarrow>)"
  "\<lambda>P. \<forall>i. P i" "\<lambda>P. \<exists>i. P i"
  id id "\<lambda>P Q x. P x \<and> Q x" "\<lambda>P Q x. P x \<longrightarrow> Q x"
  All Ex "\<lambda>P _. P" "\<lambda>P Q x. P x \<longrightarrow> Q x"
  by unfold_locales

context lift_SETS_Context
begin

interpretation lift_SETS: Sets S.lift_full S.lift_empty S.lift_prop_inj S.lift_complement
  S.lift_intersect S.lift_union S.lift_equiv S.lift_included
  S.lift_indexed_intersect S.lift_indexed_union lift_Qaux lift_Paux
  lift_conj_aux lift_imply_aux lift_forall_aux lift_exists_aux lift_inj_aux lift_derives_aux
  by unfold_locales

end

text \<open>
  Rocq's remaining @{text SETS} fields form a type-indexed auxiliary family.
  HOL represents one source index type at a time; different index types use
  different interpretations of this locale and are never identified.
\<close>

locale SETS_Aux_Properties = SETS_Aux Qaux Paux conj_aux imply_aux
    forall_aux exists_aux inj_aux derives_aux
  for Qaux :: "('t0 \<Rightarrow> bool) \<Rightarrow> 'aux"
    and Paux :: "('t0 \<Rightarrow> 't) \<Rightarrow> 'aux"
    and conj_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'aux"
    and imply_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'aux"
    and forall_aux :: "'aux \<Rightarrow> 't"
    and exists_aux :: "'aux \<Rightarrow> 't"
    and inj_aux :: "'t \<Rightarrow> 'aux"
    and derives_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 't0 \<Rightarrow> bool"
    and included :: "'t \<Rightarrow> 't \<Rightarrow> bool" +
  assumes Sets_included_derives_aux:
      "included tx ty \<Longrightarrow> derives_aux (inj_aux tx) (inj_aux ty) t0"
    and Sets_derives_aux_trans:
      "derives_aux ax ay t0 \<Longrightarrow> derives_aux ay az t0 \<Longrightarrow>
       derives_aux ax az t0"
    and Sets_Qaux_right:
      "Pr t0 \<Longrightarrow> derives_aux aq (Qaux Pr) t0"
    and Sets_Paux_left:
      "derives_aux (Paux f) (inj_aux (f t0)) t0"
    and Sets_Paux_right:
      "derives_aux (inj_aux (f t0)) (Paux f) t0"
    and Sets_Qaux_left_extract:
      "(Pr t0 \<Longrightarrow> derives_aux lq1 lq2 t0) \<Longrightarrow>
       derives_aux (conj_aux (Qaux Pr) lq1) lq2 t0"
    and Sets_Qaux_right_extract:
      "(Pr t0 \<Longrightarrow> derives_aux rq1 rq2 t0) \<Longrightarrow>
       derives_aux rq1 (imply_aux (Qaux Pr) rq2) t0"
    and Sets_Qaux_implies_left:
      "Pr t0 \<Longrightarrow> derives_aux iq1 iq2 t0 \<Longrightarrow>
       derives_aux (imply_aux (Qaux Pr) iq1) iq2 t0"
    and Sets_conj_aux_right:
      "derives_aux cp cq1 t0 \<Longrightarrow> derives_aux cp cq2 t0 \<Longrightarrow>
       derives_aux cp (conj_aux cq1 cq2) t0"
    and Sets_exists_aux_left:
      "(\<And>t0. derives_aux exq (inj_aux ep) t0) \<Longrightarrow> included (exists_aux exq) ep"
    and Sets_exists_aux_right:
      "derives_aux (inj_aux erp) erq t0 \<Longrightarrow> included erp (exists_aux erq)"
    and Sets_forall_aux_left:
      "derives_aux flq (inj_aux flp) t0 \<Longrightarrow> included (forall_aux flq) flp"
    and Sets_forall_aux_right:
      "(\<And>t0. derives_aux (inj_aux frp) frq t0) \<Longrightarrow> included frp (forall_aux frq)"

definition add_In_Marker_curr :: "('a \<Rightarrow> 'b) \<Rightarrow> 'a \<Rightarrow> 'b" where
  "add_In_Marker_curr f a = f a"
definition add_In_Marker1 :: "('a \<Rightarrow> 'b) \<Rightarrow> 'a \<Rightarrow> 'b" where
  "add_In_Marker1 f a = f a"
definition add_In_Marker1i :: "('a \<Rightarrow> 'b) \<Rightarrow> 'a \<Rightarrow> 'b" where
  "add_In_Marker1i f a = f a"
definition add_In_Marker2 :: "('a \<Rightarrow> 'b) \<Rightarrow> 'a \<Rightarrow> 'b" where
  "add_In_Marker2 f a = f a"
definition add_In_Marker2t :: "('a \<Rightarrow> 'b) \<Rightarrow> 'a \<Rightarrow> 'b" where
  "add_In_Marker2t f a = f a"
definition add_In_Marker_head :: "'a \<Rightarrow> 'a" where
  "add_In_Marker_head a = a"
definition MarkerWrapper0 :: "('a \<Rightarrow> 'b) \<Rightarrow> 'a \<Rightarrow> 'b" where
  "MarkerWrapper0 f = f"
definition MarkerWrapper1 :: "('a \<Rightarrow> 'b \<Rightarrow> 'c) \<Rightarrow> 'a \<Rightarrow> 'b \<Rightarrow> 'c" where
  "MarkerWrapper1 f = f"
definition MarkerWrapper1N :: "('a \<Rightarrow> 'b \<Rightarrow> 'c) \<Rightarrow> 'a \<Rightarrow> 'b \<Rightarrow> 'c" where
  "MarkerWrapper1N f = f"
definition MarkerWrapper1i ::
  "('a \<Rightarrow> ('i \<Rightarrow> 'b) \<Rightarrow> 'b) \<Rightarrow>
    'a \<Rightarrow> ('i \<Rightarrow> 'b) \<Rightarrow> 'b" where
  "MarkerWrapper1i f = f"
definition MarkerWrapper2 ::
  "('a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> 'd) \<Rightarrow>
    'a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> 'd" where
  "MarkerWrapper2 f = f"
definition MarkerWrapper2t ::
  "('a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> 'c) \<Rightarrow>
    'a \<Rightarrow> 'b \<Rightarrow> 'c \<Rightarrow> 'c" where
  "MarkerWrapper2t f = f"

locale SETS_Properties = Sets full empty prop_inj complement intersect union
    equiv included indexed_intersect indexed_union Qaux Paux conj_aux imply_aux
    forall_aux exists_aux inj_aux derives_aux +
    SETS_Aux_Properties Qaux Paux conj_aux imply_aux forall_aux exists_aux
      inj_aux derives_aux included
  for full :: 't and empty :: 't and prop_inj :: "bool \<Rightarrow> 't"
    and complement :: "'t \<Rightarrow> 't"
    and intersect :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and union :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and indexed_intersect :: "('i \<Rightarrow> 't) \<Rightarrow> 't"
    and indexed_union :: "('i \<Rightarrow> 't) \<Rightarrow> 't"
    and equiv :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and included :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and Qaux :: "('t \<Rightarrow> bool) \<Rightarrow> 'aux"
    and Paux :: "('t \<Rightarrow> 't) \<Rightarrow> 'aux"
    and conj_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'aux"
    and imply_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'aux"
    and forall_aux :: "'aux \<Rightarrow> 't"
    and exists_aux :: "'aux \<Rightarrow> 't"
    and inj_aux :: "'t \<Rightarrow> 'aux"
    and derives_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 't \<Rightarrow> bool" +
  assumes Sets_included_refl: "included x x"
    and Sets_included_trans: "included x y \<Longrightarrow> included y z \<Longrightarrow> included x z"
    and Sets_equiv_Sets_included:
      "equiv x y \<longleftrightarrow> (included x y \<and> included y x)"
    and Sets_empty_included: "included empty x"
    and Sets_included_full: "included x full"
    and Sets_intersect_included1: "included (intersect x y) x"
    and Sets_intersect_included2: "included (intersect x y) y"
    and Sets_included_intersect:
      "included x y \<Longrightarrow> included x z \<Longrightarrow> included x (intersect y z)"
    and Sets_included_union1: "included x (union x y)"
    and Sets_included_union2: "included y (union x y)"
    and Sets_union_included_strong2:
      "included (intersect x u) z \<Longrightarrow> included (intersect y u) z \<Longrightarrow>
       included (intersect (union x y) u) z"
    and Sets_indexed_union_included_strong2:
      "(\<And>i. included (intersect (X i) u) z) \<Longrightarrow>
       included (intersect (indexed_union X) u) z"
    and Sets_included_indexed_union: "included (X i) (indexed_union X)"
    and Sets_indexed_union_included:
      "(\<And>i. included (X i) y) \<Longrightarrow> included (indexed_union X) y"
    and Sets_indexed_intersect_included: "included (indexed_intersect X) (X i)"
    and Sets_included_indexed_intersect:
      "(\<And>i. included y (X i)) \<Longrightarrow> included y (indexed_intersect X)"
    and Sets_prop_inj_included:
      "(P \<Longrightarrow> included x y) \<Longrightarrow> included (intersect (prop_inj P) x) y"
    and Sets_included_prop_inj: "P \<Longrightarrow> included x (prop_inj P)"
    and Sets_complement_fact:
      "included x (complement y) \<longleftrightarrow> equiv (intersect x y) empty"
begin

lemma Sets_included_general_union:
  assumes "X x"
  shows "included x (general_union X)"
proof -
  have d: "derives_aux (inj_aux x) (conj_aux (Qaux X) (Paux id)) x"
    by (metis assms Sets_conj_aux_right Sets_Qaux_right Sets_Paux_right id_apply)
  show ?thesis unfolding general_union_def by (rule Sets_exists_aux_right[OF d])
qed

lemma Sets_general_union_included:
  assumes upper: "\<And>x. X x \<Longrightarrow> included x y"
  shows "included (general_union X) y"
  unfolding general_union_def
proof (rule Sets_exists_aux_left; rule Sets_Qaux_left_extract)
  fix x
  assume "X x"
  then have step: "derives_aux (inj_aux x) (inj_aux y) x"
    by (rule Sets_included_derives_aux[OF upper])
  show "derives_aux (Paux id) (inj_aux y) x"
    by (metis Sets_derives_aux_trans Sets_Paux_left step id_apply)
qed

lemma Sets_general_intersect_included:
  assumes "X x"
  shows "included (general_intersect X) x"
proof -
  have d: "derives_aux (imply_aux (Qaux X) (Paux id)) (inj_aux x) x"
    by (metis assms Sets_Qaux_implies_left Sets_Paux_left id_apply)
  show ?thesis unfolding general_intersect_def by (rule Sets_forall_aux_left[OF d])
qed

lemma Sets_included_general_intersect:
  assumes lower: "\<And>x. X x \<Longrightarrow> included y x"
  shows "included y (general_intersect X)"
  unfolding general_intersect_def
proof (rule Sets_forall_aux_right; rule Sets_Qaux_right_extract)
  fix x
  assume "X x"
  then have step: "derives_aux (inj_aux y) (inj_aux x) x"
    by (rule Sets_included_derives_aux[OF lower])
  show "derives_aux (inj_aux y) (Paux id) x"
    by (metis Sets_derives_aux_trans Sets_Paux_right step id_apply)
qed

lemma Sets_filter1_defn:
  "filter1 P Q = lift_intersect (test1 P) Q"
  by (rule ext; simp add: Sets.filter1_def Sets.lift_intersect_def Sets.test1_def)

lemma Sets_equiv_refl: "equiv x x"
  by (simp add: Sets_equiv_Sets_included Sets_included_refl)

lemma Sets_equiv_sym: "equiv x y \<Longrightarrow> equiv y x"
  by (auto simp: Sets_equiv_Sets_included)

lemma Sets_equiv_trans: "equiv x y \<Longrightarrow> equiv y z \<Longrightarrow> equiv x z"
  by (auto simp: Sets_equiv_Sets_included intro: Sets_included_trans)

lemma Sets_equiv_equiv:
  "(\<forall>x. equiv x x) \<and> (\<forall>x y. equiv x y \<longrightarrow> equiv y x) \<and>
   (\<forall>x y z. equiv x y \<longrightarrow> equiv y z \<longrightarrow> equiv x z)"
  using Sets_equiv_refl Sets_equiv_sym Sets_equiv_trans by blast

lemma Sets_included_congr:
  "Proper (equiv \<Rightarrow>\<^sub>r (equiv \<Rightarrow>\<^sub>r (\<longleftrightarrow>))) included"
proof -
  have pointwise: "equiv x x' \<Longrightarrow> equiv y y' \<Longrightarrow>
    (included x y \<longleftrightarrow> included x' y')"
    for x x' y y'
    by (auto simp: Sets_equiv_Sets_included intro: Sets_included_trans)
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

lemma Sets_intersect_full_r: "equiv (intersect x full) x"
  by (simp add: Sets_equiv_Sets_included Sets_intersect_included1
      Sets_included_intersect Sets_included_full Sets_included_refl)

lemma Sets_intersect_full_l: "equiv (intersect full x) x"
  by (simp add: Sets_equiv_Sets_included Sets_intersect_included2
      Sets_included_intersect Sets_included_full Sets_included_refl)

lemma Sets_union_full_r: "equiv (union x full) full"
  by (simp add: Sets_equiv_Sets_included Sets_included_full Sets_included_union2)

lemma Sets_union_full_l: "equiv (union full x) full"
  by (simp add: Sets_equiv_Sets_included Sets_included_full Sets_included_union1)

lemma Sets_equiv_full_fact: "included full x \<longleftrightarrow> equiv x full"
  by (auto simp: Sets_equiv_Sets_included Sets_included_full)

lemma Sets_union_included:
  "included x z \<Longrightarrow> included y z \<Longrightarrow> included (union x y) z"
proof -
  assume xz: "included x z" and yz: "included y z"
  have ix: "included (intersect x full) z"
    by (rule Sets_included_trans[OF Sets_intersect_included1 xz])
  have iy: "included (intersect y full) z"
    by (rule Sets_included_trans[OF Sets_intersect_included1 yz])
  have core: "included (intersect (union x y) full) z"
    by (rule Sets_union_included_strong2[OF ix iy])
  have into: "included (union x y) (intersect (union x y) full)"
    by (rule Sets_included_intersect[OF Sets_included_refl Sets_included_full])
  show "included (union x y) z" by (rule Sets_included_trans[OF into core])
qed

lemma Sets_union_mono:
  "Proper (included \<Rightarrow>\<^sub>r (included \<Rightarrow>\<^sub>r included)) union"
proof -
  have pointwise: "included x x' \<Longrightarrow> included y y' \<Longrightarrow>
   included (union x y) (union x' y')"
    for x x' y y'
    by (auto intro: Sets_union_included Sets_included_trans
      Sets_included_union1 Sets_included_union2)
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

lemma Sets_union_congr:
  "Proper (equiv \<Rightarrow>\<^sub>r (equiv \<Rightarrow>\<^sub>r equiv)) union"
proof -
  have pointwise: "equiv x x' \<Longrightarrow> equiv y y' \<Longrightarrow> equiv (union x y) (union x' y')"
    for x x' y y'
    by (auto simp: Sets_equiv_Sets_included intro: Sets_union_mono[proper_rule])
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

lemma Sets_intersect_mono:
  "Proper (included \<Rightarrow>\<^sub>r (included \<Rightarrow>\<^sub>r included)) intersect"
proof -
  have pointwise: "included x x' \<Longrightarrow> included y y' \<Longrightarrow>
   included (intersect x y) (intersect x' y')"
    for x x' y y'
    by (auto intro: Sets_included_intersect Sets_included_trans
      Sets_intersect_included1 Sets_intersect_included2)
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

lemma Sets_intersect_congr:
  "Proper (equiv \<Rightarrow>\<^sub>r (equiv \<Rightarrow>\<^sub>r equiv)) intersect"
proof -
  have pointwise: "equiv x x' \<Longrightarrow> equiv y y' \<Longrightarrow> equiv (intersect x y) (intersect x' y')"
    for x x' y y'
    by (auto simp: Sets_equiv_Sets_included intro: Sets_intersect_mono[proper_rule])
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

lemma Sets_indexed_union_mono:
  "Proper ((\<lambda>X Y. \<forall>i. included (X i) (Y i)) \<Rightarrow>\<^sub>r included) indexed_union"
proof -
  have pointwise: "(\<And>i. included (X i) (Y i)) \<Longrightarrow> included (indexed_union X) (indexed_union Y)"
    for X Y
proof -
  assume point: "\<And>i. included (X i) (Y i)"
  show "included (indexed_union X) (indexed_union Y)"
  proof (rule Sets_indexed_union_included)
    fix i
    show "included (X i) (indexed_union Y)"
      by (rule Sets_included_trans[OF point Sets_included_indexed_union])
  qed
qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

lemma Sets_indexed_union_congr:
  "Proper ((\<lambda>X Y. \<forall>i. equiv (X i) (Y i)) \<Rightarrow>\<^sub>r equiv) indexed_union"
proof -
  have pointwise: "(\<And>i. equiv (X i) (Y i)) \<Longrightarrow> equiv (indexed_union X) (indexed_union Y)"
    for X Y
    by (auto simp: Sets_equiv_Sets_included intro: Sets_indexed_union_mono[proper_rule])
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

lemma Sets_indexed_intersect_mono:
  "Proper ((\<lambda>X Y. \<forall>i. included (X i) (Y i)) \<Rightarrow>\<^sub>r included) indexed_intersect"
proof -
  have pointwise: "(\<And>i. included (X i) (Y i)) \<Longrightarrow>
   included (indexed_intersect X) (indexed_intersect Y)"
    for X Y
proof -
  assume point: "\<And>i. included (X i) (Y i)"
  show "included (indexed_intersect X) (indexed_intersect Y)"
  proof (rule Sets_included_indexed_intersect)
    fix i
    show "included (indexed_intersect X) (Y i)"
      by (rule Sets_included_trans[OF Sets_indexed_intersect_included point])
  qed
qed
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

lemma Sets_indexed_intersect_congr:
  "Proper ((\<lambda>X Y. \<forall>i. equiv (X i) (Y i)) \<Rightarrow>\<^sub>r equiv) indexed_intersect"
proof -
  have pointwise: "(\<And>i. equiv (X i) (Y i)) \<Longrightarrow>
   equiv (indexed_intersect X) (indexed_intersect Y)"
    for X Y
    by (auto simp: Sets_equiv_Sets_included intro: Sets_indexed_intersect_mono[proper_rule])
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

lemma Sets_intersect_absorb1:
  "included x y \<Longrightarrow> equiv (intersect x y) x"
  by (auto simp: Sets_equiv_Sets_included intro: Sets_included_intersect
      Sets_intersect_included1 Sets_intersect_included2 Sets_included_refl)

lemma Sets_intersect_absorb2:
  "included x y \<Longrightarrow> equiv (intersect y x) x"
  by (auto simp: Sets_equiv_Sets_included intro: Sets_included_intersect
      Sets_intersect_included1 Sets_intersect_included2 Sets_included_refl)

lemma Sets_union_absorb1:
  "included x y \<Longrightarrow> equiv (union x y) y"
  by (auto simp: Sets_equiv_Sets_included intro: Sets_union_included
      Sets_included_union1 Sets_included_union2 Sets_included_refl)

lemma Sets_union_absorb2:
  "included x y \<Longrightarrow> equiv (union y x) y"
  by (auto simp: Sets_equiv_Sets_included intro: Sets_union_included
      Sets_included_union1 Sets_included_union2 Sets_included_refl)

lemma Sets_prop_inj_included_prop_inj:
  assumes implication: "P \<Longrightarrow> Q"
  shows "included (prop_inj P) (prop_inj Q)"
proof -
  have conditional: "P \<Longrightarrow> included full (prop_inj Q)"
    using implication Sets_included_prop_inj by blast
  have core: "included (intersect (prop_inj P) full) (prop_inj Q)"
    by (rule Sets_prop_inj_included[OF conditional])
  have into: "included (prop_inj P) (intersect (prop_inj P) full)"
    by (rule Sets_included_intersect[OF Sets_included_refl Sets_included_full])
  show ?thesis by (rule Sets_included_trans[OF into core])
qed

lemma Sets_prop_inj_and:
  "equiv (prop_inj (P \<and> Q)) (intersect (prop_inj P) (prop_inj Q))"
proof (simp add: Sets_equiv_Sets_included; intro conjI)
  show "included (prop_inj (P \<and> Q)) (intersect (prop_inj P) (prop_inj Q))"
    by (rule Sets_included_intersect;
        rule Sets_prop_inj_included_prop_inj; blast)
  have conditional: "P \<Longrightarrow> included (prop_inj Q) (prop_inj (P \<and> Q))"
    by (intro Sets_prop_inj_included_prop_inj; blast)
  show "included (intersect (prop_inj P) (prop_inj Q)) (prop_inj (P \<and> Q))"
    by (rule Sets_prop_inj_included[OF conditional])
qed

lemma Sets_prop_inj_or:
  "equiv (prop_inj (P \<or> Q)) (union (prop_inj P) (prop_inj Q))"
proof (simp add: Sets_equiv_Sets_included; intro conjI)
  have conditional:
    "P \<or> Q \<Longrightarrow> included full (union (prop_inj P) (prop_inj Q))"
  proof -
    assume "P \<or> Q"
    then show "included full (union (prop_inj P) (prop_inj Q))"
    proof
      assume p_true: P
      have "included full (prop_inj P)" by (rule Sets_included_prop_inj[OF p_true])
      then show ?thesis by (rule Sets_included_trans[OF _ Sets_included_union1])
    next
      assume q_true: Q
      have "included full (prop_inj Q)" by (rule Sets_included_prop_inj[OF q_true])
      then show ?thesis by (rule Sets_included_trans[OF _ Sets_included_union2])
    qed
  qed
  have core:
    "included (intersect (prop_inj (P \<or> Q)) full)
      (union (prop_inj P) (prop_inj Q))"
    by (rule Sets_prop_inj_included[OF conditional])
  have into: "included (prop_inj (P \<or> Q)) (intersect (prop_inj (P \<or> Q)) full)"
    by (rule Sets_included_intersect[OF Sets_included_refl Sets_included_full])
  show "included (prop_inj (P \<or> Q)) (union (prop_inj P) (prop_inj Q))"
    by (rule Sets_included_trans[OF into core])
  show "included (union (prop_inj P) (prop_inj Q)) (prop_inj (P \<or> Q))"
    by (rule Sets_union_included;
        rule Sets_prop_inj_included_prop_inj; blast)
qed

lemma Sets_prop_inj_ex:
  "equiv (prop_inj (\<exists>i. P i)) (indexed_union (\<lambda>i. prop_inj (P i)))"
proof (simp add: Sets_equiv_Sets_included; intro conjI)
  have conditional:
    "(\<exists>i. P i) \<Longrightarrow> included full (indexed_union (\<lambda>i. prop_inj (P i)))"
  proof -
    assume "\<exists>i. P i"
    then obtain i where Pi: "P i" by blast
    have "included full (prop_inj (P i))" by (rule Sets_included_prop_inj[OF Pi])
    then show ?thesis by (rule Sets_included_trans[OF _ Sets_included_indexed_union])
  qed
  have core:
    "included (intersect (prop_inj (\<exists>i. P i)) full)
      (indexed_union (\<lambda>i. prop_inj (P i)))"
    by (rule Sets_prop_inj_included[OF conditional])
  have into:
    "included (prop_inj (\<exists>i. P i)) (intersect (prop_inj (\<exists>i. P i)) full)"
    by (rule Sets_included_intersect[OF Sets_included_refl Sets_included_full])
  show "included (prop_inj (\<exists>i. P i)) (indexed_union (\<lambda>i. prop_inj (P i)))"
    by (rule Sets_included_trans[OF into core])
  show "included (indexed_union (\<lambda>i. prop_inj (P i))) (prop_inj (\<exists>i. P i))"
  proof (rule Sets_indexed_union_included)
    fix i
    show "included (prop_inj (P i)) (prop_inj (\<exists>i. P i))"
      by (rule Sets_prop_inj_included_prop_inj; blast)
  qed
qed

lemma Sets_test1_imply:
  "(\<And>a. P a \<Longrightarrow> Q a) \<Longrightarrow> lift_included (test1 P) (test1 Q)"
  by (auto simp: lift_included_def test1_def intro: Sets_prop_inj_included_prop_inj)

lemma Sets_test1_and:
  "lift_equiv (test1 (\<lambda>a. P a \<and> Q a))
    (lift_intersect (test1 P) (test1 Q))"
  by (simp add: lift_equiv_def test1_def lift_intersect_def Sets_prop_inj_and)

lemma Sets_test1_or:
  "lift_equiv (test1 (\<lambda>a. P a \<or> Q a))
    (lift_union (test1 P) (test1 Q))"
  by (simp add: lift_equiv_def test1_def lift_union_def Sets_prop_inj_or)

lemma Sets_prop_inj_mono:
  "Proper ((\<longrightarrow>) \<Rightarrow>\<^sub>r included) prop_inj"
proof -
  have pointwise: "(P \<longrightarrow> Q) \<Longrightarrow> included (prop_inj P) (prop_inj Q)"
    for P Q
    by (rule Sets_prop_inj_included_prop_inj; blast)
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

lemma Sets_prop_inj_congr:
  "Proper ((\<longleftrightarrow>) \<Rightarrow>\<^sub>r equiv) prop_inj"
proof -
  have pointwise: "(P \<longleftrightarrow> Q) \<Longrightarrow> equiv (prop_inj P) (prop_inj Q)"
    for P Q
    by (auto simp: Sets_equiv_Sets_included intro: Sets_prop_inj_mono[proper_rule])
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

lemma Sets_test1_mono:
  "Proper ((\<lambda>P Q. \<forall>a. P a \<longrightarrow> Q a) \<Rightarrow>\<^sub>r lift_included) test1"
proof -
  have pointwise: "(\<forall>a. P a \<longrightarrow> Q a) \<Longrightarrow> lift_included (test1 P) (test1 Q)"
    for P Q
    by (auto simp: lift_included_def test1_def intro: Sets_prop_inj_mono[proper_rule])
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

lemma Sets_test1_congr:
  "Proper ((\<lambda>P Q. \<forall>a. P a \<longleftrightarrow> Q a) \<Rightarrow>\<^sub>r lift_equiv) test1"
proof -
  have pointwise: "(\<forall>a. P a \<longleftrightarrow> Q a) \<Longrightarrow> lift_equiv (test1 P) (test1 Q)"
    for P Q
    by (auto simp: lift_equiv_def test1_def intro: Sets_prop_inj_congr[proper_rule])
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

lemma Sets_filter1_mono:
  "Proper ((\<lambda>P Q. \<forall>a. P a \<longrightarrow> Q a) \<Rightarrow>\<^sub>r ((\<lambda>X Y. \<forall>a. included (X a) (Y a)) \<Rightarrow>\<^sub>r lift_included)) filter1"
proof -
  have pointwise: "lift_included (filter1 P X) (filter1 Q Y)"
    if predicate_order: "\<forall>a. P a \<longrightarrow> Q a"
      and value_order: "\<forall>a. included (X a) (Y a)"
    for P Q X Y
using predicate_order value_order
  by (auto simp: lift_included_def filter1_def intro: Sets_intersect_mono[proper_rule]
      Sets_prop_inj_mono[proper_rule])
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

lemma Sets_filter1_congr:
  "Proper ((\<lambda>P Q. \<forall>a. P a \<longleftrightarrow> Q a) \<Rightarrow>\<^sub>r ((\<lambda>X Y. \<forall>a. equiv (X a) (Y a)) \<Rightarrow>\<^sub>r lift_equiv)) filter1"
proof -
  have pointwise: "lift_equiv (filter1 P X) (filter1 Q Y)"
    if predicate_equiv: "\<forall>a. P a \<longleftrightarrow> Q a"
      and value_equiv: "\<forall>a. equiv (X a) (Y a)"
    for P Q X Y
using predicate_equiv value_equiv
  by (auto simp: lift_equiv_def filter1_def intro: Sets_intersect_congr[proper_rule]
      Sets_prop_inj_congr[proper_rule])
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

lemma Sets_lift1_mono:
  "Proper (included \<Rightarrow>\<^sub>r lift_included) lift1"
proof -
  have pointwise: "included x y \<Longrightarrow> lift_included (lift1 x) (lift1 y)"
    for x y
    by (simp add: lift_included_def lift1_def)
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

lemma Sets_lift1_congr:
  "Proper (equiv \<Rightarrow>\<^sub>r lift_equiv) lift1"
proof -
  have pointwise: "equiv x y \<Longrightarrow> lift_equiv (lift1 x) (lift1 y)"
    for x y
    by (simp add: lift_equiv_def lift1_def)
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed
context
  fixes LQaux :: "(('a \<Rightarrow> 't) \<Rightarrow> bool) \<Rightarrow> 'auxL"
    and LPaux :: "(('a \<Rightarrow> 't) \<Rightarrow> 't) \<Rightarrow> 'auxL"
    and Lconj :: "'auxL \<Rightarrow> 'auxL \<Rightarrow> 'auxL"
    and Limply :: "'auxL \<Rightarrow> 'auxL \<Rightarrow> 'auxL"
    and Lforall :: "'auxL \<Rightarrow> 't"
    and Lexists :: "'auxL \<Rightarrow> 't"
    and Linj :: "'t \<Rightarrow> 'auxL"
    and Lderives :: "'auxL \<Rightarrow> 'auxL \<Rightarrow> ('a \<Rightarrow> 't) \<Rightarrow> bool"
  assumes L_properties:
    "SETS_Aux_Properties LQaux LPaux Lconj Limply Lforall Lexists
      Linj Lderives included"
begin

interpretation L: SETS_Aux_Properties LQaux LPaux Lconj Limply Lforall Lexists
  Linj Lderives included
  by (rule L_properties)


interpretation lift_SETS_Properties: SETS_Properties
  lift_full lift_empty lift_prop_inj lift_complement lift_intersect lift_union
  lift_indexed_intersect lift_indexed_union lift_equiv lift_included
  "\<lambda>P a. LQaux P" "\<lambda>P a. LPaux (\<lambda>x. P x a)"
  "\<lambda>P Q a. Lconj (P a) (Q a)" "\<lambda>P Q a. Limply (P a) (Q a)"
  "\<lambda>P a. Lforall (P a)" "\<lambda>P a. Lexists (P a)"
  "\<lambda>P a. Linj (P a)" "\<lambda>P Q x. \<forall>a. Lderives (P a) (Q a) x"
  by standard
    (auto simp: lift_full_def lift_empty_def lift_prop_inj_def
      lift_complement_def lift_intersect_def lift_union_def
      lift_indexed_intersect_def lift_indexed_union_def lift_equiv_def
      lift_included_def lift_general_union_def lift_general_intersect_def
      Sets_equiv_Sets_included Sets_complement_fact
      intro: Sets_included_refl Sets_included_trans
      Sets_empty_included Sets_included_full Sets_intersect_included1
      Sets_intersect_included2 Sets_included_intersect Sets_included_union1
      Sets_included_union2 Sets_union_included_strong2
      Sets_indexed_union_included_strong2 Sets_included_indexed_union
      Sets_indexed_union_included Sets_indexed_intersect_included
      Sets_included_indexed_intersect Sets_prop_inj_included
      Sets_included_prop_inj
      L.Sets_included_derives_aux L.Sets_derives_aux_trans L.Sets_Qaux_right
      L.Sets_Paux_left L.Sets_Paux_right L.Sets_Qaux_left_extract
      L.Sets_Qaux_right_extract L.Sets_Qaux_implies_left L.Sets_conj_aux_right
      L.Sets_exists_aux_left L.Sets_exists_aux_right L.Sets_forall_aux_left
      L.Sets_forall_aux_right
      dest: Sets_complement_fact[THEN iffD1]
      )

end

lemma Sets_union_comm: "equiv (union x y) (union y x)"
  by (simp add: Sets_equiv_Sets_included Sets_union_included
      Sets_included_union1 Sets_included_union2)

lemma Sets_union_assoc: "equiv (union (union x y) z) (union x (union y z))"
  by (auto simp: Sets_equiv_Sets_included intro: Sets_union_included
      Sets_included_union1 Sets_included_union2 Sets_included_trans)

lemma Sets_intersect_comm: "equiv (intersect x y) (intersect y x)"
  by (auto simp: Sets_equiv_Sets_included intro: Sets_included_intersect
      Sets_intersect_included1 Sets_intersect_included2)

lemma Sets_intersect_assoc:
  "equiv (intersect (intersect x y) z) (intersect x (intersect y z))"
  by (auto simp: Sets_equiv_Sets_included intro: Sets_included_intersect
      Sets_intersect_included1 Sets_intersect_included2 Sets_included_trans)

lemma Sets_union_included_strong1:
  "included (intersect u x) z \<Longrightarrow> included (intersect u y) z \<Longrightarrow>
   included (intersect u (union x y)) z"
proof -
  assume hx: "included (intersect u x) z" and hy: "included (intersect u y) z"
  have cx: "included (intersect x u) z"
    by (rule iffD2[OF Sets_included_congr[proper_rule, OF Sets_intersect_comm Sets_equiv_refl] hx])
  have cy: "included (intersect y u) z"
    by (rule iffD2[OF Sets_included_congr[proper_rule, OF Sets_intersect_comm Sets_equiv_refl] hy])
  have core: "included (intersect (union x y) u) z"
    by (rule Sets_union_included_strong2[OF cx cy])
  show ?thesis
    by (rule iffD2[OF Sets_included_congr[proper_rule, OF Sets_intersect_comm Sets_equiv_refl] core])
qed

lemma Sets_indexed_union_included_strong1:
  "(\<And>i. included (intersect u (X i)) z) \<Longrightarrow>
   included (intersect u (indexed_union X)) z"
proof -
  assume each: "\<And>i. included (intersect u (X i)) z"
  have each': "\<And>i. included (intersect (X i) u) z"
  proof -
    fix i
    show "included (intersect (X i) u) z"
      by (rule iffD2[OF Sets_included_congr[proper_rule, OF Sets_intersect_comm Sets_equiv_refl]
            each[of i]])
  qed
  have core: "included (intersect (indexed_union X) u) z"
    by (rule Sets_indexed_union_included_strong2[OF each'])
  show ?thesis
    by (rule iffD2[OF Sets_included_congr[proper_rule, OF Sets_intersect_comm Sets_equiv_refl] core])
qed

lemma Sets_union_empty_r: "equiv (union x empty) x"
  by (simp add: Sets_equiv_Sets_included Sets_included_union1 Sets_union_included
      Sets_empty_included Sets_included_refl)

lemma Sets_union_empty_l: "equiv (union empty x) x"
  by (simp add: Sets_equiv_Sets_included Sets_included_union2 Sets_union_included
      Sets_empty_included Sets_included_refl)

lemma Sets_equiv_empty_fact: "included x empty \<longleftrightarrow> equiv x empty"
  by (auto simp: Sets_equiv_Sets_included Sets_empty_included)

lemma Sets_intersect_empty_r: "equiv (intersect x empty) empty"
  by (simp add: Sets_equiv_Sets_included Sets_intersect_included2
      Sets_empty_included)

lemma Sets_intersect_empty_l: "equiv (intersect empty x) empty"
  by (simp add: Sets_equiv_Sets_included Sets_intersect_included1
      Sets_empty_included)

lemma Sets_intersect_union_distr_r_aux:
  "equiv (intersect (union x y) z)
    (union (intersect x z) (intersect y z))"
proof (simp add: Sets_equiv_Sets_included; intro conjI)
  show "included (intersect (union x y) z)
      (union (intersect x z) (intersect y z))"
  proof (rule Sets_union_included_strong2)
    show "included (intersect x z) (union (intersect x z) (intersect y z))"
      by (rule Sets_included_union1)
    show "included (intersect y z) (union (intersect x z) (intersect y z))"
      by (rule Sets_included_union2)
  qed
  show "included (union (intersect x z) (intersect y z))
      (intersect (union x y) z)"
  proof (rule Sets_union_included)
    show "included (intersect x z) (intersect (union x y) z)"
      by (rule Sets_intersect_mono[proper_rule, OF Sets_included_union1 Sets_included_refl])
    show "included (intersect y z) (intersect (union x y) z)"
      by (rule Sets_intersect_mono[proper_rule, OF Sets_included_union2 Sets_included_refl])
  qed
qed

lemma Sets_intersect_union_distr_l_aux:
  "equiv (intersect x (union y z))
    (union (intersect x y) (intersect x z))"
proof -
  have first: "equiv (intersect x (union y z)) (intersect (union y z) x)"
    by (rule Sets_intersect_comm)
  have middle:
    "equiv (intersect (union y z) x) (union (intersect y x) (intersect z x))"
    by (rule Sets_intersect_union_distr_r_aux)
  have last:
    "equiv (union (intersect y x) (intersect z x))
      (union (intersect x y) (intersect x z))"
    by (rule Sets_union_congr[proper_rule]; rule Sets_intersect_comm)
  show ?thesis by (rule Sets_equiv_trans[OF first Sets_equiv_trans[OF middle last]])
qed

lemma Sets_intersect_indexed_union_distr_r_aux:
  "equiv (intersect (indexed_union X) y)
    (indexed_union (\<lambda>i. intersect (X i) y))"
proof (simp add: Sets_equiv_Sets_included; intro conjI)
  show "included (intersect (indexed_union X) y)
      (indexed_union (\<lambda>i. intersect (X i) y))"
  proof (rule Sets_indexed_union_included_strong2)
    fix i
    show "included (intersect (X i) y)
      (indexed_union (\<lambda>i. intersect (X i) y))"
      by (rule Sets_included_indexed_union)
  qed
  show "included (indexed_union (\<lambda>i. intersect (X i) y))
      (intersect (indexed_union X) y)"
  proof (rule Sets_indexed_union_included)
    fix i
    show "included (intersect (X i) y) (intersect (indexed_union X) y)"
      by (rule Sets_intersect_mono[proper_rule, OF Sets_included_indexed_union Sets_included_refl])
  qed
qed

lemma Sets_intersect_indexed_union_distr_l_aux:
  "equiv (intersect x (indexed_union Y))
    (indexed_union (\<lambda>i. intersect x (Y i)))"
proof -
  have first: "equiv (intersect x (indexed_union Y)) (intersect (indexed_union Y) x)"
    by (rule Sets_intersect_comm)
  have middle:
    "equiv (intersect (indexed_union Y) x)
      (indexed_union (\<lambda>i. intersect (Y i) x))"
    by (rule Sets_intersect_indexed_union_distr_r_aux)
  have last:
    "equiv (indexed_union (\<lambda>i. intersect (Y i) x))
      (indexed_union (\<lambda>i. intersect x (Y i)))"
    by (rule Sets_indexed_union_congr[proper_rule]; intro allI; rule Sets_intersect_comm)
  show ?thesis by (rule Sets_equiv_trans[OF first Sets_equiv_trans[OF middle last]])
qed

lemma Sets_union_intersect_distr_r_aux:
  "equiv (union (intersect x y) z)
    (intersect (union x z) (union y z))"
proof (simp add: Sets_equiv_Sets_included; intro conjI)
  show "included (union (intersect x y) z)
      (intersect (union x z) (union y z))"
  proof (rule Sets_union_included)
    show "included (intersect x y) (intersect (union x z) (union y z))"
    proof (rule Sets_included_intersect)
      show "included (intersect x y) (union x z)"
        by (rule Sets_included_trans[OF Sets_intersect_included1 Sets_included_union1])
      show "included (intersect x y) (union y z)"
        by (rule Sets_included_trans[OF Sets_intersect_included2 Sets_included_union1])
    qed
    show "included z (intersect (union x z) (union y z))"
      by (rule Sets_included_intersect[OF Sets_included_union2 Sets_included_union2])
  qed
  show "included (intersect (union x z) (union y z))
      (union (intersect x y) z)"
  proof (rule Sets_union_included_strong1)
    show "included (intersect (union x z) y) (union (intersect x y) z)"
    proof (rule Sets_union_included_strong2)
      show "included (intersect x y) (union (intersect x y) z)"
        by (rule Sets_included_union1)
      have "included (intersect z y) z" by (rule Sets_intersect_included1)
      then show "included (intersect z y) (union (intersect x y) z)"
        by (rule Sets_included_trans[OF _ Sets_included_union2])
    qed
    have "included (intersect (union x z) z) z" by (rule Sets_intersect_included2)
    then show "included (intersect (union x z) z) (union (intersect x y) z)"
      by (rule Sets_included_trans[OF _ Sets_included_union2])
  qed
qed

lemma Sets_union_intersect_distr_l_aux:
  "equiv (union x (intersect y z))
    (intersect (union x y) (union x z))"
proof -
  have first: "equiv (union x (intersect y z)) (union (intersect y z) x)"
    by (rule Sets_union_comm)
  have middle:
    "equiv (union (intersect y z) x) (intersect (union y x) (union z x))"
    by (rule Sets_union_intersect_distr_r_aux)
  have last:
    "equiv (intersect (union y x) (union z x))
      (intersect (union x y) (union x z))"
    by (rule Sets_intersect_congr[proper_rule]; rule Sets_union_comm)
  show ?thesis by (rule Sets_equiv_trans[OF first Sets_equiv_trans[OF middle last]])
qed

lemma Sets_complement_self_intersect:
  "equiv (intersect (complement x) x) empty"
  by (rule iffD1[OF Sets_complement_fact Sets_included_refl])

lemma Sets_intersect_complement_self:
  "equiv (intersect x (complement x)) empty"
  by (rule Sets_equiv_trans[OF Sets_intersect_comm Sets_complement_self_intersect])

lemma Sets_contrapositive_PP:
  "included x y \<Longrightarrow> included (complement y) (complement x)"
proof -
  assume xy: "included x y"
  have mono: "included (intersect (complement y) x) (intersect (complement y) y)"
    by (rule Sets_intersect_mono[proper_rule, OF Sets_included_refl xy])
  have right_empty: "included (intersect (complement y) y) empty"
    using Sets_complement_self_intersect
    by (simp add: Sets_equiv_Sets_included)
  have left_empty: "included (intersect (complement y) x) empty"
    by (rule Sets_included_trans[OF mono right_empty])
  have eq_empty: "equiv (intersect (complement y) x) empty"
    by (simp add: Sets_equiv_Sets_included left_empty Sets_empty_included)
  show ?thesis by (rule iffD2[OF Sets_complement_fact eq_empty])
qed

lemma Sets_contrapositive_PC:
  "included y (complement x) \<Longrightarrow> included x (complement y)"
proof -
  assume h: "included y (complement x)"
  have empty_yx: "equiv (intersect y x) empty"
    by (rule iffD1[OF Sets_complement_fact h])
  have empty_xy: "equiv (intersect x y) empty"
    by (rule Sets_equiv_trans[OF Sets_intersect_comm empty_yx])
  show ?thesis by (rule iffD2[OF Sets_complement_fact empty_xy])
qed

lemma Sets_included_double_complement:
  "included x (complement (complement x))"
  by (rule Sets_contrapositive_PC[OF Sets_included_refl])

lemma Sets_included_complement_intersect:
  "included (union (complement x) (complement y))
    (complement (intersect x y))"
proof (rule Sets_union_included)
  show "included (complement x) (complement (intersect x y))"
    by (rule Sets_contrapositive_PP[OF Sets_intersect_included1])
  show "included (complement y) (complement (intersect x y))"
    by (rule Sets_contrapositive_PP[OF Sets_intersect_included2])
qed

lemma Sets_complement_union:
  "equiv (complement (union x y))
    (intersect (complement x) (complement y))"
proof (simp add: Sets_equiv_Sets_included; intro conjI)
  show "included (complement (union x y))
      (intersect (complement x) (complement y))"
  proof (rule Sets_included_intersect)
    show "included (complement (union x y)) (complement x)"
      by (rule Sets_contrapositive_PP[OF Sets_included_union1])
    show "included (complement (union x y)) (complement y)"
      by (rule Sets_contrapositive_PP[OF Sets_included_union2])
  qed
  have dx:
    "included (intersect (intersect (complement x) (complement y)) x) empty"
  proof -
    have "included (intersect (intersect (complement x) (complement y)) x)
      (intersect (complement x) x)"
      by (rule Sets_intersect_mono[proper_rule, OF Sets_intersect_included1 Sets_included_refl])
    moreover have "included (intersect (complement x) x) empty"
      using Sets_complement_self_intersect by (simp add: Sets_equiv_Sets_included)
    ultimately show ?thesis by (rule Sets_included_trans)
  qed
  have dy:
    "included (intersect (intersect (complement x) (complement y)) y) empty"
  proof -
    have "included (intersect (intersect (complement x) (complement y)) y)
      (intersect (complement y) y)"
      by (rule Sets_intersect_mono[proper_rule, OF Sets_intersect_included2 Sets_included_refl])
    moreover have "included (intersect (complement y) y) empty"
      using Sets_complement_self_intersect by (simp add: Sets_equiv_Sets_included)
    ultimately show ?thesis by (rule Sets_included_trans)
  qed
  have distributed:
    "equiv (intersect (intersect (complement x) (complement y)) (union x y))
      (union (intersect (intersect (complement x) (complement y)) x)
        (intersect (intersect (complement x) (complement y)) y))"
    by (rule Sets_intersect_union_distr_l_aux)
  have union_empty:
    "included (union (intersect (intersect (complement x) (complement y)) x)
      (intersect (intersect (complement x) (complement y)) y)) empty"
    by (rule Sets_union_included[OF dx dy])
  have lhs_empty:
    "included (intersect (intersect (complement x) (complement y)) (union x y)) empty"
    by (rule iffD2[OF Sets_included_congr[proper_rule, OF distributed Sets_equiv_refl] union_empty])
  have eq_empty:
    "equiv (intersect (intersect (complement x) (complement y)) (union x y)) empty"
    by (simp add: Sets_equiv_Sets_included lhs_empty Sets_empty_included)
  show "included (intersect (complement x) (complement y)) (complement (union x y))"
    by (rule iffD2[OF Sets_complement_fact eq_empty])
qed

lemma Sets_complement_empty: "equiv (complement empty) full"
proof (simp add: Sets_equiv_Sets_included; intro conjI)
  show "included (complement empty) full" by (rule Sets_included_full)
  have eq_empty: "equiv (intersect full empty) empty"
    by (rule Sets_intersect_empty_r)
  show "included full (complement empty)"
    by (rule iffD2[OF Sets_complement_fact eq_empty])
qed

lemma Sets_complement_full: "equiv (complement full) empty"
proof -
  have core: "equiv (intersect (complement full) full) empty"
    by (rule iffD1[OF Sets_complement_fact Sets_included_refl])
  have first: "equiv (complement full) (intersect (complement full) full)"
    by (rule Sets_equiv_sym[OF Sets_intersect_full_r])
  show ?thesis by (rule Sets_equiv_trans[OF first core])
qed

lemma Sets_complement_mono:
  "Proper ((conversep included) \<Rightarrow>\<^sub>r included) complement"
proof -
  have pointwise: "included x y \<Longrightarrow> included (complement y) (complement x)"
    for x y
    by (rule Sets_contrapositive_PP)
  show ?thesis using pointwise unfolding Proper_def respectful_def conversep_iff by blast
qed

lemma Sets_complement_congr:
  "Proper (equiv \<Rightarrow>\<^sub>r equiv) complement"
proof -
  have pointwise: "equiv x y \<Longrightarrow> equiv (complement x) (complement y)"
    for x y
    by (auto simp: Sets_equiv_Sets_included intro: Sets_contrapositive_PP)
  show ?thesis using pointwise unfolding Proper_def respectful_def by blast
qed

lemma Sets_union_empty_aux: "equiv (union x empty) x"
  by (rule Sets_union_empty_r)

lemma Sets_empty_union: "equiv (union empty x) x"
  by (rule Sets_union_empty_l)

lemma Sets_intersect_empty: "equiv (intersect x empty) empty"
  by (rule Sets_intersect_empty_r)

lemma Sets_empty_intersect: "equiv (intersect empty x) empty"
  by (rule Sets_intersect_empty_l)

lemma Sets_intersect_full: "equiv (intersect x full) x"
  by (rule Sets_intersect_full_r)

lemma Sets_full_intersect: "equiv (intersect full x) x"
  by (rule Sets_intersect_full_l)

end

interpretation Prop_SETS_Properties: SETS_Properties True False id Not "(\<and>)" "(\<or>)"
  "\<lambda>P. \<forall>i. P i" "\<lambda>P. \<exists>i. P i" "(\<longleftrightarrow>)" "(\<longrightarrow>)"
  id id "\<lambda>P Q x. P x \<and> Q x" "\<lambda>P Q x. P x \<longrightarrow> Q x"
  All Ex "\<lambda>P _. P" "\<lambda>P Q x. P x \<longrightarrow> Q x"
  by standard auto

locale SETS_General_Properties = SETS_Properties full empty prop_inj complement
    intersect union indexed_intersect indexed_union equiv included
    Qaux Paux conj_aux imply_aux forall_aux exists_aux inj_aux derives_aux
  for full :: 't and empty :: 't and prop_inj :: "bool \<Rightarrow> 't"
    and complement :: "'t \<Rightarrow> 't"
    and intersect :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and union :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and indexed_intersect :: "('i \<Rightarrow> 't) \<Rightarrow> 't"
    and indexed_union :: "('i \<Rightarrow> 't) \<Rightarrow> 't"
    and equiv :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and included :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and Qaux :: "('t \<Rightarrow> bool) \<Rightarrow> 'aux"
    and Paux :: "('t \<Rightarrow> 't) \<Rightarrow> 'aux"
    and conj_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'aux"
    and imply_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'aux"
    and forall_aux :: "'aux \<Rightarrow> 't"
    and exists_aux :: "'aux \<Rightarrow> 't"
    and inj_aux :: "'t \<Rightarrow> 'aux"
    and derives_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 't \<Rightarrow> bool"

interpretation Prop_SETS_General_Properties: SETS_General_Properties
  True False id Not "(\<and>)" "(\<or>)" "\<lambda>P. \<forall>i. P i" "\<lambda>P. \<exists>i. P i"
  "(\<longleftrightarrow>)" "(\<longrightarrow>)"
  id id "\<lambda>P Q x. P x \<and> Q x" "\<lambda>P Q x. P x \<longrightarrow> Q x"
  All Ex "\<lambda>P _. P" "\<lambda>P Q x. P x \<longrightarrow> Q x"
  by standard (auto simp: Sets.general_union_def Sets.general_intersect_def)

context SETS_General_Properties
begin

lemma lift_included_general_unionI:
  assumes "X x"
  shows "lift_included x (lift_general_union X)"
  unfolding lift_included_def lift_general_union_def
proof (intro allI)
  fix a
  show "included (x a) (general_union (\<lambda>v. \<exists>z. X z \<and> z a = v))"
    by (rule Sets_included_general_union; use assms in blast)
qed

lemma lift_general_union_includedI:
  assumes "\<And>x. X x \<Longrightarrow> lift_included x y"
  shows "lift_included (lift_general_union X) y"
  unfolding lift_included_def lift_general_union_def
proof (intro allI)
  fix a
  show "included (general_union (\<lambda>v. \<exists>x. X x \<and> x a = v)) (y a)"
  proof (rule Sets_general_union_included)
    fix v
    assume "\<exists>x. X x \<and> x a = v"
    then obtain x where source: "X x" "x a = v" by blast
    from assms[OF source(1)] source(2) show "included v (y a)"
      unfolding lift_included_def by blast
  qed
qed

lemma lift_general_intersect_includedI:
  assumes "X x"
  shows "lift_included (lift_general_intersect X) x"
  unfolding lift_included_def lift_general_intersect_def
proof (intro allI)
  fix a
  show "included (general_intersect (\<lambda>v. \<exists>z. X z \<and> z a = v)) (x a)"
    by (rule Sets_general_intersect_included; use assms in blast)
qed

lemma lift_included_general_intersectI:
  assumes "\<And>x. X x \<Longrightarrow> lift_included y x"
  shows "lift_included y (lift_general_intersect X)"
  unfolding lift_included_def lift_general_intersect_def
proof (intro allI)
  fix a
  show "included (y a) (general_intersect (\<lambda>v. \<exists>x. X x \<and> x a = v))"
  proof (rule Sets_included_general_intersect)
    fix v
    assume "\<exists>x. X x \<and> x a = v"
    then obtain x where source: "X x" "x a = v" by blast
    from assms[OF source(1)] source(2) show "included (y a) v"
      unfolding lift_included_def by blast
  qed
qed

end

locale SETS_Nat_Properties = SETS_Properties full empty prop_inj complement
    intersect union indexed_intersect indexed_union equiv included
    Qaux Paux conj_aux imply_aux forall_aux exists_aux inj_aux derives_aux
  for full :: 't and empty :: 't and prop_inj :: "bool \<Rightarrow> 't"
    and complement :: "'t \<Rightarrow> 't"
    and intersect :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and union :: "'t \<Rightarrow> 't \<Rightarrow> 't"
    and indexed_intersect :: "(nat \<Rightarrow> 't) \<Rightarrow> 't"
    and indexed_union :: "(nat \<Rightarrow> 't) \<Rightarrow> 't"
    and equiv :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and included :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and Qaux :: "('t \<Rightarrow> bool) \<Rightarrow> 'aux"
    and Paux :: "('t \<Rightarrow> 't) \<Rightarrow> 'aux"
    and conj_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'aux"
    and imply_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 'aux"
    and forall_aux :: "'aux \<Rightarrow> 't"
    and exists_aux :: "'aux \<Rightarrow> 't"
    and inj_aux :: "'t \<Rightarrow> 'aux"
    and derives_aux :: "'aux \<Rightarrow> 'aux \<Rightarrow> 't \<Rightarrow> bool"

context SETS_Nat_Properties
begin

lemma omega_union_union:
  assumes zs: "\<And>n. zs n = union (xs n) (ys n)"
    and x: "equiv x (indexed_union xs)" "\<And>n. included (xs n) (xs (Suc n))"
    and y: "equiv y (indexed_union ys)" "\<And>n. included (ys n) (ys (Suc n))"
  shows "equiv (union x y) (indexed_union zs) \<and>
    (\<forall>n. included (zs n) (zs (Suc n)))"
proof
  have left: "included (union x y) (indexed_union zs)"
  proof (rule Sets_union_included)
    have x_to_xs: "included x (indexed_union xs)" using x(1)
      by (simp add: Sets_equiv_Sets_included)
    have xs_to_zs: "included (indexed_union xs) (indexed_union zs)"
    proof (rule Sets_indexed_union_mono[proper_rule]; intro allI)
      fix n
      have "included (xs n) (union (xs n) (ys n))" by (rule Sets_included_union1)
      then show "included (xs n) (zs n)" by (simp add: zs)
    qed
    show "included x (indexed_union zs)"
      by (rule Sets_included_trans[OF x_to_xs xs_to_zs])
  next
    have y_to_ys: "included y (indexed_union ys)" using y(1)
      by (simp add: Sets_equiv_Sets_included)
    have ys_to_zs: "included (indexed_union ys) (indexed_union zs)"
    proof (rule Sets_indexed_union_mono[proper_rule]; intro allI)
      fix n
      have "included (ys n) (union (xs n) (ys n))" by (rule Sets_included_union2)
      then show "included (ys n) (zs n)" by (simp add: zs)
    qed
    show "included y (indexed_union zs)"
      by (rule Sets_included_trans[OF y_to_ys ys_to_zs])
  qed
  have right: "included (indexed_union zs) (union x y)"
  proof (rule Sets_indexed_union_included)
    fix n
    have xi: "included (xs n) x"
      using x(1) Sets_included_indexed_union[of xs n]
      by (auto simp: Sets_equiv_Sets_included intro: Sets_included_trans)
    have yi: "included (ys n) y"
      using y(1) Sets_included_indexed_union[of ys n]
      by (auto simp: Sets_equiv_Sets_included intro: Sets_included_trans)
    show "included (zs n) (union x y)"
      by (simp add: zs; rule Sets_union_mono[proper_rule, OF xi yi])
  qed
  show "equiv (union x y) (indexed_union zs)"
    by (simp add: Sets_equiv_Sets_included left right)
  show "\<forall>n. included (zs n) (zs (Suc n))"
    by (intro allI; simp add: zs; rule Sets_union_mono[proper_rule, OF x(2) y(2)])
qed

lemma omega_union_const:
  "equiv x (indexed_union (\<lambda>_ :: nat. x)) \<and>
   (\<forall>n :: nat. included x x)"
proof
  show "equiv x (indexed_union (\<lambda>_ :: nat. x))"
  proof (simp add: Sets_equiv_Sets_included; intro conjI)
    show "included x (indexed_union (\<lambda>_ :: nat. x))"
      by (rule Sets_included_indexed_union[of "\<lambda>_ :: nat. x" 0])
    show "included (indexed_union (\<lambda>_ :: nat. x)) x"
      by (rule Sets_indexed_union_included; simp add: Sets_included_refl)
  qed
  show "\<forall>n :: nat. included x x" by (simp add: Sets_included_refl)
qed

end

context SETS_Properties
begin

lemma Sets_prop_inj_full: "equiv (prop_inj True) full"
  by (auto simp: Sets_equiv_Sets_included intro: Sets_included_full
      Sets_included_prop_inj)

lemma Sets_prop_inj_empty: "equiv (prop_inj False) empty"
proof (simp add: Sets_equiv_Sets_included; intro conjI)
  have core: "included (intersect (prop_inj False) full) empty"
    by (rule Sets_prop_inj_included; blast)
  have into: "included (prop_inj False) (intersect (prop_inj False) full)"
    by (rule Sets_included_intersect[OF Sets_included_refl Sets_included_full])
  show "included (prop_inj False) empty" by (rule Sets_included_trans[OF into core])
  show "included empty (prop_inj False)" by (rule Sets_empty_included)
qed

lemma Sets_intersect_union_distr_r:
  "equiv (intersect (union x y) z)
    (union (intersect x z) (intersect y z))"
  by (rule Sets_intersect_union_distr_r_aux)

lemma Sets_intersect_union_distr_l:
  "equiv (intersect x (union y z))
    (union (intersect x y) (intersect x z))"
  by (rule Sets_intersect_union_distr_l_aux)

lemma Sets_union_intersect_distr_r:
  "equiv (union (intersect x y) z)
    (intersect (union x z) (union y z))"
  by (rule Sets_union_intersect_distr_r_aux)

lemma Sets_union_intersect_distr_l:
  "equiv (union x (intersect y z))
    (intersect (union x y) (union x z))"
  by (rule Sets_union_intersect_distr_l_aux)

lemma Sets_intersect_indexed_union_distr_r:
  "equiv (intersect (indexed_union X) y)
    (indexed_union (\<lambda>i. intersect (X i) y))"
  by (rule Sets_intersect_indexed_union_distr_r_aux)

lemma Sets_intersect_indexed_union_distr_l:
  "equiv (intersect x (indexed_union Y))
    (indexed_union (\<lambda>i. intersect x (Y i)))"
  by (rule Sets_intersect_indexed_union_distr_l_aux)

end


context SETS_General_Properties
begin

lemma Sets_general_union_congr:
  assumes family: "\<And>x. X x \<longleftrightarrow> Y x"
  shows "equiv (general_union X) (general_union Y)"
  unfolding Sets_equiv_Sets_included
proof
  show "included (general_union X) (general_union Y)"
  proof (rule Sets_general_union_included)
    fix x
    assume "X x"
    then have "Y x" using family[of x] by blast
    then show "included x (general_union Y)" by (rule Sets_included_general_union)
  qed
  show "included (general_union Y) (general_union X)"
  proof (rule Sets_general_union_included)
    fix x
    assume "Y x"
    then have "X x" using family[of x] by blast
    then show "included x (general_union X)" by (rule Sets_included_general_union)
  qed
qed

lemma Sets_general_intersect_congr:
  assumes family: "\<And>x. X x \<longleftrightarrow> Y x"
  shows "equiv (general_intersect X) (general_intersect Y)"
  unfolding Sets_equiv_Sets_included
proof
  show "included (general_intersect X) (general_intersect Y)"
  proof (rule Sets_included_general_intersect)
    fix y
    assume "Y y"
    then have "X y" using family[of y] by blast
    then show "included (general_intersect X) y"
      by (rule Sets_general_intersect_included)
  qed
  show "included (general_intersect Y) (general_intersect X)"
  proof (rule Sets_included_general_intersect)
    fix x
    assume "X x"
    then have "Y x" using family[of x] by blast
    then show "included (general_intersect Y) x"
      by (rule Sets_general_intersect_included)
  qed
qed

lemma general_union_lift:
  "equiv (lift_general_union X a)
    (general_union (\<lambda>y. \<exists>x. X x \<and> x a = y))"
  by (simp add: lift_general_union_def Sets_equiv_refl)

lemma Sets_empty_general_union:
  "equiv (general_union (\<lambda>_ :: 't. False)) empty"
  unfolding Sets_equiv_Sets_included
  by (auto intro: Sets_general_union_included Sets_empty_included)

end

context SETS_Properties
begin

lemma Sets_union_empty: "equiv (union x empty) x"
  by (rule Sets_union_empty_aux)

end

method test_SETS_unit =
  (simp add: Sets.lift_full_def Sets.lift_empty_def
    Sets.lift_prop_inj_def)

method SETS_simplify_rec =
  (simp add: Sets.lift_full_def Sets.lift_empty_def Sets.lift_prop_inj_def
      Sets.lift_complement_def Sets.lift_intersect_def Sets.lift_union_def
      Sets.lift_indexed_intersect_def Sets.lift_indexed_union_def
      Sets.lift_equiv_def Sets.lift_included_def Sets.lift1_def
      Sets.test1_def Sets.filter1_def)

method SETS_inner_pattern1 = (SETS_simplify_rec)
method SIMPLIFY_TAC = (SETS_simplify_rec)
method PATTERN1_INNER_TAC = (SETS_inner_pattern1)
method unfold_SETS_in_goal_tac = (SETS_simplify_rec)
method add_MarkerWrapper_rec =
  (simp add: add_In_Marker_curr_def add_In_Marker1_def add_In_Marker1i_def
      add_In_Marker2_def add_In_Marker2t_def add_In_Marker_head_def
      MarkerWrapper0_def MarkerWrapper1_def MarkerWrapper1N_def
      MarkerWrapper1i_def MarkerWrapper2_def MarkerWrapper2t_def)
method ADD_MARKER_WRAPPER_TAC = (add_MarkerWrapper_rec)

lemmas sets_unfold_simps =
  Sets.lift_full_def Sets.lift_empty_def Sets.lift_prop_inj_def
  Sets.lift_complement_def Sets.lift_intersect_def Sets.lift_union_def
  Sets.lift_indexed_intersect_def Sets.lift_indexed_union_def
  Sets.lift_equiv_def Sets.lift_included_def Sets.lift1_def
  Sets.test1_def Sets.filter1_def

lemmas Sets_unfold_marker_simps =
  add_In_Marker_curr_def add_In_Marker1_def add_In_Marker1i_def
  add_In_Marker2_def add_In_Marker2t_def add_In_Marker_head_def
  MarkerWrapper0_def MarkerWrapper1_def MarkerWrapper1N_def
  MarkerWrapper1i_def MarkerWrapper2_def MarkerWrapper2t_def

text \<open>
  Lower-case methods perform the source's ordinary SETS/In expansion.  The
  upper-case forms additionally discharge the marker wrappers used by the
  source tactic to ensure that nested operations are visited once.  Goal and
  named-fact variants are intentionally separate: an @{text "_in"} method
  derives exactly one normalized theorem from the selected fact and inserts it
  as the active proof-state premise. Isabelle's outer Isar fact is an immutable
  snapshot; it is not searched or rewritten implicitly. The behavior contract
  checks that the derived premise alone has the requested source-normal form.
\<close>

method sets_unfold =
  (changed \<open>simp add: sets_unfold_simps\<close>)
method_setup sets_unfold_in =
  \<open>(Scan.lift (Args.$$$ "H" -- Args.colon) |-- Attrib.thms) >>
    (fn selected => fn ctxt => METHOD (fn _ =>
      HEADGOAL (QCP_SimpleC_Term_Rewrite.replace_unfolded_hypothesis
        ["sets_unfold_simps"] ctxt selected)))\<close>
method Sets_unfold =
  (changed \<open>simp add: Sets_unfold_marker_simps sets_unfold_simps\<close>)
method_setup Sets_unfold_in =
  \<open>(Scan.lift (Args.$$$ "H" -- Args.colon) |-- Attrib.thms) >>
    (fn selected => fn ctxt => METHOD (fn _ =>
      HEADGOAL (QCP_SimpleC_Term_Rewrite.replace_unfolded_hypothesis
        ["Sets_unfold_marker_simps", "sets_unfold_simps"] ctxt selected)))\<close>

method sets_unfold1 =
  (unfold sets_unfold_simps)
method_setup sets_unfold1_in =
  \<open>(Scan.lift (Args.$$$ "H" -- Args.colon) |-- Attrib.thms) >>
    (fn selected => fn ctxt => METHOD (fn _ =>
      HEADGOAL (QCP_SimpleC_Term_Rewrite.replace_unfolded_hypothesis
        ["sets_unfold_simps"] ctxt selected)))\<close>
method Sets_unfold1 =
  (unfold Sets_unfold_marker_simps sets_unfold_simps)
method_setup Sets_unfold1_in =
  \<open>(Scan.lift (Args.$$$ "H" -- Args.colon) |-- Attrib.thms) >>
    (fn selected => fn ctxt => METHOD (fn _ =>
      HEADGOAL (QCP_SimpleC_Term_Rewrite.replace_unfolded_hypothesis
        ["Sets_unfold_marker_simps", "sets_unfold_simps"] ctxt selected)))\<close>

text \<open>The source exposes distinct goal and hypothesis tactic notations.
  These wrappers preserve that distinction in behavior contracts.\<close>

ML \<open>
structure QCP_SetsDomain_Automation =
struct
  fun SIMPLIFY_TAC_initial _ term = term;
  fun PATTERN1_INNER_TAC_initial _ _ _ =
    error "PATTERN1_INNER_TAC: initial source hook intentionally fails";
  fun ADD_MARKER_WRAPPER_TAC_initial _ term = term;

  val simplify_rules =
    ["Sets.lift_full_def", "Sets.lift_empty_def",
     "Sets.lift_prop_inj_def", "Sets.lift_complement_def",
     "Sets.lift_intersect_def", "Sets.lift_union_def",
     "Sets.lift_indexed_intersect_def", "Sets.lift_indexed_union_def",
     "Sets.lift_equiv_def", "Sets.lift_included_def",
     "Sets.lift1_def", "Sets.test1_def", "Sets.filter1_def"];
  val marker_rules =
    ["add_In_Marker_curr_def", "add_In_Marker1_def",
     "add_In_Marker1i_def", "add_In_Marker2_def",
     "add_In_Marker2t_def", "add_In_Marker_head_def",
     "MarkerWrapper0_def", "MarkerWrapper1_def", "MarkerWrapper1N_def",
     "MarkerWrapper1i_def", "MarkerWrapper2_def", "MarkerWrapper2t_def"];

  fun simplify_rec ctxt term =
    QCP_SimpleC_Term_Rewrite.rewrite_with ctxt simplify_rules term;

  fun inner_pattern1 transform ctxt term =
    let val result = simplify_rec ctxt term
    in
      if result aconv term
      then error "SETS_inner_pattern1: no registered pattern occurs"
      else transform ctxt result
    end;

  fun add_marker_wrapper_rec ctxt term =
    QCP_SimpleC_Term_Rewrite.rewrite_with ctxt marker_rules term;

  fun test_SETS_unit term =
    (case QCP_SimpleC_Term_Rewrite.head term of
      Const (name, _) =>
        if member (op =)
          [@{const_name Sets.lift_full}, @{const_name Sets.lift_empty},
           @{const_name Sets.lift_prop_inj}] name
        then ()
        else error ("test_SETS_unit: unsupported target representation " ^ quote name)
    | _ => error "test_SETS_unit: expected a registered SETS operation");

  val SETS_simplify_rec = simplify_rec;
  val SETS_inner_pattern1 = inner_pattern1;
  val SIMPLIFY_TAC = simplify_rec;
  val PATTERN1_INNER_TAC = inner_pattern1;
  val add_MarkerWrapper_rec = add_marker_wrapper_rec;
  val ADD_MARKER_WRAPPER_TAC = add_marker_wrapper_rec;
end
\<close>

unbundle no proper_relation_syntax

end
