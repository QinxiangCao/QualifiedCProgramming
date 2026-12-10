theory Path_Representation_Prototype
  imports "GraphLib.Path_Recursion"
begin

definition nat_cut :: "nat => (nat,unit,unit) view" where
 "nat_cut n = (if n = 0 then Base () else Next (n - 1) () () ())"

interpretation Nat_Path: decomposition nat_cut id "(%n::nat. True)" "(%_. 0)" "(%q _ _ _. Suc q)"
  "(%_ _ _ _. True)"
  by unfold_locales (auto simp: nat_cut_def split: if_splits)

lemma varying_fibre:
  "EX r. Nat_Path.recurse (%_. []) (%q _ _ _ r. q # r) 3 = Some r & length r = 3"
  using Nat_Path.recurse_fibre[where X="(%n. {xs::nat list. length xs = n})"
    and base="(%_. [])" and step="(%q _ _ _ r. q # r)" and p=3] by auto

lemma another_result_type:
  "Nat_Path.recurse (%_. (0::int)) (%q _ _ _ r. r + 1) 3 = Some 3"
  by (simp add: Nat_Path.recurse_def nat_cut_def numeral_eq_Suc)

lemma another_instance:
  "view_fold 1 (%n::nat. Base False) id (%q u v e r::bool. r) 0 = Some False &
   view_fold 1 (%n::nat. Base True) id (%q u v e r::bool. r) 0 = Some True"
  by simp


fun cons_cut :: "'e list => ('e list,unit,'e) view" where
 "cons_cut [] = Base ()"
| "cons_cut (e#es) = Next es () () e"

definition snoc_cut :: "'e list => ('e list,unit,'e) view" where
 "snoc_cut es = (if es=[] then Base () else Next (butlast es) () () (last es))"

interpretation C: decomposition cons_cut length "(%p::'e list. True)" "(%_::unit. [])"
  "(%q _ _ e. e#q)" "(%_ _ _ _. True)"
proof
  fix p::"'e list"
  show "True ==> (case cons_cut p of Base v => p = []
    | Next q u v e => True & True & p = e#q)" by (cases p) auto
next
  fix p q::"'e list" and u v::unit and e::'e
  show "True ==> cons_cut p = Next q u v e ==> length q < length p"
    by (cases p) auto
qed

interpretation S: decomposition snoc_cut length "(%p::'e list. True)" "(%_::unit. [])"
  "(%q _ _ e. q@[e])" "(%_ _ _ _. True)"
proof
  fix p::"'e list"
  show "True ==> (case snoc_cut p of Base v => p = []
    | Next q u v e => True & True & p = q @ [e])"
    by (auto simp: snoc_cut_def split: if_splits)
next
  fix p q::"'e list" and u v::unit and e::'e
  show "True ==> snoc_cut p = Next q u v e ==> length q < length p"
    by (auto simp: snoc_cut_def length_butlast split: if_splits)
qed

definition reverse_step :: "'e list => unit => unit => 'e =>
    ('e list,unit,'e) view => ('e list,unit,'e) view" where
 "reverse_step q u v e d = (case d of Base w => Next [] u v e
     | Next prefix a b f => Next (e#prefix) a b f)"

definition forward_step :: "'e list => unit => unit => 'e =>
    ('e list,unit,'e) view => ('e list,unit,'e) view" where
 "forward_step q u v e d = (case d of Base w => Next [] u v e
     | Next rest a b f => Next (rest@[e]) a b f)"

lemma all_four_builders:
  "C.recurse Base (%q u v e _. Next q u v e) [False,True] =
      Some (Next [True] () () False) &
   S.recurse Base (%q u v e _. Next q u v e) [False,True] =
      Some (Next [False] () () True) &
   C.recurse Base reverse_step [False,True] =
      Some (Next [False] () () True) &
   S.recurse Base forward_step [False,True] =
      Some (Next [True] () () False)"
  by (simp add: C.recurse_def S.recurse_def snoc_cut_def
     reverse_step_def forward_step_def numeral_eq_Suc)


lemma cons_to_snoc:
  "EX d. C.recurse Base reverse_step (p::'e list) = Some d &
    (case d of Base v => p=[] | Next q u v e => p=q@[e])"
proof -
  let ?X = "%p::'e list. {d. case d of Base v => p=[] | Next q u v e => p=q@[e]}"
  have B: "!!v::unit. Base v : ?X []" by simp
  have T: "!!q u v e r. True ==> True ==> r : ?X q ==>
    reverse_step q u v e r : ?X (e#q)"
    by (auto simp: reverse_step_def split: view.splits)
  show ?thesis
    using C.recurse_fibre[where X="?X" and base=Base and step=reverse_step and p=p] B T
    by (simp only: mem_Collect_eq; blast)
qed

lemma snoc_to_cons:
  "EX d. S.recurse Base forward_step (p::'e list) = Some d &
    (case d of Base v => p=[] | Next q u v e => p=e#q)"
proof -
  let ?X = "%p::'e list. {d. case d of Base v => p=[] | Next q u v e => p=e#q}"
  have B: "!!v::unit. Base v : ?X []" by simp
  have T: "!!q u v e r. True ==> True ==> r : ?X q ==>
    forward_step q u v e r : ?X (q@[e])"
    by (auto simp: forward_step_def split: view.splits)
  show ?thesis
    using S.recurse_fibre[where X="?X" and base=Base and step=forward_step and p=p] B T
    by (simp only: mem_Collect_eq; blast)
qed


end
