theory ListBasic
  imports OptionMonad
begin

definition list_monad :: "('a,'b,'a list,'b list) Monad" where
  "list_monad = \<lparr>bind = (\<lambda>xs f. concat (map f xs)), ret = (\<lambda>x. [x])\<rparr>"

definition list_fmap :: "('a,'b,'a list,'b list) FMap" where
  "list_fmap = \<lparr>fmap = map\<rparr>"

text \<open>A source mapM application uses the B and list-B bind slots and the
  list-B return slot of one selected Monad family. No monad laws are assumed.\<close>
locale MonadTraversal_Operations =
  fixes return_list :: "'b list \<Rightarrow> 'mlist"
    and bind_element :: "'mb \<Rightarrow> ('b \<Rightarrow> 'mlist) \<Rightarrow> 'mlist"
    and bind_list :: "'mlist \<Rightarrow> ('b list \<Rightarrow> 'mlist) \<Rightarrow> 'mlist"
begin

fun mapM :: "('a \<Rightarrow> 'mb) \<Rightarrow> 'a list \<Rightarrow> 'mlist" where
  "mapM f [] = return_list []"
| "mapM f (x # xs) = bind_element (f x) (\<lambda>y. bind_list (mapM f xs) (\<lambda>ys. return_list (y # ys)))"

end

interpretation OptionTraversal: MonadTraversal_Operations Some Option.bind Option.bind .

context
  fixes f :: "'a \<Rightarrow> 'b option"
begin

lemma mapM_ext:
  "(\<And>x. f x = g x) \<Longrightarrow> OptionTraversal.mapM f l = OptionTraversal.mapM g l"
  by (induction l) auto

lemma Forall2_mapM_ext:
  "list_all2 (\<lambda>x y. f x = g y) l k \<Longrightarrow> OptionTraversal.mapM f l = OptionTraversal.mapM g k"
  by (induction rule: list_all2_induct) auto

lemma Forall_mapM_ext:
  "list_all (\<lambda>x. f x = g x) l \<Longrightarrow> OptionTraversal.mapM f l = OptionTraversal.mapM g l"
  by (induction l) auto

lemma mapM_Some_1:
  "OptionTraversal.mapM f l = Some k \<Longrightarrow> list_all2 (\<lambda>x y. f x = Some y) l k"
  by (induction l arbitrary: k) (auto simp: Option.bind_eq_Some_conv)

lemma mapM_Some_2:
  "list_all2 (\<lambda>x y. f x = Some y) l k \<Longrightarrow> OptionTraversal.mapM f l = Some k"
  by (induction rule: list_all2_induct) auto

lemma mapM_Some:
  "OptionTraversal.mapM f l = Some k \<longleftrightarrow> list_all2 (\<lambda>x y. f x = Some y) l k"
  using mapM_Some_1 mapM_Some_2 by blast

lemma mapM_None_1:
  "OptionTraversal.mapM f l = None \<Longrightarrow> list_ex (\<lambda>x. f x = None) l"
  by (induction l) (auto simp: Option.bind_eq_None_conv split: option.splits)

lemma mapM_None_2:
  "list_ex (\<lambda>x. f x = None) l \<Longrightarrow> OptionTraversal.mapM f l = None"
  by (induction l) (auto simp: Option.bind_eq_None_conv split: option.splits)

lemma mapM_None:
  "OptionTraversal.mapM f l = None \<longleftrightarrow> list_ex (\<lambda>x. f x = None) l"
  using mapM_None_1 mapM_None_2 by blast

lemma mapM_app:
  "OptionTraversal.mapM f (l1 @ l2) = Option.bind (OptionTraversal.mapM f l1)
    (\<lambda>l1'. Option.bind (OptionTraversal.mapM f l2) (\<lambda>l2'. Some (l1' @ l2')))"
  by (induction l1) (auto simp: Option.bind_assoc split: option.splits)

end

bundle listprog_scope
begin
syntax
  "_list_map_comprehension" :: "'b \<Rightarrow> pttrn \<Rightarrow> 'a list \<Rightarrow> 'b list"
    ("MAP _ FOR _ IN _" [0,0,0] 1000)
  "_list_choose2" :: "'a list \<Rightarrow> 'a list \<Rightarrow> 'a list" ("CHOOSE {_ | _}" [51,51] 1000)
  "_list_choose3" :: "'a list \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'a list" ("CHOOSE {_ | _ | _}" [51,51,51] 1000)
  "_list_choose4" :: "'a list \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'a list" ("CHOOSE {_ | _ | _ | _}" [51,51,51,51] 1000)
  "_list_choose5" :: "'a list \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'a list" ("CHOOSE {_ | _ | _ | _ | _}" [51,51,51,51,51] 1000)
  "_list_choose6" :: "'a list \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'a list" ("CHOOSE {_ | _ | _ | _ | _ | _}" [51,51,51,51,51,51] 1000)
translations
  "MAP e FOR x IN l" == "CONST List.map (\<lambda>x. e) l"
  "CHOOSE {a | b}" == "a @ b"
  "CHOOSE {a | b | c}" == "a @ (b @ c)"
  "CHOOSE {a | b | c | d}" == "a @ (b @ (c @ d))"
  "CHOOSE {a | b | c | d | e}" == "a @ (b @ (c @ (d @ e)))"
  "CHOOSE {a | b | c | d | e | f}" == "a @ (b @ (c @ (d @ (e @ f))))"
end

end
