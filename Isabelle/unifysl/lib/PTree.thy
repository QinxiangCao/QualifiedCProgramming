theory PTree
  imports "./Unifysl_Coqlib"
begin

(*
  Rocq: Rocq/unifysl/lib/PTree.v
  Lean: Lean/unifysl/Unifysl/Lib/PTree.lean
  Lean SHA-256: B0426A28087560A2B96BF797EF32B289295D5AB9551FE46E68898E606C4B5B9C
  Rocq SHA-256: 71F7D5C4376827AD70ECDC0195C2B6F1F07824EAFC23CD4CFAAC8B0053CD1B3B

  The public datatype and operation names follow the Rocq module.  Rocq's
  explicit type arguments are implicit in HOL.  The two continuation-passing
  workers are retained; executable lookup/update equations are proved below.
*)

type_synonym positive = num

abbreviation xH :: positive where "xH \<equiv> Num.One"
abbreviation xO :: "positive \<Rightarrow> positive" where "xO p \<equiv> Num.Bit0 p"
abbreviation xI :: "positive \<Rightarrow> positive" where "xI p \<equiv> Num.Bit1 p"

datatype (plugins del: "quickcheck") 'a tree = Leaf | Node "'a tree" "'a option" "'a tree"

definition empty :: "'a tree" where
  "empty = Leaf"

fun get_rec' ::
  "positive \<Rightarrow> 'a tree \<Rightarrow> ('a tree \<Rightarrow> 'a tree) \<Rightarrow> 'a tree" where
  "get_rec' xH m f = f m"
| "get_rec' (xO p) m f =
    get_rec' p m (\<lambda>m0. case f m0 of Leaf \<Rightarrow> Leaf | Node l ov r \<Rightarrow> l)"
| "get_rec' (xI p) m f =
    get_rec' p m (\<lambda>m0. case f m0 of Leaf \<Rightarrow> Leaf | Node l ov r \<Rightarrow> r)"

fun get_rec :: "positive \<Rightarrow> 'a tree \<Rightarrow> 'a option" where
  "get_rec xH Leaf = None"
| "get_rec xH (Node l ov r) = ov"
| "get_rec (xO p) Leaf = None"
| "get_rec (xO p) (Node l ov r) = get_rec p l"
| "get_rec (xI p) Leaf = None"
| "get_rec (xI p) (Node l ov r) = get_rec p r"

fun set_rec' ::
  "positive \<Rightarrow> 'a \<Rightarrow> 'a tree \<Rightarrow> ('a tree \<Rightarrow> 'a tree) \<Rightarrow> 'a tree" where
  "set_rec' xH v Leaf f = f (Node Leaf (Some v) Leaf)"
| "set_rec' (xO p) v Leaf f =
    set_rec' p v Leaf (\<lambda>hole. f (Node hole None Leaf))"
| "set_rec' (xI p) v Leaf f =
    set_rec' p v Leaf (\<lambda>hole. f (Node Leaf None hole))"
| "set_rec' xH v (Node l ov r) f = f (Node l (Some v) r)"
| "set_rec' (xO p) v (Node l ov r) f =
    set_rec' p v l (\<lambda>hole. f (Node hole ov r))"
| "set_rec' (xI p) v (Node l ov r) f =
    set_rec' p v r (\<lambda>hole. f (Node l ov hole))"

fun set_rec :: "positive \<Rightarrow> 'a \<Rightarrow> 'a tree \<Rightarrow> 'a tree" where
  "set_rec xH v Leaf = Node Leaf (Some v) Leaf"
| "set_rec xH v (Node l ov r) = Node l (Some v) r"
| "set_rec (xO p) v Leaf = Node (set_rec p v Leaf) None Leaf"
| "set_rec (xO p) v (Node l ov r) = Node (set_rec p v l) ov r"
| "set_rec (xI p) v Leaf = Node Leaf None (set_rec p v Leaf)"
| "set_rec (xI p) v (Node l ov r) = Node l ov (set_rec p v r)"

fun xelements :: "'a tree \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "xelements Leaf k = k"
| "xelements (Node l None r) k = xelements l (xelements r k)"
| "xelements (Node l (Some x) r) k = xelements l (x # xelements r k)"

definition elements :: "'a tree \<Rightarrow> 'a list" where
  "elements m = xelements m []"

lemma isabelle_set_rec'_map:
  "set_rec' p v m f = f (set_rec p v m)"
proof (induction p arbitrary: m f)
  case One
  then show ?case by (cases m) simp_all
next
  case (Bit0 p)
  then show ?case by (cases m) simp_all
next
  case (Bit1 p)
  then show ?case by (cases m) simp_all
qed

lemma get_empty: "get_rec p (empty :: 'a tree) = None"
  by (induction p) (simp_all add: empty_def)

lemma elements_set_empty:
  "elements (set_rec p x (empty :: 'a tree)) = [x]"
  by (induction p) (simp_all add: empty_def elements_def)

lemma get_node0:
  "get_rec (xO p) (Node m1 ov m2) = get_rec p m1"
  by simp

lemma get_node1:
  "get_rec (xI p) (Node m1 ov m2) = get_rec p m2"
  by simp

lemma set_node0:
  "set_rec (xO p) x (Node m1 ov m2) = Node (set_rec p x m1) ov m2"
  by simp

lemma set_node1:
  "set_rec (xI p) x (Node m1 ov m2) = Node m1 ov (set_rec p x m2)"
  by simp

lemma xelements_append:
  "xelements m (l1 @ l2) = xelements m l1 @ l2"
proof (induction m arbitrary: l1)
  case Leaf
  then show ?case by simp
next
  case (Node l ov r)
  show ?case
  proof (cases ov)
    case None
    have hr: "xelements r (l1 @ l2) = xelements r l1 @ l2"
      using Node.IH(2) .
    have hl: "xelements l (xelements r l1 @ l2) = xelements l (xelements r l1) @ l2"
      using Node.IH(1) .
    show ?thesis unfolding None by (simp add: hr hl)
  next
    case (Some a)
    have hr: "xelements r (l1 @ l2) = xelements r l1 @ l2"
      using Node.IH(2) .
    have hl:
      "xelements l ((a # xelements r l1) @ l2) = xelements l (a # xelements r l1) @ l2"
      using Node.IH(1) .
    show ?thesis unfolding Some
      by (simp only: xelements.simps hr; fold append_Cons; rule hl)
  qed
qed

lemma isabelle_xelements_as_append: "xelements m k = elements m @ k"
  unfolding elements_def using xelements_append[of m "[]" k] by simp

lemma isabelle_elements_Node_None:
  "elements (Node l None r) = elements l @ elements r"
  unfolding elements_def
  using xelements_append[of l "[]" "xelements r []"] by simp

lemma isabelle_elements_Node_Some:
  "elements (Node l (Some a) r) = elements l @ (a # elements r)"
  unfolding elements_def
  using xelements_append[of l "[]" "a # xelements r []"] by simp

lemma isabelle_lookup_update_elements:
  assumes "get_rec p m = old"
  shows
    "\<exists>l1 l2.
      elements m = l1 @ (case old of None \<Rightarrow> l2 | Some x \<Rightarrow> x # l2) \<and>
      elements (set_rec p x' m) = l1 @ (x' # l2)"
  using assms
proof (induction m arbitrary: p)
  case Leaf
  have old_none: "old = None"
    using Leaf.prems by (induction p) simp_all
  show ?case
    apply (intro exI[of _ "[]"] exI[of _ "[]"] conjI)
    subgoal by (simp add: elements_def old_none)
    subgoal using elements_set_empty[of p x']
      by (simp add: empty_def old_none)
    done
next
  case (Node left ov right)
  show ?case
  proof (cases p)
    case One
    have old_eq: "old = ov"
      using Node.prems One by simp
    have old_part:
      "elements (Node left ov right) =
        elements left @ (case old of None \<Rightarrow> elements right
          | Some x \<Rightarrow> x # elements right)"
      using old_eq by (cases ov)
        (simp_all add: isabelle_elements_Node_None isabelle_elements_Node_Some)
    have new_part:
      "elements (set_rec xH x' (Node left ov right)) =
        elements left @ (x' # elements right)"
      by (simp add: isabelle_elements_Node_Some)
    show ?thesis
      using old_part new_part One by auto
  next
    case (Bit0 q)
    from Node.IH(1)[of q] Node.prems Bit0 obtain l1 l2 where
      left_old: "elements left = l1 @ (case old of None \<Rightarrow> l2 | Some x \<Rightarrow> x # l2)" and
      left_new: "elements (set_rec q x' left) = l1 @ (x' # l2)"
      by auto
    let ?tail = "(case ov of None \<Rightarrow> elements right | Some a \<Rightarrow> a # elements right)"
    have old_part:
      "elements (Node left ov right) =
        l1 @ (case old of None \<Rightarrow> l2 @ ?tail | Some x \<Rightarrow> x # (l2 @ ?tail))"
      using left_old by (cases ov; cases old)
        (simp_all add: isabelle_elements_Node_None isabelle_elements_Node_Some)
    have new_part:
      "elements (set_rec (xO q) x' (Node left ov right)) =
        l1 @ (x' # (l2 @ ?tail))"
      using left_new by (cases ov)
        (simp_all add: isabelle_elements_Node_None isabelle_elements_Node_Some)
    show ?thesis
      using old_part new_part Bit0 by blast
  next
    case (Bit1 q)
    from Node.IH(2)[of q] Node.prems Bit1 obtain l1 l2 where
      right_old: "elements right = l1 @ (case old of None \<Rightarrow> l2 | Some x \<Rightarrow> x # l2)" and
      right_new: "elements (set_rec q x' right) = l1 @ (x' # l2)"
      by auto
    let ?prefix = "elements left @ (case ov of None \<Rightarrow> [] | Some a \<Rightarrow> [a])"
    have old_part:
      "elements (Node left ov right) =
        (?prefix @ l1) @ (case old of None \<Rightarrow> l2 | Some x \<Rightarrow> x # l2)"
      using right_old by (cases ov)
        (simp_all add: isabelle_elements_Node_None isabelle_elements_Node_Some)
    have new_part:
      "elements (set_rec (xI q) x' (Node left ov right)) =
        (?prefix @ l1) @ (x' # l2)"
      using right_new by (cases ov)
        (simp_all add: isabelle_elements_Node_None isabelle_elements_Node_Some)
    show ?thesis
      using old_part new_part Bit1 by blast
  qed
qed

lemma elements_set_none:
  assumes "get_rec p m = None"
  shows "\<exists>l1 l2. elements m = l1 @ l2 \<and>
    elements (set_rec p x m) = l1 @ (x # l2)"
  using isabelle_lookup_update_elements[of p m None x] assms
  by simp

lemma elements_set_some:
  assumes "get_rec p m = Some x"
  shows "\<exists>l1 l2. elements m = l1 @ (x # l2) \<and>
    elements (set_rec p x' m) = l1 @ (x' # l2)"
  using isabelle_lookup_update_elements[of p m "Some x" x'] assms
  by simp

end
