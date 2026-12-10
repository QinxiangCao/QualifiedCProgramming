theory Path_Recursion imports Main begin

datatype (plugins del: "quickcheck") ('p,'v,'e) view = Base 'v | Next 'p 'v 'v 'e

fun view_fold :: "nat => ('p => ('p,'v,'e) view) =>
  ('v => 'r) => ('p => 'v => 'v => 'e => 'r => 'r) => 'p => 'r option" where
  "view_fold 0 gcut base step p = None"
| "view_fold (Suc n) gcut base step p =
   (case gcut p of Base v => Some (base v)
    | Next q u v e => map_option (step q u v e) (view_fold n gcut base step q))"

locale recursion_operations =
  fixes gcut :: "'p => ('p,'v,'e) view"
    and size :: "'p => nat"
begin
definition recurse where
  "recurse base step p = view_fold (Suc (size p)) gcut base step p"
end

locale decomposition = recursion_operations gcut size
  for gcut :: "'p => ('p,'v,'e) view" and size :: "'p => nat" +
  fixes valid :: "'p => bool"
    and nil_path :: "'v => 'p"
    and build :: "'p => 'v => 'v => 'e => 'p"
    and admissible :: "'p => 'v => 'v => 'e => bool"
  assumes cut_spec: "valid p ==> (case gcut p of Base v => p = nil_path v
    | Next q u v e => valid q & admissible q u v e & p = build q u v e)"
    and cut_decreases: "valid p ==> gcut p = Next q u v e ==> size q < size p"
begin

lemma fibre:
  fixes X :: "'p => 'r set"
  assumes B: "!!v. base v : X (nil_path v)"
    and S: "!!q u v e r. valid q ==> admissible q u v e ==> r : X q ==>
      step q u v e r : X (build q u v e)"
    and V: "valid p" and N: "size p < n"
  shows "EX r. view_fold n gcut base step p = Some r & r : X p"
using V N
proof (induction n arbitrary: p)
  case 0 then show ?case by simp
next
  case (Suc n)
  show ?case
  proof (cases "gcut p")
    case (Base v)
    have "p = nil_path v" using cut_spec[OF Suc.prems(1)] Base by simp
    then show ?thesis using B[of v] Base by simp
  next
    case (Next q u v e)
    have Q: "valid q" and A: "admissible q u v e" and P: "p = build q u v e"
      using cut_spec[OF Suc.prems(1)] Next by auto
    have "size q < n" using cut_decreases[OF Suc.prems(1) Next] Suc.prems(2) by arith
    then obtain r where R: "view_fold n gcut base step q = Some r" "r : X q"
      using Suc.IH[OF Q] by blast
    show ?thesis using S[OF Q A R(2)] R(1) Next P by simp
  qed
qed

lemma recurse_fibre:
  fixes X :: "'p => 'r set"
  assumes "!!v. base v : X (nil_path v)"
    and "!!q u v e r. valid q ==> admissible q u v e ==> r : X q ==>
      step q u v e r : X (build q u v e)"
    and "valid p"
  shows "EX r. recurse base step p = Some r & r : X p"
  unfolding recurse_def by (rule fibre[OF assms]; arith)

lemma proposition_induction:
  assumes B: "!!v. X (nil_path v)"
    and S: "!!q u v e. valid q ==> admissible q u v e ==> X q ==> X (build q u v e)"
    and V: "valid p"
  shows "X p"
proof -
  have B': "!!v. () : {r::unit. X (nil_path v)}" using B by simp
  have S': "!!q u v e r::unit. valid q ==> admissible q u v e ==>
    r : {r::unit. X q} ==> () : {r::unit. X (build q u v e)}"
    using S by (simp only: mem_Collect_eq; blast)
  have "EX r. recurse (%_. ()) (%q u v e r. ()) p = Some r &
    r : {r::unit. X p}"
    by (rule recurse_fibre[OF B' S' V])
  then show ?thesis by blast
qed

lemma direct_view:
  assumes V: "valid p"
  shows "EX r. recurse Base (%q u v e _. Next q u v e) p = Some r &
    (case r of Base v => p = nil_path v
      | Next q u v e => valid q & admissible q u v e & p = build q u v e)"
proof -
  let ?X = "%p. {r. case r of Base v => p = nil_path v
      | Next q u v e => valid q & admissible q u v e & p = build q u v e}"
  show ?thesis using recurse_fibre[where X="?X" and base=Base
      and step="(%q u v e _. Next q u v e)" and p=p] V by auto
qed

lemma nonempty_result_fibre:
  fixes X :: "'p => 'r set"
  assumes B: "!!v. base v : X (nil_path v)"
    and S: "!!q u v e r. valid q ==> admissible q u v e ==> r : X q ==>
      step q u v e r : X (build q u v e)"
    and V: "valid p"
  shows "X p ~= {}"
proof -
  have "EX r. recurse base step p = Some r & r : X p"
    by (rule recurse_fibre[OF B S V])
  then show ?thesis by blast
qed

end

locale source_lengths =
  fixes valid :: "'p => bool" and edges :: "'p => 'e list"
    and nil_path :: "'v => 'p" and single :: "'v => 'v => 'e => 'p"
    and append :: "'p => 'p => 'p"
  assumes single_edges: "edges (single u v e) = [e]"
    and append_edges: "edges (append p q) = edges p @ edges q"
begin
lemma cons_decreases:
  "p = append (single u v e) q ==> length (edges q) < length (edges p)"
  by (simp add: single_edges append_edges)
lemma snoc_decreases:
  "p = append q (single u v e) ==> length (edges q) < length (edges p)"
  by (simp add: single_edges append_edges)
end

end
