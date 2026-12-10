theory OptionBasic
  imports MonadLib.Monad
begin

definition option_monad :: "('a,'b,'a option,'b option) Monad" where
  "option_monad = \<lparr>bind = Option.bind, ret = Some\<rparr>"

definition option_map :: "('a \<Rightarrow> 'b) \<Rightarrow> 'a option \<Rightarrow> 'b option" where
  "option_map f x = (case x of None \<Rightarrow> None | Some y \<Rightarrow> Some (f y))"

definition option_fmap :: "('a,'b,'a option,'b option) FMap" where
  "option_fmap = \<lparr>fmap = option_map\<rparr>"

lemma fmap_Some: "option_map f mx = Some y \<longleftrightarrow> (\<exists>x. mx = Some x \<and> y = f x)"
  by (cases mx) (auto simp: option_map_def)

lemma fmap_Some_1: "option_map f mx = Some y \<Longrightarrow> \<exists>x. mx = Some x \<and> y = f x"
  by (simp add: fmap_Some)

lemma fmap_Some_2: "mx = Some x \<Longrightarrow> option_map f mx = Some (f x)"
  by (simp add: option_map_def)

lemma fmap_None: "option_map f mx = None \<longleftrightarrow> mx = None"
  by (cases mx) (auto simp: option_map_def)

lemma option_fmap_id: "option_map id mx = mx"
  by (cases mx) (auto simp: option_map_def)

lemma bind_Some: "Option.bind mx f = Some y \<longleftrightarrow> (\<exists>x. mx = Some x \<and> f x = Some y)"
  by (cases mx) auto

lemma bind_None: "Option.bind mx f = None \<longleftrightarrow> mx = None \<or> (\<exists>x. mx = Some x \<and> f x = None)"
  by (cases mx) auto

lemma bind_with_Some: "Option.bind mx Some = mx" by (cases mx) auto

lemma bind_Some_l: "Option.bind (Some x) f = f x" by simp

lemma bind_None_l: "Option.bind None f = None" by simp

method_setup simpl_option_monad = \<open>
  Scan.succeed (fn ctxt => Method.SIMPLE_METHOD' (CONVERSION
    (Raw_Simplifier.rewrite ctxt true (map (Local_Defs.meta_rewrite_rule ctxt)
      @{thms bind_Some_l bind_None_l}))))
\<close> "Rewrite constructor-headed option binds in premises and conclusion"

lemma test_simpl_option_monad:
  "Option.bind (Some x) f = f x \<and> Option.bind None f = None"
  apply simpl_option_monad
  by simp

lemma test_simpl_option_monad_in_hyp:
  "Option.bind (Some x) f = f x \<Longrightarrow> Option.bind None f = None \<Longrightarrow> True"
  apply simpl_option_monad
  by simp

bundle optprog_scope
begin
syntax
  "_option_map_comprehension" :: "'b \<Rightarrow> pttrn \<Rightarrow> 'a option \<Rightarrow> 'b option"
    ("MAP _ FOR _ IN _" [0,0,0] 1000)
translations
  "MAP e FOR x IN m" == "CONST OptionBasic.option_map (\<lambda>x. e) m"
end

end
