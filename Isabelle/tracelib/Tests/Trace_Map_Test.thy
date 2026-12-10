theory Trace_Map_Test
  imports TraceLib.Trace_MapLib
begin

context EqDec_Operations
begin

unbundle trace_map_scope

lemma selected_update_syntax:
  "(k !-> v; m) x = (if eq_dec D k x then v else m x)"
  unfolding t_set_def by simp

lemma right_associated_update_syntax:
  "(k !-> v; j !-> w; _ !-> d) x =
    (if eq_dec D k x then v else if eq_dec D j x then w else d)"
  unfolding t_set_def t_empty_def by simp

end

end
