theory Graph_Syntax
  imports graph_basic "HOL-Eisbach.Eisbach"
begin

method destruct_equality_impl for x :: 'a and y :: 'a =
  (cases "x = y"; (hypsubst_thin | -); (solves auto | -))

method destruct_equality for x :: 'a and y :: 'a =
  (destruct_equality_impl x y)

end
