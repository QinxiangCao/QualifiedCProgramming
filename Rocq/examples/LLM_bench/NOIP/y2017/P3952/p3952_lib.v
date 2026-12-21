From Stdlib Require Import ZArith List Bool.
Import ListNotations.
Open Scope Z_scope.
Definition p3952_at (xs : list Z) (i : Z) : Z := nth (Z.to_nat i) xs 0.
Definition p3952_frame := (Z*Z)%type.
Definition p3952_contains (xs : list Z) (depth key : Z) : Z :=
 if existsb (Z.eqb key) (firstn (Z.to_nat depth) xs) then 1 else 0.
Definition p3952_rank (stack : list p3952_frame) : Z :=
 match stack with [] => 0 | (_,rank)::_ => rank end.
(* Stack is innermost first. Rank -1 means unreachable; other ranks count
   live constant-to-n ancestors. Dead bodies still undergo syntax checks. *)
Definition p3952_step (variable low high : Z)
 (state : option (list p3952_frame * Z)) : option (list p3952_frame * Z) :=
 match state with
 | None => None
 | Some (stack,maximum) =>
   if variable =? -1 then
     match stack with [] => None | _::tail => Some(tail,maximum) end
   else if existsb (fun frame => fst frame =? variable) stack then None
   else let outer := p3952_rank stack in
        let rank := if (outer <? 0) || (high <? low) then -1
                    else outer + (if (low <? 100) && (high =? 100) then 1 else 0) in
        Some ((variable,rank)::stack,Z.max maximum rank)
 end.
Fixpoint p3952_run (vars lows highs : list Z) (fuel : nat)
 (state : option (list p3952_frame * Z)) : option (list p3952_frame * Z) :=
 match fuel,vars,lows,highs with
 | S remaining,v::vs,l::ls,h::hs => p3952_run vs ls hs remaining (p3952_step v l h state)
 | _,_,_,_ => state
 end.
Definition p3952_result (vars lows highs : list Z) (claimed : Z) : Z :=
 match p3952_run vars lows highs (length vars) (Some([],0)) with
 | Some([],maximum) => if maximum =? claimed then 1 else 0
 | _ => -1
 end.
Definition p3952_input (lines claimed : Z) (vars lows highs : list Z) : Prop :=
 1 <= lines <= 100 /\ 0 <= claimed < 100 /\
 Z.of_nat(length vars)=lines /\ Z.of_nat(length lows)=lines /\ Z.of_nat(length highs)=lines /\
 forall i, 0<=i<lines ->
 (p3952_at vars i = -1 \/ 0<=p3952_at vars i<26 /\ p3952_at vars i<>13) /\
 (p3952_at vars i <> -1 -> 1<=p3952_at lows i<=100 /\ 1<=p3952_at highs i<=100).
Definition p3952_stack (sv sr : list Z) (depth : Z) : list p3952_frame :=
 rev (combine (firstn (Z.to_nat depth) sv) (firstn (Z.to_nat depth) sr)).
Definition p3952_prefix (vars lows highs sv sr : list Z) (done depth maximum : Z) : Prop :=
 p3952_run vars lows highs (Z.to_nat done) (Some([],0)) =
 Some(p3952_stack sv sr depth,maximum) /\
 (forall i, 0<=i<depth -> 0<=p3952_at sv i<26 /\ -1<=p3952_at sr i<=100).
