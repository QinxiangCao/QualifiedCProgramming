import AUXLib.BinaryTree.Abstraction
import Lean

/-! The ten abstraction tactics in auxlibs/BinaryTree.v:1149-1277.
The module dictionaries are inferred from the goal and local context. -/
namespace AUXLib.BinaryTree.Abstraction.Automation

open Lean Meta Elab Tactic KEY_NOTAIION_SIG

private theorem singleton_keys_list_lt {N : NODE_SIG} (K : KEY_SIG N) (s : K.t → Prop) :
    keys_list_lt K [s] := ⟨keys_keys_lt_empty_set K s, True.intro⟩

private theorem singleton_domain_rev {N : NODE_SIG} (K : KEY_SIG N) (V : VALUE_SIG N)
    (n : N.t) : SetEquiv K (Sets_singleton_setoid K (K.of_node n))
      (MAP_SIG.domain K V (MAP_SIG.singleton K V (K.of_node n) (V.of_node n))) :=
  fun k => (MapFacts.singleton_domain K V (K.of_node n) (V.of_node n) k).symm

private partial def stripMetadata (e : Expr) : Expr :=
  e.replace fun
    | .mdata _ b => some (stripMetadata b)
    | _ => none

/-- Stop at interface heads, before reducing concrete models or domain predicates. -/
private partial def view (e : Expr) (names : Array Name) : MetaM (Option Expr) := do
  let e := stripMetadata (← instantiateMVars e)
  if let .const name _ := e.getAppFn then
    if names.contains name then return some e
  let b := e.headBeta
  if b != e then return ← view b names
  match e.getAppFn with
  | .fvar f =>
    if let some value := (← f.getDecl).value? then
      return ← view (mkAppN value e.getAppArgs) names
  | .letE _ _ value body _ =>
    return ← view (mkAppN (body.instantiate1 value) e.getAppArgs) names
  | _ => pure ()
  if let some b ← withTransparency .default (unfoldDefinition? e) then
    if b != e then return ← view b names
  return none

private def expectView (e : Expr) (name : Name) : MetaM Expr := do
  let some e ← view e #[name] | throwError "expected {name}, got{indentExpr e}"
  return e

private def listType (list : Expr) : MetaM Expr := do
  let ty ← whnf (← inferType list)
  unless ty.isAppOfArity ``List 1 do throwError "expected a list, got{indentExpr list}"
  return ty.getAppArgs[0]!

private def nilOf (type : Expr) : MetaM Expr := mkAppOptM ``List.nil #[some type]
private def cons (head tail : Expr) : MetaM Expr := mkAppM ``List.cons #[head, tail]
private partial def append (left right : Expr) : MetaM Expr := do
  if let some left ← view left #[``List.nil, ``List.cons] then
    if left.isAppOf ``List.nil then return right
    let a := left.getAppArgs
    return ← cons a[1]! (← append a[2]! right)
  mkAppM ``List.append #[left, right]
private def snoc (left item : Expr) : MetaM Expr := do
  append left (← cons item (← nilOf (← inferType item)))

private def emptyPrefix (element : Expr) : MetaM Expr := do
  withLocalDeclD `xs (← mkAppM ``List #[element]) fun xs => mkLambdaFVars #[xs] xs

private def extendPrefix (f item : Expr) : MetaM Expr := do
  withLocalDeclD `xs (← mkAppM ``List #[← inferType item]) fun xs => do
    mkLambdaFVars #[xs] ((mkApp f (← cons item xs)).headBeta)

private def prefixList (f : Expr) : MetaM Expr := do
  let t ← whnf (← inferType f)
  let element := (← whnf t.bindingDomain!).getAppArgs.back!
  return (mkApp f (← nilOf element)).headBeta

private def listStep (xs : Expr) : MetaM (Option (Expr × Expr)) := do
  let some xs ← view xs #[``List.nil, ``List.cons]
    | throwError "expected an explicit list spine, got{indentExpr xs}"
  if xs.isAppOf ``List.nil then return none
  let args := xs.getAppArgs
  return some (args[1]!, args[2]!)

private def mapDomains (key value maps : Expr) : MetaM Expr := do
  mkAppM ``List.map #[← mkAppM ``MAP_SIG.domain #[key, value], maps]

private def keysList (key sets : Expr) : MetaM Expr :=
  mkAppM ``keys_list_lt #[key, sets]

private def listHyp (proof : Expr) : MetaM (Expr × Expr) := do
  let t ← expectView (← inferType proof) ``keys_list_lt
  let a := t.getAppArgs
  return (a[a.size - 2]!, a.back!)

private def mappedList (sets : Expr) : MetaM (Expr × Expr × Expr) := do
  let a := (← expectView sets ``List.map).getAppArgs
  let d := (← expectView a[a.size - 2]! ``MAP_SIG.domain).getAppArgs
  return (d[d.size - 2]!, d.back!, a.back!)

private def localProofs : MetaM (Array Expr) := do
  return (← getLCtx).foldl (init := #[]) fun result decl =>
    if decl.isImplementationDetail then result else result.push decl.toExpr

private def findProof (type : Expr) (facts : Array Expr) : MetaM Expr := do
  for h in facts.reverse do
    if ← isDefEq (← inferType h) type then return h
  throwError "missing hypothesis{indentExpr type}"

private def hasDependentUse (goal : MVarId) (hyp : FVarId) : MetaM Bool := goal.withContext do
  if (← goal.getType).containsFVar hyp then return true
  for decl in ← getLCtx do
    if decl.fvarId != hyp &&
        (decl.type.containsFVar hyp || decl.value?.any (·.containsFVar hyp)) then return true
  return false

private def valueCandidates (key : Expr) (expressions : Array Expr) : TacticM (Array Expr) := do
  let node := (← expectView (← inferType key) ``KEY_SIG).getAppArgs.back!
  let mut candidates := #[]
  for e in expressions do
    let e ← instantiateMVars e
    let e := (← view e #[``Abs, ``keys_list_lt, ``keys_keys_lt]).getD e
    let (_, found) ← (e.forEach fun t => do
      let t := stripMetadata t
      if t.isAppOfArity ``Abs 6 || t.isAppOfArity ``MAP_SIG.domain 3 then
        let a := t.getAppArgs
        let ki := if t.isAppOf ``Abs then a.size - 4 else a.size - 2
        let vi := ki + 1
        if ← isDefEq a[ki]! key then modify (·.push a[vi]!)
      if t.isAppOfArity ``VALUE_SIG.t 2 then
        let a := t.getAppArgs
        if ← isDefEq a[0]! node then modify (·.push a[1]!) : StateRefT (Array Expr) TacticM Unit).run #[]
    for value in found do
      unless ← candidates.anyM (fun other => isDefEq value other) do candidates := candidates.push value
  return candidates

private def uniqueValue (candidates : Array Expr) : TacticM (Option Expr) := do
  if candidates.size > 1 then
    throwError "ambiguous VALUE_SIG dictionary; add `using Value` to select the source module's dictionary"
  return candidates[0]?

private def findValue (key : Expr) (explicit : Option (TSyntax `term) := none)
    (hints : Array Expr := #[]) : TacticM Expr := do
  let keyArgs := (← expectView (← inferType key) ``KEY_SIG).getAppArgs
  let node := keyArgs.back!
  if let some explicit := explicit then
    let value ← Term.elabTerm explicit none
    let ty ← expectView (← inferType value) ``VALUE_SIG
    unless ← isDefEq ty.getAppArgs.back! node do throwError "the Value dictionary uses a different Node module"
    return value
  if let some value ← uniqueValue (← valueCandidates key #[← (← getMainGoal).getType]) then return value
  if let some value ← uniqueValue (← valueCandidates key hints) then return value
  let mut expressions := #[]
  for h in ← localProofs do expressions := expressions.push (← inferType h)
  if let some value ← uniqueValue (← valueCandidates key expressions) then return value
  let mut candidates := #[]
  for decl in ← getLCtx do
    if let some ty ← view decl.type #[``VALUE_SIG] then
      if ← isDefEq ty.getAppArgs.back! node then
        unless ← candidates.anyM (fun other => isDefEq decl.toExpr other) do candidates := candidates.push decl.toExpr
  if let some candidate ← uniqueValue candidates then return candidate
  throwError "cannot infer the VALUE_SIG dictionary; keep the source module's Value parameter in context"

private def valueForMaps (key : Expr) (maps : Array Expr) : TacticM Expr := do
  -- Explicit map arguments retain the dictionary after domain lists reduce.
  let types ← maps.mapM fun maps => do inferType maps
  if let some value ← uniqueValue (← valueCandidates key types) then return value
  findValue key none types

private def replaceHyp (hyp : FVarId) (proof type : Expr) : TacticM FVarId := do
  let goal ← getMainGoal
  if ← isDefEq (← inferType (mkFVar hyp)) type then
    replaceMainGoal [← goal.replaceLocalDeclDefEq hyp type]
    return hyp
  if ← hasDependentUse goal hyp then throwError "cannot change a hypothesis used by a dependent declaration"
  let result ← goal.replace hyp proof (some type)
  replaceMainGoal [result.mvarId]
  return result.fvarId

private def getHyp (id : Syntax) : TacticM FVarId := do
  let e ← Term.elabTerm id none
  unless e.isFVar do throwError "expected a local hypothesis"
  return e.fvarId!

private structure TreeResult where
  proof : Expr
  sets : Expr
  facts : Array Expr
  consumed : Array Expr

private partial def expandTrees (key pre suffix proof : Expr) (facts : Array Expr)
    (blocked : Array Expr) (consumed : Array Expr := #[]) : MetaM TreeResult := do
  match ← listStep suffix with
  | none => return ⟨proof, ← prefixList pre, facts, consumed⟩
  | some (s, rest) =>
    if let some ks ← view s #[``SearchTree.key_set] then
      let ka := ks.getAppArgs
      let tr := ka.back!
      let levels := ks.getAppFn.constLevels!
      let treeApp (name : Name) (args : Array Expr) :=
        mkAppM' (mkConst name levels) (ka[1:3].toArray ++ args)
      if let some made ← view tr #[``BIN_TREE_SIG.make_tree] then
        let saved ← saveState
        try
          let a := made.getAppArgs
          let n := a[a.size - 3]!
          let l := a[a.size - 2]!
          let r := a.back!
          let hs ← findProof (← treeApp ``SearchTree.SearchTree #[tr]) (facts.filter (!blocked.contains ·))
          let proof ← treeApp ``SearchTree.key_set_list_lt_make_tree #[← prefixList pre, rest, n, l, r, hs, proof]
          let split ← mkAppM ``Iff.mp #[← treeApp ``SearchTree.SearchTree_make_tree #[n, l, r], hs]
          let left ← mkAppM ``And.left #[split]
          let rem ← mkAppM ``And.right #[split]
          let right ← mkAppM ``And.left #[rem]
          let rem ← mkAppM ``And.right #[rem]
          let sl ← mkAppM ``And.left #[rem]
          let sr ← mkAppM ``And.right #[rem]
          let i := (facts.toList.idxOf hs)
          let facts := facts[:i].toArray ++ #[left, right, sl, sr] ++ facts[i + 1:].toArray
          let kl ← treeApp ``SearchTree.key_set #[l]
          let kr ← treeApp ``SearchTree.key_set #[r]
          let kn ← mkAppM ``Sets_singleton_setoid #[key, ← mkAppM ``KEY_SIG.of_node #[key, n]]
          return ← expandTrees key pre (← cons kl (← cons kn (← cons kr rest))) proof facts
            blocked (consumed.push hs)
        catch _ => saved.restore
    expandTrees key (← extendPrefix pre s) rest proof facts blocked consumed

private def unfoldTrees (hyp : FVarId) (pre suffix : Expr) : TacticM Unit := do
  let (key, sets) ← listHyp (mkFVar hyp)
  unless ← isDefEq sets ((mkApp pre suffix).headBeta) do
    throwError "the recursive arguments do not match the hypothesis"
  let pre ← instantiateMVars pre
  let suffix ← instantiateMVars suffix
  let goal ← getMainGoal
  if ← hasDependentUse goal hyp then return
  let facts ← localProofs
  let blocked ← facts.filterM fun fact => hasDependentUse goal fact.fvarId!
  let result ← expandTrees key pre suffix (mkFVar hyp) facts blocked
  if result.consumed.isEmpty then
    discard <| replaceHyp hyp result.proof (← keysList key result.sets)
    return
  let replaced ← goal.replace hyp result.proof (some (← keysList key result.sets))
  let mut goal := replaced.mvarId
  let mut subst := replaced.subst.insert hyp (mkFVar replaced.fvarId)
  let mut previous : Option FVarId := none
  for fact in result.facts do
    if fact.isFVar then previous := some (subst.apply fact).fvarId!
    else
      let proof := subst.apply fact
      match previous with
      | some before =>
        let inserted ← goal.withContext do
          goal.assertAfter before (← mkFreshUserName `H) (← inferType proof) proof
        goal := inserted.mvarId
        subst := subst.append inserted.subst
        previous := some inserted.fvarId
      | none =>
        let (newHyp, next) ← goal.withContext do goal.note (← mkFreshUserName `H) proof
        goal := next
        previous := some newHyp
  for used in result.consumed do
    if used.isFVar then
      let used := subst.apply used
      goal ← goal.clear used.fvarId!
  replaceMainGoal [goal]

private partial def treesToMaps (key value pre suffix proof : Expr)
    (facts : Array Expr) : MetaM (Expr × Expr) := do
  match ← listStep suffix with
  | none => return (proof, ← prefixList pre)
  | some (s, rest) =>
    if let some ks ← view s #[``SearchTree.key_set] then
      let a := ks.getAppArgs
      let tree := a[a.size - 3]!
      let tr := a.back!
      for h in facts.reverse do
        if let some abs ← view (← inferType h) #[``Abs] then
          let b := abs.getAppArgs
          if (← isDefEq b[b.size - 4]! key) && (← isDefEq b[b.size - 3]! value) &&
              (← isDefEq b[b.size - 2]! tr) && (← isDefEq b[b.size - 5]! tree) then
            let saved ← saveState
            try
              let m := b.back!
              let equiv ← mkAppM' (mkConst ``Abs_domain abs.getAppFn.constLevels!) (b[1:].toArray.push h)
              let proof ← mkAppM ``keys_list_lt_replace_1
                #[key, ← mapDomains key value (← prefixList pre), s, ← mkAppM ``MAP_SIG.domain #[key, value, m],
                  rest, equiv, proof]
              return ← treesToMaps key value (← extendPrefix pre m) rest proof facts
            catch _ => saved.restore
      throwError "missing Abs hypothesis for{indentExpr tr}"
    if let some ss ← view s #[``Sets_singleton_setoid] then
      let some nk ← view ss.getAppArgs.back! #[``KEY_SIG.of_node]
        | throwError "expected a singleton of a node key"
      let n := nk.getAppArgs.back!
      let m ← mkAppM ``MAP_SIG.singleton
        #[key, value, ← mkAppM ``KEY_SIG.of_node #[key, n], ← mkAppM ``VALUE_SIG.of_node #[value, n]]
      let equiv ← mkAppM ``singleton_domain_rev #[key, value, n]
      let proof ← mkAppM ``keys_list_lt_replace_1
        #[key, ← mapDomains key value (← prefixList pre), s, ← mkAppM ``MAP_SIG.domain #[key, value, m],
          rest, equiv, proof]
      return ← treesToMaps key value (← extendPrefix pre m) rest proof facts
    throwError "from_tree_to_map cannot translate{indentExpr s}"

private def convertTrees (hyp : FVarId) (value pre suffix : Expr) : TacticM FVarId := do
  let (key, sets) ← listHyp (mkFVar hyp)
  unless ← isDefEq sets (← append (← mapDomains key value (← prefixList pre)) suffix) do
    throwError "the recursive arguments do not match the hypothesis"
  let pre ← instantiateMVars pre
  let suffix ← instantiateMVars suffix
  let (proof, maps) ← treesToMaps key value pre suffix (mkFVar hyp) (← localProofs)
  replaceHyp hyp proof (← keysList key (← mapDomains key value maps))

private partial def expandMerges (key value pre suffix : Expr) (goal : MVarId) : MetaM MVarId :=
  goal.withContext do
    match ← listStep suffix with
    | none => goal.change (← keysList key (← mapDomains key value (← prefixList pre)))
    | some (m, rest) =>
      if let some merged ← view m #[``MAP_SIG.merge] then
        let saved ← saveState
        try
          let a := merged.getAppArgs
          let left := a[a.size - 2]!
          let right := a.back!
          let prefixMaps ← prefixList pre
          let input ← keysList key (← mapDomains key value (← append prefixMaps (← cons left (← cons right rest))))
          let hole ← mkFreshExprSyntheticOpaqueMVar input
          let proof ← mkAppM ``MapFacts.domain_list_lt_merge #[key, value, prefixMaps, left, right, rest, hole]
          unless ← isDefEq (← inferType proof) (← goal.getType) do
            throwError "merge expansion does not match the target"
          goal.assign proof
          return ← expandMerges key value pre (← cons left (← cons right rest)) hole.mvarId!
        catch _ => saved.restore
      expandMerges key value (← extendPrefix pre m) rest goal

private partial def sublistStep2 (key value pre selected suffix wanted proof : Expr) : MetaM Expr := do
  match ← listStep wanted with
  | none => mkAppM ``MapFacts.domain_sublist_lt #[key, value, pre, selected, suffix, proof]
  | some (item, tail) =>
    let some (actual, rest) ← listStep suffix | throwError "the requested interval exceeds the source list"
    unless ← isDefEq actual item do throwError "the requested maps are not a contiguous interval"
    sublistStep2 key value pre (← snoc selected item) rest tail proof

private partial def sublistStep1 (key value pre suffix wanted proof : Expr) : MetaM Expr := do
  let empty ← nilOf (← listType suffix)
  match ← listStep suffix with
  | none => sublistStep2 key value pre empty suffix wanted proof
  | some (item, rest) =>
    if let some (first, _) ← listStep wanted then
      if ← isDefEq item first then
        let saved ← saveState
        try return ← sublistStep2 key value pre empty suffix wanted proof
        catch _ => saved.restore
    sublistStep1 key value (← snoc pre item) rest wanted proof

private def exactChecked (proof : Expr) : TacticM Unit := do
  let goal ← getMainGoal
  unless ← isDefEq (← inferType proof) (← goal.getType) do
    throwError "the extracted interval does not match the target"
  goal.assign proof
  replaceMainGoal []

private def viaSublist : TacticM Unit := do
  let (_, sets) ← listHyp (← mkFreshExprMVar (← (← getMainGoal).getType))
  let (key, value, wanted) ← mappedList sets
  for h in (← localProofs).reverse do
    let saved ← saveState
    try
      let (hk, source) ← listHyp h
      let (mk, mv, maps) ← mappedList source
      unless (← isDefEq hk key) && (← isDefEq mk key) && (← isDefEq mv value) do
        throwError "different map dictionaries"
      exactChecked (← sublistStep1 key value (← nilOf (← listType maps)) maps wanted h)
      return
    catch _ => saved.restore
  throwError "no ordered map-domain list contains the requested contiguous interval"

private def elabList (stx : Syntax) : TacticM Expr := do
  let e ← Term.elabTerm stx none
  discard <| listType e
  return e

elab "unfold_make_tree_in_keys_list_lt_rec " f:term:max xs:term:max h:ident : tactic =>
  withMainContext do
    let suffix ← elabList xs
    unfoldTrees (← getHyp h) (← Term.elabTerm f none) suffix

elab "unfold_make_tree_in_keys_list_lt " h:ident : tactic => withMainContext do
  let hyp ← getHyp h
  let (_, sets) ← listHyp (mkFVar hyp)
  unfoldTrees hyp (← emptyPrefix (← listType sets)) sets

private def convertTreeTactic (h : Syntax) (recArgs : Option (Syntax × Syntax))
    (explicit : Option (TSyntax `term)) : TacticM Unit := withMainContext do
  let hyp ← getHyp h
  let (key, sets) ← listHyp (mkFVar hyp)
  let value ← findValue key explicit
  if let some (f, xs) := recArgs then
    discard <| convertTrees hyp value (← Term.elabTerm f none) (← elabList xs)
  else
    let pre ← emptyPrefix (← inferType (← mkAppM ``MAP_SIG.empty #[key, value]))
    discard <| convertTrees hyp value pre sets

elab "from_tree_to_map_rec " f:term:max xs:term:max h:ident : tactic =>
  convertTreeTactic h (some (f, xs)) none
elab "from_tree_to_map_rec " f:term:max xs:term:max h:ident " using " value:term : tactic =>
  convertTreeTactic h (some (f, xs)) (some value)
elab "from_tree_to_map " h:ident : tactic => convertTreeTactic h none none
elab "from_tree_to_map " h:ident " using " value:term : tactic => convertTreeTactic h none (some value)

private def buildKeys (maps : Syntax) (explicit : Option (TSyntax `term)) : TacticM Unit := withMainContext do
  let maps ← elabList maps
  let mut lastError : Option Exception := none
  for h in (← localProofs).reverse do
    if let some st ← view (← inferType h) #[``SearchTree.SearchTree] then
      let saved ← saveState
      try
        let a := st.getAppArgs
        let key := a[a.size - 2]!
        let value ← findValue key explicit #[← inferType maps]
        let type ← keysList key (← mapDomains key value maps)
        let assertion ← mkFreshExprSyntheticOpaqueMVar type
        let (_, continuation) ← (← getMainGoal).note (← mkFreshUserName `H) assertion
        let rest := (← getGoals).tail!
        setGoals [assertion.mvarId!]
        let ks := mkAppN (mkConst ``SearchTree.key_set st.getAppFn.constLevels!) a
        let singleton ← mkAppM ``singleton_keys_list_lt #[key, ks]
        let (hyp, goal) ← assertion.mvarId!.note (← mkFreshUserName `H) singleton
        let hypName ← goal.withContext do return (← hyp.getDecl).userName
        setGoals [goal]
        goal.withContext do
          let (_, sets) ← listHyp (mkFVar hyp)
          unfoldTrees hyp (← emptyPrefix (← listType sets)) sets
        let hyp ← withMainContext do
          let goal ← getMainGoal
          let hyp ← goal.withContext do
            let decls := (← getLCtx).foldl (init := #[]) fun acc d => acc.push d
            let some h := decls.reverse.find? (fun d => d.userName == hypName)
              | throwError "lost the generated key-list hypothesis"
            return h.fvarId
          let (_, sets) ← listHyp (mkFVar hyp)
          convertTrees hyp value (← emptyPrefix (← inferType (← mkAppM ``MAP_SIG.empty #[key, value]))) sets
        withMainContext do
          let saved ← saveState
          try exactChecked (mkFVar hyp) catch _ => saved.restore
        setGoals ((← getGoals) ++ [continuation] ++ rest)
        return
      catch ex =>
        saved.restore
        lastError := some ex
  if let some ex := lastError then throw ex
  throwError "build_keys_lt requires a SearchTree hypothesis"

elab "build_keys_lt " maps:term : tactic => buildKeys maps none
elab "build_keys_lt " maps:term " using " value:term : tactic => buildKeys maps (some value)

elab "unfold_merge_in_keys_list_lt_rec " f:term:max xs:term:max : tactic => withMainContext do
  let suffix ← elabList xs
  let target ← expectView (← (← getMainGoal).getType) ``keys_list_lt
  let key := target.getAppArgs[target.getAppArgs.size - 2]!
  let value ← valueForMaps key #[suffix]
  let pre ← Term.elabTerm f none
  replaceMainGoal [← expandMerges key value pre suffix (← getMainGoal)]

elab "prove_sublist_step2 " pre:term:max selected:term:max suffix:term:max wanted:term:max h:ident : tactic =>
  withMainContext do
    let hyp ← getHyp h
    let (key, _) ← listHyp (mkFVar hyp)
    let pre ← elabList pre
    let selected ← elabList selected
    let suffix ← elabList suffix
    let wanted ← elabList wanted
    let value ← valueForMaps key #[pre, selected, suffix, wanted]
    exactChecked (← sublistStep2 key value pre selected suffix wanted (mkFVar hyp))

elab "prove_sublist_step1 " pre:term:max suffix:term:max wanted:term:max h:ident : tactic =>
  withMainContext do
    let hyp ← getHyp h
    let (key, _) ← listHyp (mkFVar hyp)
    let pre ← elabList pre
    let suffix ← elabList suffix
    let wanted ← elabList wanted
    let value ← valueForMaps key #[pre, suffix, wanted]
    exactChecked (← sublistStep1 key value pre suffix wanted (mkFVar hyp))

elab "prove_via_sublist" : tactic => withMainContext viaSublist

elab "prove_from_keys_lt" : tactic => withMainContext do
  let target ← expectView (← (← getMainGoal).getType) ``keys_keys_lt
  let a := target.getAppArgs
  let key := a[a.size - 3]!
  let dl := (← expectView a[a.size - 2]! ``MAP_SIG.domain).getAppArgs
  let dr := (← expectView a.back! ``MAP_SIG.domain).getAppArgs
  let value := dl[dl.size - 2]!
  let left := dl.back!
  let right := dr.back!
  let maps ← cons left (← cons right (← nilOf (← inferType left)))
  let newType ← keysList key (← mapDomains key value maps)
  let hole ← mkFreshExprSyntheticOpaqueMVar newType
  let proof ← mkAppM ``Iff.mp #[← mkAppM ``keys_list_lt_len_2 #[key, a[a.size - 2]!, a.back!], hole]
  (← getMainGoal).assign proof
  let goal ← expandMerges key value (← emptyPrefix (← inferType left)) maps hole.mvarId!
  replaceMainGoal [goal]
  if ← goal.assumptionCore then replaceMainGoal []
  else
    let saved ← saveState
    try viaSublist catch _ => saved.restore

end AUXLib.BinaryTree.Abstraction.Automation
