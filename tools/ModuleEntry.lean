-- モジュール内の全宣言を列挙し、宣言ごとに依存先を記録する。
private unsafe def exportEntry (c : ConstantInfo) : Json := Id.run do
  let mut group : List Name := []
  let mut ctors : List Name := []
  let mut params := 0
  let mut kind := "other"
  let mut hint := toJson 0
  let mut details := Json.mkObj []
  match c with
  | .inductInfo i =>
    kind := "inductive"
    group := i.all
    ctors := i.ctors
    params := i.numParams
    details := Json.mkObj [
      ("params", toJson i.numParams), ("indices", toJson i.numIndices),
      ("nested", toJson i.numNested), ("recursive", toJson i.isRec),
      ("reflexive", toJson i.isReflexive), ("constructors", toJson (i.ctors.map exportName))]
  | .ctorInfo i =>
    kind := "constructor"
    group := [i.induct]
    details := Json.mkObj [
      ("inductive", toJson (exportName i.induct)), ("index", toJson i.cidx),
      ("params", toJson i.numParams), ("fields", toJson i.numFields)]
  | .recInfo i =>
    kind := "recursor"
    group := i.all
    details := Json.mkObj [
      ("params", toJson i.numParams), ("indices", toJson i.numIndices),
      ("motives", toJson i.numMotives), ("minors", toJson i.numMinors), ("k", toJson i.k)]
  | .quotInfo q =>
    kind := "quotient"
    let tag := match q.kind with
      | .type => "type"
      | .ctor => "ctor"
      | .lift => "lift"
      | .ind => "ind"
    details := Json.mkObj [("quot_kind", toJson tag)]
  | .axiomInfo _ => kind := "axiom"
  | .thmInfo t =>
    kind := "theorem"
    group := t.all
  | .opaqueInfo o =>
    kind := "opaque"
    group := o.all
  | .defnInfo d =>
    group := d.all
    kind := "definition"
    hint := match d.hints with
      | .regular h => toJson h.toNat
      | .opaque => toJson "opaque"
      | .abbrev => toJson "abbrev"
  let body := c.value? true
  let (typeRef, table) := (internTerm c.type).run {}
  let (bodyRef, table) := (body.mapM internTerm).run table
  let mut nodes := table
  let mut rules := #[]
  if let .recInfo recInfo := c then
    for rule in recInfo.rules do
      let (rhs, updated) := (internTerm rule.rhs).run nodes
      nodes := updated
      rules := rules.push (Json.arr #[toJson (exportName rule.ctor), toJson rule.nfields, rhs])
  let deps := c.type.getUsedConstants ++ (body.map Expr.getUsedConstants).getD #[]
  return Json.mkObj [
    ("name", toJson (exportName c.name)), ("kind", toJson kind), ("hint", hint),
    ("levels", toJson (c.levelParams.map exportName)), ("type", typeRef), ("nodes", .arr nodes.nodes),
    ("rules", .arr rules), ("details", details),
    ("body", toJson bodyRef), ("params", toJson params),
    ("group", toJson (group.map exportName)), ("ctors", toJson (ctors.map exportName)),
    ("deps", toJson (deps.map exportName)), ("unsafe", toJson c.isUnsafe),
    ("partial", toJson c.isPartial)]
