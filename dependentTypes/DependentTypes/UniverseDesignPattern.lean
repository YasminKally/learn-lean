  -- examples

  inductive NatOrBool where
    | nat | bool

  abbrev NatOrBool.asType (code : NatOrBool) : Type :=
    match code with
    | .nat => Nat
    | .bool => Bool

  def decode (t : NatOrBool) (input : String) : Option t.asType :=
    match t with
    | .nat => input.toNat?
    | .bool =>
      match input with
      | "true" => some true
      | "false" => some false
      | _ => none

  inductive NestedPairs where
    | nat : NestedPairs
    | pair : NestedPairs → NestedPairs → NestedPairs

  abbrev NestedPairs.asType : NestedPairs → Type
    | .nat => Nat
    | .pair t1 t2 => asType t1 × asType t2

  def NestedPairs.beq (t : NestedPairs) (x y : t.asType) : Bool :=
    match t with
    | .nat => x == y
    | .pair t1 t2 => beq t1 x.fst y.fst && beq t2 x.snd y.snd

  instance {t : NestedPairs} : BEq t.asType where
    beq x y := t.beq x y

  inductive Finite where
    | unit : Finite
    | bool : Finite
    | empty : Finite
    | option : Finite → Finite
    | pair : Finite → Finite → Finite
    | arr : Finite → Finite → Finite

  abbrev Finite.asType : Finite → Type
    | .unit => Unit
    | .bool => Bool
    | .empty => Empty
    | .option t => Option t.asType
    | .pair t1 t2 => asType t1 × asType t2
    | .arr dom cod => asType dom → asType cod

  def List.product (xs : List α) (ys : List β) : List (α × β) := Id.run do
    let mut out : List (α × β) := []
    for x in xs do
      for y in ys do
        out := (x, y) :: out
    pure out.reverse

  mutual
    def Finite.enumerate (t : Finite) : List t.asType :=
      match t with
      | .unit => [()]
      | .bool => [true, false]
      | .empty => []
      | .option t => none :: t.enumerate.map some
      | .pair t1 t2 => t1.enumerate.product t2.enumerate
      | .arr dom cod => dom.functions cod.enumerate

    def Finite.functions
        (t : Finite)
        (results : List α) : List (t.asType → α) :=
      match t with
      | .unit =>
        results.map fun r =>
          fun () => r
      | .bool =>
        (results.product results).map fun (r1, r2) =>
          fun
            | true => r1
            | false => r2
      | .empty => [fun e => nomatch e]
      | .option t =>
        (results.product (t.functions results)).map fun (rNone, fSome) =>
          fun
            | none => rNone
            | some x => fSome x
      | .pair t1 t2 =>
        let f1s := t1.functions <| t2.functions results
        f1s.map fun f =>
          fun (x, y) =>
            f x y
      | .arr t1 t2 =>
        let args := t1.enumerate
        let base :=
          results.map fun r =>
            fun _ => r
        args.foldr
          (fun arg rest =>
            (t2.functions rest).map fun more =>
              fun f => more (f arg) f)
          base
  end

  def Finite.beq (t : Finite) (x y : t.asType) : Bool :=
    match t with
    | .unit => true
    | .bool => x == y
    | .empty => nomatch x
    | .option t =>
      match x, y with
      | none, none => true
      | some a, some b => beq t a b
      | _, _ => false
    | .pair t1 t2 => beq t1 x.fst y.fst && beq t2 x.snd y.snd
    | .arr dom cod =>
    dom.enumerate.all fun arg => beq cod (x arg) (y arg)

-- exercises

def Finite.toString : (t : Finite) → t.asType → String
  | .unit, () => "()"
  | .empty, x => nomatch x
  | .bool, b => if b then "true" else "false"
  | .option _, none => "none"
  | .option t, some x => s!"some ({Finite.toString t x})"
  | .pair t1 t2, (x, y) => s!"({Finite.toString t1 x}, {Finite.toString t2 y})"
  | .arr dom cod, f =>
    let rows := dom.enumerate.map fun arg =>
      s!"{Finite.toString dom arg} => {Finite.toString cod (f arg)}"
    "{" ++ String.intercalate ", " rows ++ "}"
