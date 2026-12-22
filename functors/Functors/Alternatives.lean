-- Exercises

abbrev NonEmptyString := {s : String // s ≠ ""}

inductive LegacyCheckedInput where
  | humanBefore1970 :
    (birthYear : {y : Nat // y > 999 ∧ y < 1970}) →
    String →
    LegacyCheckedInput
  | humanAfter1970 :
    (birthYear : {y : Nat // y > 1970}) →
    NonEmptyString →
    LegacyCheckedInput
  | company :
    NonEmptyString →
    LegacyCheckedInput
deriving Repr

abbrev Field := String

structure RawInput where
  name : String
  birthYear : String

inductive Validate (ε α : Type) : Type where
  | ok : α → Validate ε α
  | errors : ε → Validate ε α
  deriving Repr

instance : Functor (Validate ε) where
  map f
   | .ok x => .ok (f x)
   | .errors errs => .errors errs

instance : Pure (Validate ε) where
  pure := .ok

instance [Append ε] : Applicative (Validate ε) where
  seq f x :=
    match f with
    | .ok g => g <$> (x ())
    | .errors errs =>
      match x () with
      | .ok _ => .errors errs
      | .errors errs' => .errors (errs ++ errs')

inductive TreeError where
  | field : Field → String → TreeError
  | path : String → TreeError → TreeError
  | both : TreeError → TreeError → TreeError
  deriving Repr

instance : Append TreeError where
  append := .both

def Validate.mapErrors : Validate ε α → (ε → ε') → Validate ε' α
  | .ok x, _ => .ok x
  | .errors errs, f => .errors (f errs)

def report : TreeError → String :=
  let rec go (indent : String) : TreeError → String
    | .field f msg => s!"{indent}{f}: {msg}"
    | .path p err =>
      s!"{indent}In {p}:\n{go (indent ++ "  ") err}"
    | .both e1 e2 =>
      s!"{go indent e1}\n{go indent e2}"
  go ""

def Validate.andThen (val : Validate ε α)
    (next : α → Validate ε β) : Validate ε β :=
  match val with
  | .errors errs => .errors errs
  | .ok x => next x

def reportError (f : Field) (msg : String) : Validate TreeError α :=
  .errors (.field f msg)

def checkName (name : String) :
    Validate TreeError {n : String // n ≠ ""} :=
  if h : name = "" then
    reportError "name" "Required"
  else pure ⟨name, h⟩

def checkYearIsNat (year : String) : Validate TreeError Nat :=
  match year.trimAscii.toNat? with
  | none => reportError "birth year" "Must be digits"
  | some n => pure n

def Validate.orElse [Append ε]
    (a : Validate ε α)
    (b : Unit → Validate ε α) :
    Validate ε α :=
  match a with
  | .ok x => .ok x
  | .errors errs1 =>
    match b () with
    | .ok x => .ok x
    | .errors errs2 => .errors (errs1 ++ errs2)

instance [Append ε] : OrElse (Validate ε α) where
  orElse := Validate.orElse

def checkThat (condition : Bool)
    (field : Field) (msg : String) :
    Validate TreeError Unit :=
  if condition then pure () else reportError field msg

def checkCompany (input : RawInput) :
    Validate TreeError LegacyCheckedInput :=
  checkThat (input.birthYear == "FIRM")
    "birth year" "FIRM if a company" *>
  .company <$> checkName input.name

def checkSubtype {α : Type} (v : α) (p : α → Prop) [Decidable (p v)]
    (err : ε) : Validate ε {x : α // p x} :=
  if h : p v then
    pure ⟨v, h⟩
  else
    .errors err

def checkHumanBefore1970 (input : RawInput) :
    Validate TreeError LegacyCheckedInput :=
  (checkYearIsNat input.birthYear).andThen fun y =>
    .humanBefore1970 <$>
      checkSubtype y (fun x => x > 999 ∧ x < 1970)
        (.field "birth year" "less than 1970") <*>
      pure input.name

def checkHumanAfter1970 (input : RawInput) :
    Validate TreeError LegacyCheckedInput :=
  (checkYearIsNat input.birthYear).andThen fun y =>
    (checkSubtype y (· > 1970)
      (.field "birth year" "greater than 1970")).andThen fun y' =>
      .humanAfter1970 y' <$> checkName input.name

def checkLegacyInput (input : RawInput) :
    Validate TreeError LegacyCheckedInput :=
  (checkCompany input).mapErrors (.path "Company") <|>
  (checkHumanBefore1970 input).mapErrors (.path "Human born before 1970") <|>
  (checkHumanAfter1970 input).mapErrors (.path "Human born after 1970")

#eval match checkLegacyInput ⟨"Johnny's Troll Groomers", "FIRM"⟩ with
  | .ok v => reprStr v
  | .errors errs => report errs
  
#eval match checkLegacyInput ⟨"Johnny", "1963"⟩ with
  | .ok v => reprStr v
  | .errors errs => report errs

#eval match checkLegacyInput ⟨"", "1963"⟩ with
  | .ok v => reprStr v
  | .errors errs => report errs

#eval match checkLegacyInput ⟨"", "1970"⟩ with
  | .ok v => reprStr v
  | .errors errs => report errs
