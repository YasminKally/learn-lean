inductive Expr (op: Type) where
  | const : Int → Expr op
  | prim : op → Expr op → Expr op → Expr op

inductive Prim (special : Type) where
  | plus
  | minus
  | times
  | other : special → Prim special

inductive CanFail where
  | div

def divOption : CanFail → Int → Int → Option Int
  | CanFail.div, x, y => if y == 0 then none else pure (x / y)

def divExcept : CanFail → Int → Int → Except String Int
  | CanFail.div, x, y =>
    if y == 0 then
      Except.error s!"Tried to divide {x} by zero"
    else pure (x / y)

def applyPrim [Monad m]
    (applySpecial : special → Int → Int → m Int) :
    Prim special → Int → Int → m Int
  | Prim.plus, x, y => pure (x + y)
  | Prim.minus, x, y => pure (x - y)
  | Prim.times, x, y => pure (x * y)
  | Prim.other op, x, y => applySpecial op x y

def evaluateM [Monad m]
    (applySpecial : special → Int → Int → m Int) :
    Expr (Prim special) → m Int
  | Expr.const i => pure i
  | Expr.prim p e1 e2 =>
    evaluateM applySpecial e1 >>= fun v1 =>
    evaluateM applySpecial e2 >>= fun v2 =>
    applyPrim applySpecial p v1 v2

def applyEmpty [Monad m] (op : Empty) (_ : Int) (_ : Int) : m Int :=
  nomatch op

open Expr Prim in
#eval evaluateM (m := Id) applyEmpty (prim plus (const 5) (const (-14)))

inductive Many (α : Type) where
  | none : Many α
  | more : α → (Unit → Many α) → Many α

def Many.one (x : α) : Many α := Many.more x (fun () => Many.none)

def Many.union : Many α → Many α → Many α
  | Many.none, ys => ys
  | Many.more x xs, ys => Many.more x (fun () => union (xs ()) ys)

def Many.fromList : List α → Many α
  | [] => Many.none
  | x :: xs => Many.more x (fun () => fromList xs)

def Many.take : Nat → Many α → List α
  | 0, _ => []
  | _ + 1, Many.none => []
  | n + 1, Many.more x xs => x :: (xs ()).take n

def Many.takeAll : Many α → List α
  | Many.none => []
  | Many.more x xs => x :: (xs ()).takeAll

def Many.bind : Many α → (α → Many β) → Many β
  | Many.none, _ =>
    Many.none
  | Many.more x xs, f =>
    (f x).union (bind (xs ()) f)

instance : Monad Many where
  pure := Many.one
  bind := Many.bind

def addsTo (goal : Nat) : List Nat → Many (List Nat)
  | [] =>
    if goal == 0 then
      pure []
    else
      Many.none
  | x :: xs =>
    if x > goal then
      addsTo goal xs
    else
      (addsTo goal xs).union
        (addsTo (goal - x) xs >>= fun answer =>
         pure (x :: answer))

def printList [ToString α] : List α → IO Unit
  | [] => pure ()
  | x :: xs => do
    IO.println x
    printList xs

#eval printList (addsTo 15 [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]).takeAll

inductive NeedsSearch
  | div
  | choose

def applySearch : NeedsSearch → Int → Int → Many Int
  | NeedsSearch.choose, x, y =>
    Many.fromList [x, y]
  | NeedsSearch.div, x, y =>
    if y == 0 then
      Many.none
    else Many.one (x / y)

def Reader (ρ : Type) (α : Type) : Type := ρ → α

def read : Reader ρ ρ := fun env => env

def Reader.pure (x : α) : Reader ρ α := fun _ => x

def Reader.bind
    (result : Reader ρ α)
    (next : α → Reader ρ β) : Reader ρ β :=
  fun env => next (result env) env

instance : Monad (Reader ρ) where
  pure x := fun _ => x
  bind x f := fun env => f (x env) env

abbrev Env : Type := List (String × (Int → Int → Int))

def exampleEnv : Env := [("max", max), ("mod", (· % ·))]

def applyPrimReader (op : String) (x : Int) (y : Int) : Reader Env Int :=
  read >>= fun env =>
  match env.lookup op with
  | none => pure 0
  | some f => pure (f x y)

open Expr Prim in
#eval
  evaluateM applyPrimReader
    (prim (other "max") (prim plus (const 5) (const 4))
      (prim times (const 3)
        (const 2)))
    exampleEnv

-- Exercises

def ReaderOption (p : Type) (α : Type) : Type := p → Option α

def ReaderOption.pure (x : α) : ReaderOption p α := fun _ => some x

def ReaderOption.bind
    (result : ReaderOption ρ α)
    (next : α → ReaderOption ρ β) : ReaderOption ρ β :=
  fun env =>
    match result env with
    | none => none
    | some x => next x env

instance : Monad (ReaderOption p) where
  pure := ReaderOption.pure
  bind := ReaderOption.bind

def ReaderExcept (ε : Type) (ρ : Type) (α : Type) : Type := ρ → Except ε α

def ReaderExcept.pure (x : α) : ReaderExcept ε ρ α := fun _ => Except.ok x

def ReaderExcept.bind
    (result : ReaderExcept ε ρ α)
    (next : α → ReaderExcept ε ρ β) : ReaderExcept ε ρ β :=
  fun env =>
    match result env with
    | Except.error e => Except.error e
    | Except.ok x => next x env

instance : Monad (ReaderExcept ε p) where
  pure := ReaderExcept.pure
  bind := ReaderExcept.bind

def applyPrimReaderOption (op : String) (a b : Int) : ReaderOption Env Int :=
  fun env =>
    match env.lookup op with
    | none => none
    | some f => some (f a b)

def applyPrimReaderExcept (op : String) (a b : Int) : ReaderExcept String Env Int :=
  fun env =>
    match env.lookup op with
    | none => Except.error s!"unknown operator {op}"
    | some f => Except.ok (f a b)

#eval
  evaluateM applyPrimReaderOption
    (Expr.prim (Prim.other "max")
      (Expr.prim Prim.plus (Expr.const 5) (Expr.const 4))
      (Expr.prim Prim.times (Expr.const 3) (Expr.const 2)))
    exampleEnv

#eval
  evaluateM applyPrimReaderOption
    (Expr.prim (Prim.other "max")
      (Expr.prim Prim.plus (Expr.const 5) (Expr.const 4))
      (Expr.prim Prim.times (Expr.const 3) (Expr.const 2)))
    []

#eval
  evaluateM applyPrimReaderExcept
    (Expr.prim (Prim.other "max")
      (Expr.prim Prim.plus (Expr.const 5) (Expr.const 4))
      (Expr.prim Prim.times (Expr.const 3) (Expr.const 2)))
    exampleEnv

#eval
  evaluateM applyPrimReaderExcept
    (Expr.prim (Prim.other "unknown")
      (Expr.prim Prim.plus (Expr.const 5) (Expr.const 4))
      (Expr.prim Prim.times (Expr.const 3) (Expr.const 2)))
    exampleEnv
