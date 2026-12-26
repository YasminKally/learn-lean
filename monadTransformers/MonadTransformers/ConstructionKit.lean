def getSomeInput : OptionT IO String := do
  let input ← (← IO.getStdin).getLine
  let trimmed := input.trimAscii
  if trimmed.isEmpty then
    failure
  else pure trimmed.copy

structure UserInfo where
  name : String
  favoriteBeetle : String

def getUserInfo : OptionT IO UserInfo := do
  IO.println "What is your name?"
  let name ← getSomeInput
  IO.println "What is your favorite species of beetle?"
  let beetle ← getSomeInput
  pure ⟨name, beetle⟩

def interact : IO Unit := do
  match ← getUserInfo with
  | none =>
    IO.eprintln "Missing info"
  | some ⟨name, beetle⟩ =>
    IO.println s!"Hello {name}, whose favorite beetle is {beetle}."


inductive Err where
  | divByZero
  | notANumber : String → Err

def divBackend [Monad m] [MonadExcept Err m] (n k : Int) : m Int :=
  if k == 0 then
    throw .divByZero
  else pure (n / k)

def asNumber [Monad m] [MonadExcept Err m] (s : String) : m Int :=
  match s.toInt? with
  | none => throw (.notANumber s)
  | some i => pure i

def divFrontend [Monad m] [MonadExcept Err m] (n k : String) : m String :=
  try
    pure (toString (← divBackend (← asNumber n) (← asNumber k)))
  catch
    | .divByZero => pure "Division by zero!"
    | .notANumber s => pure s!"Not a number: \"{s}\""

-- Exercises

structure WithLog (logged : Type) (α : Type) where
  log : List logged
  val : α
  deriving Repr

structure WithLogT (logged : Type) (m : Type → Type) (α : Type) where
  run : m (WithLog logged α)

instance [Monad m] [MonadExcept ε m] : MonadExcept ε (WithLogT logged m) where
  throw e := ⟨throw e⟩
  tryCatch body handler := ⟨
    tryCatch body.run (fun e => (handler e).run)
  ⟩

instance [Monad m] : Monad (WithLogT logged m) where
  pure x := ⟨pure { log := [], val := x }⟩
  bind action next := ⟨do
    let ⟨log1, v⟩ ← action.run
    let ⟨log2, res⟩ ← (next v).run
    pure { log := log1 ++ log2, val := res }⟩

instance [Monad m] : MonadLift m (WithLogT logged m) where
  monadLift action := ⟨do
    let v ← action
    pure { log := [], val := v }⟩

class MonadWithLog (logged : outParam Type) (m : Type → Type) where
  save : logged → m Unit

export MonadWithLog (save)

instance [Monad m] : MonadWithLog logged (WithLogT logged m) where
  save entry := ⟨pure { log := [entry], val := () }⟩

instance [Monad m] [MonadLift m n] [MonadWithLog logged m] : MonadWithLog logged n where
  save entry := monadLift (m := m) (save entry)

def dividir [Monad m] [MonadWithLog String m] [MonadExcept String m]
    (a b : Nat) : m Nat := do
  save s!"Tentando dividir {a} por {b}"
  if b == 0 then
    save "Erro: divisão por zero!"
    throw "Divisão por zero"
  else
    let res := a / b
    save s!"Resultado: {res}"
    pure res

def programa [Monad m] [MonadWithLog String m] [MonadExcept String m] : m Nat := do
  let x ← dividir 10 2
  let y ← dividir x 0
  pure y

abbrev AppKeepLog (α : Type) := ExceptT String (WithLogT String Id) α

abbrev AppLoseLog (α : Type) := WithLogT String (ExceptT String Id) α

#eval (programa : AppKeepLog Nat).run.run

#eval (programa : AppLoseLog Nat).run.run
