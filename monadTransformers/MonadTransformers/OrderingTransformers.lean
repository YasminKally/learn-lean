-- exercises

inductive Many (α : Type) where
  | none : Many α
  | more : α → (Unit → Many α) → Many α

structure ManyT (m : Type → Type) (α : Type) where
  run : m (Many α)

def Many.union : Many α → Many α → Many α
  | .none, ys => ys
  | .more x xs, ys => .more x (fun () => union (xs ()) ys)

instance [Monad m] : Monad (ManyT m) where
  pure x := ⟨pure (.more x (fun () => .none))⟩
  bind action next := ⟨do
    let results ← action.run
    let rec go
      | .none => pure .none
      | .more x xs => do
        let head ← (next x).run
        let tail ← go (xs ())
        pure (head.union tail)
    go results⟩
