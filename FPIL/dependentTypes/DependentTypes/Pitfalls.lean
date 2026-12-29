-- examples

inductive Vect (α : Type u) : Nat → Type u where
  | nil : Vect α 0
  | cons : α → Vect α n → Vect α (n + 1)

def Nat.plusL : Nat → Nat → Nat
  | 0, k => k
  | n + 1, k => plusL n k + 1

def Nat.plusR : Nat → Nat → Nat
  | n, 0 => n
  | n, k + 1 => plusR n k + 1

def appendL : Vect α n → Vect α k → Vect α (n.plusL k)
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (appendL xs ys)

theorem plusR_zero_left : (k : Nat) → k = Nat.plusR 0 k
  | 0 => by rfl
  | k + 1 =>
    congrArg (· + 1) (plusR_zero_left k)

theorem plusR_succ_left (n : Nat) :
    (k : Nat) → Nat.plusR (n + 1) k = Nat.plusR n k + 1
  | 0 => by rfl
  | k + 1 => congrArg (· + 1) (plusR_succ_left n k)

def appendR : Vect α n → Vect α k → Vect α (n.plusR k)
  | .nil, ys => plusR_zero_left _ ▸ ys
  | .cons x xs, ys => plusR_succ_left _ _ ▸ .cons x (appendR xs ys)

-- exercises

theorem plusR_eq_plus : (n k : Nat) → n.plusR k = n + k
  | _, 0 => rfl
  | n, k + 1 => congrArg (· + 1) (plusR_eq_plus n k)

def Vect.append : Vect α n → Vect α k → Vect α (n.plusR k)
  | xs, .nil => xs
  | xs, .cons y ys => .cons y (xs.append ys)

def ex1 : Vect String 2 :=
  .cons "a" (.cons "b" .nil)

def ex2 : Vect String 2 :=
  .cons "c" (.cons "d" .nil)

#eval Vect.append ex1 ex2
