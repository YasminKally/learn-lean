-- examples

def Nat.plusR : Nat → Nat → Nat
  | n, 0 => n
  | n, k + 1 => plusR n k + 1

theorem plusR_zero_left (k : Nat) : k = Nat.plusR 0 k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    unfold Nat.plusR
    rw [←ih]

theorem plusR_zero_left2 (k : Nat) : k = Nat.plusR 0 k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp [Nat.plusR]
    exact ih

theorem plusR_zero_left3 (k : Nat) : k = Nat.plusR 0 k := by
  induction k with
  | zero => rfl
  | succ n ih =>
    simp [Nat.plusR]
    assumption

theorem plusR_zero_left4 (k : Nat) : k = Nat.plusR 0 k := by
  induction k
  case zero => rfl
  case succ n ih =>
    simp [Nat.plusR]
    exact ih

theorem plusR_zero_left5 (k : Nat) : k = Nat.plusR 0 k := by
  induction k <;> simp [Nat.plusR] <;> assumption

inductive BinTree (α : Type u) where
  | leaf : BinTree α
  | branch : BinTree α → α → BinTree α → BinTree α
  deriving Repr, BEq

def BinTree.count : BinTree α → Nat
  | .leaf => 0
  | .branch l _ r =>
    1 + l.count + r.count

def BinTree.mirror : BinTree α → BinTree α
  | .leaf => .leaf
  | .branch left val right => .branch right.mirror val left.mirror

theorem BinTree.mirror_count (t : BinTree α) :
    t.mirror.count = t.count := by
  induction t with
  | leaf => simp [BinTree.mirror]
  | branch l x r ihl ihr =>
    simp [BinTree.mirror, BinTree.count]
    rw [ihl, ihr]
    simp +arith

theorem BinTree.mirror_count2 (t : BinTree α) :
    t.mirror.count = t.count := by
  induction t with
  | leaf => simp [BinTree.mirror]
  | branch l x r ihl ihr =>
    simp +arith [BinTree.mirror, BinTree.count, ihl, ihr]

theorem BinTree.mirror_count3 (t : BinTree α) :
    t.mirror.count = t.count := by
  induction t with
  | leaf => simp [BinTree.mirror]
  | branch l x r ihl ihr =>
    simp +arith [BinTree.mirror, BinTree.count, *]

theorem BinTree.mirror_count4 (t : BinTree α) :
    t.mirror.count = t.count := by
  induction t <;> simp +arith [BinTree.mirror, BinTree.count, *]

theorem BinTree.mirror_count5 (t : BinTree α) :
    t.mirror.count = t.count := by
  induction t <;> grind [BinTree.mirror, BinTree.count]

-- exercises

theorem plusR_succ_left (n k : Nat) : (n + 1).plusR k = n.plusR k + 1 := by
  induction k with
  | zero => rfl
  | succ k' ih => simp [Nat.plusR, ih]

theorem plusR_succ_left2 (n k : Nat) : (n + 1).plusR k = n.plusR k + 1 := by
  induction k <;> simp [Nat.plusR] <;> assumption

theorem List.append_assoc1 (xs ys zs : List α) :
    xs ++ (ys ++ zs) = (xs ++ ys) ++ zs := by
  induction xs with
  | nil => rfl
  | cons x xs' ih =>
    repeat rw [List.cons_append]
    rw [ih]
