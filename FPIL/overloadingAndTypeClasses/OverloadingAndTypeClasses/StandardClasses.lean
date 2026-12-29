-- Examples

inductive BinTree (α : Type) where
  | leaf : BinTree α
  | branch : BinTree α → α → BinTree α → BinTree α

def eqBinTree [BEq α] : BinTree α → BinTree α → Bool
  | BinTree.leaf, BinTree.leaf =>
    true
  | BinTree.branch l x r, BinTree.branch l2 x2 r2 =>
    x == x2 && eqBinTree l l2 && eqBinTree r r2
  | _, _ =>
    false

instance [BEq α] : BEq (BinTree α) where
  beq := eqBinTree

def hashBinTree [Hashable α] : BinTree α → UInt64
  | BinTree.leaf =>
    0
  | BinTree.branch left x right =>
    mixHash 1
      (mixHash (hashBinTree left)
        (mixHash (hash x)
          (hashBinTree right)))

instance [Hashable α] : Hashable (BinTree α) where
  hash := hashBinTree

structure NonEmptyList (α : Type) : Type where
  head : α
  tail : List α

instance : Append (NonEmptyList α) where
  append xs ys :=
    { head := xs.head, tail := xs.tail ++ ys.head :: ys.tail }

instance : HAppend (NonEmptyList α) (List α) (NonEmptyList α) where
  hAppend xs ys :=
    { head := xs.head, tail := xs.tail ++ ys }

#eval Functor.map (· + 5) [1, 2, 3]

#eval Functor.map toString (some (List.cons 5 List.nil))

#eval Functor.map List.reverse [[1, 2, 3], [4, 5, 6]]

instance : Functor NonEmptyList where
  map f xs := { head := f xs.head, tail := f <$> xs.tail }

-- Exercises

instance {α : Type} : HAppend (List α) (NonEmptyList α) (NonEmptyList α) where
  hAppend
    | [], ys => ys
    | x :: rest, ys => { head := x, tail := rest ++ ys.head :: ys.tail }

def BinTree.map {α β : Type} (f : α → β) : BinTree α → BinTree β
  | .leaf => .leaf
  | .branch left x right =>
    .branch (BinTree.map f left) (f x) (BinTree.map f right)

instance : Functor BinTree where
  map := BinTree.map
