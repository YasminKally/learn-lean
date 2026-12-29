structure Pos where
  succ ::
  pred : Nat

instance : OfNat Pos (n + 1) where
  ofNat := Pos.succ n

instance : Add Pos where
  add a b := Pos.succ (a.pred + b.pred + 1)

instance : Mul Pos where
  mul a b := Pos.succ (a.pred * b.pred + a.pred + b.pred)

instance : ToString Pos where
  toString p := toString (p.pred + 1)

#eval (3 : Pos) + (4 : Pos)

structure Even where
  double ::
  half : Nat

instance : Add Even where
  add a b := Even.double (a.half + b.half)

instance : Mul Even where
  mul a b := Even.double (2 * a.half * b.half)

instance : ToString Even where
  toString p := toString (2 * p.half)

instance : OfNat Even 0 where
  ofNat := Even.double 0

instance [OfNat Even n] : OfNat Even (n + 2) where
  ofNat := Even.double ((OfNat.ofNat n : Even).half + 1)


