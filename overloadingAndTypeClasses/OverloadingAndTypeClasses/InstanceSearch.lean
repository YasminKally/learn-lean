-- exercises

structure PPoint (α : Type) where
  x : α
  y : α

instance {α : Type} [Mul α] : HMul (PPoint α) α (PPoint α) where
  hMul p s := {
    x := p.x * s
    y := p.y * s
  }
