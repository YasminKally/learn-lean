-- Examples

def OnePlusOneIsTwo : Prop := 1 + 1 = 2

theorem onePlusOneIsTwo : OnePlusOneIsTwo := rfl

theorem onePlusOneIsTwo2 : 1 + 1 = 2 := by
  decide

theorem addAndAppend : 1 + 1 = 2 ∧ "Str".append "ing" = "String" := by
  decide

theorem andimpliesOr : A ∧ B → A ∨ B :=
  fun andEvidence =>
    match andEvidence with
    | And.intro a _ => Or.inl a

def third (xs : List α) (ok : xs.length > 2) : α := xs[2]

-- Exercises

def TwoPlusThreeIsFive : Prop := 2 + 3 = 5

theorem twoPlusThreeIsFive : TwoPlusThreeIsFive := rfl

theorem helloWorld : "Hello".append ", world!" = "Hello, world!" := by
  decide

def fifth (xs : List α) (h : 4 < xs.length) : α := xs[4]'h
