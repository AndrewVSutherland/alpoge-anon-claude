import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded

section

namespace ExplicitBounds.NumberFieldAbc.GrowthSteps

def arithmeticInProof (a b : ℕ) : ℕ := (a + b + 2) ^ (a + 10) ^ 2

def MonotoneCondition (a : ℕ) (G : ℕ → ℕ) : Prop := Monotone G ∧ ∀ b, arithmeticInProof a b ≤ G b

def MatrixTranslateIsSymmPhaseCases (a : ℕ) (G G' : ℕ → ℕ) : Prop := MonotoneCondition a G ∧ ∀ b, G^[9] b ≤ G' b

def MonotoneConditionCondition : Prop := ∀ a : ℕ, MonotoneCondition a (arithmeticInProof a) ∧
  (∀ i b, (arithmeticInProof a)^[i] b ≤ (a + b + 2) ^ (a + 11) ^ (2 * i)) ∧ ∀ G, MonotoneCondition a G →
    (∀ i j b b', i ≤ j → b ≤ b' → G^[i] b ≤ G^[j] b') ∧
        (∀ i b x e, x ≤ G^[i] b + a + 2 → e ≤ (a + 10) ^ 2 → x ^ e ≤ G^[i + 1] b) ∧
    (∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → 1000 * (x + y + x * y + 1) ≤ G^[i + 1] b ∧ G x ≤
        G^[i + 1] b) ∧
    ∀ i G', (∀ b, G^[9 ^ (i + 1)] b ≤ G' b) → MatrixTranslateIsSymmPhaseCases a G^[9 ^ i] G'

end ExplicitBounds.NumberFieldAbc.GrowthSteps
