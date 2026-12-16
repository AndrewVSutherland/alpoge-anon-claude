import P.EffectiveAbelianVarieties.AbelianVarietyFoundations.Embedding
set_option autoImplicit false

namespace CanonicalHeights.Poly
open Module Arithmetic.AbelianHeights

def ForAllDataInProof (T : ∀ {K : Ground} [NumberField K] {A : AbelianVariety K} {m : ℕ}, Embedding A m → ℕ → Prop) : Prop :=
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K) (m : ℕ) (c : Embedding A m), T c ((2 * finrank ℚ K) ^ ack 32 A.dim)

def LangSilverman : Prop := ForAllDataInProof fun {_ _ A _} c B => A.dim ≠ 0 → ∀ P, GeneratesInProof {P} → Below A (B * c.canonInProof P)

def ForAllDataDimCondition_2 : Prop := ForAllDataInProof fun {_ _ A _} c B => A.dim ≠ 0 → ∀ t, GeneratesInProof {P | c.canonInProof P ≤ t} → Below A (B * t)

def HeightGap : Prop := ForAllDataInProof fun {_ _ A _} c B => (∀ P, ¬ IsOfFinAddOrder P → 1 ≤ B * c.canonInProof P) ∧
  ∀ (r T : ℕ) (Γ : AddSubgroup (RationalPointInProof A)), Module.rank ℤ Γ ≤ r →
    {P ∈ Γ | c.canonInProof P ≤ T}.encard ≤ (B * ((B * T).sqrt + 1) ^ r : ℕ)

def ForAllDataRationalPointCondition : Prop := ForAllDataInProof fun {_ _ A _} c B => ∀ (r : ℕ) (P : Fin r → RationalPointInProof A), LinearIndependent ℤ P →
  1 ≤ (B * r) ^ r * c.idealMemAdjoin P ∧ (A.dim ≠ 0 → GeneratesInProof (Set.range P) → Below A ((B * r) ^ r * c.idealMemAdjoin P))

end CanonicalHeights.Poly
