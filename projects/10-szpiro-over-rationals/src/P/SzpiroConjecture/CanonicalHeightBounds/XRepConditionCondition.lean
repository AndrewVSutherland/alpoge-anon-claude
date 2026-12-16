module
public import P.SzpiroConjecture.CanonicalHeightBounds.NegCubicDiscr

@[expose] public section

namespace Corollaries

open Filter Topology

def LogDetCondition_2 : Prop :=
  ∃ C : ℝ, ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ (j m : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ),
    j ≤ m → (∀ b, v b ≠ 0) →
      Real.log |((matrixInProof_161 A B j v).det : ℝ)| ≤ Real.log ((4 ^ j).factorial : ℝ) +
        ∑ b, (((4 : ℝ) ^ j - 1) / 4 ^ m * Real.log ‖(corollariesInProof_6 A B)^[m] (v b)‖ +
          3 * j * C * logCurveHeight A B)

def CorollariesCondition_188 : Prop := LogLogMaxCondition → IsCoprimeGcdCondition → LogDetCondition_2

def PrimeIsCoprimeCondition_4 : Prop :=
  ∀ A B : ℤ, negCubicDiscr A B ≠ 0 → ∀ p : ℕ, p.Prime →
    ∀ (j m : ℕ) (v : (Fin j → Fin 4) → Fin 2 → ℤ), j ≤ m → (∀ b, IsCoprime (v b 0) (v b 1)) →
      (matrixInProof_161 A B j v).det ≠ 0 →
        ∑ b, (((4 : ℝ) ^ j - 1) / 4 ^ m *
            (padicValNat p (Int.gcd ((corollariesInProof_6 A B)^[m] (v b) 0) ((corollariesInProof_6 A B)^[m] (v b) 1)) : ℝ) -
          3 * j * (padicValInt p (4 * negCubicDiscr A B) : ℝ)) ≤
          (padicValInt p (matrixInProof_161 A B j v).det : ℝ)

def CorollariesCondition_248 : Prop := IsCoprimeGcdCondition → PrimeIsCoprimeCondition_4

def XRepConditionCondition_3 : Prop :=
  TendstoNaiveHeightCondition → XRepCondition → IsCoprimeGcdCondition → LogDetCondition_2 → PrimeIsCoprimeCondition_4 → MatrixDetCondition_17 →
    PrimeMatrixCondition_9 → PrimeIsCoprimeCondition → InjectiveXRepCondition_2

def XRepConditionCondition_4 : Prop :=
  TendstoNaiveHeightCondition → XRepCondition → IsCoprimeGcdCondition → LogLogMaxCondition → NaiveHeightLogMaxCondition

theorem corollariesInProof_212 (hU : CorollariesCondition_188) (hL : CorollariesCondition_248)
    (hP : XRepConditionCondition_3) : XRepConditionCondition_5 :=
  fun hC hF symplecticGroupInProof_19 hA hNZ hDiv hN ↦ hP hC hF symplecticGroupInProof_19 (hU hA symplecticGroupInProof_19) (hL symplecticGroupInProof_19) hNZ hDiv hN

end Corollaries
