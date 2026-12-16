import P.EffectiveAbelianVarieties.AbelianVarietyEncoding.AbelianVariety2

namespace AbelianVarietyEncoding

open NumberField Module

abbrev matrixSearchProcedure := ∀ {n}, (Fin n → Matrix (Fin n) (Fin n) ℤ) → (Fin n → ℚ) → ℕ → Finset (SearchProcedureImpl (Fin n → ℚ))

def SearchProcedureComputableCondition_2 (Φ : matrixSearchProcedure) : Prop := ∃ F : (ℕ × List (List (List ℤ))) × List ℚ × ℕ → List (SearchProcedureImpl (List ℚ)),
  Computable F ∧ ∀ n T δ b x, x ∈ F ((n, .ofFn fun i => .ofFn fun j => .ofFn (T i j)), .ofFn δ, b) ↔
    ∃ y ∈ Φ (n := n) T δ b, (y.1.map .ofFn, y.2.map (·.map (Prod.map .ofFn id))) = x

def GroundBasisCondition_2 (Φ : matrixSearchProcedure) : Prop := ∀ (K : Ground) n (β : Basis (Fin n) ℚ K) T (δ : 𝓞 K) b, AbelianVarietyCondition β T → δ ≠ 0 →
  (∀ x ∈ Φ T (β.equivFun δ) b, (∃ A : AbelianVariety K, XIdentityGetCondition (β.equivFun.symm ·) x A) ∧
    ∀ A : AbelianVariety K, XIdentityGetCondition (β.equivFun.symm ·) x A → A.AlgebraicNumbersFixedClassesPadic b δ ∧
      ∀ B : AbelianVariety K, CategoryTheory.Iso B.toGrp A.toGrp → XIdentityGetCondition (β.equivFun.symm ·) x B) ∧
    ∀ A : AbelianVariety K, A.AlgebraicNumbersFixedClassesPadic b δ → ∃! x, x ∈ Φ T (β.equivFun δ) b ∧ XIdentityGetCondition (β.equivFun.symm ·) x A

end AbelianVarietyEncoding
