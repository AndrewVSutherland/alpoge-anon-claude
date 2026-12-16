module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Specialise

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField MvPolynomial

namespace IntermediateFieldAdjoinCondition_2
variable {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {ι : Type} [Fintype ι]
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : MvPolynomialHomogeneousIsData_2 ρ} (h : IntermediateFieldAdjoinCondition_2 g θ ρ ω)
include h

theorem intermediateFieldEqTop : IntermediateField.adjoin ℚ {θ} = ⊤ := h.1

theorem pNeNatDegree_4 :
    ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ Arithmetic.V.EffectiveForm.Bounded g μ ∧ aeval (fun _ => θ) μ = 0 :=
  h.2.1

theorem addLeG : r + 1 ≤ g := h.2.2.2.1

theorem gBound : ω.g ≤ g := h.2.2.2.2.2.1

theorem eqnsInProof_2 : ∀ i, ∃ q, Arithmetic.V.EffectiveForm.Bounded g q ∧ specialise θ q = ρ i :=
  h.2.2.2.2.2.2.1

theorem arithmeticIdentity : ∀ a b l, ∃ q, Arithmetic.V.EffectiveForm.Bounded g q ∧ specialise θ q = ω.c a b l :=
  h.2.2.2.2.2.2.2

end IntermediateFieldAdjoinCondition_2

theorem sumNonneg {r : ℕ} {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F)
    (t : F) (e : ℕ) : 0 ≤ sumInProof_2 z t e :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _

theorem logNonneg (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

end Corollaries.GeneratedCotangent
