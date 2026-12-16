import P.EffectiveLogDerivatives.TangentVectorBounds.Chart2
import P.EffectiveLogDerivatives.TangentVectorBounds.MvPolynomial

noncomputable section

namespace Arithmetic.TangentVectorBounds
namespace EtaleCoordinatesNumberFieldCondition

open MvPolynomial Matrix Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.Variants.LogDerivativeLemmas.Field.MatrixTranslateIsSymmPhaseCases

theorem sizeInProof_2 {ι F τ : Type} [Fintype ι] [Field F] [NumberField F] {Λ Λ' : ℝ} {x : ι → F} {u : τ → ι → F}
    (h : MatrixDerivationCondition Λ x u) (hΛ : Λ ≤ Λ') : MatrixDerivationCondition Λ' x u :=
  ⟨fun v a l => (h.1 v a l).trans (Real.exp_le_exp.2 hΛ), h.2⟩

theorem boundedDegree_85 {ι F : Type} [Fintype ι] [Field F] {g g' : ℕ} {x u : ι → F} (h : DerivationPderivCondition g' x u)
    (hg : g ≤ g') : DerivationPderivCondition g x u :=
  fun p hp hx => h p (EffectiveLogDerivatives.mvPolynomialMatrix.MvPolynomialCardCondition_13.boundedDegree_18 hg hp) hx

theorem sumIdentity_341 {ι τ F : Type} [Fintype ι] [Fintype τ] [Field F] (x : ι → F) (c : τ → F) (v : τ → ι → F)
    (p : MvPolynomial ι ℤ) : differentiableOnGtFderiv x (fun l => ∑ b, c b * v b l) p = ∑ b, c b * differentiableOnGtFderiv x (v b) p := by
  unfold differentiableOnGtFderiv
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring

theorem sumGt_45 {ι τ F : Type} [Fintype ι] [Fintype τ] [Field F] {g : ℕ} {x : ι → F} (c : τ → F)
    {v : τ → ι → F} (h : ∀ b, DerivationPderivCondition g x (v b)) : DerivationPderivCondition g x fun l => ∑ b, c b * v b l :=
  fun p hp hx => by
    rw [sumIdentity_341]
    exact Finset.sum_eq_zero fun b _ => by rw [h b p hp hx, mul_zero]

theorem sumGt_42 {ι τ σ F : Type} [Fintype ι] [Fintype σ] [Field F] {x : ι → F} {v : σ → ι → F}
    (M : τ → σ → ℚ) (hvImpl : ∀ (φ : F →+* F) l l', φ (x l) = x l' → ∀ b, φ (v b l) = v b l') :
    DerivationValueCondition x fun a l => ∑ b, (M a b : F) * v b l := by
  intro φ l l' h a
  simp only [map_sum, map_mul, map_ratCast, hvImpl φ l l' h]


end EtaleCoordinatesNumberFieldCondition
end Arithmetic.TangentVectorBounds
