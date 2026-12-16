module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.BaseChange2
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.Specialises

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace LogForms.baseChangeInProof_2

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem pointExistsPointGt (hρ : Homogeneous ρ) (ω : LogForms ρ) {L : Type} [Field L] [Algebra k L] {o b : Fin (r + 1)}
    {ξ : Fin (r + 1) → L} (hξ : ω.AevalCondition o ξ) (hb : ω.Λ b = ∅) (h0 : ξ b ≠ 0) :
    ω.AevalCondition b fun j => ξ j / ξ b := by
  obtain ⟨P, hP⟩ := Point.existsPoint (ω := ω) hρ hξ.2.2 ⟨o, hξ.1, by rw [hξ.2.1]; exact one_ne_zero⟩
  have hx : (fun j => ξ j / ξ b) = (ξ b)⁻¹ • ξ := funext fun j => by simp [div_eq_inv_mul]
  refine ⟨hb, div_self h0, fun i => ?_⟩
  rw [hx]
  exact Point.SrcCompatAevalIffTgtData.aevalIffEval hρ (hP.smul (inv_ne_zero h0)) i

theorem valueEqAeval_3 (hρ : Homogeneous ρ) (ω : LogForms ρ) {L : Type} [Field L] [Algebra k L] {o b : Fin (r + 1)}
    {ξ : Fin (r + 1) → L} (hξ : ω.AevalCondition o ξ) (hb : ω.Λ b = ∅) (h0 : ξ b ≠ 0) (a : Fin ω.g)
    (D : Derivation k L L) : ω.value a b (fun j => ξ j / ξ b) D = ω.value a o ξ D := by
  rw [valueEqAeval hρ hξ h0 a D]
  simp [LogForms.value, hb]

end LogForms.baseChangeInProof_2

open LogForms.baseChangeInProof_2 in
theorem LogForms.baseChangeInProof_2 (hFPImpl : NumberFieldMvPolynomialCondition_54) {k : Type} [Field k] [NumberField k] {r : ℕ}
    {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : Homogeneous ρ) (ω : LogForms ρ) (G : ω.GroupLaw)
    (hspImpl : ω.ValuationIdentityElimCondition) (hclImpl : ω.Closed) (K : Type) [Field K] [Algebra k K] (o₁ : Fin (r + 1))
    (ζ : Fin (r + 1) → K) (hgen : ω.IntermediateFieldAdjoinCondition_4 o₁ ζ) (hΛ : ∀ b, ω.Λ b = ∅) {k' : Type} [Field k'] (f : k →+* k')
    {K' : Type} [Field K'] [Algebra k' K'] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K')
    (hξ : (ω.baseChangeImpl f).AevalCondition o ξ) : (ω.baseChangeImpl f).DerivationValueCondition o ξ := by
  intro D hD b l
  by_cases h0 : ξ b = 0
  · simp [h0]
  have hLamBound_4 : Homogeneous fun i => map f (ρ i) := fun i => ⟨_, ((hρ i).choose_spec).map f⟩
  set x : Fin (r + 1) → K' := fun j => ξ j / ξ b
  have hx' : (ω.baseChangeImpl f).AevalCondition b x := pointExistsPointGt hLamBound_4 _ hξ (hΛ b) h0
  obtain ⟨d, hd⟩ := hFPImpl k r ι ρ hρ ω G hspImpl hclImpl K o₁ ζ hgen b (hΛ b)
  letI : Algebra k k' := f.toAlgebra
  letI : Algebra k K' := ((algebraMap k' K').comp f).toAlgebra
  haveI : IsScalarTower k k' K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hf : ∀ a, algebraMap k' K' (f a) = algebraMap k K' a := fun _ => rfl
  have hx : ω.AevalCondition b x := (LogForms.baseChangeIff f ω hf b x).1 hx'
  have h := hd K' x hx (D.restrictScalars k) l
  change D (ξ l / ξ b) = _ at h
  rw [h]
  refine Subalgebra.sum_mem _ fun a _ => Subalgebra.mul_mem _ ?_ ?_
  · have hvImpl : ω.value a b x (D.restrictScalars k) = (ω.baseChangeImpl f).value a o ξ D := by
      rw [← valueEqAeval_3 hLamBound_4 _ hξ (hΛ b) h0 a D, LogForms.baseChangeEqValue f ω hf]
      rfl
    obtain ⟨c, hc⟩ := hD a
    rw [hvImpl, ← hc]
    exact Subalgebra.algebraMap_mem _ c
  · rw [← aevalIdentity_253 f hf, ← MvPolynomial.aeval_range]
    exact ⟨_, rfl⟩

end Corollaries.LogCotangent
