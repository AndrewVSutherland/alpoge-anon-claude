module
public import P.ThetaNullHeights.GradedReductionModels.ConePrimeCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ExplicitInequalitiesImpl

open Arithmetic.AbelianHeights MvPolynomial

private theorem finsuppIffSupport {σ : Type*} (w : σ → ℕ) (s : σ →₀ ℕ) :
    Finsupp.weight w s = 0 ↔ ∀ v ∈ s.support, w v = 0 := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.sum_eq_zero_iff,
    mul_eq_zero, Finsupp.mem_support_iff]
  exact forall_congr' fun v => ⟨fun h hvImpl => (h hvImpl).resolve_left hvImpl, fun h hvImpl => .inr (h hvImpl)⟩

private theorem weightedHomogeneousComponentEq {σ R : Type*} [CommSemiring R]
    (w : σ → ℕ) (φ : MvPolynomial σ R) :
    weightedHomogeneousComponent w 0 φ = aeval (fun v => if w v = 0 then X v else 0) φ := by
  classical
  induction φ using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w s a rfl),
      aeval_monomial, algebraMap_eq]
    by_cases hs : Finsupp.weight w s = 0
    · simp only [hs, ↓reduceIte, monomial_eq]
      congr 1
      refine Finsupp.prod_congr fun v hvImpl => ?_
      simp only [(finsuppIffSupport w s).mp hs v hvImpl, ↓reduceIte]
    · simp only [Ne.symm hs, ↓reduceIte]
      obtain ⟨v, hvImpl, hwv⟩ := not_forall₂.mp (mt (finsuppIffSupport w s).mpr hs)
      rw [Finsupp.prod, Finset.prod_eq_zero hvImpl (by
        simp only [hwv, ↓reduceIte, zero_pow (Finsupp.mem_support_iff.mp hvImpl)]), mul_zero]
  | add p q hp hq => simp [hp, hq]

private theorem constantCoeffMembership_3 (𝒞 : Cone) {y : 𝒞.η}
    {q : Polynomial (MvPolynomial 𝒞.θ ℤ)} (hy : 𝒞.wt y = 0)
    (hq : q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I) :
    (q.map constantCoeff).eval₂ C (X (.inr y)) ∈ 𝒞.I := by
  have h := 𝒞.submoduleIdentity _ hq 0
  rw [weightedHomogeneousComponentEq, ← AlgHom.coe_toRingHom,
    Polynomial.hom_eval₂] at h
  convert h using 1
  rw [Polynomial.eval₂_map]
  congr 1
  · ext t <;> simp
  · simp [hy]

theorem algHomCoeToRingHom : ConePolynomialCondition := by
  intro 𝒞 y q hy hq A _ z hz
  have h := hz _ (constantCoeffMembership_3 𝒞 hy hq)
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂] at h
  rw [Polynomial.aeval_def, ← h]
  congr 1
  · exact RingHom.ext_int _ _
  · simp

end Arithmetic.AbelianHeights.ExplicitInequalitiesImpl
