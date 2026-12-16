import P.MilnorWoodMethod.GenericSimpleBranching.Isomorphic

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

variable {g k d : ℕ}

def iteratedComap (Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) (μ : ℂ) (k : ℕ) (y : ℂ⸨X⸩) (j : Fin k) : ℂ :=
  μ ^ k * (Φ y).coeff (-((j : ℕ) : ℤ))

theorem mapMulAlgEquivEq (Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) (c : ℂ) (y : ℂ⸨X⸩) : Φ (c • y) = c • Φ y := by
  rw [← algebraMapIdentity_72, map_mul, AlgEquiv.commutes, algebraMapIdentity_72]

def subalgebraMapSubalgebra {C C' : MvPolynomialPolynomialConstBallData ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.subsemiringDep C' μ Φ) : C.ring ≃ₐ[ℂ] C'.ring :=
  (Φ.subalgebraMap C.ring).trans (Subalgebra.equivOfEq _ _ h.2)

theorem shiftIdentity_17 (cl : CardInjectiveSupportMonomialPrimes) {C C' : MvPolynomialPolynomialConstBallData ℂ g} (hC' : C'.IsAdmissibleImpl) {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩}
    (h : C.subsemiringDep C' μ Φ) {φ : C.ring} (hφ : CoeffCondition_2 k φ.1) : ∃ φ' : C'.ring,
      φ'.1 = shift C' k (iteratedComap Φ μ k φ.1) ∧ subalgebraMapSubalgebra h φ = (μ : ℂ)⁻¹ ^ k • φ' := by
  refine ⟨(μ : ℂ) ^ k • subalgebraMapSubalgebra h φ, ?_,
    by rw [smul_smul, ← mul_pow, inv_mul_cancel₀ μ.ne_zero, one_pow, one_smul]⟩
  have hvImpl : ((μ : ℂ) ^ k • subalgebraMapSubalgebra h φ : C'.ring).1 = (μ : ℂ) ^ k • Φ φ.1 := smulDefSubalgebraEq _ _
  obtain ⟨h₁, h₂⟩ := h.1 (-k) φ.1 hφ.2
  have h₃ := (cl g ℂ C' hC').2.1 _ ((μ : ℂ) ^ k • subalgebraMapSubalgebra h φ).2 k (hvImpl ▸ AbsoluteValueMvPolynomialCondition.smul _ h₁)
  rw [h₃, hvImpl, Finset.sum_range_succ, Finset.sum_range, add_comm, HahnSeries.coeff_smul, h₂, hφ.1]
  simp [shift, iteratedComap]

theorem isIntegrallyClosedIff_3 {C C' : MvPolynomialPolynomialConstBallData ℂ g} {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.subsemiringDep C' μ Φ) :
    IsIntegrallyClosed C.ring ↔ IsIntegrallyClosed C'.ring := by
  have e := (subalgebraMapSubalgebra h).toRingEquiv
  exact ⟨fun _ => .of_equiv e, fun _ => .of_equiv e.symm⟩

theorem ShiftCondition_2.shiftConditionEvalIff (cl : CardInjectiveSupportMonomialPrimes) (sc : ModelRedGradeData) {C C' : MvPolynomialPolynomialConstBallData ℂ g} (hC : C.IsAdmissibleImpl) (hC' : C'.IsAdmissibleImpl)
    {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : C.subsemiringDep C' μ Φ) (hk : 0 < k) (hg : 2 * g ≤ k) {a : Fin k → ℂ}
    {a' : Fin (k + 1) → ℂ} {u : ComputableIrreducibleCondition k d} (hu : ShiftCondition_2 C' (iteratedComap Φ μ k (shift C k a))
      (iteratedComap Φ μ (k + 1) (shift C (k + 1) a')) u) : ShiftCondition_2 C a a' (u.evalIff (μ : ℂ)⁻¹) := by
  intro φ f hφ hf
  have measurableInProof_43 : CoeffCondition_2 k φ.1 := hφ ▸ (cl.logBound_8 hC hg a).elim fun _ h => h.1 ▸ h.2
  have hfm : CoeffCondition_2 (k + 1) f.1 := hf ▸ (cl.logBound_8 hC (hg.trans k.le_succ) a').elim fun _ h => h.1 ▸ h.2
  obtain ⟨φ', hφ', piTensorProductInProof⟩ := shiftIdentity_17 cl hC' h measurableInProof_43
  obtain ⟨f', hf', efImpl⟩ := shiftIdentity_17 cl hC' h hfm
  exact (sc k d _ u (inv_ne_zero μ.ne_zero) hk).2.2 _ _ (subalgebraMapSubalgebra h) φ f φ' f' measurableInProof_43 hfm piTensorProductInProof efImpl
    (hu φ' f' (hφ ▸ hφ') (hf ▸ hf'))

theorem continuousOnGtIteratedComap {O : Set ℂ} {C : ℂ → MvPolynomialPolynomialConstBallData ℂ g} {Φ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} {μ : ℂ → ℂ}
    (hΦ : ∀ j l, ContinuousOn (fun s => (Φ s ((C s).f j)).coeff l) O) (hμ : ContinuousOn μ O) (a : Fin k → ℂ)
    (j : Fin k) : ContinuousOn (fun s => iteratedComap (Φ s) (μ s) k (shift (C s) k a) j) O := by
  simp only [iteratedComap, shift, map_add, map_sum, mapMulAlgEquivEq, HahnSeries.coeff_add, HahnSeries.coeff_sum,
    HahnSeries.coeff_smul]
  exact (hμ.pow k).mul ((hΦ _ _).add (continuousOn_finsetSum _ fun i _ => (hΦ i _).const_smul (a i)))

end Arithmetic.MilnorWood.PointedCurveAlgebra
