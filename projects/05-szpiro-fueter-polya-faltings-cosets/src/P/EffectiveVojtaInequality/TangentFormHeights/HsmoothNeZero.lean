import P.EffectiveVojtaInequality.TangentFormHeights.ArithmeticCondition

noncomputable section

namespace Arithmetic.TangentFormHeights.IsAlgClosedCharZeroCondition

open MvPolynomial

namespace MvPolynomialIsHomogeneousCondition_65

theorem cNeCrossProduct {F : Type} [Field F] {z y g : Fin 3 → F} (hg : g ≠ 0) (hgzImpl : g ⬝ᵥ z = 0)
    (hgy : g ⬝ᵥ y = 0) (hzy : LinearIndependent F ![z, y]) :
    ∃ c : F, c ≠ 0 ∧ crossProduct z y = c • g := by
  have hw : crossProduct z y ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.mpr hzy
  have hPowIdentity_9 : crossProduct g (crossProduct z y) = 0 := by
    rw [cross_cross_eq_smul_sub_smul', hgy, dotProduct_comm z g, hgzImpl, zero_smul, zero_smul, sub_zero]
  have hDepPos_3 : ¬ LinearIndependent F ![g, crossProduct z y] := by
    rw [← crossProduct_ne_zero_iff_linearIndependent, not_not]
    exact hPowIdentity_9
  rw [LinearIndependent.pair_iff' hg] at hDepPos_3
  push Not at hDepPos_3
  obtain ⟨c, hc⟩ := hDepPos_3
  refine ⟨c, ?_, hc.symm⟩
  rintro rfl
  exact hw (by rw [← hc, zero_smul])

theorem evalNeZero_41 {F : Type} [Field F] {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F} {z : Fin 3 → F}
    (hG : AlgebraicClosureAevalCondition Λ G) (hz : z ≠ 0) (hzG : eval z G = 0) : (fun i => eval z (pderiv i G)) ≠ 0 := by
  have hP : (algebraMap F (AlgebraicClosure F) ∘ z) ≠ 0 := by
    intro h
    apply hz
    funext i
    have := congr_fun h i
    simpa using this
  have hPG : aeval (algebraMap F (AlgebraicClosure F) ∘ z) G = 0 := by
    rw [aeval_algebraMap_apply]
    exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).mpr hzG
  obtain ⟨c, hc, -⟩ := hG _ hP hPG
  intro h
  apply hc
  rw [aeval_algebraMap_apply]
  exact (map_eq_zero_iff _ (algebraMap F (AlgebraicClosure F)).injective).mpr (congr_fun h c)

theorem evalEqZero_194 {F : Type} [Field F] {N : ℕ} {G : MvPolynomial (Fin 3) F} {z : Fin 3 → F}
    (hG : G.IsHomogeneous N) (hzG : eval z G = 0) : (fun i => eval z (pderiv i G)) ⬝ᵥ z = 0 := by
  have h := congr_arg (eval z) hG.sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, map_nsmul, hzG, smul_zero] at h
  rw [dotProduct, ← h]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem evalEqZero_208 {F : Type} [Field F] {G : MvPolynomial (Fin 3) F} {z y : Fin 3 → F}
    (hy : EqnCondition (fun _ : Unit => G) z y) : (fun i => eval z (pderiv i G)) ⬝ᵥ y = 0 := by
  rw [dotProduct, ← hy ()]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end MvPolynomialIsHomogeneousCondition_65

theorem hsmoothNeZero : MvPolynomialIsHomogeneousCondition_65 := by
  intro N F _ Λ G z y hG hsmooth hzG hy hzy
  have hz : z ≠ 0 := by simpa using hzy.ne_zero 0
  exact MvPolynomialIsHomogeneousCondition_65.cNeCrossProduct (MvPolynomialIsHomogeneousCondition_65.evalNeZero_41 hsmooth hz hzG)
    (MvPolynomialIsHomogeneousCondition_65.evalEqZero_194 hG hzG) (MvPolynomialIsHomogeneousCondition_65.evalEqZero_208 hy) hzy

end Arithmetic.TangentFormHeights.IsAlgClosedCharZeroCondition
