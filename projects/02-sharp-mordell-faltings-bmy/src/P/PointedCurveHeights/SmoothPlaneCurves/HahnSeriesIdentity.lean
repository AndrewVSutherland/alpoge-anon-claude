import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech
import P.PointedCurveHeights.SmoothPlaneCurves.LaurentSeriesIdentity2
import P.PointedCurveHeights.SmoothPlaneCurves.SeqSModEq

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PlaneCurves.MonicEvalEvalCondition
open GenusImpl

variable {R : Type} [CommRing R]

private lemma hahnSeriesEqPolynomial {σ : Type} (u : σ → PowerSeries R) (P : MvPolynomial σ R) :
    HahnSeries.ofPowerSeries ℤ R (aeval u P) = aeval (fun i => HahnSeries.ofPowerSeries ℤ R (u i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, algebraMapEqHahnSeries, PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C]
    rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p n hp => simp [map_mul, hp]

private lemma powerSeriesEqMvPolynomial_2 {σ : Type} (u : σ → PowerSeries R) (P : MvPolynomial σ R) :
    PowerSeries.constantCoeff (aeval u P) = eval (fun i => PowerSeries.constantCoeff (u i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p n hp => simp [map_mul, hp]

private lemma hahnSeriesEqZero_3 (p : PowerSeries R) {n : ℤ} (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ R p).coeff n = 0 := by
  have := PowerSeries.coeff_coe (f := p) n
  simpa [hn] using this

private lemma hahnSeriesEqPowerSeries_2 (p : PowerSeries R) :
    (HahnSeries.ofPowerSeries ℤ R p).coeff 0 = PowerSeries.constantCoeff p := by
  have := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) p 0
  simpa using this

theorem hahnSeriesIdentity_4 (δ : ℕ) (G : SubfieldWittVectorCondition R) (hG : G.IsHomogeneous δ) (h0 : eval ![0, 1, 0] G = 0)
    (hu : IsUnit (evalLeUniv G (![0, 1, 0] : Fin 3 → R) 2)) :
    ∃ X ρ, X 0 = HahnSeries.single 1 1 ∧ X 1 = 1 ∧ AevalCoeffCondition G ![0, 1, 0] X ρ := by
  classical
  set φ := HahnSeries.ofPowerSeries ℤ R with hφ
  let v : Fin 3 → PowerSeries R := ![PowerSeries.X, 1, 0]
  let f := MvPolynomial.aeval (fun j => if j = 2 then Polynomial.X else Polynomial.C (v j)) G
  have hcvImpl : ∀ a : PowerSeries R, PowerSeries.constantCoeff a = 0 →
      (fun i => PowerSeries.constantCoeff (Function.update v 2 a i)) = ![0, 1, 0] := by
    intro a ha
    funext j; fin_cases j <;> simp [v, ha]
  have evalPderiv_4 : evalLeUniv G (![0, 1, 0] : Fin 3 → R) 2 = eval ![0, 1, 0] (pderiv 2 G) := by
    simp [evalLeUniv]
  have h₁ : f.eval 0 ∈ Ideal.span {(PowerSeries.X : PowerSeries R)} := by
    rw [StepProofs.IsHomogeneousEvalCondition_3.SeqSMODTheory.mvPolynomialIdentity_213, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff,
      powerSeriesEqMvPolynomial_2, hcvImpl 0 (map_zero _), h0]
  have h₂ : IsUnit (f.derivative.eval 0) := by
    rw [StepProofs.IsHomogeneousEvalCondition_3.SeqSMODTheory.derivativeEqMvPolynomial_2, StepProofs.IsHomogeneousEvalCondition_3.SeqSMODTheory.mvPolynomialIdentity_213, PowerSeries.isUnit_iff_constantCoeff,
      powerSeriesEqMvPolynomial_2, hcvImpl 0 (map_zero _), ← evalPderiv_4]
    exact hu
  obtain ⟨a, ha, ha0⟩ := StepProofs.IsHomogeneousEvalCondition_3.SeqSMODTheory.isRootMemI _ f 0 h₁ h₂
  rw [sub_zero, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff] at ha0
  rw [Polynomial.IsRoot, StepProofs.IsHomogeneousEvalCondition_3.SeqSMODTheory.mvPolynomialIdentity_213] at ha
  set u := Function.update v 2 a with hu'
  have hcu := hcvImpl a ha0
  have hg2 : IsUnit (aeval u (pderiv 2 G)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, powerSeriesEqMvPolynomial_2, hcu, ← evalPderiv_4]
    exact hu
  set X : Fin 3 → R⸨X⸩ := fun i => φ (u i) with hX
  set w : R⸨X⸩ := φ ↑(hg2.unit⁻¹) with hw
  have hClosedBallMembership : X 0 = HahnSeries.single 1 1 := by
    simp [hX, u, v, hφ, HahnSeries.ofPowerSeries_X]
  have hX1 : X 1 = 1 := by simp [hX, u, v]
  have hGX : aeval X G = 0 := by
    rw [hX, ← hahnSeriesEqPolynomial, ha, map_zero]
  have hSubmoduleSubfieldIdentity_2 : ∀ i, aeval X (pderiv i G) = φ (aeval u (pderiv i G)) := fun i => by
    rw [hX, hahnSeriesEqPolynomial]
  have hMem_25 : w * aeval X (pderiv 2 G) = 1 := by
    rw [hSubmoduleSubfieldIdentity_2, hw, ← map_mul, IsUnit.val_inv_mul, map_one]
  have hD1 : LaurentSeries.hasseDeriv R 1 (HahnSeries.single (1 : ℤ) (1 : R)) = 1 := by
    rw [LaurentSeries.hasseDeriv_single]
    simp
  have hD0 : LaurentSeries.hasseDeriv R 1 (1 : R⸨X⸩) = 0 := by
    rw [← HahnSeries.single_zero_one, LaurentSeries.hasseDeriv_single]
    simp
  have hchain := StepProofs.IsHomogeneousEvalCondition_3.CoeffSingleMulChooseOneRightTheory.polynomialEqAeval X G
  simp only [hGX, map_zero, Fin.sum_univ_three, hClosedBallMembership, hX1, LaurentSeries.derivative_apply, hD1, hD0,
    mul_one, mul_zero, add_zero] at hchain
  have hAddEqC := congrArg (aeval X) hG.sum_X_mul_pderiv
  rw [map_nsmul, hGX, smul_zero, map_sum, Fin.sum_univ_three] at hAddEqC
  simp only [map_mul, aeval_X, hClosedBallMembership, hX1, one_mul] at hAddEqC
  refine ⟨X, -w, hClosedBallMembership, hX1, hGX, fun i => ⟨?_, fun n hn => hahnSeriesEqZero_3 _ hn⟩,
    fun n hn => ?_, ?_, ?_⟩
  · rw [hahnSeriesEqPowerSeries_2]
    exact congrFun hcu i
  · rw [HahnSeries.coeff_neg, hw, hahnSeriesEqZero_3 _ hn, neg_zero]
  · rw [HahnSeries.coeff_neg, hw, hahnSeriesEqPowerSeries_2]
    exact ((hg2.unit⁻¹).isUnit.map _).neg
  · funext j
    fin_cases j <;> simp [cross_apply, evalLeUniv, hClosedBallMembership, hX1, hD0, hD1]
    · linear_combination (-(LaurentSeries.hasseDeriv R 1 (X 2))) * hMem_25 + (-w) * hchain
    · linear_combination (-(X 2) + HahnSeries.single 1 1 * LaurentSeries.hasseDeriv R 1 (X 2)) * hMem_25 +
        w * hAddEqC + (HahnSeries.single 1 1 * w) * hchain
    · linear_combination (-1 : R⸨X⸩) * hMem_25

end Arithmetic.MilnorWood.PlaneCurves.MonicEvalEvalCondition
