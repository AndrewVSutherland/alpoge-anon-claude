import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech
import P.PointedCurveHeights.SmoothPlaneCurves.ToFunMapOne
import P.PointedCurveHeights.SmoothPlaneCurves.AIdentity
import P.PointedCurveHeights.SmoothPlaneCurves.MvPolynomialIff
import P.PointedCurveHeights.SmoothPlaneCurves.RangeAeval
import P.PointedCurveHeights.SmoothPlaneCurves.QEqZero

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PlaneCurves.StepProofs.SubmoduleFieldSubmoduleOfCarrier.DegreeOfXPowOfNeDegreeOfSubLeTheory

open Arithmetic.MilnorWood.PlaneCurves Arithmetic.MilnorWood.PlaneCurves.StepProofs.SubmoduleFieldSubmoduleOfCarrier.DegreesDefDomainTheory

variable {D : Type} [CommRing D] [IsDomain D]

theorem yEqZero_19 (hB : IsHomogeneousEvalCondition_3) (hK : FamCardCondition) {δ : ℕ} {G : SubfieldWittVectorCondition D} {X : Fin 3 → D⸨X⸩}
    (hP : IsHomogeneousIsSmoothFormCondition_2 δ G X) {E : ℕ → SubfieldWittVectorCondition D} (hE : DegreeOfAevalCondition δ X E) :
    ∀ y ∈ funcGtCardIdentity X, (∀ n ≤ 0, y.coeff n = 0) → y = 0 := by
  intro y hy hy0
  obtain ⟨hG, hS, h1, hClosedBallMembership, hX1, ρ, hρ⟩ := hP
  have hc := hρ.2.1
  have c0 : (X 0).coeff 0 = 0 := by simpa using (hc 0).1
  have c1 : (X 1).coeff 0 = 1 := by simpa using (hc 1).1
  have c2 : (X 2).coeff 0 = 0 := by simpa using (hc 2).1
  have hreg : RelIndexCondition X y := (((hB δ D G hG).2 _ X ρ hρ).1 y).mp hy
  obtain ⟨⟨N, H, hH, e1⟩, ⟨N', H', hHImpl, e2⟩⟩ :=
    (StepProofs.SubmoduleFieldSubmoduleOfCarrier.CMulEqSmulOfPowerSeriesCTheory.mvPolynomialIff_6 c0 c1 c2 y).mp hreg
  have hz : ∀ n ≤ 0, (X 2).coeff n = 0 := by
    intro n hn
    rcases hn.lt_or_eq with h | h
    · exact (hc 2).2 n h
    · rw [h]; exact c2
  obtain ⟨hdegImpl, hu, hw, ht⟩ := hE (N + N')
  have hδ : 0 < δ := lt_of_le_of_lt (Nat.zero_le _) hdegImpl
  have hyR : y ∈ (aeval X : SubfieldWittVectorCondition D →ₐ[D] D⸨X⸩).range := by
    refine StepProofs.SubmoduleFieldSubmoduleOfCarrier.OrderTopNegOrderTopSingleLeTheory.rangeAeval hClosedBallMembership hX1 hz (N := N) (M := N + N' + 1) (by omega)
      ⟨E (N + N'), rfl⟩ hu hw ht (fun n hn => hy0 n hn.le) ⟨H, e1.symm⟩ ?_
    refine ⟨H' * MvPolynomial.X 2 ^ (N + 1), ?_⟩
    show aeval X (H' * MvPolynomial.X 2 ^ (N + 1)) = _
    rw [map_mul, map_pow, aeval_X, ← e2, mul_assoc, ← pow_add]
    congr 2
    omega
  obtain ⟨K, hHKInProof_3⟩ := hyR
  have hIsIntegralIdentity_5 : aeval X K = y := hHKInProof_3
  have hLe_64 := aevalIdentityIsHomogeneous (F := K) (D := K.totalDegree) le_rfl
  obtain ⟨Q, K0, hK0, normLeInsert, hKeq⟩ := StepProofs.SubmoduleFieldSubmoduleOfCarrier.FinSuccEquivCoeffIsHomogeneousTheory.isHomogeneousEqAdd hδ hG h1 hLe_64
  obtain ⟨Q', H0, hH0, hOrderTop_7, hHeq⟩ := StepProofs.SubmoduleFieldSubmoduleOfCarrier.FinSuccEquivCoeffIsHomogeneousTheory.isHomogeneousEqAdd hδ hG h1 hH
  have hGX : aeval X G = 0 := hρ.1
  have vK : aeval X K0 = y := by
    have := congrArg (aeval X) hKeq
    rw [aevalIdentity_38 hX1, map_add, map_mul, hGX, zero_mul, zero_add] at this
    rw [← this, hIsIntegralIdentity_5]
  have hAevalIdentity_52 : aeval X H0 = aeval X H := by
    have := congrArg (aeval X) hHeq
    rw [map_add, map_mul, hGX, zero_mul, zero_add] at this
    exact this.symm
  set D0Impl := K.totalDegree
  set F : SubfieldWittVectorCondition D := MvPolynomial.X 0 ^ N * K0 - MvPolynomial.X 1 ^ D0Impl * H0 with hArgIdentity
  have isHomogeneousInProof_97 : F.IsHomogeneous (N + D0Impl) := by
    refine ((isHomogeneous_X_pow 0 N).mul hK0).sub ?_
    rw [add_comm]
    exact (isHomogeneous_X_pow 1 D0Impl).mul hH0
  have finiteDimensionalInProof_43 : degreeOf 2 F < δ := by
    refine lt_of_le_of_lt (degreeOf_sub_le 2 _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (degreeOf_mul_le 2 _ _) ?_
      rw [degreeOf_X_pow_of_ne _ (by decide), zero_add]
      exact normLeInsert
    · refine lt_of_le_of_lt (degreeOf_mul_le 2 _ _) ?_
      rw [degreeOf_X_pow_of_ne _ (by decide), zero_add]
      exact hOrderTop_7
  have hF0 : aeval X F = 0 := by
    rw [hArgIdentity, map_sub, map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X, vK, hAevalIdentity_52, ← e1, hX1, one_pow,
      one_mul, mul_comm, sub_self]
  have hFMemDep := StepProofs.SubmoduleFieldSubmoduleOfCarrier.DegreeOfMulEqDegreeOfTheory.qEqZero_2 hK ⟨hG, hS, h1, hClosedBallMembership, hX1, ρ, hρ⟩ isHomogeneousInProof_97 finiteDimensionalInProof_43 hF0
  have hEqImpl : MvPolynomial.X 0 ^ N * K0 = MvPolynomial.X 1 ^ D0Impl * H0 := sub_eq_zero.mp hFMemDep
  have hsupp : ∀ m ∈ K0.support, m = Finsupp.single 1 D0Impl := by
    intro m hm
    have hNeInProof : (MvPolynomial.X 0 ^ N * K0).coeff (Finsupp.single 0 N + m) ≠ 0 := by
      rw [X_pow_eq_monomial, coeff_monomial_mul, one_mul]
      exact mem_support_iff.mp hm
    rw [hEqImpl, X_pow_eq_monomial, coeff_monomial_mul'] at hNeInProof
    split_ifs at hNeInProof with hle
    · have hdm : m 0 + m 1 + m 2 = D0Impl := by
        have := hK0 (mem_support_iff.mp hm)
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using this
      have hle1 := Finsupp.le_def.mp hle 1
      simp at hle1
      ext i
      fin_cases i <;> simp <;> omega
    · exact absurd rfl hNeInProof
  have hK0EqMonomial : K0 = monomial (Finsupp.single 1 D0Impl) (K0.coeff (Finsupp.single 1 D0Impl)) := by
    ext m
    rw [coeff_monomial]
    split_ifs with h
    · rw [h]
    · by_contra hNeInProof
      exact h (hsupp m (mem_support_iff.mpr hNeInProof)).symm
  have hyc : y = algebraMap D D⸨X⸩ (K0.coeff (Finsupp.single 1 D0Impl)) := by
    rw [← vK]
    conv_lhs => rw [hK0EqMonomial]
    rw [aeval_monomial, Finsupp.prod_single_index (by simp), hX1, one_pow, mul_one]
  have hc0 : K0.coeff (Finsupp.single 1 D0Impl) = 0 := by
    have := hy0 0 le_rfl
    rw [hyc, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply, HahnSeries.coeff_single_same] at this
    simpa using this
  rw [hyc, hc0, map_zero]

end Arithmetic.MilnorWood.PlaneCurves.StepProofs.SubmoduleFieldSubmoduleOfCarrier.DegreeOfXPowOfNeDegreeOfSubLeTheory
