module
public import P.SmallPlaneModels.ChartEquations.AbcAndLogarithmicRadicalBound

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}
  {l : HeightOneSpectrum (𝓞 F)}

theorem uMemAbcAndLogarithmicRadicalBound_2 {u : K} (hu : η.RelIndexCondition u) {n : ℕ} (hn : η.transcendentalEqFinrank ≤ n)
    (h : ∀ j, j < η.transcendentalEqFinrank → ValuationCoeffCondition l (((n.factorial : F)⁻¹) • η.aevalIdentityTrace (u ^ (j + 1)))) :
    u ∈ η.abc_and_logarithmicRadicalBound l := by
  have hP := rangeMonomialMonic (η := η) u
  have hdegImpl := rangeMonomialIdentity (η := η) u
  have key : ∀ j, j ≤ η.transcendentalEqFinrank → aeval η.T ((η.rangeMonomial u).coeff (η.transcendentalEqFinrank - j)) ∈ η.abc_and_logarithmicRadicalBound l := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [Nat.sub_zero, ← hdegImpl, hP.coeff_natDegree, map_one]
        exact one_mem _
      obtain ⟨m, hm⟩ : j ∣ n.factorial := Nat.dvd_factorial hj0 (hj.trans hn)
      have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 fun h0 => Nat.factorial_ne_zero n (by simp [hm, h0])
      have hToNatEqToNatOfNonneg : (j : F) ≠ 0 := Nat.cast_ne_zero.2 hj0.ne'
      have h1 : C (m : F) * C ((n.factorial : F)⁻¹) * C (j : F) = 1 := by
        rw [← C_mul, ← C_mul, ← C_1, hm]
        congr 1
        push_cast
        field_simp
      have heq : (η.rangeMonomial u).coeff (η.transcendentalEqFinrank - j) = -(m : F[X]) * ∑ i ∈ Finset.range j,
          (η.rangeMonomial u).coeff (η.transcendentalEqFinrank - i) * ((n.factorial : F)⁻¹ • η.aevalIdentityTrace (u ^ (j - i))) := by
        simp_rw [mul_smul_comm, ← Finset.smul_sum, hu.rangeEqRangeMonomial hj, smul_eq_C_mul,
          ← C_eq_natCast]
        linear_combination (-(η.rangeMonomial u).coeff (η.transcendentalEqFinrank - j)) * h1
      rw [heq, map_mul, map_neg, map_natCast, map_sum]
      refine mul_mem (neg_mem (natCast_mem _ _)) (sum_mem fun i hi => ?_)
      have hi := Finset.mem_range.1 hi
      rw [map_mul]
      refine mul_mem (ih i hi (by omega)) (aevalMemAbcAndLogarithmicRadical ?_)
      have := h (j - i - 1) (by omega)
      rwa [show j - i - 1 + 1 = j - i by omega] at this
  refine abcAndLogarithmicRadicalBoundIff.2 ⟨η.rangeMonomial u, hP, fun k => ?_, hu.aevalAevalEqZero_2⟩
  rcases le_or_gt k η.transcendentalEqFinrank with hk | hk
  · have := key (η.transcendentalEqFinrank - k) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hk] at this
    exact aevalEval this
  · rw [coeff_eq_zero_of_natDegree_lt (hdegImpl ▸ hk)]
    intro i
    simp

theorem abcAndLogarithmicRadicalBound_3 {u : K} (hu : u ∈ η.abc_and_logarithmicRadicalBound l) {c : F} (hc0 : c ≠ 0) (hc : l.valuation F c ≤ 1)
    {n : ℕ} (hn : η.transcendentalEqFinrank ≤ n)
    (h : ∀ j, j < η.transcendentalEqFinrank → ValuationCoeffCondition l (((n.factorial : F) * c ^ n)⁻¹ • η.aevalIdentityTrace (u ^ (j + 1)))) :
    c⁻¹ • u ∈ η.abc_and_logarithmicRadicalBound l := by
  have hu' := subringInclusion hu
  refine uMemAbcAndLogarithmicRadicalBound_2 (IsIntegral.smul c⁻¹ hu') hn fun j hj => ?_
  rw [_root_.smul_pow, aevalAevalCEq (hu'.pow _)]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show j + 1 ≤ n by omega)
  have hf : ((j + 1 + k).factorial : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have heq : ((j + 1 + k).factorial : F)⁻¹ • (c⁻¹ ^ (j + 1) • η.aevalIdentityTrace (u ^ (j + 1))) =
      c ^ k • ((((j + 1 + k).factorial : F) * c ^ (j + 1 + k))⁻¹ • η.aevalIdentityTrace (u ^ (j + 1))) := by
    rw [smul_smul, smul_smul]
    congr 1
    rw [pow_add c (j + 1) k, inv_pow]
    field_simp
  rw [heq]
  refine aevalEval (η := η) ?_
  rw [map_smul]
  exact abcAndLogarithmicRadicalBound_2 (by rw [map_pow]; exact pow_le_one' hc _) (aevalMemAbcAndLogarithmicRadical (h j hj))

end Frame

end Arithmetic.CurveReduction
