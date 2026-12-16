import P.CanonicalClassInequality.LatticeChernInequality.Count
import P.CanonicalClassInequality.LatticeChernInequality.StatementEqProofType

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem closedPush : ContainsSpecialLinearCondition_12 := by
  intro hSLImpl containsSpecialLinearLog L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch hClosureMembership hPowIdentity_14 l P hl hE hfP
  have := hx.closed
  by_contra hn
  push Not at hn
  set H0 := isAlgClosedIsLocalRing K ({1, x} : Finset K) with hH0
  set subalgebraInProof_4 := ringHomBound K t + H0 with hE0
  obtain ⟨w, hwl, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := l) (by rintro rfl; simp at hl)
  have valuationInProof_86 : l = K ∙ w := (Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hwl) (by rw [finrank_span_singleton hw0, hl])).symm
  obtain ⟨M, hM⟩ := (hSLImpl L Ω K t x ht hx W G ⊥ w).1 hClosureMembership.span (by simpa using hw0)
  have hst := (hClosureMembership.step ⊥ w M hM).1
  rw [bot_sup_eq, hClosureMembership.bot.1, sub_zero, ← valuationInProof_86] at hst
  set a := B P P
  set b := B P subalgebraInProof_4
  set cc := B subalgebraInProof_4 subalgebraInProof_4
  set β := B (ringHomBound K t) subalgebraInProof_4
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * |b| + |cc|) / a + |β| / B (ringHomBound K t) P + 1)
  have i1Impl : 0 ≤ (2 * |b| + |cc|) / a := div_nonneg (by positivity) hn.le
  have i2Impl : 0 ≤ |β| / B (ringHomBound K t) P := div_nonneg (abs_nonneg _) hfP.le
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have charZeroSubEqZero : 2 * |b| + |cc| < m * a := by
    have : (2 * |b| + |cc|) / a < m := by linarith
    rwa [div_lt_iff₀ hn] at this
  have hmf : |β| < m * B (ringHomBound K t) P := by
    have : |β| / B (ringHomBound K t) P < m := by linarith
    rwa [div_lt_iff₀ hfP] at this
  have hm0 : (0 : ℝ) < m := by linarith
  have hmqImpl : (m : ℚ) ≠ 0 := by exact_mod_cast hm0.ne'
  have hmN : 0 < m := by exact_mod_cast hm0
  set q : ℚ := 1 / (m : ℚ) with hq
  have hqr : (q : ℝ) = 1 / m := by rw [hq]; push_cast; ring
  have realInProof_31 : ∀ X, B X (P - q • subalgebraInProof_4) = B X P - q * B X subalgebraInProof_4 := fun X => by
    simp only [map_sub, map_smul, Rat.smul_def]
  have hDepthIdentity : ∀ X, B (P - q • subalgebraInProof_4) X = B P X - q * B subalgebraInProof_4 X := fun X => by
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, Rat.smul_def]
  have logHeightInProof_11 : B (P - q • subalgebraInProof_4) (P - q • subalgebraInProof_4) = a - 2 * q * b + q ^ 2 * cc := by
    rw [hDepthIdentity, realInProof_31, realInProof_31, hB.symm subalgebraInProof_4 P]; ring
  have hfq : B (ringHomBound K t) (P - q • subalgebraInProof_4) = B (ringHomBound K t) P - q * β := realInProof_31 _
  have hq1Impl : (q : ℝ) * m = 1 := by rw [hqr]; field_simp
  have hq0Impl : (0 : ℝ) < q := by rw [hqr]; positivity
  have k1Impl : 0 < B (P - q • subalgebraInProof_4) (P - q • subalgebraInProof_4) := by
    rw [logHeightInProof_11]
    have e1 : -(2 * q * b) ≥ -(2 * q * |b|) := by nlinarith [le_abs_self b]
    have e2 : (q : ℝ) ^ 2 * cc ≥ -(q * |cc|) := by
      have h3 : (q : ℝ) ≤ 1 := by nlinarith
      have h4 : (q : ℝ) ^ 2 * cc ≥ (q : ℝ) ^ 2 * (-|cc|) :=
        mul_le_mul_of_nonneg_left (neg_abs_le cc) (by positivity)
      have h5 : (q : ℝ) ^ 2 * |cc| ≤ q * |cc| :=
        mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg cc)
      linarith
    have e3Impl : (q : ℝ) * (2 * |b| + |cc|) < 1 * a := by
      rw [← hq1Impl]; nlinarith
    nlinarith
  have k2Impl : 0 < B (ringHomBound K t) (P - q • subalgebraInProof_4) := by
    rw [hfq]
    have : (q : ℝ) * |β| < 1 * B (ringHomBound K t) P := by rw [← hq1Impl]; nlinarith
    nlinarith [le_abs_self β]
  have hP' := containsSpecialLinearLog L Ω K t x ht hx B hB _ k1Impl k2Impl
  have h1 : EffectiveFormImpl L Ω (c l - q • subalgebraInProof_4) := by
    have := effectiveForm_10 hE hP'
    rwa [show c l - P + (P - q • subalgebraInProof_4) = c l - q • subalgebraInProof_4 by abel] at this
  have h2 : EffectiveFormImpl L Ω ((m : ℚ) • c l - subalgebraInProof_4) := by
    have := effectiveForm_7 (q := (m : ℚ)) (by positivity) h1
    rwa [smul_sub, smul_smul, hq, mul_one_div_cancel hmqImpl, one_smul] at this
  have hlinImpl : ProjectiveVarietiesCondition_3 L Ω ((m : ℚ) • (M - D) - subalgebraInProof_4) ((m : ℚ) • c l - subalgebraInProof_4) := by
    obtain ⟨s0, hs0, h0⟩ := hst.symm
    exact ProjectiveVarietiesCondition_3.intermediateFieldGt ⟨s0 ^ m, pow_ne_zero _ hs0, fun V hV => by rw [powIdentity_25, powIdentity_25, h0 V hV, mul_pow, map_pow]⟩
      ProjectiveVarietiesCondition_3.rfl
  obtain ⟨s, hs0, hValuationEqOne_4⟩ := valuationBound_29.mp (hlinImpl.effectiveForm_2 h2)
  refine hPowIdentity_14 w hw0 m hmN s hs0 fun V hV => ?_
  obtain ⟨u, hu⟩ := appIdentity_2 D V
  have hu' := gEqZero.mp hu
  have hu0 := uNeZero hu
  obtain ⟨g, hg0, hg⟩ := uNeValuation M V
  obtain ⟨τ, inlInProof_57, hτ⟩ := uNeValuation (ringHomBound K t) V
  obtain ⟨ξ, hValueNeZero_17, hξ⟩ := uNeValuation H0 V
  have hAddSubCancelRightIdentity : V.valuation τ ≠ 0 := by simpa using inlInProof_57
  have hValuationIdentity_32 : V.valuation ξ ≠ 0 := by simpa using hValueNeZero_17
  have hValuationIdentity_4 : V.valuation g ≠ 0 := by simpa using hg0
  have hvu : V.valuation u ≠ 0 := by simpa using hu0
  have hk : V.valuation (s * (u / g) ^ m) * (V.valuation τ * V.valuation ξ) ≤ 1 := by
    have hs := hValuationEqOne_4 V hV
    rw [subIdentity_14, powIdentity_25, subIdentity_14, hE0, addBound_14, ← hg, ← hu', ← hτ, ← hξ] at hs
    rw [map_mul, map_pow, map_div₀]
    calc V.valuation s * (V.valuation u / V.valuation g) ^ m * (V.valuation τ * V.valuation ξ)
        ≤ (V.valuation g / V.valuation u) ^ m / (V.valuation τ * V.valuation ξ) *
            (V.valuation u / V.valuation g) ^ m * (V.valuation τ * V.valuation ξ) :=
          mul_le_mul_left (mul_le_mul_left hs _) _
      _ = 1 := by
        rw [div_pow, div_pow]
        simp only [div_eq_mul_inv]
        rw [show V.valuation g ^ m * (V.valuation u ^ m)⁻¹ * (V.valuation τ * V.valuation ξ)⁻¹ *
            (V.valuation u ^ m * (V.valuation g ^ m)⁻¹) * (V.valuation τ * V.valuation ξ) =
            (V.valuation g ^ m * (V.valuation g ^ m)⁻¹) * (V.valuation u ^ m * (V.valuation u ^ m)⁻¹) *
            ((V.valuation τ * V.valuation ξ) * (V.valuation τ * V.valuation ξ)⁻¹) by ac_rfl]
        rw [mul_inv_cancel₀ (pow_ne_zero _ hValuationIdentity_4), mul_inv_cancel₀ (pow_ne_zero _ hvu),
          mul_inv_cancel₀ (mul_ne_zero hAddSubCancelRightIdentity hValuationIdentity_32), one_mul, one_mul]
  have hτ1 : 1 ≤ V.valuation τ := by rw [hτ, maxDistinct_2]; exact le_max_left _ _
  have hValuationEqLeMaxRight : V.valuation (algebraMap Ω K t) ≤ V.valuation τ := by rw [hτ, maxDistinct_2]; exact le_max_right _ _
  have hValueEqZero_25 : 1 ≤ V.valuation ξ := by rw [hξ, hH0, maxIdentity_8]; exact le_max_left _ _
  have hCharPIdentity : V.valuation x ≤ V.valuation ξ := by
    rw [hξ, hH0, maxIdentity_8]
    simpa using le_max_right (1 : V.ValueGroup) (V.valuation x)
  set y := s * (u / g) ^ m
  refine ⟨u / g, u, div_ne_zero hu0 hg0, hu, ?_, ?_, ?_, ?_⟩
  · rw [div_div_cancel₀ hu0, iffHBoundToAddSubgroup]
    obtain ⟨z, hz, hz'⟩ := (hM.2 V hV g).mpr hg.le
    rw [Submodule.mem_bot] at hz
    simpa [hz] using hz'
  · rw [← V.valuation_le_one_iff]
    refine le_trans ?_ hk
    exact le_mul_of_one_le_right' (one_le_mul hτ1 hValueEqZero_25)
  · rw [← V.valuation_le_one_iff, map_mul]
    refine le_trans ?_ hk
    exact mul_le_mul_right (hValuationEqLeMaxRight.trans (le_mul_of_one_le_right' hValueEqZero_25)) _
  · rw [← V.valuation_le_one_iff, map_mul]
    refine le_trans ?_ hk
    exact mul_le_mul_right (hCharPIdentity.trans (le_mul_of_one_le_left' hτ1)) _

end Arithmetic.Parshin.LatticeChernInequality
