import P.CanonicalClassInequality.NodeLengthInequality.ArithmeticFixedDegreeCondition
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical

namespace GeneralPositionAlgebraMapCondition

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω}

theorem valuationBound_97 {b : Valuation Ω ℝ≥0} {V : ValuationSubring K} (hb : ValuationConditionConjCondition b V) {a a' : Ω}
    (ha' : a' ≠ 0) (h : b a ≤ b a') :
    V.valuation (algebraMap Ω K a) ≤ V.valuation (algebraMap Ω K a') := by
  rw [comapIffValuation_5 V (by simpa using ha'), ← map_div₀]
  exact hb _ (by rw [map_div₀]; exact div_le_one_of_le₀ h (by simp))

theorem maxDistinct_2 [IsAlgClosed K] {b : Valuation Ω ℝ≥0} {V : ValuationSubring K} (hb : ValuationConditionConjCondition b V) :
    ∃ τ : Ω, τ ≠ 0 ∧ b τ = max 1 (b t) ∧ LatticeChernInequality.logHeightLeFinrank_2 (ringHomBound K t) V = V.valuation (algebraMap Ω K τ) := by
  have hs : (![1, algebraMap Ω K t] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have e : LatticeChernInequality.logHeightLeFinrank_2 (ringHomBound K t) V = max (V.valuation 1) (V.valuation (algebraMap Ω K t)) := by
    rw [ringHomBound, LatticeChernInequality.idealInclusionEqUniv hs]
    simp [Fin.univ_succ]
  by_cases ht : b t ≤ 1
  · refine ⟨1, one_ne_zero, by simp [ht], ?_⟩
    rw [e, max_eq_left]
    · simp
    · have h1 := valuationBound_97 (K := K) hb one_ne_zero (a := t) (by simpa using ht)
      rwa [map_one] at h1
  · have ht0Impl : t ≠ 0 := by rintro rfl; simp at ht
    refine ⟨t, ht0Impl, (max_eq_right (not_le.1 ht).le).symm, ?_⟩
    rw [e, max_eq_right]
    have h1 := valuationBound_97          (K := K) hb ht0Impl (a := 1) (by simpa using (not_le.1 ht).le)
    rwa [map_one] at h1

theorem powBoundInProof_951 {A C T : ℝ≥0} (hA : 0 < A) (hC : 0 < C) (hT : 1 ≤ T) (n p₁ p₂ : ℕ) (q : ℝ)
    (hq : (n : ℝ) * q = p₁ - p₂) (h : 0 ≤ -logLeNatAbs C + q * logLeNatAbs T + logLeNatAbs A) : A ^ n * T ^ p₁ ≤ C ^ n * T ^ p₂ := by
  have hT0Impl : 0 < T := zero_lt_one.trans_le hT
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  simp only [logLeNatAbs] at h
  have e : (n : ℝ) * (q * Real.log T) = (p₁ - p₂) * Real.log T := by rw [← mul_assoc, hq]
  have hn : (0 : ℝ) ≤ n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h hn]

theorem effectiveForm_20 (prodEqZero : UnderRingsCentreRedData) (hL : ElimInrCondition L t) [IsAlgClosed K] : EffectiveFormImpl L Ω (ringHomBound K t) := by
  refine LatticeChernInequality.valuationBound_29.2 ⟨1, one_ne_zero, fun V hV => ?_⟩
  obtain ⟨b, hb⟩ := ((prodEqZero.under L Ω t hL K V).1).1 hV
  obtain ⟨τ, inlInProof_57, hτ, hf⟩ := maxDistinct_2 (t := t) hb
  have h1 := valuationBound_97 (K := K) hb inlInProof_57 (a := 1) (by rw [hτ, map_one]; exact le_max_left _ _)
  rwa [map_one, ← hf] at h1

theorem effectiveForm_13 (k : SchemeBranchSmoothCurveIntegralData) (prodEqZero : UnderRingsCentreRedData) (hL : ElimInrCondition L t) [IsAlgClosed K] (N : IsPrimeTrdegCondition K) (c : FieldPointAbsoluteValueStrictData L t → Ω)
    (hc : ∀ b, c b ≠ 0) (hs : SubmoduleColIdentityCondition fun b => -logLeNatAbs (b.1 (c b)))
    (hN : ∀ b V, ValuationConditionConjCondition b.1 V → ∀ u, GeneralPositionImpl N V u → algebraMap Ω K (c b) / u ∈ V) (q : ℚ)
    (hq : (q : ℝ) < eNNRealLeBall fun b : FieldPointAbsoluteValueStrictData L t => -logLeNatAbs (b.1 (c b))) : EffectiveFormImpl L Ω (N - q • ringHomBound K t) := by
  obtain ⟨hT, hTm, -⟩ := prodEqZero.redInProof_3 L Ω t hL
  have aevalEqZero := k.meanInProof hL
  have hPowEqLeTrans_14 : SubmoduleColIdentityCondition fun b : FieldPointAbsoluteValueStrictData L t => (q : ℝ) * logLeNatAbs (max 1 (b.1 t)) :=
    SubmoduleColIdentityCondition.map₂ aevalEqZero.both (fun y _ => (q : ℝ) * y) (by simp) hT hT
  have hψ : SubmoduleColIdentityCondition fun b : FieldPointAbsoluteValueStrictData L t => -logLeNatAbs (b.1 (c b)) + (q : ℝ) * logLeNatAbs (max 1 (b.1 t)) :=
    SubmoduleColIdentityCondition.map₂ aevalEqZero.both (· + ·) (by simp) hs hPowEqLeTrans_14
  have hm : eNNRealLeBall (fun b : FieldPointAbsoluteValueStrictData L t => -logLeNatAbs (b.1 (c b)) + (q : ℝ) * logLeNatAbs (max 1 (b.1 t))) =
      (eNNRealLeBall fun b : FieldPointAbsoluteValueStrictData L t => -logLeNatAbs (b.1 (c b))) - q := by
    have h1 : eNNRealLeBall (fun b : FieldPointAbsoluteValueStrictData L t => -logLeNatAbs (b.1 (c b)) + (q : ℝ) * logLeNatAbs (max 1 (b.1 t))) =
        (eNNRealLeBall fun b : FieldPointAbsoluteValueStrictData L t => -logLeNatAbs (b.1 (c b))) + eNNRealLeBall fun b : FieldPointAbsoluteValueStrictData L t => (q : ℝ) * logLeNatAbs (max 1 (b.1 t)) :=
      aevalEqZero.vInProof.add _ _ hs hPowEqLeTrans_14
    have h2 : (eNNRealLeBall fun b : FieldPointAbsoluteValueStrictData L t => (q : ℝ) * logLeNatAbs (max 1 (b.1 t))) =
        (q : ℝ) * eNNRealLeBall fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (max 1 (b.1 t)) :=
      aevalEqZero.vInProof.smul (q : ℝ) _ hT
    rw [h1, h2, hTm]
    ring
  obtain ⟨a, ha0, ha⟩ := prodEqZero.bijectiveKer L Ω t hL _ hψ (by rw [hm]; linarith)
  refine LatticeChernInequality.valuationBound_29.2 ⟨algebraMap Ω K a, by simpa using ha0, fun V hV => ?_⟩
  obtain ⟨b, hb⟩ := ((prodEqZero.under L Ω t hL K V).1).1 hV
  have hnq : (q.den : ℚ) * q = (q.num.toNat : ℚ) - ((-q.num).toNat : ℚ) := by
    rw [mul_comm, Rat.mul_den_eq_num]
    exact_mod_cast (Int.toNat_sub_toNat_neg q.num).symm
  have hD : (q.den : ℚ) • (N - q • ringHomBound K t) + (q.num.toNat : ℚ) • ringHomBound K t =
      (q.den : ℚ) • N + ((-q.num).toNat : ℚ) • ringHomBound K t := by
    rw [smul_sub, smul_smul, hnq, sub_smul]
    abel
  have heightLeFinrank := congrArg (fun D => LatticeChernInequality.logHeightLeFinrank_2 D V) hD
  simp only [LatticeChernInequality.addBound_14, LatticeChernInequality.powIdentity_25] at heightLeFinrank
  obtain ⟨τ, inlInProof_57, hτ, hf⟩ := maxDistinct_2 (t := t) hb
  obtain ⟨u, hu0, hu⟩ := LatticeChernInequality.uNeValuation N V
  have hcu : V.valuation (algebraMap Ω K (c b)) ≤ LatticeChernInequality.logHeightLeFinrank_2 N V := by
    rw [← hu, comapIffValuation_5 V hu0]
    exact hN b V hb u (LatticeChernInequality.gEqZero.2 hu)
  have hRealEqTrue : b.1 a ^ q.den * max 1 (b.1 t) ^ q.num.toNat ≤ b.1 (c b) ^ q.den * max 1 (b.1 t) ^ (-q.num).toNat :=
    powBoundInProof_951 (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ha0)) (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hc b)))
      (le_max_left _ _) _ _ _ (q : ℝ) (by exact_mod_cast hnq) (by have := ha b; linarith)
  have hvImpl := valuationBound_97 (K := K) hb (a := a ^ q.den * τ ^ q.num.toNat) (a' := c b ^ q.den * τ ^ (-q.num).toNat)
    (by simp [hc b, inlInProof_57]) (by simpa only [map_mul, map_pow, hτ] using hRealEqTrue)
  simp only [map_mul, map_pow, ← hf] at hvImpl
  have hle : V.valuation (algebraMap Ω K a) ^ q.den * LatticeChernInequality.logHeightLeFinrank_2 (ringHomBound K t) V ^ q.num.toNat ≤
      LatticeChernInequality.logHeightLeFinrank_2 (N - q • ringHomBound K t) V ^ q.den * LatticeChernInequality.logHeightLeFinrank_2 (ringHomBound K t) V ^ q.num.toNat := by
    rw [heightLeFinrank]
    exact hvImpl.trans (mul_le_mul_left (pow_le_pow_left' hcu _) _)
  rw [← LatticeChernInequality.powIff_8 q.den_nz]
  have hX := pow_ne_zero q.num.toNat (LatticeChernInequality.valueNeZero_25 (ringHomBound K t) V)
  simpa [mul_assoc, mul_inv_cancel₀ hX] using mul_le_mul_left hle (LatticeChernInequality.logHeightLeFinrank_2 (ringHomBound K t) V ^ q.num.toNat)⁻¹

end GeneralPositionAlgebraMapCondition

theorem closedEffectiveForm : ArithmeticConditionCondition_54 := by
  intro k prodEqZero _ L Ω K _ _ _ _ _ t x hL hK B H N c hH hc hs hN
  have := hK.closed
  have hf : 0 ≤ B H (ringHomBound K t) := hH _ (GeneralPositionAlgebraMapCondition.effectiveForm_20 prodEqZero hL)
  have key : ∀ q : ℚ, (q : ℝ) < (eNNRealLeBall fun b : FieldPointAbsoluteValueStrictData L t => -logLeNatAbs (b.1 (c b))) → (q : ℝ) * B H (ringHomBound K t) ≤ B H N := by
    intro q hq
    have := hH _ (GeneralPositionAlgebraMapCondition.effectiveForm_13 k prodEqZero hL N c hc hs hN q hq)
    rwa [map_sub, map_smul, Rat.smul_def, sub_nonneg] at this
  by_contra hlt'
  have hlt := lt_of_not_ge hlt'
  rcases hf.eq_or_lt with h0 | hpos
  · obtain ⟨q, hq⟩ := exists_rat_lt (eNNRealLeBall fun b : FieldPointAbsoluteValueStrictData L t => -logLeNatAbs (b.1 (c b)))
    have := key q hq
    rw [← h0] at this hlt
    simp only [mul_zero] at this hlt
    linarith
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn ((div_lt_iff₀ hpos).2 hlt)
    have := key q h2
    rw [div_lt_iff₀ hpos] at h1
    linarith

end Arithmetic.Parshin.CanonicalClassInequality
