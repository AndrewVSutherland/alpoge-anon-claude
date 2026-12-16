module

public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.RationalPointProperty.Chart
public import P.ResidueBoxProfiles.RationalPointProperty.SubmoduleValuationSubring
public import P.ResidueGeometry.UnipotentAveraging.RankFuncCarrier
public import P.Framework.PrimePowerFiltrations.EquivariantRules.Subgroup
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
public import P.GaloisPrimeEstimates.ScaleParameters.DistHS

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.BoxNeZeroTheory

theorem logLeMul_30 {t S : ℝ} (ht : 10 ^ 9 ≤ t) (hS : t ^ 8 ≤ S) :
    t ^ 7 * Real.log S ≤ 2 * S := by
  have ht0Impl : 0 < t := by linarith
  have hExpIdentity_15 : 0 < t ^ 8 := by positivity
  have hS0 : 0 < S := lt_of_lt_of_le hExpIdentity_15 hS
  have hsq : 16 ≤ Real.sqrt t := by
    rw [Real.le_sqrt (by norm_num) ht0Impl.le]; linarith
  have logInProof_155 : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hLogIdentity_19 : Real.log t = 2 * Real.log (Real.sqrt t) := by
    rw [Real.log_sqrt ht0Impl.le]; ring
  have hst : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0Impl.le
  have h8Impl : 8 * Real.log t ≤ t := by nlinarith
  have hsplit : Real.log S = Real.log (S / t ^ 8) + 8 * Real.log t := by
    rw [Real.log_div hS0.ne' hExpIdentity_15.ne', Real.log_pow]; push_cast; ring
  have hq : Real.log (S / t ^ 8) ≤ S / t ^ 8 := by
    have := Real.log_le_sub_one_of_pos (div_pos hS0 hExpIdentity_15); linarith
  have h1 : t ^ 7 * (S / t ^ 8) ≤ S := by
    have e : t ^ 7 * (S / t ^ 8) = S / t := by field_simp
    rw [e]; exact div_le_self hS0.le (by linarith)
  have h2 : t ^ 7 * (8 * Real.log t) ≤ t ^ 8 := by
    have e : t ^ 8 = t ^ 7 * t := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left h8Impl (by positivity)
  have h3 := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ t ^ 7)
  rw [hsplit, mul_add]
  linarith

theorem addLePow_197 {a ρ rr R D' o mvPolynomialIdeal_2 S₁ δ L P s σ W t : ℝ} (ha : 0 ≤ a) (hρ : ρ = a + 2 * rr)
    (hrrImpl : 1 ≤ rr) (hR : 0 ≤ R) (hD' : 0 ≤ D') (ho : 0 ≤ o) (hSR : 0 ≤ mvPolynomialIdeal_2)
    (hValueNonneg : 0 ≤ δ) (hδ1 : δ ≤ 1) (hL : 1 ≤ L) (hP0 : 0 ≤ P) (hK : S₁ * P ≤ 2 * mvPolynomialIdeal_2) (hs : 1 ≤ s)
    (algebraMapInProof_146 : 0 ≤ σ) (hσ : σ ≤ s * (a + 1)) (ht : 0 ≤ t)
    (hmainImpl : 10 ^ 12 * ρ * (R + 1 + s * L) * (a + 1) ≤ S₁) (hDD : ρ * (a + 1) ^ 2 * D' ≤ mvPolynomialIdeal_2 / 10 ^ 10)
    (hW : W ≤ a + 1) :
    (a + 1) * (R + 1) ≤ S₁ ∧ (a + 1) * D' + (a + 1) * P ≤ mvPolynomialIdeal_2 ∧ ρ ≤ S₁ ∧
    W * D' + (a + 1) * P ≤ mvPolynomialIdeal_2 / 10 ^ 9 ∧
    ρ * ((a + 1) * (R + δ)) + δ ≤ 2 * (ρ * (R + 1 + s * L) * (a + 1)) ∧
    ρ * (W * D' + (a + 1) * P) + P ≤ mvPolynomialIdeal_2 / 10 ^ 10 + 4 * mvPolynomialIdeal_2 / 10 ^ 12 ∧ σ ≤ S₁ ∧
    2 * (ρ * (R + 1 + s * L) * (a + 1)) + 20 * (ρ + 1) * σ * (3 * L) + a + 2 ≤
      123 * (ρ * (R + 1 + s * L) * (a + 1)) ∧
    123 * (ρ * (R + 1 + s * L) * (a + 1)) ≤ S₁ ∧
    mvPolynomialIdeal_2 / 10 ^ 10 + 4 * mvPolynomialIdeal_2 / 10 ^ 12 + (a + 2) * P ≤ mvPolynomialIdeal_2 / 10 ^ 9 ∧ ρ⁻¹ ≤ S₁ ∧
    ρ⁻¹ * (123 * (ρ * (R + 1 + s * L) * (a + 1))) + δ ≤ 10 ^ 12 * (R + 1 + s * L) * (a + 1) ∧
    ρ⁻¹ * (mvPolynomialIdeal_2 / 10 ^ 10 + 4 * mvPolynomialIdeal_2 / 10 ^ 12 + (a + 2) * P) + P ≤ mvPolynomialIdeal_2 / 10 ^ 8 ∧
    ρ⁻¹ * (ρ * (t * o + δ) + δ + (2 * ρ + a + 3) * δ) + δ ≤ 10 ^ 12 * (t * o + δ) := by
  have hsL : 1 ≤ s * L := by nlinarith
  have hB1 : 1 ≤ R + 1 + s * L := by linarith
  have ha1Impl : 1 ≤ a + 1 := by linarith
  have algebraMapInProof_151 : 2 ≤ ρ := by linarith
  have hTsupportEqBallSubsetBall : a + 2 ≤ ρ := by linarith
  have kInProof : 0 < ρ := by linarith
  have hMulEqMulNonneg_69 : 0 ≤ ρ * a := mul_nonneg kInProof.le ha
  have hV1 : 2 ≤ ρ * (a + 1) := by linarith
  have pB : 0 ≤ ρ * (a + 1) * (R + 1 + s * L - 1) := mul_nonneg (by linarith) (by linarith)
  have hVU : ρ * (a + 1) ≤ ρ * (R + 1 + s * L) * (a + 1) := by linarith
  have hadmissible : ρ * (a + 1) ≤ S₁ / 10 ^ 12 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have hAddBound_24 : ρ * (a + 1) * P ≤ 2 * mvPolynomialIdeal_2 / 10 ^ 12 := by
    have h1 := mul_le_mul_of_nonneg_right hadmissible hP0
    have h2 : S₁ / 10 ^ 12 * P = S₁ * P / 10 ^ 12 := by ring
    have h3 : S₁ * P / 10 ^ 12 ≤ 2 * mvPolynomialIdeal_2 / 10 ^ 12 := div_le_div_of_nonneg_right hK (by norm_num)
    linarith
  have hMulEqMulNonneg_73 : 0 ≤ a * P := mul_nonneg ha hP0
  have hAsIdealIffValuation : (a + 1) * P ≤ ρ * (a + 1) * P := by
    have := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ ρ - 1) (by linarith : (0:ℝ) ≤ a + 1)) hP0
    linarith
  have hPowBound_85 : (a + 1) * D' ≤ ρ * (a + 1) ^ 2 * D' := by
    have := mul_nonneg (by linarith : (0:ℝ) ≤ ρ * (a + 1) - 1) (mul_nonneg (by linarith : (0:ℝ) ≤ a + 1) hD')
    linarith
  have hWD : W * D' ≤ (a + 1) * D' := mul_le_mul_of_nonneg_right hW hD'
  have hc1 : (a + 1) * (R + 1) ≤ ρ * (R + 1 + s * L) * (a + 1) := by
    have p1 := mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ a + 1) (by linarith : (0:ℝ) ≤ ρ - 1))
      (by linarith : (0:ℝ) ≤ R + 1 + s * L)
    have p2 := mul_nonneg (by linarith : (0:ℝ) ≤ a + 1) (by linarith : (0:ℝ) ≤ s * L)
    linarith
  have sizedInProof_31 : σ ≤ s * L * (a + 1) := by
    have := mul_le_mul_of_nonneg_left hL (by nlinarith : (0:ℝ) ≤ s * (a + 1)); linarith
  have hMatrixZModEqAdd : σ * L ≤ (R + 1 + s * L) * (a + 1) := by
    have h1 := mul_le_mul_of_nonneg_right hσ (by linarith : (0:ℝ) ≤ L)
    have h2 := mul_le_mul_of_nonneg_right (by linarith : s * L ≤ R + 1 + s * L) (by linarith : (0:ℝ) ≤ a + 1)
    linarith
  have hOneLePow : 1 ≤ (R + 1 + s * L) * (a + 1) := one_le_mul_of_one_le_of_one_le hB1 ha1Impl
  have hPowLeMul_2 : σ ≤ ρ * (R + 1 + s * L) * (a + 1) := by
    have := mul_le_mul_of_nonneg_right (by linarith : s * L ≤ R + 1 + s * L) (by linarith : (0:ℝ) ≤ a + 1)
    have p := mul_nonneg (by linarith : (0:ℝ) ≤ ρ - 1)
      (mul_nonneg (by linarith : (0:ℝ) ≤ R + 1 + s * L) (by linarith : (0:ℝ) ≤ a + 1))
    linarith
  have hE : 20 * (ρ + 1) * σ * (3 * L) ≤ 120 * (ρ * (R + 1 + s * L) * (a + 1)) := by
    have h1 := mul_le_mul_of_nonneg_left hMatrixZModEqAdd (by linarith : (0:ℝ) ≤ 60 * (ρ + 1))
    have h2 := mul_le_mul_of_nonneg_right (by linarith : ρ + 1 ≤ 2 * ρ)
      (mul_nonneg (by linarith : (0:ℝ) ≤ R + 1 + s * L) (by linarith : (0:ℝ) ≤ a + 1))
    linarith
  have hIsLocalizationEqMvPolynomial : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hInvNonnegIdentity_8 : 0 ≤ ρ⁻¹ := inv_nonneg.2 kInProof.le
  have hAddEqBy_162 : (a + 2) * P ≤ ρ * (a + 1) * P := by
    have := mul_nonneg (by linarith : (0:ℝ) ≤ ρ * (a + 1) - (a + 2)) hP0; linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_, by linarith, by linarith,
    by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (by linarith : R + δ ≤ R + 1) (by linarith : (0:ℝ) ≤ ρ * (a + 1))
    have h2 := mul_nonneg (by linarith : (0:ℝ) ≤ ρ * (a + 1)) (by linarith : (0:ℝ) ≤ s * L)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left 
      (by linarith : W * D' + (a + 1) * P ≤ (a + 1) * D' + (a + 1) * P) kInProof.le
    have h2 := mul_nonneg (mul_nonneg kInProof.le (by linarith : (0:ℝ) ≤ a + 1)) (mul_nonneg ha hD')
    linarith
  · have e : ρ⁻¹ * (123 * (ρ * (R + 1 + s * L) * (a + 1))) = 123 * ((R + 1 + s * L) * (a + 1)) := by
      field_simp
    rw [e]; linarith
  · have h1 : ρ⁻¹ * (mvPolynomialIdeal_2 / 10 ^ 10 + 4 * mvPolynomialIdeal_2 / 10 ^ 12 + (a + 2) * P) ≤
        mvPolynomialIdeal_2 / 10 ^ 10 + 4 * mvPolynomialIdeal_2 / 10 ^ 12 + (a + 2) * P :=
      mul_le_of_le_one_left (by positivity) hIsLocalizationEqMvPolynomial
    linarith
  · have h1 : ρ⁻¹ * (ρ * (t * o + δ) + δ + (2 * ρ + a + 3) * δ) ≤ t * o + 8 * δ := by
      rw [inv_mul_le_iff₀ kInProof]
      have := mul_le_mul_of_nonneg_right (by linarith : a + 4 ≤ 5 * ρ) hValueNonneg
      linarith
    have := mul_nonneg ht ho
    linarith

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

theorem rationalPointSetoid_2 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ]
    {h η β : ℝ} {r : ℕ} {k₀ : ℤ} {q q' : ℕ} [NeZero q] [NeZero q']
    (y : FamImpl w (BoxShearEstimates.Box fun _ : Φ × Fin (r + 1) => q)) {R D o mvPolynomialIdeal_2 S₁ realInProof_39 z : ℝ}
    (hN : PowBoundAddBoundLamSqLeData h η β r k₀) (hr : FamilyOperations.ElimBoundHRData mvPolynomialIdeal_2 S₁ realInProof_39) (hy : RationalPointInProof y R D o) (hq : Real.log q ≤ z)
    (hz : 1 ≤ z)
    (hS : 10 ^ 12 * artinLSeriesCutOutInWeight_2 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) *
      (artinLSeriesCutOutInWeight β r + 1) ≤ S₁)
    (hD : artinLSeriesCutOutInWeight_2 β r * (artinLSeriesCutOutInWeight β r + 1) ^ 2 * D ≤ mvPolynomialIdeal_2 / 10 ^ 10) (i : Fin 3) :
    RationalPointInProof (setoidInProof (β := β) (some (onePointZMod_3 i)) q' (valuationSubringInProof_9 (β := β) y))
      (10 ^ 12 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (artinLSeriesCutOutInWeight β r + 1))
      (mvPolynomialIdeal_2 / 10 ^ 8) (10 ^ 12 * (Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * o + realInProof_39)) := by
  obtain ⟨X₀, -, -, hValuationIdentity_3, -⟩ := finsuppIdentity (BoxShearEstimates.Box fun _ : Φ × Fin (r + 1) => q) ∅
  obtain ⟨y₀, hy₀, hd₀⟩ := hy X₀ hValuationIdentity_3
  have hR0Impl : 0 ≤ R := MatrixTranslateIsSymmPhaseCases.IsRat.rNonneg hy₀
  have hONonneg_2 : 0 ≤ o := dist_nonneg.trans hd₀
  have hUnfoldIdentity_10 : (artinLSeriesCutOutInWeight_2 β r : ℝ) = artinLSeriesCutOutInWeight β r + 2 * r := by unfold artinLSeriesCutOutInWeight_2; push_cast; ring
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.hOneLeR
  have ha0 : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r := Nat.cast_nonneg _
  have hS₁ := hr.hPowBound_6
  have hMulNonnegIdentity : 0 < S₁ := by linarith
  have hSR : (100 : ℝ) ≤ mvPolynomialIdeal_2 := hr.hPowLeS
  have hL : 1 ≤ Real.log S₁ := by
    rw [Real.le_log_iff_exp_le hMulNonnegIdentity]; have := Real.exp_one_lt_d9; linarith
  have hLogEqLogNonneg_82 : 0 ≤ Real.log mvPolynomialIdeal_2 := Real.log_nonneg (by linarith)
  have hP0 : 0 ≤ S₁ ^ 6 * Real.log mvPolynomialIdeal_2 := by positivity
  have hK : S₁ * (S₁ ^ 6 * Real.log mvPolynomialIdeal_2) ≤ 2 * mvPolynomialIdeal_2 := by
    have := logLeMul_30 hS₁ hr.hPowLeS_2
    linarith [show S₁ * (S₁ ^ 6 * Real.log mvPolynomialIdeal_2) = S₁ ^ 7 * Real.log mvPolynomialIdeal_2 by ring]
  have hδ1 := hr.hOneBound
  have hValueNonneg : 0 < realInProof_39 := lt_of_lt_of_le (by positivity) hr.hLe_9
  have hM1 : (1 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := by exact_mod_cast Fintype.card_pos
  have cardInProof_128 : 1 ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z := by nlinarith
  have hs : 1 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) := Real.one_le_sqrt.2 cardInProof_128
  have hcard : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) * z =
      (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) := by
    simp only [SubringOrderExponentTestData, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hσ1 : 1 ≤ Real.sqrt ((Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) * z) := by
    rw [Real.one_le_sqrt, hcard]; nlinarith
  have hσ : Real.sqrt ((Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) * z) ≤
      Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) := by
    have e : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) =
        Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) ^ 2) := by
      rw [Real.sqrt_mul' _ (sq_nonneg ((artinLSeriesCutOutInWeight β r : ℝ) + 1)), Real.sqrt_sq (by linarith)]
    rw [e, hcard]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by nlinarith) (by linarith))
  have hW : ∑ l, (artinLSeriesCutOutInWeight_4 β r l : ℝ) ≤ (artinLSeriesCutOutInWeight β r : ℝ) + 1 := by
    have h1 : ∀ l ∈ (Finset.univ : Finset (Fin (artinLSeriesCutOutInWeight β r + 1))), (artinLSeriesCutOutInWeight_4 β r l : ℝ) ≤ 1 := by
      intro l _
      unfold artinLSeriesCutOutInWeight_4
      rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
      refine div_le_one_of_le₀ (Nat.cast_le.2 ?_) (Nat.cast_nonneg _)
      unfold artinLSeriesCutOutInWeight_2; omega
    have := Finset.sum_le_card_nsmul _ _ _ h1
    simpa [Finset.card_univ, Fintype.card_fin] using this
  have hy' : RationalPointInProof y R (max D 0) o := rationalPoint hy le_rfl (le_max_left _ _) le_rfl
  have hValueNonneg_52 : 0 ≤ max D 0 := le_max_right _ _
  have hDD : (artinLSeriesCutOutInWeight_2 β r : ℝ) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) ^ 2 * max D 0 ≤ mvPolynomialIdeal_2 / 10 ^ 10 := by
    rcases le_total D 0 with hD0 | hD0
    · rw [max_eq_right hD0]; simp; positivity
    · rw [max_eq_left hD0]; exact hD
  obtain ⟨c1, c2, c3Impl, ofNatCond_2, dvdRflAlg, dvdRflMk, htFinrankBound, mkHu, valuePosOneNeZero, arithmeticConstantTuple_3, hAddCommIdentity, f1, f2, f3Impl⟩ :=
    addLePow_197 (W := ∑ l, (artinLSeriesCutOutInWeight_4 β r l : ℝ)) (t := Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1)) ha0 hUnfoldIdentity_10 hr1 hR0Impl hValueNonneg_52
      hONonneg_2 (by linarith) hValueNonneg.le hδ1 hL hP0 hK hs (Real.sqrt_nonneg _) hσ (Real.sqrt_nonneg _) hS hDD hW
  have hPowEqRpowPosOfPos := mul_le_mul_of_nonneg_left (by linarith : R + realInProof_39 ≤ R + 1)
    (by linarith : (0 : ℝ) ≤ (artinLSeriesCutOutInWeight β r : ℝ) + 1)
  have h1 := CoeUnionCoeImageTheory.rationalPointValuationSubring (β := β) hr (by linarith [c1]) (by linarith [c2]) hy'
  have h2 := rationalPointSmul hr (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) (by rw [NNReal.coe_natCast]; exact c3Impl) (by linarith [c1])
    (by linarith [ofNatCond_2]) h1
  rw [NNReal.coe_natCast] at h2
  have h2InProof_4 := rationalPoint (R' := 2 * ((artinLSeriesCutOutInWeight_2 β r : ℝ) * (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * Real.log S₁) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1)))
    (D' := mvPolynomialIdeal_2 / 10 ^ 10 + 4 * mvPolynomialIdeal_2 / 10 ^ 12) h2 (by linarith [dvdRflAlg])
    (by linarith [dvdRflMk]) le_rfl
  have e2 : (((2 * r : ℝ≥0)) : ℝ) = 2 * (r : ℝ) := by push_cast; ring
  have hH : Real.log (∏ _α : SubringOrderExponentTestData Φ β r, (q : ℝ)) ≤ (Real.sqrt ((Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) * z)) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)
  have algebraMapInProof_146 : 0 < Real.sqrt ((Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) * z) := by linarith
  have hlg : 1 + Real.log (Real.sqrt ((Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) * z) / realInProof_39) ≤ 3 * Real.log S₁ := by
    rw [Real.log_div algebraMapInProof_146.ne' hValueNonneg.ne']
    have h1 : Real.log (Real.sqrt ((Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) * z)) ≤ Real.log S₁ := Real.log_le_log algebraMapInProof_146 htFinrankBound
    have h2 : Real.log (1 / S₁) ≤ Real.log realInProof_39 := Real.log_le_log (by positivity) hr.hLe_9
    rw [one_div, Real.log_inv] at h2
    linarith
  have hm := mul_le_mul_of_nonneg_left hlg
    (by positivity : (0 : ℝ) ≤ 20 * ((artinLSeriesCutOutInWeight_2 β r : ℝ) + 1) * Real.sqrt ((Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) * z))
  have h3 := ShiftedCoefficientFamilies.logLeSqrt (q := fun _ : SubringOrderExponentTestData Φ β r => q) (q' := fun _ : SubringOrderExponentTestData Φ β r => q') hr
    (some (onePointZMod_3 i)) (2 * r : ℝ≥0) (by rw [e2, ← hUnfoldIdentity_10]; exact c3Impl) hσ1 htFinrankBound hH
    (by rw [e2, ← hUnfoldIdentity_10]; linarith [mkHu, valuePosOneNeZero]) (by linarith [arithmeticConstantTuple_3]) h2InProof_4
  rw [e2, ← hUnfoldIdentity_10] at h3
  have lamInProof_81 := rationalPoint (R' := 123 * ((artinLSeriesCutOutInWeight_2 β r : ℝ) * (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * Real.log S₁) *
      ((artinLSeriesCutOutInWeight β r : ℝ) + 1)))
    (D' := mvPolynomialIdeal_2 / 10 ^ 10 + 4 * mvPolynomialIdeal_2 / 10 ^ 12 + ((artinLSeriesCutOutInWeight β r : ℝ) + 2) * (S₁ ^ 6 * Real.log mvPolynomialIdeal_2)) h3
    (by linarith [mkHu]) (by linarith) le_rfl
  have h4 := rationalPointSmul hr ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹) (by rw [NNReal.coe_inv, NNReal.coe_natCast]; exact hAddCommIdentity)
    (by linarith [valuePosOneNeZero]) (by linarith [arithmeticConstantTuple_3]) lamInProof_81
  rw [NNReal.coe_inv, NNReal.coe_natCast] at h4
  exact rationalPoint h4 (by linarith [f1]) (by linarith [f2]) (by linarith [f3Impl])

theorem valueEqZero_581 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] [Subsingleton Γ] (F : FamImpl w Γ)
    (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X) : F.Y X = 0 := by
  have hm := F.mean X hX
  have hf : IsFixedByStabilizer (fun _ : MixedSampleSpace => ()) (F.Y X) := fun g _ => F.fix X hX g (Subsingleton.elim _ _)
  have h1 : projFixedByStabilizer (fun _ : MixedSampleSpace => ()) (F.Y X) = F.Y X :=
    DependsOnIndATheory.projEqU (submoduleMatrixIsClosed _).1 (submoduleMatrixIsClosed _).2 hf (fun v _ => le_rfl) (matrixEqPow _).ge
  rw [polynomialIffIdentity_2] at h1
  rw [← h1]
  exact (matrixConditionIffPolynomialIff _).1 (matrixCondition_4 w.A.prod hm)

theorem rationalPointSetoid_4 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Φ : Type} [Fintype Φ] [DecidableEq Φ] [IsEmpty Φ]
    {h η β : ℝ} {r : ℕ} {k₀ : ℤ} {q q' : ℕ} [NeZero q] [NeZero q']
    (y : FamImpl w (BoxShearEstimates.Box fun _ : Φ × Fin (r + 1) => q)) {R D o mvPolynomialIdeal_2 S₁ realInProof_39 z : ℝ}
    (hN : PowBoundAddBoundLamSqLeData h η β r k₀) (hr : FamilyOperations.ElimBoundHRData mvPolynomialIdeal_2 S₁ realInProof_39) (hy : RationalPointInProof y R D o)
    (hD : artinLSeriesCutOutInWeight_2 β r * (artinLSeriesCutOutInWeight β r + 1) ^ 2 * D ≤ mvPolynomialIdeal_2 / 10 ^ 10) (i : Fin 3) :
    RationalPointInProof (setoidInProof (β := β) (some (onePointZMod_3 i)) q' (valuationSubringInProof_9 (β := β) y))
      (10 ^ 12 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z) * Real.log S₁) * (artinLSeriesCutOutInWeight β r + 1))
      (mvPolynomialIdeal_2 / 10 ^ 8) (10 ^ 12 * (Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * o + realInProof_39)) := by
  obtain ⟨X₀, -, -, hValuationIdentity_3, -⟩ := finsuppIdentity (BoxShearEstimates.Box fun _ : Φ × Fin (r + 1) => q) ∅
  obtain ⟨y₀, hy₀, hd₀⟩ := hy X₀ hValuationIdentity_3
  have hR0Impl : 0 ≤ R := MatrixTranslateIsSymmPhaseCases.IsRat.rNonneg hy₀
  have hONonneg_2 : 0 ≤ o := dist_nonneg.trans hd₀
  have e0 : y.Y X₀ = 0 := valueEqZero_581 y X₀ hValuationIdentity_3
  intro X hX
  rw [valueEqZero_581 _ X hX]
  have hA : w.IsHomogeneousSubalgebraCondition 0 R D o := ⟨y₀, hy₀, by rw [← e0]; exact hd₀⟩
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.hOneLeR
  have ha0 : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r := Nat.cast_nonneg _
  have hρ : (2 : ℝ) ≤ artinLSeriesCutOutInWeight_2 β r := by
    have : (artinLSeriesCutOutInWeight_2 β r : ℝ) = artinLSeriesCutOutInWeight β r + 2 * r := by unfold artinLSeriesCutOutInWeight_2; push_cast; ring
    linarith
  have hL : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith [hr.hPowBound_6])
  have hsL : 0 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) * Real.log S₁ :=
    mul_nonneg (Real.sqrt_nonneg _) hL
  have hSR : (0 : ℝ) ≤ mvPolynomialIdeal_2 := by linarith [hr.hPowLeS]
  refine PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono _ hA ?_ ?_ ?_
  · have p := mul_nonneg (by linarith : (0 : ℝ) ≤ R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z) *
      Real.log S₁) ha0
    nlinarith
  · rcases le_total D 0 with hD0 | hD0
    · have : (0 : ℝ) ≤ mvPolynomialIdeal_2 / 10 ^ 8 := by positivity
      linarith
    · have h1 : (1 : ℝ) ≤ (artinLSeriesCutOutInWeight_2 β r : ℝ) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) ^ 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 hD0
      have h3 : mvPolynomialIdeal_2 / 10 ^ 10 ≤ mvPolynomialIdeal_2 / 10 ^ 8 := by
        apply div_le_div_of_nonneg_left hSR (by norm_num) (by norm_num)
      linarith
  · have ht : 1 ≤ Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) := Real.one_le_sqrt.2 (by linarith)
    have h1 := mul_le_mul_of_nonneg_right ht hONonneg_2
    linarith [hr.hLe_9, show (0 : ℝ) < 1 / S₁ by have := hr.hPowBound_6; positivity]

end ArtinLSeries.CutOutInWeightImpl.BoxNeZeroTheory
