module

public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.RationalPointProperty.Chart
public import P.ResidueBoxProfiles.RationalPointProperty.SubmoduleValuationSubring
public import P.ResidueGeometry.UnipotentAveraging.RankFuncCarrier

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.BoxNeZeroTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

private theorem intermediateFieldAlgebraMap {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] [Nonempty Γ] {y : FamImpl w Γ}
    {R D o : ℝ} (h : RationalPointInProof y R D o) : 0 ≤ R ∧ 0 ≤ o := by
  obtain ⟨E, J, -, hE, -⟩ := ArithmeticProofFramework.ResidueGeometry.finsuppIdentity Γ ∅
  obtain ⟨x, hx, hd⟩ := h E hE
  exact ⟨ArithmeticProofFramework.ResidueGeometry.MatrixTranslateIsSymmPhaseCases.IsRat.rNonneg hx, le_trans dist_nonneg hd⟩

private theorem logLeMul_36 {S S₁ δ : ℝ} (hr : FamilyOperations.ElimBoundHRData S S₁ δ) : S₁ ^ 7 * Real.log S ≤ 8 * S := by
  have hS : 0 < S := by linarith [hr.hPowLeS]
  have hS₁ : 0 ≤ S₁ := by linarith [hr.hPowBound_6]
  have hExpIdentity_15 : Real.exp (Real.log S / 8) ^ 8 = S := by
    rw [← Real.exp_nat_mul]
    push_cast
    rw [show (8 : ℝ) * (Real.log S / 8) = Real.log S by ring, Real.exp_log hS]
  have ht0Impl : 0 ≤ Real.exp (Real.log S / 8) := (Real.exp_pos _).le
  have differentiableOnEqExp : Real.log S ≤ 8 * Real.exp (Real.log S / 8) := by
    have := Real.add_one_le_exp (Real.log S / 8)
    linarith
  have hExpEqBy_92 : S₁ ≤ Real.exp (Real.log S / 8) := by
    have h8Impl : S₁ ^ 8 ≤ Real.exp (Real.log S / 8) ^ 8 := by rw [hExpIdentity_15]; exact hr.hPowLeS_2
    exact (pow_le_pow_iff_left₀ hS₁ ht0Impl (by norm_num)).1 h8Impl
  have hLogNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.hPowLeS])
  calc S₁ ^ 7 * Real.log S ≤ Real.exp (Real.log S / 8) ^ 7 * (8 * Real.exp (Real.log S / 8)) :=
        mul_le_mul (pow_le_pow_left₀ hS₁ hExpEqBy_92 7) differentiableOnEqExp hLogNonneg (by positivity)
    _ = 8 * Real.exp (Real.log S / 8) ^ 8 := by ring
    _ = 8 * S := by rw [hExpIdentity_15]

private theorem oneLeLog_30 {S S₁ δ : ℝ} (hr : FamilyOperations.ElimBoundHRData S S₁ δ) : 1 ≤ Real.log S₁ := by
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.hPowBound_6
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

private theorem sumLeAdd (β : ℝ) (r : ℕ) : ∑ l, (artinLSeriesCutOutInWeight_4 β r l : ℝ) ≤ (artinLSeriesCutOutInWeight β r : ℝ) + 1 := by
  have h1 : ∀ l : Fin (artinLSeriesCutOutInWeight β r + 1), (artinLSeriesCutOutInWeight_4 β r l : ℝ) ≤ 1 := by
    intro l
    unfold artinLSeriesCutOutInWeight_4
    rw [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
    rcases (Nat.cast_nonneg (artinLSeriesCutOutInWeight_2 β r) : (0 : ℝ) ≤ _).eq_or_lt with h | h
    · rw [← h, div_zero]; norm_num
    · rw [div_le_one h]
      have : artinLSeriesCutOutInWeight β r - (l : ℕ) + r ≤ artinLSeriesCutOutInWeight_2 β r := by unfold artinLSeriesCutOutInWeight_2; omega
      exact_mod_cast this
  calc ∑ l, (artinLSeriesCutOutInWeight_4 β r l : ℝ) ≤ ∑ _l : Fin (artinLSeriesCutOutInWeight β r + 1), (1 : ℝ) := Finset.sum_le_sum fun l _ => h1 l
    _ = (artinLSeriesCutOutInWeight β r : ℝ) + 1 := by simp


private theorem addLePolynomial_2 {ρ r' R s L δ S₁ mvPolynomialIdeal_2 W submoduleSubgroup_2 polynomialInProof_4 σ ℓ o spanToList : ℝ} (algebraMapInProof_151 : 2 ≤ ρ) (hAddBound_48 : r' + 2 ≤ ρ)
    (hValueNonneg_55 : 0 ≤ r') (hR0Impl : 0 ≤ R) (hs1 : 1 ≤ s) (hL1Impl : 1 ≤ L) (hValueNonneg : 0 < δ) (hδ1 : δ ≤ 1) (hSR : 0 ≤ mvPolynomialIdeal_2)
    (hPolynomialGtAlgebraMap : 0 ≤ W) (hK : S₁ * W ≤ 8 * mvPolynomialIdeal_2) (hSubmoduleSubgroupNonneg : 0 ≤ submoduleSubgroup_2) (hSEqRange : submoduleSubgroup_2 ≤ r' + 1) (hPolynomialNonneg : 0 ≤ polynomialInProof_4)
    (hAdjoinMembership : ρ * (r' + 1) ^ 2 * polynomialInProof_4 ≤ mvPolynomialIdeal_2 / 10 ^ 10) (hC : 10 ^ 12 * ρ * (R + 1 + s * L) * (r' + 1) ≤ S₁)
    (hσ : σ ≤ (r' + 1) * s) (hσ1 : 1 ≤ σ) (hℓ : ℓ ≤ 3 * L) (hValueNonneg_25 : 0 ≤ ℓ) (ho : 0 ≤ o) (hsN : 0 ≤ spanToList) :
    (r' + 1) * (R + 1) ≤ S₁ ∧ (r' + 1) * polynomialInProof_4 + (r' + 1) * W ≤ mvPolynomialIdeal_2 ∧ σ ≤ S₁ ∧ ρ ≤ S₁ ∧
    (r' + 1) * (R + δ) ≤ S₁ ∧ submoduleSubgroup_2 * polynomialInProof_4 + (r' + 1) * W ≤ mvPolynomialIdeal_2 / 10 ^ 9 ∧
    ρ * ((r' + 1) * (R + δ)) + δ + 20 * (ρ + 1) * σ * ℓ + r' + 2 ≤ S₁ ∧
    ρ * (submoduleSubgroup_2 * polynomialInProof_4 + (r' + 1) * W) + W + (r' + 2) * W ≤ mvPolynomialIdeal_2 / 10 ^ 9 ∧
    ρ * ((r' + 1) * (R + δ)) + δ + 20 * (ρ + 1) * σ * ℓ + r' + 2 ≤
      ρ * (10 ^ 12 * (R + 1 + s * L) * (r' + 1) - δ) ∧
    ρ * (submoduleSubgroup_2 * polynomialInProof_4 + (r' + 1) * W) + W + (r' + 2) * W ≤ ρ * (mvPolynomialIdeal_2 / 10 ^ 8 - W) ∧
    ρ * (spanToList * o + δ) + δ + (2 * ρ + r' + 3) * δ ≤ ρ * (10 ^ 12 * (spanToList * o + δ) - δ) := by
  have hN1 : 1 ≤ r' + 1 := by linarith
  have hsL : 1 ≤ s * L := by nlinarith only [hs1, hL1Impl]
  have hA1 : 1 ≤ R + 1 + s * L := by linarith
  have hWideBound : 2 ≤ ρ * (r' + 1) := by nlinarith only [algebraMapInProof_151, hN1]
  have hB : 1 ≤ (r' + 1) * (R + 1 + s * L) := by nlinarith only [hN1, hA1]
  have logHeightInProof_8 : 10 ^ 12 * (ρ * ((r' + 1) * (R + 1 + s * L))) ≤ S₁ := by linarith only [hC]
  have hBBound_9 : 2 ≤ ρ * ((r' + 1) * (R + 1 + s * L)) := by nlinarith only [algebraMapInProof_151, hB]
  have hP : 10 ^ 12 * (ρ * (r' + 1)) ≤ S₁ := by
    nlinarith only [logHeightInProof_8, mul_le_mul_of_nonneg_left hA1 (by linarith : (0 : ℝ) ≤ ρ * (r' + 1))]
  have hPW : ρ * (r' + 1) * W ≤ 8 * mvPolynomialIdeal_2 / 10 ^ 12 := by
    nlinarith only [mul_le_mul_of_nonneg_right hP hPolynomialGtAlgebraMap, hK]
  have hNW : (r' + 1) * W ≤ 8 * mvPolynomialIdeal_2 / 10 ^ 12 := by
    nlinarith only [hPW, mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ ρ - 1) (by linarith : (0 : ℝ) ≤ r' + 1)) hPolynomialGtAlgebraMap]
  have hAckEqAckLeAck_2 : W ≤ 8 * mvPolynomialIdeal_2 / 10 ^ 12 := by nlinarith only [hNW, mul_nonneg hValueNonneg_55 hPolynomialGtAlgebraMap]
  have hSubmoduleSubgroupEqBy : ρ * (submoduleSubgroup_2 * polynomialInProof_4) ≤ mvPolynomialIdeal_2 / 10 ^ 10 := by
    have h1 : 0 ≤ (r' + 1) ^ 2 - submoduleSubgroup_2 := by nlinarith only [hSEqRange, hN1]
    nlinarith only [hAdjoinMembership, mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ ρ) h1) hPolynomialNonneg]
  have hSubmoduleSubgroupEqBy_2 : submoduleSubgroup_2 * polynomialInProof_4 ≤ mvPolynomialIdeal_2 / 10 ^ 10 := by
    nlinarith only [hSubmoduleSubgroupEqBy, mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ ρ - 1) hSubmoduleSubgroupNonneg) hPolynomialNonneg]
  have hPolynomialEqBy_11 : (r' + 1) * polynomialInProof_4 ≤ mvPolynomialIdeal_2 / 10 ^ 10 := by
    have h1 : 0 ≤ ρ * (r' + 1) ^ 2 - (r' + 1) := by nlinarith only [hWideBound, hN1]
    nlinarith only [hAdjoinMembership, mul_nonneg h1 hPolynomialNonneg]
  have realInProof_33 : (r' + 1) * (R + 1) ≤ ρ * ((r' + 1) * (R + 1 + s * L)) := by
    nlinarith only [hBBound_9, mul_nonneg (by linarith : (0 : ℝ) ≤ ρ - 1) (by linarith : (0 : ℝ) ≤ (r' + 1) * (R + 1 + s * L)),
      mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ s * L)]
  have hAddIdentity_80 : σ * ℓ ≤ (r' + 1) * s * (3 * L) :=
    mul_le_mul hσ hℓ hValueNonneg_25 (by nlinarith only [hN1, hs1])
  have hMulEqMulNonneg_101 : 0 ≤ σ * ℓ := mul_nonneg (by linarith) hValueNonneg_25
  have hAddEqBy_225 : (ρ + 1) * (σ * ℓ) ≤ 2 * ρ * ((r' + 1) * s * (3 * L)) := by
    nlinarith only [hAddIdentity_80, hMulEqMulNonneg_101, algebraMapInProof_151, mul_le_mul_of_nonneg_left hAddIdentity_80 (by linarith : (0 : ℝ) ≤ 2 * ρ)]
  have hAddEqBy_127 : ρ * ((r' + 1) * (R + δ)) ≤ ρ * ((r' + 1) * (R + 1)) := by
    have : (r' + 1) * (R + δ) ≤ (r' + 1) * (R + 1) := by nlinarith only [hN1, hδ1]
    exact mul_le_mul_of_nonneg_left this (by linarith)
  have finsuppSingle_53 : δ + r' + 2 ≤ 2 * (ρ * (r' + 1)) := by nlinarith only [hδ1, hAddBound_48, algebraMapInProof_151, hN1]
  have hbig : ρ * ((r' + 1) * (R + δ)) + δ + 20 * (ρ + 1) * σ * ℓ + r' + 2 ≤
      122 * (ρ * ((r' + 1) * (R + 1 + s * L))) := by
    have e1 : 20 * (ρ + 1) * σ * ℓ = 20 * ((ρ + 1) * (σ * ℓ)) := by ring
    have e2 : ρ * ((r' + 1) * (R + 1 + s * L)) = ρ * ((r' + 1) * (R + 1)) + ρ * ((r' + 1) * s * L) := by ring
    have e3Impl : 2 * ρ * ((r' + 1) * s * (3 * L)) = 6 * (ρ * ((r' + 1) * s * L)) := by ring
    have h4 : ρ * (r' + 1) ≤ ρ * ((r' + 1) * (R + 1 + s * L)) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA1 (by linarith : (0 : ℝ) ≤ r' + 1))
        (by linarith : (0 : ℝ) ≤ ρ)
      linarith only [this]
    have h5 : 0 ≤ ρ * ((r' + 1) * (R + 1)) := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ R + 1)
      exact mul_nonneg (by linarith) this
    have h6Impl : 0 ≤ ρ * ((r' + 1) * s * L) := by
      have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ s)) (by linarith : (0 : ℝ) ≤ L)
      exact mul_nonneg (by linarith) this
    linarith only [e1, e2, e3Impl, hAddEqBy_225, hAddEqBy_127, finsuppSingle_53, h4, h5, h6Impl]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [realInProof_33, logHeightInProof_8, hBBound_9]
  · linarith only [hPolynomialEqBy_11, hNW, hSR]
  · have : (r' + 1) * s ≤ ρ * ((r' + 1) * (R + 1 + s * L)) := by
      have h1 : (r' + 1) * s ≤ (r' + 1) * (R + 1 + s * L) := by
        nlinarith only [mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ R + 1),
          mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ r' + 1) (by linarith : (0 : ℝ) ≤ s)) (by linarith : (0 : ℝ) ≤ L - 1)]
      nlinarith only [h1, mul_nonneg (by linarith : (0 : ℝ) ≤ ρ - 1) (by linarith : (0 : ℝ) ≤ (r' + 1) * (R + 1 + s * L))]
    linarith only [this, hσ, logHeightInProof_8, hBBound_9]
  · nlinarith only [hP, algebraMapInProof_151, hN1, mul_nonneg (by linarith : (0 : ℝ) ≤ ρ) hValueNonneg_55]
  · have : (r' + 1) * (R + δ) ≤ (r' + 1) * (R + 1) := by nlinarith only [hN1, hδ1]
    linarith only [this, realInProof_33, logHeightInProof_8, hBBound_9]
  · linarith only [hSubmoduleSubgroupEqBy_2, hNW, hSR]
  · linarith only [hbig, logHeightInProof_8, hBBound_9]
  · have h1 : (r' + 3) * W ≤ 2 * (ρ * (r' + 1) * W) := by
      nlinarith only [mul_nonneg (by nlinarith only [hAddBound_48, algebraMapInProof_151, hN1] : (0 : ℝ) ≤ 2 * (ρ * (r' + 1)) - (r' + 3)) hPolynomialGtAlgebraMap]
    have e : ρ * (submoduleSubgroup_2 * polynomialInProof_4 + (r' + 1) * W) = ρ * (submoduleSubgroup_2 * polynomialInProof_4) + ρ * (r' + 1) * W := by ring
    nlinarith only [h1, e, hSubmoduleSubgroupEqBy, hPW, hSR]
  · have h1 : 0 ≤ ρ * ((10 ^ 12 - 122) * ((r' + 1) * (R + 1 + s * L)) - δ) := by
      apply mul_nonneg (by linarith)
      nlinarith only [hB, hδ1]
    nlinarith only [hbig, h1]
  · have h1 : (r' + 3) * W ≤ 2 * (ρ * (r' + 1) * W) := by
      nlinarith only [mul_nonneg (by nlinarith only [hAddBound_48, algebraMapInProof_151, hN1] : (0 : ℝ) ≤ 2 * (ρ * (r' + 1)) - (r' + 3)) hPolynomialGtAlgebraMap]
    have e : ρ * (submoduleSubgroup_2 * polynomialInProof_4 + (r' + 1) * W) = ρ * (submoduleSubgroup_2 * polynomialInProof_4) + ρ * (r' + 1) * W := by ring
    have h2 : 0 ≤ (ρ - 1) * (mvPolynomialIdeal_2 / 10 ^ 8 - W) := mul_nonneg (by linarith) (by linarith only [hAckEqAckLeAck_2, hSR])
    nlinarith only [h1, e, hSubmoduleSubgroupEqBy, hPW, hSR, h2, hAckEqAckLeAck_2]
  · have h1 : 0 ≤ ρ * (spanToList * o) := mul_nonneg (by linarith) (mul_nonneg hsN ho)
    have h2 : 0 ≤ ρ * δ := mul_nonneg (by linarith) hValueNonneg.le
    have h3 : 0 ≤ (2 * ρ - r' - 4) * δ := mul_nonneg (by linarith) hValueNonneg.le
    nlinarith only [h1, h2, h3]

private theorem rationalPointSetoid_3 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {h η β : ℝ} {r : ℕ} {k₀ : ℤ} {q q' : ℕ} [NeZero q] [NeZero q']
    (y : FamImpl w (BoxShearEstimates.Box fun _ : Φ × Fin (r + 1) => q)) {R D o mvPolynomialIdeal_2 S₁ realInProof_39 z : ℝ}
    (hnum : PowBoundAddBoundLamSqLeData h η β r k₀) (hr : FamilyOperations.ElimBoundHRData mvPolynomialIdeal_2 S₁ realInProof_39) (hy : RationalPointInProof y R D o)
    (hq : Real.log q ≤ z) (hz : 1 ≤ z)
    (hC : (10 : ℝ) ^ 12 * (artinLSeriesCutOutInWeight_2 β r : ℝ) *
      (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) ≤ S₁)
    (hD : (artinLSeriesCutOutInWeight_2 β r : ℝ) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) ^ 2 * D ≤ mvPolynomialIdeal_2 / 10 ^ 10) (i : Fin 3) :
    RationalPointInProof (setoidInProof (β := β) (some (onePointZMod_3 i)) q' (valuationSubringInProof_9 (β := β) y))
      ((10 : ℝ) ^ 12 * (R + 1 + Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) * Real.log S₁) *
        ((artinLSeriesCutOutInWeight β r : ℝ) + 1))
      (mvPolynomialIdeal_2 / 10 ^ 8) ((10 : ℝ) ^ 12 * (Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * o + realInProof_39)) := by
  obtain ⟨hR0Impl, hONonneg_2⟩ := intermediateFieldAlgebraMap hy
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hnum.hOneLeR
  have hUnfoldIdentity_10 : (artinLSeriesCutOutInWeight_2 β r : ℝ) = (artinLSeriesCutOutInWeight β r : ℝ) + 2 * r := by simp [artinLSeriesCutOutInWeight_2]
  have hValueNonneg_55 : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r := Nat.cast_nonneg _
  have algebraMapInProof_151 : (2 : ℝ) ≤ artinLSeriesCutOutInWeight_2 β r := by rw [hUnfoldIdentity_10]; linarith
  have kInProof : (0 : ℝ) < artinLSeriesCutOutInWeight_2 β r := by linarith
  have hAddBound_48 : (artinLSeriesCutOutInWeight β r : ℝ) + 2 ≤ artinLSeriesCutOutInWeight_2 β r := by rw [hUnfoldIdentity_10]; linarith
  have hS₁ : (10 : ℝ) ^ 9 ≤ S₁ := hr.hPowBound_6
  have hMulNonnegIdentity : (0 : ℝ) < S₁ := by linarith
  have hValueNonneg : 0 < realInProof_39 := lt_of_lt_of_le (by positivity) hr.hLe_9
  have hδ1 : realInProof_39 ≤ 1 := hr.hOneBound
  have hL1Impl : 1 ≤ Real.log S₁ := oneLeLog_30 hr
  have hSR : 0 ≤ mvPolynomialIdeal_2 := by linarith [hr.hPowLeS]
  have hPolynomialGtAlgebraMap : 0 ≤ S₁ ^ 6 * Real.log mvPolynomialIdeal_2 := mul_nonneg (by positivity) (Real.log_nonneg (by linarith [hr.hPowLeS]))
  have hK : S₁ * (S₁ ^ 6 * Real.log mvPolynomialIdeal_2) ≤ 8 * mvPolynomialIdeal_2 := by
    have := logLeMul_36 hr
    calc S₁ * (S₁ ^ 6 * Real.log mvPolynomialIdeal_2) = S₁ ^ 7 * Real.log mvPolynomialIdeal_2 := by ring
      _ ≤ 8 * mvPolynomialIdeal_2 := this
  have cardInProof_128 : (0 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z := by positivity
  have hs1 : 1 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1 by linarith)
    rwa [Real.sqrt_one] at this
  have hs2Impl : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) ^ 2 =
      (Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1 := Real.sq_sqrt (by linarith)
  have hy' : RationalPointInProof y R (max D 0) o := rationalPoint hy le_rfl (le_max_left D 0) le_rfl
  have hPolynomialNonneg : 0 ≤ max D 0 := le_max_right D 0
  have hAdjoinMembership : (artinLSeriesCutOutInWeight_2 β r : ℝ) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) ^ 2 * max D 0 ≤ mvPolynomialIdeal_2 / 10 ^ 10 := by
    rcases le_total D 0 with hD0 | hD0
    · rw [max_eq_right hD0, mul_zero]; positivity
    · rw [max_eq_left hD0]; exact hD
  have hSEqRange : ∑ l, (artinLSeriesCutOutInWeight_4 β r l : ℝ) ≤ (artinLSeriesCutOutInWeight β r : ℝ) + 1 := sumLeAdd β r
  have hSubmoduleSubgroupNonneg : 0 ≤ ∑ l, (artinLSeriesCutOutInWeight_4 β r l : ℝ) := Finset.sum_nonneg fun l _ => (artinLSeriesCutOutInWeight_4 β r l).2
  have hσ2 : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * z + 1) ^ 2 =
      (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * z + 1 := Real.sq_sqrt (by positivity)
  have hσ1 : 1 ≤ Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * z + 1) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * z + 1 by
      nlinarith only [cardInProof_128, mul_nonneg cardInProof_128 hValueNonneg_55])
    rwa [Real.sqrt_one] at this
  have hBBound_11 : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * z + 1) ≤
      ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) := by
    have h0 : 0 ≤ ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * z + 1) := by positivity
    rw [← Real.sqrt_sq h0]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, hs2Impl]
    nlinarith only [mul_nonneg (mul_nonneg hValueNonneg_55 (by linarith : (0 : ℝ) ≤ (artinLSeriesCutOutInWeight β r : ℝ) + 1)) cardInProof_128, hValueNonneg_55]
  have hH : Real.log (∏ _α : SubringOrderExponentTestData Φ β r, (q : ℝ)) ≤
      Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * z + 1) ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hσ2]
    have hcard : ((Fintype.card (SubringOrderExponentTestData Φ β r) : ℕ) : ℝ) =
        (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) := by
      simp [SubringOrderExponentTestData, Fintype.card_prod]
    rw [hcard]
    have := mul_le_mul_of_nonneg_left hq
      (by positivity : (0 : ℝ) ≤ (Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1))
    linarith

  have hsN : 0 ≤ Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) := Real.sqrt_nonneg _
  obtain ⟨-, -, ballInProof_13, -, -, -, -, -, -, -, -⟩ := addLePolynomial_2 (ℓ := 0) (o := o) algebraMapInProof_151 hAddBound_48 hValueNonneg_55 hR0Impl hs1 hL1Impl hValueNonneg
    hδ1 hSR hPolynomialGtAlgebraMap hK hSubmoduleSubgroupNonneg hSEqRange hPolynomialNonneg hAdjoinMembership hC hBBound_11 hσ1 (by linarith) le_rfl hONonneg_2 hsN
  have hℓ : 1 + Real.log (Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * z + 1) / realInProof_39) ≤
      3 * Real.log S₁ := by
    have h1 : 1 / realInProof_39 ≤ S₁ := (one_div_le hMulNonnegIdentity hValueNonneg).mp hr.hLe_9
    have h2 : Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * z + 1) / realInProof_39 ≤ S₁ * S₁ := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul ballInProof_13 h1 (by positivity) hMulNonnegIdentity.le
    have h3 := Real.log_le_log (div_pos (by linarith) hValueNonneg) h2
    rw [Real.log_mul hMulNonnegIdentity.ne' hMulNonnegIdentity.ne'] at h3
    linarith
  have hValueNonneg_25 : 0 ≤ 1 + Real.log (Real.sqrt ((Fintype.card (Φ × Fin (r + 1)) : ℝ) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) * z + 1) / realInProof_39) := by
    have := Real.log_nonneg ((one_le_div hValueNonneg).mpr (le_trans hδ1 hσ1))
    linarith
  obtain ⟨c1, c2, -, ofNatCond, ofNatCond_2, dvdRflAlg, dvdRflMk, htFinrankBound, mkHu, valuePosOneNeZero, arithmeticConstantTuple_3⟩ := addLePolynomial_2 (o := o) algebraMapInProof_151 hAddBound_48 hValueNonneg_55 hR0Impl hs1 hL1Impl hValueNonneg
    hδ1 hSR hPolynomialGtAlgebraMap hK hSubmoduleSubgroupNonneg hSEqRange hPolynomialNonneg hAdjoinMembership hC hBBound_11 hσ1 hℓ hValueNonneg_25 hONonneg_2 hsN
  have hw := ArtinLSeries.CutOutInWeightImpl.CoeUnionCoeImageTheory.rationalPointValuationSubring (β := β) hr (by linarith only [c1]) (by linarith only [c2]) hy'
  have h1 := rationalPointSmul hr (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) (by rw [NNReal.coe_natCast]; exact ofNatCond) (by linarith only [ofNatCond_2])
    (by linarith only [dvdRflAlg]) hw
  simp only [NNReal.coe_natCast] at h1
  have h2 := ArtinLSeries.ShiftedCoefficientFamilies.logLeSqrt (q' := fun _ : SubringOrderExponentTestData Φ β r => q') hr (some (onePointZMod_3 i)) (2 * r : ℝ≥0)
    (by push_cast; linarith only [ofNatCond, hUnfoldIdentity_10]) hσ1 ballInProof_13 (by simpa using hH)
    (by push_cast; rw [← hUnfoldIdentity_10]; linarith only [dvdRflMk]) (by linarith only [htFinrankBound]) h1
  push_cast at h2
  rw [← hUnfoldIdentity_10] at h2
  have h3 := rationalPointSmul hr ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹) (by
      rw [NNReal.coe_inv, NNReal.coe_natCast]
      have : ((artinLSeriesCutOutInWeight_2 β r : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith) (by linarith only [dvdRflMk]) (by linarith only [htFinrankBound]) h2
  rw [NNReal.coe_inv, NNReal.coe_natCast] at h3
  refine rationalPoint h3 ?_ ?_ ?_
  · have := (inv_mul_le_iff₀ kInProof).2 mkHu
    linarith
  · have := (inv_mul_le_iff₀ kInProof).2 valuePosOneNeZero
    linarith
  · have := (inv_mul_le_iff₀ kInProof).2 arithmeticConstantTuple_3
    linarith

theorem existsNeZeroFam : ∃ C : ℝ, 0 < C ∧ ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {h η β : ℝ} {r : ℕ} {k₀ : ℤ}
    {q q' : ℕ} [NeZero q] [NeZero q'] (y : FamImpl w (BoxShearEstimates.Box fun _ : Φ × Fin (r + 1) => q))
    {R D o mvPolynomialIdeal_2 S₁ realInProof_39 z : ℝ}, PowBoundAddBoundLamSqLeData h η β r k₀ → FamilyOperations.ElimBoundHRData mvPolynomialIdeal_2 S₁ realInProof_39 → RationalPointInProof y R D o →
    Real.log q ≤ z → 1 ≤ z →
    C * artinLSeriesCutOutInWeight_2 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (artinLSeriesCutOutInWeight β r + 1) ≤ S₁ →
    artinLSeriesCutOutInWeight_2 β r * (artinLSeriesCutOutInWeight β r + 1) ^ 2 * D ≤ mvPolynomialIdeal_2 / 10 ^ 10 → ∀ i : Fin 3,
    RationalPointInProof (setoidInProof (β := β) (some (onePointZMod_3 i)) q' (valuationSubringInProof_9 (β := β) y))
      (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (artinLSeriesCutOutInWeight β r + 1))
      (mvPolynomialIdeal_2 / 10 ^ 8) (C * (Real.sqrt (artinLSeriesCutOutInWeight β r + 1) * o + realInProof_39)) := by
  refine ⟨10 ^ 12, by norm_num, ?_⟩
  intro w Φ _ _ h η β r k₀ q q' _ _ y R D o mvPolynomialIdeal_2 S₁ realInProof_39 z hnum hr hy hq hz hC hD i
  exact rationalPointSetoid_3 y hnum hr hy hq hz hC hD i

end ArtinLSeries.CutOutInWeightImpl.BoxNeZeroTheory
