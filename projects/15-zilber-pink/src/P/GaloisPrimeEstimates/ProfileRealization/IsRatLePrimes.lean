module
public import P.RationalPointApproximation.RationalPointSteps.NeZeroSubmoduleZModDigitsData
public import P.GaloisPrimeEstimates.DigitExpansions.IsRatLePrimes

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem logPos_10 {σ δ : ℝ} (hσ : 1 ≤ σ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∃ (a : ℝ) (k : ℕ), 0 < a ∧ 1 ≤ k ∧ a ^ 2 * (2 * k * σ ^ 2 / a ^ 2) ^ k ≤ (δ / 2) ^ 2 ∧
      a + 1 ≤ 20 * σ * (1 + Real.log (σ / δ)) := by
  obtain ⟨L, hDifferentiableOnStrictBound⟩ : ∃ L, L = Real.log (σ / δ) := ⟨_, rfl⟩
  obtain ⟨k, factorialInProof_2⟩ : ∃ k : ℕ, k = ⌈2 * L⌉₊ + 20 := ⟨_, rfl⟩
  obtain ⟨a, sumBound⟩ : ∃ a : ℝ, a = Real.exp 1 * σ * Real.sqrt (2 * k) := ⟨_, rfl⟩
  refine ⟨a, k, ?_⟩
  rw [← hDifferentiableOnStrictBound]
  have algebraMapInProof_146 : 0 < σ := by linarith
  have ht1Impl : 1 ≤ σ / δ := by rw [le_div_iff₀ hδ]; linarith
  have hL0Impl : 0 ≤ L := hDifferentiableOnStrictBound ▸ Real.log_nonneg ht1Impl
  have hExpEqIdeal : Real.exp L = σ / δ := hDifferentiableOnStrictBound ▸ Real.exp_log (by positivity)
  have hk1Impl : 1 ≤ k := by omega
  have hKStrictBound : 2 * L + 20 ≤ (k : ℝ) := by
    have := Nat.le_ceil (2 * L)
    rw [factorialInProof_2]; push_cast; linarith
  have hLeRflIdentity : (k : ℝ) ≤ 2 * L + 21 := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 2 * L)
    rw [factorialInProof_2]; push_cast; linarith
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hk0Impl : (0 : ℝ) < k := by exact_mod_cast hk1Impl
  have ha0 : 0 < a := by rw [sumBound]; positivity
  have ha2Impl : a ^ 2 = Real.exp 1 ^ 2 * σ ^ 2 * (2 * k) := by
    rw [sumBound, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  refine ⟨ha0, hk1Impl, ?_, ?_⟩
  · have hr : 2 * k * σ ^ 2 / a ^ 2 = (Real.exp 1 ^ 2)⁻¹ := by
      rw [ha2Impl]; field_simp
    rw [hr, inv_pow, ← pow_mul]
    have hE : Real.exp 1 ^ (2 * k) = Real.exp (2 * k) := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [hE, ha2Impl]
    have hPowEqPowLePowRight_3 : 2 * L + 1 ≤ (σ / δ) ^ 2 := by
      have := Real.add_one_le_exp (2 * L)
      rw [show 2 * L = L + L by ring, Real.exp_add, hExpEqIdeal] at this
      nlinarith
    have zeroLeCardDistinct : (k : ℝ) ≤ 21 * (σ / δ) ^ 2 := by nlinarith
    have hExpEqBy_28 : (σ / δ) ^ 4 * Real.exp 40 ≤ Real.exp (2 * k) := by
      have h1 : Real.exp (4 * L + 40) ≤ Real.exp (2 * k) := Real.exp_le_exp.2 (by linarith)
      have h2 : Real.exp (4 * L + 40) = (σ / δ) ^ 4 * Real.exp 40 := by
        rw [Real.exp_add, show 4 * L = L + L + L + L by ring, Real.exp_add, Real.exp_add, Real.exp_add, hExpEqIdeal]
        ring
      linarith
    have coreCondition_54 : (168 : ℝ) ≤ Real.exp 38 := by
      have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 38 by norm_num)
      nlinarith
    have hOrderBound : 168 * Real.exp 1 ^ 2 ≤ Real.exp 40 := by
      have : Real.exp 40 = Real.exp 1 ^ 2 * Real.exp 38 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
      rw [this]; nlinarith [sq_nonneg (Real.exp 1)]
    have hpos : 0 < Real.exp (2 * (k : ℝ)) := Real.exp_pos _
    have hFieldSimpIdentity : σ = δ * (σ / δ) := by field_simp
    rw [show Real.exp 1 ^ 2 * σ ^ 2 * (2 * (k : ℝ)) * (Real.exp (2 * k))⁻¹ =
      Real.exp 1 ^ 2 * σ ^ 2 * (2 * k) / Real.exp (2 * k) by ring, div_le_iff₀ hpos]
    set t := σ / δ with ht
    have ht0Impl : 0 < t := by positivity
    have onePoint_32 : σ ^ 2 = δ ^ 2 * t ^ 2 := by rw [hFieldSimpIdentity]; ring
    rw [onePoint_32]
    have hE2Impl : 0 ≤ Real.exp 1 ^ 2 := by positivity
    calc Real.exp 1 ^ 2 * (δ ^ 2 * t ^ 2) * (2 * k)
        ≤ Real.exp 1 ^ 2 * (δ ^ 2 * t ^ 2) * (2 * (21 * t ^ 2)) := by gcongr
      _ = δ ^ 2 * t ^ 4 * (168 * Real.exp 1 ^ 2) / 4 := by ring
      _ ≤ δ ^ 2 * t ^ 4 * Real.exp 40 / 4 := by gcongr
      _ = (δ / 2) ^ 2 * (t ^ 4 * Real.exp 40) := by ring
      _ ≤ (δ / 2) ^ 2 * Real.exp (2 * k) := by gcongr
  · have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hsq : Real.sqrt (2 * k) ≤ (19 / Real.exp 1) * (1 + L) := by
      rw [Real.sqrt_le_left (by positivity)]
      rw [div_mul_eq_mul_div, div_pow, le_div_iff₀ (by positivity)]
      have he2Impl : Real.exp 1 ^ 2 ≤ 7.39 := by nlinarith
      have h1 : 2 * (k : ℝ) * Real.exp 1 ^ 2 ≤ 2 * (2 * L + 21) * 7.39 := by gcongr
      nlinarith [sq_nonneg L]
    have : a ≤ 19 * σ * (1 + L) := by
      rw [sumBound]
      calc Real.exp 1 * σ * Real.sqrt (2 * k) ≤ Real.exp 1 * σ * ((19 / Real.exp 1) * (1 + L)) := by gcongr
        _ = 19 * σ * (1 + L) := by field_simp
    have : 1 ≤ σ * (1 + L) := by nlinarith
    linarith


theorem isRatLePrimes_2 (w : PairMemDomUpperData L) {x : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) {σ δ : ℝ} (hσ : 1 ≤ σ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hn : radius (w.W.F x) ≤ σ) :
    ∃ y, w.IsRat y (20 * σ * (1 + Real.log (σ / δ))) (w.algebraMapInProof * (σ + 1)) ∧ dist y (w.W.F x) ≤ δ ∧
      ∀ P ∈ w.submoduleAddSubmonoid, dist (w.polynomialIdentity P y) ((w.A.res P).F x) ≤ δ := by
  obtain ⟨a, k, ha0, hk1Impl, hclImpl, hra⟩ := logPos_10 hσ hδ hδ₁
  have hAlgebraMapNonneg : 0 ≤ w.algebraMapInProof := by have := w.algebraMapInProof_5.hundred; linarith
  have hm : totalRank (w.W.M.Sub Unit) = 1 := w.W.mass
  have spanUniv_33 : (w.W.F x).firstMoment = 0 := IsPolarToInvariants.eNNRealLeBall (matrixCondition_6 hx)
  have hLe_58 : 0 < δ / 3 := by positivity
  set a' : ℝ≥0 := ⟨a, ha0.le⟩ with ha'
  have hHuHcardIdentity : (a' : ℝ) = a := rfl
  have hSubtypeDistinct : 0 < a' := by rw [← NNReal.coe_pos, hHuHcardIdentity]; exact ha0
  obtain ⟨hfin, hD⟩ := w.algebraMapInProof_5.filterLocal x (δ / 3) 0 hLe_58 a' hx
  set z := ((w.W.F x).discretize (δ / 3) 0 hLe_58).truncate a' with hz
  have hR : StepCondition z (a' : ℝ) := stepCondition_2 a' _
  have logHeightLeNum := ZeroFreeHalfPlane.Field.Ext.IsRat.isMaximalIffAlgebraMap hfin hR
  have hSupIdentity : dist (w.W.F x) ((w.W.F x).truncate a') ≤ δ / 2 := by
    have h := IntegrableDoubleFactorialCondition.distIdentity_15 (lawGaussianReal hx) hn hSubtypeDistinct hk1Impl
    rw [hHuHcardIdentity] at h
    have h2 : dist (w.W.F x) ((w.W.F x).truncate a') ^ 2 ≤ (δ / 2) ^ 2 := le_trans h hclImpl
    nlinarith [dist_nonneg (x := w.W.F x) (y := (w.W.F x).truncate a')]
  have weierstrassCurve_31 : dist ((w.W.F x).discretize (δ / 3) 0 hLe_58) (w.W.F x) ≤ δ / 3 := by
    rw [dist_comm]
    have := L2Filtration.distLeMul (θ := 0) hLe_58 (w.W.F x)
    rwa [hm, Real.sqrt_one, mul_one] at this
  have hzx : dist z (w.W.F x) ≤ 5 * δ / 6 := by
    have h1 : dist z ((w.W.F x).truncate a') ≤ δ / 3 := by
      have := (L2Filtration.lipschitzWithGtLam a').dist_le_mul ((w.W.F x).discretize (δ / 3) 0 hLe_58) (w.W.F x)
      simp only [NNReal.coe_one, one_mul] at this
      exact this.trans weierstrassCurve_31
    have h2 := dist_triangle z ((w.W.F x).truncate a') (w.W.F x)
    rw [dist_comm ((w.W.F x).truncate a')] at h2
    linarith
  obtain ⟨hc1, hc2Impl⟩ := ResidueGeometry.distBound_2 hm z spanUniv_33
  have hyx : dist z.shiftByNegFirstMoment (w.W.F x) ≤ δ := by linarith
  refine ⟨z.shiftByNegFirstMoment, logHeightLeNum.mono ?_ ?_, hyx, fun P hP => ?_⟩
  · rw [hHuHcardIdentity]; linarith
  · have : radius (w.W.F x) + δ / 3 ≤ σ + 1 := by linarith
    exact hD.trans (mul_le_mul_of_nonneg_left this  hAlgebraMapNonneg)
  · have h1 : w.polynomialIdentity P z.shiftByNegFirstMoment = w.toSubmoduleMaskElimMaskData.resInProof (w.pairNode P hP) z.shiftByNegFirstMoment := by
      rw [PairMemDomUpperData.polynomialIdentity, dif_pos hP] <;> rfl
    have h2 : w.toSubmoduleMaskElimMaskData.resInProof (w.pairNode P hP) (w.W.F x) = (w.A.res P).F x :=
      ZeroFreeHalfPlane.Field.SubmoduleMaskElimMaskData.resIdentity_8 w.toSubmoduleMaskElimMaskData (w.pairNode P hP) x hx
    rw [h1, ← h2]
    exact (ZeroFreeHalfPlane.Field.SubmoduleMaskElimMaskData.distBound_3 w.toSubmoduleMaskElimMaskData _ _ _).trans hyx

theorem isRatLePrimes (w : PairMemDomUpperData L) {Γ : Type} {Z : MixedSampleSpace → Γ} (hZImpl : Loc Z) {σ δ : ℝ} (hσ : 1 ≤ σ)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hH : ArithmeticProofFramework.ResidueGeometry.H Z ≤ σ ^ 2) :
    ∃ y, w.IsRat y (20 * σ * (1 + Real.log (σ / δ))) (w.algebraMapInProof * (σ + 1)) ∧ dist y (entropyFiltration w.W Z) ≤ δ ∧
      ∀ P ∈ w.submoduleAddSubmonoid, dist (w.polynomialIdentity P y) (entropyFiltration (w.A.res P) Z) ≤ δ := by
  have hn : radius (entropyFiltration w.W Z) ≤ σ := by
    have h2 : radius (entropyFiltration w.W Z) ^ 2 ≤ σ ^ 2 := by rw [radius_sq_entropyFiltration_eq_entropy hZImpl]; exact hH
    have h3 := sq_le_sq.mp h2
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ σ)] at h3
    exact (le_abs_self _).trans h3
  exact isRatLePrimes_2 w (setoidKer hZImpl) hσ hδ hδ₁ hn

theorem isRatLePrimes_3 (w : PairMemDomUpperData L) (I : Finset MixedAlphabetIndex) {σ δ : ℝ} (hσ : 1 ≤ σ) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hn : radius (negCoordinateFiltration w.W I) ≤ σ) :
    ∃ y, w.IsRat y (20 * σ * (1 + Real.log (σ / δ))) (w.algebraMapInProof * (σ + 1)) ∧ dist y (negCoordinateFiltration w.W I) ≤ δ ∧
      ∀ P ∈ w.submoduleAddSubmonoid, dist (w.polynomialIdentity P y) (negCoordinateFiltration (w.A.res P) I) ≤ δ := by
  exact isRatLePrimes_2 w (submoduleCondition I) hσ hδ hδ₁ hn

end ZeroFreeHalfPlane.Field.QuantitativeImpl
