module

public import P.EntropyEstimates.ShiftedEntropyInequality.ScInvAnti
import P.EntropyEstimates.ShiftedEntropyInequality.ExistsNeZeroLog2
import P.EntropyEstimates.ShiftedEntropyInequality.PadicAlgClMono
import P.GaloisPrimeEstimates.DigitExpansions.IsRatLePrimes
import P.GaloisPrimeEstimates.DigitExpansions.IsRatLeDist
import P.GaloisPrimeEstimates.DigitExpansions.IsRatLeSqrt
import P.ResidueConePoints.TransvectionCones.AppIncGt
import P.Framework.PrimePowerFiltrations.EquivariantRules.ShiftProj
import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import P.Framework.PrimePowerFiltrations.EquivariantRules.SubmoduleMatrix
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.IndicatorConeTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

section NumberFieldLogHeightCondition

theorem logLeCard_2 {κ m : ℕ} (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)] {L : ℝ}
    (hL : ∀ i, Real.log (Q i) ≤ L) :
    Real.log (Fintype.card (AffineHeightSubfieldCondition (κ := κ) Q)) ≤ (κ * (m + 1) : ℕ) * L := by
  have hpos : ∀ α : matrixInProof_2 κ m, (Q α.2 : ℝ) ≠ 0 := fun α => by exact_mod_cast NeZero.ne (Q α.2)
  rw [Fintype.card_pi]
  simp only [ZMod.card]
  rw [Nat.cast_prod, Real.log_prod fun α _ => hpos α]
  calc ∑ α : matrixInProof_2 κ m, Real.log (Q α.2) ≤ ∑ _α : matrixInProof_2 κ m, L := Finset.sum_le_sum fun α _ => hL α.2
    _ = (κ * (m + 1) : ℕ) * L := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp [matrixInProof_2, Fintype.card_prod, Fintype.card_fin]

theorem leTransPowLePowRightLe_3 (sc : UltrafilterTendstoAtTopRepData) (hT : (10 : ℝ) ^ 5000 ≤ sc.T) : 270 / sc.T ≤ ResidueFamilyEstimates.oneInProof sc 3 := by
  have hPowLeT_3 : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by positivity) hPowLeT_3
  clear hT
  set u := sc.T ^ ((1 : ℝ) / 27) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hT0Impl _
  have hPowIdentity_470 : u ^ 27 = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num
  have hErrBound : ResidueFamilyEstimates.oneInProof sc 3 = u⁻¹ := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [hu, ← Real.rpow_neg hT0Impl.le]
    norm_num
  have hu2 : 2 ≤ u := by
    by_contra h
    push_neg at h
    have h1 : u ^ 27 < 2 ^ 27 := pow_lt_pow_left₀ h hu0.le (by norm_num)
    have h2 : (2 : ℝ) ^ 27 < 10 ^ 9 := by norm_num
    linarith
  have memComplSingletonIff_7 : (2 : ℝ) ^ 26 ≤ u ^ 26 := pow_le_pow_left₀ (by norm_num) hu2 26
  have hk : u⁻¹ * u ^ 27 = u ^ 26 := by
    field_simp
  rw [hErrBound, ← hPowIdentity_470, div_le_iff₀ (by positivity), hk]
  linarith

theorem leTransSumLeSum_4 {m : ℕ} {K K' : ℝ} (hK : K' ≤ K) {Q : Fin (m + 1) → ℕ} (hQ : UnivFilterCondition_2 K Q) :
    UnivFilterCondition_2 K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (hQ i)
  exact mul_le_mul_of_nonneg_left hK (by positivity)

theorem logPos_49 {T θ : ℝ} (hT : 100 ≤ T) (hValuePos_26 : 0 ≤ θ) (expInProof_156 : θ ≤ 5 * T) :
    0 < 1 / T ^ 2 ∧ 1 / T ^ 2 ≤ 1 / 10 ^ 4 ∧ 1 / T ^ 2 ≤ 1 / T ∧ θ * (1 / T ^ 2) ≤ 5 / T ∧
      θ * (20 * T * (1 + Real.log (T / (1 / T ^ 2)))) ≤ 400 * T ^ 3 ∧
      0 ≤ 20 * T * (1 + Real.log (T / (1 / T ^ 2))) ∧ θ * (2000 * (T + 1)) ≤ 20000 * T ^ 2 := by
  have hT0Impl : (0 : ℝ) < T := by linarith
  have hT2Impl : (10 : ℝ) ^ 4 ≤ T ^ 2 := by nlinarith
  have e3Impl : T / (1 / T ^ 2) = T ^ 3 := by field_simp
  have hLogBound_37 : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hT0Impl).trans (by linarith)
  have hLogEqLogNonneg_5 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hRs : 20 * T * (1 + Real.log (T / (1 / T ^ 2))) ≤ 80 * T ^ 2 := by
    rw [e3Impl, Real.log_pow]
    push_cast
    nlinarith
  have hValueNonneg_81 : 0 ≤ 20 * T * (1 + Real.log (T / (1 / T ^ 2))) := by
    rw [e3Impl, Real.log_pow]
    push_cast
    positivity
  refine ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hT2Impl,
    one_div_le_one_div_of_le hT0Impl (by nlinarith), ?_, ?_, hValueNonneg_81, ?_⟩
  · rw [mul_one_div, div_le_div_iff₀ (by positivity) hT0Impl]
    nlinarith
  · have := mul_le_mul expInProof_156 hRs hValueNonneg_81 (by linarith)
    nlinarith
  · have := mul_le_mul expInProof_156 (show 2000 * (T + 1) ≤ 4000 * T by linarith) (by positivity) (by linarith)
    nlinarith

theorem logBound_517 {T G adjoinRange_35 logBound_713 : ℝ} (hT : 100 ≤ T) (hIndepGt : T ≤ G) (hPowBound_113 : adjoinRange_35 ≤ 400 * T ^ 3) (hValueNonneg_154 : 0 ≤ adjoinRange_35)
    (hMulNeg : logBound_713 ≤ 20000 * T ^ 2) :
    100 ≤ G ^ 30 ∧ 1 / G ^ 30 ≤ 1 / T ^ 2 ∧ G ^ 10 ≤ G ^ 30 ∧ adjoinRange_35 ≤ G ^ 30 ∧ logBound_713 ≤ G ^ 30 ∧
      G ^ 10 + adjoinRange_35 + 1 / T ^ 2 ≤ G ^ 30 ∧
      G ^ 10 + logBound_713 + 10 ^ 4 * (G ^ 10 + adjoinRange_35 + 1) * Real.log (G ^ 30) ≤ G ^ 30 ∧
      0 < ⌈G ^ 26⌉₊ ∧ (⌈G ^ 26⌉₊ : ℝ) ≤ G ^ 30 ∧
      2 * (G ^ 10 + adjoinRange_35 + 1 / T ^ 2) / Real.sqrt (⌈G ^ 26⌉₊ : ℝ) ≤ 4 / T ∧
      2 * (G ^ 10 + adjoinRange_35 + 1 / T ^ 2) / Real.sqrt ((⌈G ^ 26⌉₊ : ℝ) * (1 / 32)) ≤ 4 / T := by
  have hT0Impl : (0 : ℝ) < T := by linarith
  have hG0Impl : (0 : ℝ) < G := by linarith
  have hG1Impl : (1 : ℝ) ≤ G := by linarith
  have hScEqLeTrans : (100 : ℝ) ≤ G := by linarith
  have coefficientNormMvPolynomial : T ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ hT0Impl.le hIndepGt 3
  have hPowEqPowLePowLeft_34 : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ hT0Impl.le hIndepGt 2
  have hG3 : (10 : ℝ) ^ 6 ≤ G ^ 3 :=
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ G ^ 3 := pow_le_pow_left₀ (by norm_num) hScEqLeTrans 3
  have hG2Impl : (10 : ℝ) ^ 4 ≤ G ^ 2 :=
    calc (10 : ℝ) ^ 4 = 100 ^ 2 := by norm_num
      _ ≤ G ^ 2 := pow_le_pow_left₀ (by norm_num) hScEqLeTrans 2
  have hPowEqLeTrans_13 : 10 ^ 6 * G ^ 3 ≤ G ^ 10 :=
    calc 10 ^ 6 * G ^ 3 ≤ G ^ 7 * G ^ 3 :=
          mul_le_mul_of_nonneg_right (hG3.trans (pow_le_pow_right₀ hG1Impl (by norm_num))) (by positivity)
      _ = G ^ 10 := by ring
  have hPowEqPowLePowRight_157 : G ^ 10 ≤ G ^ 30 := pow_le_pow_right₀ hG1Impl (by norm_num)
  have hPowEqPowLePowRight_199 : G ^ 15 ≤ G ^ 30 := pow_le_pow_right₀ hG1Impl (by norm_num)
  have hδ : 1 / T ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have aevalInProof_82 : G ^ 10 + adjoinRange_35 + 1 / T ^ 2 ≤ 2 * G ^ 10 := by nlinarith
  have hCardIdentity_14 : 2 * G ^ 10 ≤ G ^ 30 :=
    calc 2 * G ^ 10 ≤ G ^ 20 * G ^ 10 :=
          mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hScEqLeTrans 20))
            (by positivity)
      _ = G ^ 30 := by ring
  have hMulIdentity_137 : logBound_713 ≤ G ^ 10 := by
    have : G ^ 2 ≤ G ^ 3 := pow_le_pow_right₀ hG1Impl (by norm_num)
    nlinarith
  have hLogBound_40 : Real.log (G ^ 30) ≤ 30 * G := by
    rw [Real.log_pow]; push_cast
    nlinarith [Real.log_le_sub_one_of_pos hG0Impl]
  have hLogEqLogNonneg_73 : 0 ≤ Real.log (G ^ 30) := Real.log_nonneg (one_le_pow₀ hG1Impl)
  have hBuImpl : G ^ 10 + logBound_713 + 10 ^ 4 * (G ^ 10 + adjoinRange_35 + 1) * Real.log (G ^ 30) ≤ G ^ 30 := by
    have h1 : G ^ 10 + adjoinRange_35 + 1 ≤ 2 * G ^ 10 := by nlinarith
    have h2 : 10 ^ 4 * (G ^ 10 + adjoinRange_35 + 1) * Real.log (G ^ 30) ≤ 10 ^ 4 * (2 * G ^ 10) * (30 * G) :=
      mul_le_mul (by linarith) hLogBound_40 hLogEqLogNonneg_73 (by positivity)
    have h3 : 10 ^ 4 * (2 * G ^ 10) * (30 * G) ≤ G ^ 14 :=
      calc 10 ^ 4 * (2 * G ^ 10) * (30 * G) = 6 * 10 ^ 5 * (G * G ^ 10) := by ring
        _ ≤ G ^ 3 * (G * G ^ 10) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = G ^ 14 := by ring
    have h5 : 2 * G ^ 10 ≤ G ^ 14 :=
      calc 2 * G ^ 10 ≤ G ^ 4 * G ^ 10 :=
            mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hScEqLeTrans 4))
              (by positivity)
        _ = G ^ 14 := by ring
    have h6Impl : 2 * G ^ 14 ≤ G ^ 15 :=
      calc 2 * G ^ 14 ≤ G * G ^ 14 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = G ^ 15 := by ring
    linarith
  have hPowEqLeCeil_16 : G ^ 26 ≤ (⌈G ^ 26⌉₊ : ℝ) := Nat.le_ceil _
  have inlInr : 0 < ⌈G ^ 26⌉₊ := by
    have : (0 : ℝ) < ⌈G ^ 26⌉₊ := lt_of_lt_of_le (by positivity) hPowEqLeCeil_16
    exact_mod_cast this
  have hNS : (⌈G ^ 26⌉₊ : ℝ) ≤ G ^ 30 := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ G ^ 26 by positivity)
    have h2 : G ^ 26 + 1 ≤ G ^ 30 :=
      calc G ^ 26 + 1 ≤ G ^ 26 + G ^ 26 := by linarith [one_le_pow₀ (n := 26) hG1Impl]
        _ = 2 * G ^ 26 := by ring
        _ ≤ G ^ 4 * G ^ 26 :=
          mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hScEqLeTrans 4))
            (by positivity)
        _ = G ^ 30 := by ring
    linarith
  have hPowEqPowLePowRight_52 : (G ^ 12) ^ 2 ≤ (⌈G ^ 26⌉₊ : ℝ) * (1 / 32) := by
    have e : G ^ 26 * (1 / 32) = G ^ 2 / 32 * (G ^ 12) ^ 2 := by ring
    have h1 : (G ^ 12) ^ 2 ≤ G ^ 26 * (1 / 32) := by
      rw [e]
      have : (1 : ℝ) ≤ G ^ 2 / 32 := by rw [le_div_iff₀ (by norm_num)]; linarith
      nlinarith [pow_pos hG0Impl 12]
    nlinarith
  have hsq2 : G ^ 12 ≤ Real.sqrt ((⌈G ^ 26⌉₊ : ℝ) * (1 / 32)) := by
    rw [← Real.sqrt_sq (pow_pos hG0Impl 12).le]; exact Real.sqrt_le_sqrt hPowEqPowLePowRight_52
  have hsq1 : G ^ 12 ≤ Real.sqrt (⌈G ^ 26⌉₊ : ℝ) :=
    hsq2.trans (Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) ⌈G ^ 26⌉₊]))
  have hq : ∀ q : ℝ, G ^ 12 ≤ q → 2 * (G ^ 10 + adjoinRange_35 + 1 / T ^ 2) / q ≤ 4 / T := by
    intro q hq
    have hq0Impl : 0 < q := lt_of_lt_of_le (by positivity) hq
    rw [div_le_div_iff₀ hq0Impl hT0Impl]
    have h1 : T * G ^ 10 ≤ G ^ 12 :=
      calc T * G ^ 10 ≤ G ^ 2 * G ^ 10 :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = G ^ 12 := by ring
    have h2 : 2 * (G ^ 10 + adjoinRange_35 + 1 / T ^ 2) * T ≤ 4 * G ^ 12 := by nlinarith
    nlinarith
  exact ⟨by nlinarith, one_div_le_one_div_of_le (by positivity) (hPowEqPowLePowLeft_34.trans (pow_le_pow_right₀ hG1Impl (by norm_num))),
    hPowEqPowLePowRight_157, by nlinarith, by linarith, aevalInProof_82.trans hCardIdentity_14, hBuImpl, inlInr, hNS, hq _ hsq1, hq _ hsq2⟩

end NumberFieldLogHeightCondition

section scInProof_15

variable {K : Type} [Field K] {W : GaussianGeometry K} (c : Core W)

theorem distBound_268 {Γ : Type} {X : MixedSampleSpace → Γ} {evalFinrankIdentity : FamElimInrDepNilData} (hB : evalFinrankIdentity.Is X) (θ : ℝ≥0) {q : PartitionPath MixedAlphabetIndex} (hq : q.IsFinitelySupportedFiltration)
    (hneg : evalFinrankIdentity.existsCharZeroIsAlgClosed c.W' = c.W'.F q) {a μ μ' ρ σ : W.M.F} (ha : IsFixedByStabilizer X a) {δ₁ e δ δ₂ : ℝ}
    (h1 : dist μ (ρ ⊞₂ θ • σ) ≤ δ₁) (h2 : dist ρ a ≤ e) (h3 : dist σ (W.F q) ≤ δ)
    (h4 : ∀ z : c.W'.M.F, dist μ' (c.evalEqZero_2 (projFixedByStabilizer X z)) ≤ dist μ (c.evalEqZero_2 z) + δ₂)
    (y : c.W'.M.F) (hy : SubmoduleMatrixSubmoduleSize y) :
    dist μ' (c.evalEqZero_2 (aevalEqRange c.W' θ y)) ≤ 3 * dist a (c.evalEqZero_2 y) + (δ₁ + e + θ * δ + δ₂) := by
  have hloc : Loc X := hB.detLog
  set y' := projFixedByStabilizer X y with hy'
  have hCastToBlocks : IsFixedByStabilizer X y' := InjInjectivePadicValNatData.submoduleMatrix_11 X y
  have hIncDistinct : c.evalEqZero_2 y' = projFixedByStabilizer X (c.evalEqZero_2 y) := ZeroFreeHalfPlane.eqOfForallDistLeLiftEq c hloc y
  have hda : dist a (c.evalEqZero_2 y') ≤ dist a (c.evalEqZero_2 y) := by
    have hl := (IsCompleteCAT0.lipschitzWithProj ((submoduleMatrixIsClosed X).1.projIdentitySmul (submoduleMatrixIsClosed X).2)).dist_le_mul a (c.evalEqZero_2 y)
    have hpa : projFixedByStabilizer X a = a := InjInjectivePadicValNatData.vIdentity_5 ha
    rw [hIncDistinct]
    calc dist a (projFixedByStabilizer X (c.evalEqZero_2 y)) = dist (projFixedByStabilizer X a) (projFixedByStabilizer X (c.evalEqZero_2 y)) := by rw [hpa]
      _ ≤ dist a (c.evalEqZero_2 y) := by simpa [projFixedByStabilizer] using hl
  have hyyImpl : dist y' y ≤ 2 * dist a (c.evalEqZero_2 y) := by
    rw [← c.isometryInProof.dist_eq]
    have := dist_triangle (c.evalEqZero_2 y') a (c.evalEqZero_2 y)
    rw [dist_comm (c.evalEqZero_2 y') a] at this
    linarith
  have hEval_5 : aevalEqRange c.W' θ y' = projFixedByStabilizer X (y' ⊞₂ θ • c.W'.F q) := by
    rw [iocIdentity hB hCastToBlocks θ, hneg]
  have hz : c.evalEqZero_2 (y' ⊞₂ θ • c.W'.F q) = c.evalEqZero_2 y' ⊞₂ θ • W.F q := by
    rw [c.coneIdentityMatrixEq, c.isometryDistEqEq]
    congr 2
    exact c.F q hq
  have hμ : dist μ (c.evalEqZero_2 (y' ⊞₂ θ • c.W'.F q)) ≤ δ₁ + (e + dist a (c.evalEqZero_2 y) + θ * δ) := by
    rw [hz]
    have hb := RadialMetricAction.distBound ρ (θ • σ) (c.evalEqZero_2 y') (θ • W.F q)
    rw [RadialMetricAction.distIdentity] at hb
    have hρ := dist_triangle ρ a (c.evalEqZero_2 y')
    have hθ := mul_le_mul_of_nonneg_left h3 (NNReal.coe_nonneg θ)
    linarith [dist_triangle μ (ρ ⊞₂ θ • σ) (c.evalEqZero_2 y' ⊞₂ θ • W.F q)]
  have hstepImpl := h4 (y' ⊞₂ θ • c.W'.F q)
  rw [← hEval_5] at hstepImpl
  have hlip : dist (aevalEqRange c.W' θ y') (aevalEqRange c.W' θ y) ≤ dist y' y := distBound_25 (IsFixedByStabilizer.impMono hCastToBlocks hloc) hy θ
  rw [← c.isometryInProof.dist_eq] at hlip
  have hd0Impl : 0 ≤ dist a (c.evalEqZero_2 y) := dist_nonneg
  linarith [dist_triangle μ' (c.evalEqZero_2 (aevalEqRange c.W' θ y')) (c.evalEqZero_2 (aevalEqRange c.W' θ y))]

end scInProof_15

section PairMemDomUpperData

set_option maxHeartbeats 800000 in
theorem coreGt (w : ZeroFreeHalfPlane.PairMemDomUpperData) (ω : TotalDegreeRegularCondition) {Γ : Type} [Fintype Γ] {X : MixedSampleSpace → Γ} (hX : IsUniformLocal X)
    {x : w.A.M.F} (hx : IsFixedByStabilizer X x) {T G : ℝ} (hT : 100 ≤ T) (hIndepGt : T ≤ G) (hΛ : G ^ 4200 ≤ ω.Λ)
    (hcard : Real.log (Fintype.card Γ) ≤ T ^ 2) {r₀ : w.A.M.F} (hr₀ : IsRat w.d r₀ (G ^ 10) (G ^ 10))
    (hDistBound_20 : dist r₀ x ≤ 100 / T) (θ : ℝ≥0) (expInProof_156 : (θ : ℝ) ≤ 5 * T) :
    ω.EvalGtNcardCondition (1 / 16) fun P => ∀ y : (w.core P).W'.M.F, SubmoduleMatrixSubmoduleSize y →
      dist (w.A.reduceFiltration P (aevalEqRange w.A.toGaussianGeometry θ x)) ((w.core P).evalEqZero_2 (aevalEqRange (w.core P).W' θ y)) ≤
        3 * dist (w.A.reduceFiltration P x) ((w.core P).evalEqZero_2 y) + 270 / T := by
  have hT0Impl : (0 : ℝ) < T := by linarith
  have hG0Impl : (0 : ℝ) < G := by linarith
  have hG1Impl : (1 : ℝ) ≤ G := by linarith
  have hValuePos_26 : (0 : ℝ) ≤ θ := NNReal.coe_nonneg θ
  have hind : ResidueGeometry.Indep X (fun _ : MixedSampleSpace => ()) := by
    refine ⟨hX.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => ?_⟩
    rw [ExportDependsOnTheory.oneIdentity_10 (A := fun ω => (fun _ : MixedSampleSpace => ()) ω = z) (fun _ => Subsingleton.elim _ _),
      mul_one]
    exact ExportDependsOnTheory.propextSubmoduleEq (fun ω => ⟨fun h => h.1, fun h => ⟨h, Subsingleton.elim _ _⟩⟩)
  obtain ⟨evalFinrankIdentity, topInProof_63, -⟩ := IsUniformLocal.rangeIdentity hX hind
  have hMatrixNonneg_4 : ((PartitionPath.negativeStep ⊤ evalFinrankIdentity.I).move evalFinrankIdentity.g.1).IsFinitelySupportedFiltration := (submoduleCondition evalFinrankIdentity.I).move evalFinrankIdentity.g.2
  have hScInProof_25 : ∀ {K' : Type} [Field K'] (W : GaussianGeometry K'),
      evalFinrankIdentity.existsCharZeroIsAlgClosed W = W.F ((PartitionPath.negativeStep ⊤ evalFinrankIdentity.I).move evalFinrankIdentity.g.1) := by
    intro K' _ W
    rw [FamElimInrDepNilData.existsCharZeroIsAlgClosed, negCoordinateFiltration]
    exact moveIdentity_2 evalFinrankIdentity.g (submoduleCondition evalFinrankIdentity.I)
  have hCutEqMin : aevalEqRange w.A.toGaussianGeometry θ x =
      projFixedByStabilizer X (x ⊞₂ θ • w.A.toGaussianGeometry.F ((PartitionPath.negativeStep ⊤ evalFinrankIdentity.I).move evalFinrankIdentity.g.1)) := by
    rw [iocIdentity topInProof_63 hx θ, hScInProof_25]
  have hAddBound_16 : radius (entropyFiltration w.A.toGaussianGeometry X) ≤ T := by
    have h2 : radius (entropyFiltration w.A.toGaussianGeometry X) ^ 2 ≤ T ^ 2 := by
      rw [radius_sq_entropyFiltration_eq_entropy hX.1, IsUniformLocal.H hX]; exact hcard
    nlinarith [valueNonneg (entropyFiltration w.A.toGaussianGeometry X)]
  have hnN : radius (evalFinrankIdentity.existsCharZeroIsAlgClosed w.A.toGaussianGeometry) = radius (entropyFiltration w.A.toGaussianGeometry X) := by
    have ho : evalFinrankIdentity.top w.A.toGaussianGeometry ⊞₂ evalFinrankIdentity.existsCharZeroIsAlgClosed w.A.toGaussianGeometry = 0 := FamElimInrDepNilData.topInProof (W := w.A.toGaussianGeometry) evalFinrankIdentity
    have e := distIdentity_4 (evalFinrankIdentity.top w.A.toGaussianGeometry) (evalFinrankIdentity.existsCharZeroIsAlgClosed w.A.toGaussianGeometry)
    rw [ho] at e
    have e2 := distIdentity_4 (0 : w.A.M.F) (evalFinrankIdentity.top w.A.toGaussianGeometry)
    rw [xIdentity] at e2
    rw [← e, dist_comm, e2, FamElimInrDepNilData.Is.top topInProof_63]
  obtain ⟨hValueNonneg, hδ1, hTBound_4, idealInProof_70, hPowBound_113, hValueNonneg_81, hMulNeg⟩ := logPos_49 hT hValuePos_26 expInProof_156
  obtain ⟨s, hs, hsdImpl, hsP⟩ := isRatLePrimes_2 w.bGt hMatrixNonneg_4 (σ := T) (by linarith) hValueNonneg (by linarith)
    (by rw [← hScInProof_25, hnN]; exact hAddBound_16)
  have hθs := IsRat.smul w.bGt hs θ
  obtain ⟨hSBound_3, hMulEqFieldSimp, hPowEqPowLePowRight_157, hInlInr_7, hInlInr_6, hInlInr_13, hBuImpl, inlInr, hNS, hq1Impl, hq2Impl⟩ :=
    logBound_517 hT hIndepGt hPowBound_113 (mul_nonneg hValuePos_26 hValueNonneg_81) hMulNeg
  have hMatrix : (G ^ 30) ^ 10 ≤ ω.Λ := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ hG1Impl (by norm_num)).trans hΛ
  have hPowEqBy_664 : (G ^ 30) ^ 140 ≤ ω.Λ := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ hG1Impl (by norm_num)).trans hΛ
  obtain ⟨u, hu, hud, huM⟩ := isRatLeDist w.bGt ω hSBound_3 hMulEqFieldSimp (by linarith) hPowEqPowLePowRight_157 hInlInr_7 hPowEqPowLePowRight_157 hInlInr_6 hMatrix hr₀ hθs
  obtain ⟨u', hu', hHu_10, hHu_13⟩ := w.isRatLeSqrt_2 ω hSBound_3 hMulEqFieldSimp (by linarith) hInlInr_13 hBuImpl hX.1 hu
    inlInr hNS (σ := 1 / 32) (by norm_num) (by norm_num) hPowEqBy_664
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω huM hHu_13) (by linarith) fun P _ hP => ?_
  obtain ⟨⟨hb1, -⟩, hsh⟩ := hP
  intro y hy
  have hw : dist (aevalEqRange w.A.toGaussianGeometry θ x) u' ≤ 100 / T + θ * (1 / T ^ 2) + 2 * (1 / T ^ 2) + 4 / T := by
    rw [hCutEqMin]
    have hl := (IsCompleteCAT0.lipschitzWithProj ((submoduleMatrixIsClosed X).1.projIdentitySmul (submoduleMatrixIsClosed X).2)).dist_le_mul
      (x ⊞₂ θ • w.A.toGaussianGeometry.F ((PartitionPath.negativeStep ⊤ evalFinrankIdentity.I).move evalFinrankIdentity.g.1)) u
    have hl' : dist (projFixedByStabilizer X (x ⊞₂ θ • w.A.toGaussianGeometry.F ((PartitionPath.negativeStep ⊤ evalFinrankIdentity.I).move evalFinrankIdentity.g.1))) (projFixedByStabilizer X u) ≤
        dist (x ⊞₂ θ • w.A.toGaussianGeometry.F ((PartitionPath.negativeStep ⊤ evalFinrankIdentity.I).move evalFinrankIdentity.g.1)) u := by simpa [projFixedByStabilizer] using hl
    have hb := RadialMetricAction.distBound x (θ • w.A.toGaussianGeometry.F ((PartitionPath.negativeStep ⊤ evalFinrankIdentity.I).move evalFinrankIdentity.g.1)) r₀ (θ • s)
    rw [RadialMetricAction.distIdentity] at hb
    have hs' : dist (w.A.toGaussianGeometry.F ((PartitionPath.negativeStep ⊤ evalFinrankIdentity.I).move evalFinrankIdentity.g.1)) s ≤ (1 / T ^ 2) := by
      rw [dist_comm]; exact hsdImpl
    have hMulLeMulOfNonnegLeftIdentity_64 := mul_le_mul_of_nonneg_left hs' hValuePos_26
    have t1 := dist_triangle (x ⊞₂ θ • w.A.toGaussianGeometry.F ((PartitionPath.negativeStep ⊤ evalFinrankIdentity.I).move evalFinrankIdentity.g.1)) (r₀ ⊞₂ θ • s) u
    have t2 := dist_triangle (projFixedByStabilizer X (x ⊞₂ θ • w.A.toGaussianGeometry.F ((PartitionPath.negativeStep ⊤ evalFinrankIdentity.I).move evalFinrankIdentity.g.1))) (projFixedByStabilizer X u) u'
    rw [dist_comm r₀ x] at hDistBound_20
    rw [dist_comm (r₀ ⊞₂ θ • s) u, dist_comm (projFixedByStabilizer X u) u'] at *
    linarith
  have hred : dist (w.A.reduceFiltration P (aevalEqRange w.A.toGaussianGeometry θ x)) (w.A.reduceFiltration P u') ≤
      100 / T + θ * (1 / T ^ 2) + 2 * (1 / T ^ 2) + 4 / T := (distBound_3 P _ _).trans hw
  have ha : IsFixedByStabilizer X (w.A.reduceFiltration P x) := by
    intro g hg
    rw [← resIdentity_7, hx g hg]
  have h1 : dist (w.A.reduceFiltration P u) (w.A.reduceFiltration P r₀ ⊞₂ θ • w.A.reduceFiltration P s) ≤ (1 / T ^ 2) := by
    rw [← ArithmeticGaussianGeometry.resIdentity]; exact hb1
  have h2 : dist (w.A.reduceFiltration P r₀) (w.A.reduceFiltration P x) ≤ 100 / T := (distBound_3 P r₀ x).trans hDistBound_20
  have hc := distBound_268 (w.core P) topInProof_63 θ hMatrixNonneg_4 (hScInProof_25 _) ha h1 h2 (hsP P) hsh y hy
  have hTi : 0 ≤ 1 / T := by positivity
  have ncardInProof_7 : 100 / T = 100 * (1 / T) := by ring
  have hMulIdentity_475 : 270 / T = 270 * (1 / T) := by ring
  have hMulIdentity_423 : 4 / T = 4 * (1 / T) := by ring
  have hMulIdentity_217 : 5 / T = 5 * (1 / T) := by ring
  linarith [dist_triangle (w.A.reduceFiltration P (aevalEqRange w.A.toGaussianGeometry θ x)) (w.A.reduceFiltration P u')
    ((w.core P).evalEqZero_2 (aevalEqRange (w.core P).W' θ y))]

end PairMemDomUpperData

theorem neZeroLeSc_3 (hH : NeZeroMeasurableConditionCondition) : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : UltrafilterTendstoAtTopRepData, padicAlgCl c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], UnivFilterCondition_2 ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.AtTopMeasureCondition sc' (Q' i) (Cone.coneInProof_2 sc'.n ((iocExp g i₀ kl hMap).indicator fun _ => (1 : ℝ≥0))),
    ∀ B : MixedSampleSpace → AffineHeightSubfieldCondition (κ := κ) Q', IsUniformLocal B →
      sc.ω.EvalGtNcardCondition (1 / 16) fun P => ∀ y : (w.core P).W'.M.F, SubmoduleMatrixSubmoduleSize y →
        dist (w.A.reduceFiltration P ((famInProof_10 (κ := κ) ϖ R' K).Y B)) ((w.core P).evalEqZero_2 (aevalEqRange (w.core P).W' (5 * m) y)) ≤
          3 * dist (w.A.reduceFiltration P ((famInProof_3 ϖ R' fun v => famInProof_7 (κ := κ) K v).Y B)) ((w.core P).evalEqZero_2 y) + ResidueFamilyEstimates.oneInProof sc 3 := by
  obtain ⟨c₁, hc₁⟩ := ArtinLSeries.Filter.MeasureTheoryBigOperatorsTheory_2.existsNeZeroLog_3
  refine ⟨0, c₁ + 4300, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl hMap hS R' hR1 hR2Impl sc' hEImpl hω hT hG hn Q' _ hQ hLogLePow_12 K B hB
  have hRpowNonnegIdentity : 270 / sc.T ≤ ResidueFamilyEstimates.oneInProof sc 3 := leTransPowLePowRightLe_3 sc hE.subfieldIdentity_2.1
  have hΛ : sc.G ^ (c₁ + 4300) ≤ sc.ω.Λ := hE.hPowBound
  have hΘ := hS.leTransLe
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hMBound_6 : (m : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.hMLeR).trans hS.r_le
  have hPowLeT : ∀ k, k ≤ c₁ + 4300 → Θ ^ k ≤ sc.T := fun k hk =>
    (pow_le_pow_right₀ hOneStrictBound_2 hk).trans hS.hPowBound_7
  obtain ⟨⟨⟨-, -⟩, -, expInProof_150, hPowBound_72, -⟩, -, -, -⟩ := id hE
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hIndepGt : sc.T ≤ sc.G := sc.maxBound
  have hG1Impl : (1 : ℝ) ≤ sc.G := by linarith
  have isPreconnectedInProof_12 : sc.T ^ 2 ≤ sc.T ^ (c₁ + 4300) := pow_le_pow_right₀ (by linarith) (by omega)
  have hβ : sc.T ^ 2 ≤ g.β := isPreconnectedInProof_12.trans hPowBound_72
  have hELeK : Real.exp (i₀ * g.η) ≤ sc.T := by
    refine le_trans (Real.exp_le_exp.mpr ?_) expInProof_150
    have : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right i₀ hMap).trans hS.hAddBound_4
    exact mul_le_mul_of_nonneg_right this g.hValuePos_2.le
  have he1 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.hValuePos_2.le; positivity)
  have hLe_57 : sc'.T ≤ ϖ := by
    rw [hT, hS.hExpIdentity]
    have : sc.T ≤ 2 / 5 * g.β := by nlinarith
    nlinarith
  have hScEqBy_2 : (ϖ : ℝ) ≤ g.β * sc'.T := by
    rw [hT, hS.hExpIdentity]
    have filterInProof_54 : 0 ≤ g.β := g.hValuePos.le
    nlinarith
  have hBaseIdentity_4 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hPowEqLeTrans : Θ ^ 3 ≤ sc.T := hPowLeT 3 (by omega)
  have hMulLeT : (m : ℝ) ≤ sc.T := by nlinarith [pow_le_pow_right₀ hOneStrictBound_2 (show 1 ≤ 3 by omega)]
  have hx := (hc₁ w sc' g (hEImpl.mono (by omega)) Θ hΘ (by rw [hT]; exact hPowLeT c₁ (by omega)) κ m hS.hOneLeM
    hMBound_6 hS.realInProof_6 ϖ R' hLe_57 hScEqBy_2 (by rw [hG]; exact hR1) (by rw [hG]; exact hR2Impl) Q'
    (by rw [hT]; exact leTransSumLeSum_4 (pow_le_pow_right₀ hBaseIdentity_4 (by omega)) hQ) (by rw [hT]; exact hLogLePow_12)
    _ K B hB).1
  clear hc₁
  rw [hG, hT] at hx
  obtain ⟨r₀, hr₀, hDistBound_20⟩ := hx
  have hfix := (famInProof_3 ϖ R' fun v => famInProof_7 (κ := κ) K v).fix B hB
  have hcard : Real.log (Fintype.card (AffineHeightSubfieldCondition (κ := κ) Q')) ≤ sc.T ^ 2 := by
    refine (logLeCard_2 (κ := κ) (L := sc.T) Q' fun i => (hLogLePow_12 i).trans ?_).trans ?_
    · exact (half_le_self (by positivity)).trans (Real.rpow_le_self_of_one_le (by linarith) (by norm_num))
    · push_cast
      have hκ : (κ : ℝ) ≤ Θ := hS.realInProof_6
      have : (κ : ℝ) * (m + 1) ≤ sc.T := by
        have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (2 * Θ) := mul_le_mul hκ (by linarith) (by positivity) (by linarith)
        have h2 : Θ * (2 * Θ) ≤ Θ ^ 3 :=
          calc Θ * (2 * Θ) = 2 * Θ ^ 2 := by ring
            _ ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg Θ)
            _ = Θ ^ 3 := by ring
        linarith
      nlinarith
  have hValueNonneg_27 : sc.G ^ 4200 ≤ sc.ω.Λ := (pow_le_pow_right₀ hG1Impl (by omega)).trans hΛ
  have expInProof_156 : ((5 * (m : ℝ≥0) : ℝ≥0) : ℝ) ≤ 5 * sc.T := by push_cast; linarith
  have polynomialPadicAlgCl_2 := coreGt w sc.ω hB hfix hTBound_2 hIndepGt hValueNonneg_27 hcard hr₀ hDistBound_20 (5 * (m : ℝ≥0)) expInProof_156
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono _ polynomialPadicAlgCl_2 le_rfl fun P _ hP y hy => ?_
  have h := hP y hy
  have hxi : (famInProof_10 (κ := κ) ϖ R' K).Y B =
      aevalEqRange w.A.toGaussianGeometry (5 * (m : ℝ≥0)) ((famInProof_3 ϖ R' fun v => famInProof_7 (κ := κ) K v).Y B) := rfl
  rw [hxi]
  linarith

end ArtinLSeries.Filter.IndicatorConeTheory_2
