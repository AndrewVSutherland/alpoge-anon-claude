module
public import P.GaloisPrimeEstimates.DepthMeasures.ExistsLogCard
public import P.GaloisPrimeEstimates.DepthMeasures.IooEqLog
public import P.GaloisPrimeEstimates.DepthMeasures.MonotoneGtMul
public import P.GaloisPrimeEstimates.DepthMeasures.IccEqRange

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.DepTauCardDepData

open ZeroFreeHalfPlane.MaxLeMaxAntitoneTheory MeasureTheory Set ZeroFreeHalfPlane.SumIccSuccTopIntegralAddAdjacentTheory
open scoped ENNReal

def logInProof_32 (B₁ A a : ℕ) : ℝ := a * logInProof_9 B₁ / A

theorem logIcc {B₁ A : ℕ} (hB₁ : 2 ≤ B₁) (hA : 0 < A) {μ : ℝ} (hμ : 0 < μ) :
    |logInProof_9 B₁ / A * ∑ a ∈ Finset.Icc 1 A, depth (memIcc B₁) (logInProof_32 B₁ A a) μ / μ -
        memIcc B₁ / 96 * regularizedInv μ| ≤
      (1 + memIcc B₁ * logInProof_9 B₁ / A) * min 1 (1 / μ) := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have hZModDistinct_2 : (12 : ℝ) ≤ (memIcc B₁ : ℝ) := by
    have : (2 : ℝ) ≤ B₁ := by exact_mod_cast hB₁
    simp only [memIcc]; push_cast; linarith
  have hm : (0 : ℝ) < memIcc B₁ := by linarith
  have differentiableOnEqExp : 0 < Real.log (memIcc B₁ : ℝ) := Real.log_pos (by linarith)
  have mvPowerSeriesPderiv : 0 < logInProof_9 B₁ := by unfold logInProof_9; positivity
  have hLogEqUnfold : Real.log (memIcc B₁ : ℝ) ≤ logInProof_9 B₁ := by unfold logInProof_9; linarith
  have hf : Antitone fun c => depth (memIcc B₁) c μ := antitoneGtDepth hm μ
  have rEqZero : ∀ c, 0 ≤ depth (memIcc B₁) c μ := fun c => ENNReal.toReal_nonneg
  set h := logInProof_9 B₁ / A with hHEqSum
  have hh : 0 ≤ h := by positivity
  have coeffInProof_56 : (A : ℝ) * h = logInProof_9 B₁ := by rw [hHEqSum]; field_simp
  obtain ⟨hR1, hR2Impl⟩ := rangeBound_39 hf hh A
  rw [coeffInProof_56] at hR1 hR2Impl
  set F : ℕ → ℝ := fun k => depth (memIcc B₁) ((k : ℝ) * h) μ with hF
  set T := ∑ k ∈ Finset.range A, F (k + 1) with hT
  have hToNNRealEqBy_2 : h * T ≤ ∫ c in (0 : ℝ)..logInProof_9 B₁, depth (memIcc B₁) c μ := hR1
  have hSeqEqRange : ∑ k ∈ Finset.range A, F k = T + F 0 - F A := by
    have := Finset.sum_range_sub' F A
    rw [Finset.sum_sub_distrib] at this
    linarith
  have hDepthEqBy_2 : ∫ c in (0 : ℝ)..logInProof_9 B₁, depth (memIcc B₁) c μ ≤ h * (T + F 0 - F A) := by
    rw [← hSeqEqRange]; exact hR2Impl
  have hF0 : F 0 ≤ (memIcc B₁ : ℝ) * min μ 1 / 8 := by
    simp only [hF]; exact depthLeMin hm hμ
  have analyticAtInProof_74 : 0 ≤ F A := rEqZero _
  have hint := integrableOnGtDepth hm hμ
  have hsplit : ∫ c in Ioi 0, depth (memIcc B₁) c μ =
      (∫ c in (0 : ℝ)..logInProof_9 B₁, depth (memIcc B₁) c μ) +
        ∫ c in Ioi (logInProof_9 B₁), depth (memIcc B₁) c μ := by
    rw [intervalIntegral.integral_of_le mvPowerSeriesPderiv.le, ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi mvPowerSeriesPderiv.le)),
      Ioc_union_Ioi_eq_Ioi mvPowerSeriesPderiv.le]
  have hSumEqSumNonneg : 0 ≤ ∫ c in Ioi (logInProof_9 B₁), depth (memIcc B₁) c μ :=
    setIntegral_nonneg measurableSet_Ioi (fun c _ => rEqZero c)
  have hTorsionPointsIdentity := ioiLeMin (by linarith : (1 : ℝ) ≤ memIcc B₁) hμ hLogEqUnfold
  have coeffInProof_52 := ioiEqMax hm hμ
  rw [← mulEqMax_2 μ] at coeffInProof_52
  have hsum : ∑ a ∈ Finset.Icc 1 A, depth (memIcc B₁) (logInProof_32 B₁ A a) μ / μ = T / μ := by
    rw [← Finset.sum_div, iccEqRange_4]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hF, logInProof_32, hHEqSum]
    congr 1; push_cast; ring
  rw [hsum]
  have hminImpl : min 1 (1 / μ) = min μ 1 / μ := by rw [← min_div_div_right hμ.le, div_self hμ.ne']
  have hcoefImpl : (memIcc B₁ : ℝ) * logInProof_9 B₁ / A = memIcc B₁ * h := by rw [hHEqSum]; ring
  rw [hminImpl, hcoefImpl]
  have hkeyImpl : |h * T - μ * ((memIcc B₁ : ℝ) / 96 * regularizedInv μ)| ≤
      (1 + memIcc B₁ * h) * min μ 1 := by
    have e : μ * ((memIcc B₁ : ℝ) / 96 * regularizedInv μ) = ∫ c in Ioi 0, depth (memIcc B₁) c μ := by
      rw [coeffInProof_52]; ring
    rw [e, hsplit, abs_le]
    have hp : 0 ≤ (memIcc B₁ : ℝ) * h * min μ 1 := by positivity
    have hFInProof_5 : h * F 0 ≤ h * ((memIcc B₁ : ℝ) * min μ 1 / 8) := mul_le_mul_of_nonneg_left hF0 hh
    have hMulEqMulNonneg_86 : 0 ≤ h * F A := mul_nonneg hh analyticAtInProof_74
    have e2 : h * (T + F 0 - F A) = h * T + h * F 0 - h * F A := by ring
    have e3Impl : (1 + (memIcc B₁ : ℝ) * h) * min μ 1 = min μ 1 + (memIcc B₁ : ℝ) * h * min μ 1 := by ring
    have e4 : h * ((memIcc B₁ : ℝ) * min μ 1 / 8) = (memIcc B₁ : ℝ) * h * min μ 1 / 8 := by ring
    rw [e3Impl]
    constructor <;> linarith
  have e5 : h * (T / μ) - (memIcc B₁ : ℝ) / 96 * regularizedInv μ =
      (h * T - μ * ((memIcc B₁ : ℝ) / 96 * regularizedInv μ)) / μ := by
    field_simp
  rw [e5, abs_div, abs_of_pos hμ, mul_div_assoc']
  exact div_le_div_of_nonneg_right hkeyImpl hμ.le

theorem logIcc_2 {B₁ A : ℕ} (hB₁ : 2 ≤ B₁) (hA : memIcc B₁ ≤ A) {μ : ℝ}
    (hμ : 0 < μ) :
    |logInProof_9 B₁ / A * ∑ a ∈ Finset.Icc 1 A, (existsLogCard B₁ (logInProof_32 B₁ A a) μ : ℝ) -
        memIcc B₁ / 96 * regularizedInv μ| ≤ 7 * logInProof_9 B₁ + 1 := by
  have hZModDistinct_2 := memIccBound hB₁
  have hAr : (memIcc B₁ : ℝ) ≤ A := by exact_mod_cast hA
  have hA' : (0 : ℝ) < A := by linarith
  have hA0Impl : 0 < A := by exact_mod_cast hA'
  have mvPowerSeriesPderiv := logPos_11 hB₁
  have key := logIcc hB₁ hA0Impl hμ
  have htermImpl : ∀ a ∈ Finset.Icc 1 A,
      depth (memIcc B₁) (logInProof_32 B₁ A a) μ / μ ≤ existsLogCard B₁ (logInProof_32 B₁ A a) μ ∧
        (existsLogCard B₁ (logInProof_32 B₁ A a) μ : ℝ) ≤ depth (memIcc B₁) (logInProof_32 B₁ A a) μ / μ + 6 := by
    intro a _
    have hc : 0 ≤ logInProof_32 B₁ A a := by unfold logInProof_32; positivity
    have h1 := depthLeMul hB₁ hc hμ
    have h2 := mulLeDepth hB₁ hc hμ
    constructor
    · rw [div_le_iff₀ hμ]; linarith
    · rw [div_add' _ _ _ hμ.ne', le_div_iff₀ hμ]; linarith
  set polynomialInProof_4 := ∑ a ∈ Finset.Icc 1 A, depth (memIcc B₁) (logInProof_32 B₁ A a) μ / μ with hAdjoinMembership
  set L := ∑ a ∈ Finset.Icc 1 A, (existsLogCard B₁ (logInProof_32 B₁ A a) μ : ℝ) with hL
  have hs1 : polynomialInProof_4 ≤ L := Finset.sum_le_sum fun a ha => (htermImpl a ha).1
  have hs2Impl : L ≤ polynomialInProof_4 + A * 6 := by
    have := Finset.sum_le_sum fun a ha => (htermImpl a ha).2
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at this
    exact this
  set Ω := logInProof_9 B₁ with spaceBall
  have hc1 : Ω / A * polynomialInProof_4 ≤ Ω / A * L := mul_le_mul_of_nonneg_left hs1 (by positivity)
  have hc2Impl : Ω / A * L ≤ Ω / A * polynomialInProof_4 + 6 * Ω := by
    have := mul_le_mul_of_nonneg_left hs2Impl (by positivity : 0 ≤ Ω / A)
    have e : Ω / A * (polynomialInProof_4 + A * 6) = Ω / A * polynomialInProof_4 + 6 * Ω := by field_simp
    linarith
  have hmin1 : min 1 (1 / μ) ≤ 1 := min_le_left _ _
  have hMinpolyDistinct : 0 ≤ min 1 (1 / μ) := le_min zero_le_one (by positivity)
  have hIsUnitEqBy_5 : (memIcc B₁ : ℝ) * Ω / A ≤ Ω := by
    rw [div_le_iff₀ hA']; nlinarith
  have hE : (1 + (memIcc B₁ : ℝ) * Ω / A) * min 1 (1 / μ) ≤ 1 + Ω := by
    have h0 : 0 ≤ (memIcc B₁ : ℝ) * Ω / A := by positivity
    nlinarith
  rw [abs_le] at key ⊢
  constructor <;> linarith [key.1, key.2]

end ZeroFreeHalfPlane.DepTauCardDepData
