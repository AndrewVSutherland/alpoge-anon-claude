module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.DistLeAdd
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ZModElim
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ElimLeCard
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.TopBound
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ZModGt
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ExpIdentityTop
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.ExistsLocalResolutionDataTop

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

namespace NeZeroMeasureTheoryTheory

theorem distBound_271 {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {x₁ x₂ y₁ y₂ Φ R : X}
    {g Z T M K : ℝ} (hZImpl : 100 ≤ Z) (hK : 1 ≤ K) (hM : 1 ≤ M) (coefficientNormInProof : (K ^ 2 * Z ^ 4) ^ 2 ≤ T)
    (hT2Impl : K ^ 2 * Z ^ 4 * M * Z ^ 2 ≤ T) (hg : g ≤ Z ^ 3) (hn₁ : radius y₁ ^ 2 ≤ g + T⁻¹)
    (hn₂ : radius y₂ ^ 2 ≤ g + T⁻¹) (hΦ : dist Φ R ≤ √g + (K ^ 2 * Z ^ 4)⁻¹)
    (hi₁ : g - (K ^ 2 * Z ^ 4)⁻¹ ≤ conePairing Φ x₁) (hi₂ : g - (K ^ 2 * Z ^ 4)⁻¹ ≤ conePairing Φ x₂)
    (hd₁ : dist x₁ y₁ ≤ (T ^ 2)⁻¹) (hd₂ : dist x₂ y₂ ≤ (T ^ 2)⁻¹) (hR : radius R ≤ M * (Z * T))
    (hS : conePairing R (y₁ ⊞₂ y₂) ≤ radius (y₁ ⊞₂ y₂) * (K ^ 2 * Z ^ 4)⁻¹) : dist y₁ y₂ ≤ K⁻¹ := by
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = K ^ 2 * Z ^ 4 := ⟨_, rfl⟩
  rw [← hW] at coefficientNormInProof hT2Impl hΦ hi₁ hi₂ hS
  have hZ1 : 1 ≤ Z := by linarith
  have hPowEqLeSelfPow : 100 ≤ Z ^ 4 := hZImpl.trans (le_self_pow₀ hZ1 (by norm_num))
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hByIdentity_456 : 100 ≤ W := by
    rw [hW]
    have := mul_le_mul hK2 hPowEqLeSelfPow (by norm_num) (by linarith)
    linarith
  have hWpos : 0 < W := by linarith
  have hLtOfLtOfLeIdentity : 0 < T := lt_of_lt_of_le (pow_pos hWpos 2) coefficientNormInProof
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = W⁻¹ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = T⁻¹ := ⟨_, rfl⟩
  rw [← hw] at hΦ hi₁ hi₂ hS
  rw [← ht] at hn₁ hn₂
  have hw0 : 0 < w := by rw [hw]; exact inv_pos.2 hWpos
  have hw2Impl : w ≤ 1 / 100 := by
    rw [hw, one_div]
    exact inv_anti₀ (by norm_num) hByIdentity_456
  have ht0Impl : 0 < t := by rw [ht]; exact inv_pos.2 hLtOfLtOfLeIdentity
  have htwImpl : t ≤ w ^ 2 := by
    rw [ht, hw, inv_pow]
    exact inv_anti₀ (pow_pos hWpos 2) coefficientNormInProof
  have hww : w ^ 2 ≤ w / 100 := by
    have := mul_le_mul_of_nonneg_left hw2Impl hw0.le
    rw [sq]
    linarith
  have hEquivIdentity_4 : M * Z ^ 2 * t ≤ w := by
    rw [ht, hw, ← div_eq_mul_inv, div_le_iff₀ hLtOfLtOfLeIdentity, ← div_eq_inv_mul, le_div_iff₀ hWpos]
    linarith
  have tendstoFilter_6 : T * t = 1 := by rw [ht]; exact mul_inv_cancel₀ hLtOfLtOfLeIdentity.ne'
  have hd2Impl : (T ^ 2)⁻¹ = t ^ 2 := by rw [ht, inv_pow]
  rw [hd2Impl] at hd₁ hd₂
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √g := ⟨_, rfl⟩
  rw [← hs] at hΦ
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have hsZ : s ≤ Z ^ 2 := by
    have ltTransPolynomialIdentityLt : Z ^ 3 ≤ Z ^ 4 := pow_le_pow_right₀ hZ1 (by norm_num)
    calc s = √g := hs
      _ ≤ √((Z ^ 2) ^ 2) := Real.sqrt_le_sqrt (by linarith [show (Z ^ 2) ^ 2 = Z ^ 4 by ring])
      _ = Z ^ 2 := Real.sqrt_sq (by positivity)
  have hgs : g ≤ s ^ 2 ∧ s ^ 2 ≤ g + t := by
    rcases le_or_gt 0 g with hg0 | hg0
    · rw [hs, Real.sq_sqrt hg0]
      exact ⟨le_rfl, by linarith⟩
    · rw [hs, Real.sqrt_eq_zero_of_nonpos hg0.le]
      have := sq_nonneg (radius y₁)
      constructor <;> norm_num <;> linarith
  have hy : ∀ y : X, radius y ^ 2 ≤ g + t → radius y ≤ s + w := by
    intro y hy
    by_contra h
    push_neg at h
    have h1 := mul_self_lt_mul_self (add_nonneg hs0 hw0.le) h
    have h2 : (s + w) * (s + w) = s ^ 2 + w ^ 2 + 2 * (s * w) := by ring
    have h3 : radius y * radius y = radius y ^ 2 := by ring
    have h4 := mul_nonneg hs0 hw0.le
    linarith [hgs.1]
  have hq : ∀ x y : X, conePairing Φ x - (dist Φ R + radius R) * dist x y ≤ conePairing Φ y := by
    intro x y
    have q := matrixLeDist_3 Φ R x y
    have a := matrixLeDist_2 R x y
    have e : (dist Φ R + radius R) * dist x y = dist Φ R * dist x y + radius R * dist x y := by ring
    linarith [le_abs_self (conePairing R x - conePairing R y)]
  have hErrBound : ∀ x y : X, dist x y ≤ t ^ 2 → (dist Φ R + radius R) * dist x y ≤ 2 * w := by
    intro x y hxy
    have h0 := dist_nonneg (x := x) (y := y)
    have hR0Impl := valueNonneg R
    have hb : 0 ≤ Z ^ 2 + 1 + M * (Z * T) :=
      add_nonneg (by positivity) (mul_nonneg (by linarith) (mul_nonneg (by linarith) hLtOfLtOfLeIdentity.le))
    have h1 : (dist Φ R + radius R) * dist x y ≤ (Z ^ 2 + 1 + M * (Z * T)) * t ^ 2 :=
      mul_le_mul (by linarith) hxy h0 hb
    have h2 : (Z ^ 2 + 1 + M * (Z * T)) * t ^ 2 = (Z ^ 2 + 1) * t * t + M * Z * (T * t) * t := by ring
    rw [tendstoFilter_6, mul_one] at h2
    have h5 : Z ^ 2 * t ≤ M * Z ^ 2 * t := by
      have := mul_le_mul_of_nonneg_right hM (mul_nonneg (sq_nonneg Z) ht0Impl.le)
      linarith
    have h6Impl : (Z ^ 2 + 1) * t = Z ^ 2 * t + t := by ring
    have h3 : (Z ^ 2 + 1) * t ≤ 1 := by linarith
    have h7 := mul_le_mul_of_nonneg_right h3 ht0Impl.le
    have hp : 0 ≤ M * Z * t := mul_nonneg (mul_nonneg (by linarith) (by linarith)) ht0Impl.le
    have h8Impl := mul_le_mul_of_nonneg_left hZImpl hp
    have h9Impl : M * Z * t * Z = M * Z ^ 2 * t := by ring
    linarith
  have hy₁ := hy y₁ hn₁
  have hy₂ := hy y₂ hn₂
  have hDist_10 := hq x₁ y₁
  have hDist_9 := hq x₂ y₂
  have he₁ := hErrBound x₁ y₁ hd₁
  have he₂ := hErrBound x₂ y₂ hd₂
  have hb0Impl := valueNonneg (y₁ ⊞₂ y₂)
  have hS' := mul_le_mul_of_nonneg_left (show w ≤ 4 * w by linarith) hb0Impl
  have key := distLeAdd_48 (x₁ := y₁) (x₂ := y₂) (Φ := Φ) (R := R) (s := s) (ε := 4 * w) hs0
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith [hgs.2]) (by linarith [hgs.2])
    (by linarith)
  have hfin : 8 * (4 * w) * (3 * s + 2 * (4 * w) + 1) ≤ (K⁻¹) ^ 2 := by
    have hZ2 : 10000 ≤ Z ^ 2 := by
      have := mul_le_mul hZImpl hZImpl (by norm_num) (by linarith)
      rw [sq]
      linarith
    have hA : 3 * s + 2 * (4 * w) + 1 ≤ 4 * Z ^ 2 := by linarith
    have h1 := mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 8 * (4 * w))
    have hz : 128 * Z ^ 2 * (Z ^ 4)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (pow_pos (by linarith) 4)]
      have := mul_le_mul_of_nonneg_right (show (128 : ℝ) ≤ Z ^ 2 by linarith) (sq_nonneg Z)
      linarith [show Z ^ 4 = Z ^ 2 * Z ^ 2 by ring]
    have h2 : 128 * Z ^ 2 * w ≤ (K⁻¹) ^ 2 := by
      rw [hw, hW, inv_pow]
      calc 128 * Z ^ 2 * (K ^ 2 * Z ^ 4)⁻¹ = (K ^ 2)⁻¹ * (128 * Z ^ 2 * (Z ^ 4)⁻¹) := by
            rw [mul_inv]; ring
        _ ≤ (K ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left hz (by positivity)
        _ = (K ^ 2)⁻¹ := mul_one _
    have e : 8 * (4 * w) * (4 * Z ^ 2) = 128 * Z ^ 2 * w := by ring
    linarith
  exact (pow_le_pow_iff_left₀ dist_nonneg (inv_nonneg.2 (by linarith)) two_ne_zero).1 (key.trans hfin)

end NeZeroMeasureTheoryTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem midCells : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m r : ℕ) (a : MeasurableBddAboveCarrier L) {ν : Type} [Fintype ν] [DecidableEq ν] (b : ν → MeasurableBddAboveCarrier L) (q : ν → ℕ)
      [∀ i, NeZero (q i)] (elimInProof_4 : ∀ i, MixedSampleSpace → expIdentity E.w.D (q i)) (Ê : MixedSampleSpace → expIdentity E.w.D (E.P ^ r))
      (H₁ H₂ : MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)) (A₁ A₂ : MixedSampleSpace → expIdentity E.w.D E.top) (Φ : E.S.R.F),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → MeasurableBddAboveCarrier.subringInProof_3 E.g m a →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.MatrixPosCardBitsData m (b i) (q i)) →
      IsUniformLocal (fun ω => (Ê ω, H₁ ω, H₂ ω, fun i => elimInProof_4 i ω)) → IsUniformLocal A₁ → IsUniformLocal A₂ →
      eventProbability (fun ω => E.w.submoduleInProof_5 1 A₁ ω ≠ E.w.submoduleInProof_5 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.submoduleInProof_5 1 H₁ ω) ≤ E.sc.τ / 4 →
      eventProbability (fun ω => E.w.submoduleInProof_5 1 A₂ ω ≠ E.w.submoduleInProof_5 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.submoduleInProof_5 1 H₂ ω) ≤ E.sc.τ / 4 →
      dist Φ (E.S.polynomialIdentity (E.spanUniv b q elimInProof_4)) ≤ Real.sqrt (rangeIoi_5 m a a) + (E.Z ^ k')⁻¹ →
      rangeIoi_5 m a a - (E.Z ^ k')⁻¹ ≤ conePairing Φ (E.rangeInclusion a E.top A₁) →
      rangeIoi_5 m a a - (E.Z ^ k')⁻¹ ≤ conePairing Φ (E.rangeInclusion a E.top A₂) →
      E.TopSubmoduleCondition m r (E.Z ^ k)⁻¹ a := by
  intro κ k
  obtain ⟨c₁, hS⟩ := NeZeroMeasureTheoryTheory.submoduleMatrixLePow_2 (L := L) κ (2 * k + 4)
  obtain ⟨c₂, hN⟩ := NeZeroMeasureTheoryTheory.rangeInclusionLeAdd (L := L)
  obtain ⟨c₃, hNsImpl⟩ := NeZeroMeasureTheoryTheory.elimLeCard (L := L)
  obtain ⟨c₄, hG⟩ := NeZeroMeasureTheoryTheory.powBoundInProof_192 (L := L)
  obtain ⟨diagonalInProof_6, hF⟩ := NeZeroMeasureTheoryTheory.topBound_2 (L := L)
  obtain ⟨c₆, hA⟩ := NeZeroMeasureTheoryTheory.submoduleLeDist_2 (L := L)
  obtain ⟨hComputableGt_3, hInsertNotMem⟩ := NeZeroMeasureTheoryTheory.expIdentityEqTop (L := L)
  obtain ⟨hMapOfNatIdentity, hUp⟩ := NeZeroMeasureTheoryTheory.topGt_5 (L := L)
  obtain ⟨hLevelLamEqMulNonneg, extInProof⟩ := NeZeroMeasureTheoryTheory.topInProof_20 (L := L)
  obtain ⟨hLevel, hstalk⟩ := NeZeroMeasureTheoryTheory.submoduleMatrixGt (L := L)
  obtain ⟨hDist_14, hT⟩ := NeZeroMeasureTheoryTheory.existsLocalResolutionDataTop_2 (L := L)
  refine ⟨2 * k + 4, c₁ + c₂ + c₃ + c₄ + diagonalInProof_6 + c₆ + hComputableGt_3 + hMapOfNatIdentity + hLevelLamEqMulNonneg + hLevel + hDist_14 + (4 * k + κ + 20), ?_⟩
  intro E hE m r a ν _ _ b q _ elimInProof_4 Ê H₁ H₂ A₁ A₂ Φ hν hm1 realInProof_34 hmn ha hr hb hU hA₁ hA₂ hp₁ hp₂ hΦ hi₁ hi₂
  have ok : ∀ c' : ℕ, c' ≤ c₁ + c₂ + c₃ + c₄ + diagonalInProof_6 + c₆ + hComputableGt_3 + hMapOfNatIdentity + hLevelLamEqMulNonneg + hLevel + hDist_14 + (4 * k + κ + 20) →
      E.SubringLamCondition c' := fun c' h => LocalResolutionData.SubringLamCondition.mono h hE
  obtain ⟨hU', hNormLeExp, hHUInProof_3, hHUInProof_6, hUX⟩ := NeZeroMeasureTheoryTheory.zModGt_27 hU
  have elimSym_2 : E.MatrixPosCardBitsData m a E.top := hF E (ok _ (by omega)) m a hm1 hmn realInProof_34 ha
  have hu₁ := extInProof E (ok _ (by omega)) r Ê H₁ hr hHUInProof_3
  have hu₂ := extInProof E (ok _ (by omega)) r Ê H₂ hr hHUInProof_6
  have hDist_5 := hA E (ok _ (by omega)) m r a Ê H₁ A₁ elimSym_2 hr hHUInProof_3 hA₁ hp₁
  have hDist_6 := hA E (ok _ (by omega)) m r a Ê H₂ A₂ elimSym_2 hr hHUInProof_6 hA₂ hp₂
  have hn₁ := hN E (ok _ (by omega)) m E.top a (E.submoduleExpIdentity_3 r Ê H₁ E.top) elimSym_2 hu₁
  have hn₂ := hN E (ok _ (by omega)) m E.top a (E.submoduleExpIdentity_3 r Ê H₂ E.top) elimSym_2 hu₂
  have hfix := hstalk E (ok _ (by omega)) m r a Ê H₁ H₂ elimSym_2 hr hNormLeExp
  have hDistGtToNNReal := hS E (ok _ (by omega)) m b q elimInProof_4 (fun ω => (Ê ω, H₁ ω, H₂ ω)) _ hν hb hU' hfix
  have hnR := hNsImpl E (ok _ (by omega)) m b q elimInProof_4 hb hUX
  have transvectionInProof_6 := hG E (ok _ (by omega)) m a ha realInProof_34
  have hZImpl : 100 ≤ E.Z := E.hZBound
  have hZ1 : 1 ≤ E.Z := by linarith
  have hadmImpl : E.Z ^ (4 * k + κ + 20) ≤ E.sc.T := (ok _ (by omega)).2.1
  have hSubmoduleEqValuationSubring : (E.Z ^ k) ^ 2 * E.Z ^ 4 = E.Z ^ (2 * k + 4) := by ring
  have coefficientNormInProof : ((E.Z ^ k) ^ 2 * E.Z ^ 4) ^ 2 ≤ E.sc.T := by
    rw [hSubmoduleEqValuationSubring, ← pow_mul]
    exact (pow_le_pow_right₀ hZ1 (by omega)).trans hadmImpl
  have hT2Impl : (E.Z ^ k) ^ 2 * E.Z ^ 4 * E.Z ^ κ * E.Z ^ 2 ≤ E.sc.T := by
    rw [hSubmoduleEqValuationSubring, ← pow_add, ← pow_add]
    exact (pow_le_pow_right₀ hZ1 (by omega)).trans hadmImpl
  have hR : radius (E.S.polynomialIdentity (E.spanUniv b q elimInProof_4)) ≤ E.Z ^ κ * (E.Z * E.sc.T) :=
    hnR.trans (mul_le_mul_of_nonneg_right hν (mul_nonneg (by linarith) (le_trans (pow_nonneg (by linarith) _) hadmImpl)))
  rw [← hSubmoduleEqValuationSubring] at hΦ hi₁ hi₂ hDistGtToNNReal
  have aevalInProof_80 := NeZeroMeasureTheoryTheory.distBound_271 hZImpl (one_le_pow₀ hZ1) (one_le_pow₀ hZ1) coefficientNormInProof hT2Impl transvectionInProof_6 hn₁ hn₂
    hΦ hi₁ hi₂ hDist_5 hDist_6 hR hDistGtToNNReal
  have pairInProof_27 := hUp E (ok _ (by omega)) r Ê H₁ H₂ hr hNormLeExp
  refine hT E (ok _ (by omega)) m r _ a elimSym_2 (E.submoduleExpIdentity_3 r Ê H₁ E.top) H₂ pairInProof_27 ?_
  rw [hInsertNotMem E (ok _ (by omega)) r Ê H₁ H₂ hr]
  exact aevalInProof_80

end ArtinLSeries.LocalResolutionData

end
