module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
import P.GaloisResidueFamilies.DepthFamilyConstruction.DistGt
import P.GaloisPrimeEstimates.ResidueVariableSplitting.ResDistSmul

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L}

private theorem absLeHab {a a' b b' D KillKillData Dc α γ M : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : 0 ≤ b) (hb' : 0 ≤ b')
    (hValueNonneg_174 : 0 ≤ KillKillData) (hDrestrict : 0 ≤ Dc) (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hab : |a - b| ≤ α) (hab' : |a' - b'| ≤ α)
    (h1 : KillKillData ≤ D) (h2 : D ≤ KillKillData + γ) (h3 : |KillKillData - Dc| ≤ 2 * α) (hM : a ≤ M) (hM' : a' ≤ M) (hDr : KillKillData ≤ a + a') :
    |(a ^ 2 + a' ^ 2 - D ^ 2) / 2 - (b ^ 2 + b' ^ 2 - Dc ^ 2) / 2| ≤ (α + γ) * (10 * M + 10 * α + 10 * γ) := by
  obtain ⟨hMulEqOneLeMulOfOneLeOfOneLe_2, hPowEqHb⟩ := abs_le.mp hab
  obtain ⟨hAbsLeHab_2, hAbsLeHab⟩ := abs_le.mp hab'
  obtain ⟨h31, h32⟩ := abs_le.mp h3
  have hM0Impl : 0 ≤ M := le_trans ha hM
  have e1 : |a ^ 2 - b ^ 2| ≤ α * (2 * M + α) := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ a + b)]
    exact mul_le_mul hab (by linarith) (by linarith) hα
  have e2 : |a' ^ 2 - b' ^ 2| ≤ α * (2 * M + α) := by
    rw [show a' ^ 2 - b' ^ 2 = (a' - b') * (a' + b') by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ a' + b')]
    exact mul_le_mul hab' (by linarith) (by linarith) hα
  have e3Impl : |D ^ 2 - Dc ^ 2| ≤ (2 * α + γ) * (4 * M + 2 * α + γ) := by
    rw [show D ^ 2 - Dc ^ 2 = (D - Dc) * (D + Dc) by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ D + Dc)]
    refine mul_le_mul ?_ (by linarith) (by linarith) (by linarith)
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨e11, e12Impl⟩ := abs_le.mp e1
  obtain ⟨e21, e22⟩ := abs_le.mp e2
  obtain ⟨hPowEqZpowNeg, hMulLeMulOfNonnegRightIdentity_26⟩ := abs_le.mp e3Impl
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hα hM0Impl, mul_nonneg hα hα, mul_nonneg hα hγ, mul_nonneg hγ hM0Impl,
    mul_nonneg hγ hγ]

private theorem algebraMapIdentity_552 (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) (sd : UltrafilterTendstoAtTopRepData) {Δ : Type} {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z)
    (hH : H Z ≤ sd.T ^ 2) {s : ℝ≥0} (hs : s ≤ 1) :
    (s • entropyFiltration w.W Z).firstMoment = 0 ∧
      w.IsHomogeneousSubalgebraCondition (s • entropyFiltration w.W Z) (10 * (sd.T / sd.e)) (w.algebraMapInProof * (sd.T + 1)) (sd.e * sd.T) ∧
      radius (s • entropyFiltration w.W Z) ≤ sd.T := by
  have he := sd.valuePos
  have hT : 100 ≤ sd.T := sd.tEqLeSelfPowLe
  have hEBound : sd.e ≤ 1 / sd.T := sd.addLeLog
  have hMulLeOne_5 : sd.e * sd.T ≤ 1 := by rw [le_div_iff₀ (by linarith)] at hEBound; linarith
  have hs' : (s : ℝ) ≤ 1 := by exact_mod_cast hs
  have hA := ZeroFreeHalfPlane.Field.QuantitativeImpl.algebraMapInProof_9 w hZImpl (N := sd.T) (e := sd.e * sd.T) (by linarith) (mul_pos he (by linarith)) hMulLeOne_5 hH
  have hR : 10 * sd.T ^ 2 / (sd.e * sd.T) = 10 * (sd.T / sd.e) := by
    have he0 : sd.e ≠ 0 := he.ne'
    have hT0Impl : sd.T ≠ 0 := by linarith
    field_simp
  rw [hR] at hA
  have hAlgebraMapLeT : 0 ≤ w.algebraMapInProof := le_trans (Nat.cast_nonneg _) w.cardLeAlgebraMap
  have hsA := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.IsHomogeneousSubalgebraCondition.smul w hA s
  have hF0 : (entropyFiltration w.W Z).firstMoment = 0 := (w.W.normIdentity (setoidKer hZImpl)).1
  have hn : radius (entropyFiltration w.W Z) ≤ sd.T := by
    have h2 := radius_sq_entropyFiltration_eq_entropy (W := w.W) hZImpl
    have h0 := valueNonneg (entropyFiltration w.W Z)
    nlinarith
  refine ⟨by rw [L2Filtration.mulIdentity_2, hF0, mul_zero], ?_, ?_⟩
  · refine ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w hsA ?_ ?_ ?_
    · exact mul_le_of_le_one_left (by have := div_pos (by linarith : (0 : ℝ) < sd.T) he; linarith) hs'
    · exact mul_le_of_le_one_left (mul_nonneg hAlgebraMapLeT (by linarith)) hs'
    · exact mul_le_of_le_one_left (mul_nonneg he.le (by linarith)) hs'
  · rw [valuationIdentity_3]
    calc (s : ℝ) * radius (entropyFiltration w.W Z) ≤ 1 * sd.T := mul_le_mul hs' hn (valueNonneg _) (by norm_num)
      _ = sd.T := one_mul _

private theorem addLePow_134 {e T N : ℝ} (he : 0 < e) (hT : 100 ≤ T) (hMulLeOne_5 : e * T ≤ 1) (inlInr : 0 ≤ N) :
    (4 * e + 2 * (e * T) + (5 * e + 4 * (e * T))) *
      (10 * (N + T) + 10 * (4 * e + 2 * (e * T)) + 10 * (5 * e + 4 * (e * T))) ≤ e * T ^ 3 * (N + 1) := by
  have hMulEqMulNonneg_2 : 0 ≤ e * T := mul_nonneg he.le (by linarith)
  have hαγ : 4 * e + 2 * (e * T) + (5 * e + 4 * (e * T)) ≤ 7 * (e * T) := by
    have : 9 * e ≤ e * T := by nlinarith
    linarith
  have he1 : 100 * e ≤ 1 := by nlinarith
  have hadmImpl : N ≤ T * N := by nlinarith
  have hMulEqMulNonneg_53 : 0 ≤ T * N := mul_nonneg (by linarith) inlInr
  have hM : 10 * (N + T) + 10 * (4 * e + 2 * (e * T)) + 10 * (5 * e + 4 * (e * T)) ≤ 11 * T * (N + 1) := by
    have : 11 * T * (N + 1) = 11 * (T * N) + 11 * T := by ring
    rw [this]
    linarith
  have hq : 0 ≤ e * T ^ 2 * (N + 1) := mul_nonneg (mul_nonneg he.le (sq_nonneg _)) (by linarith)
  calc _ ≤ 7 * (e * T) * (11 * T * (N + 1)) := mul_le_mul hαγ hM (by linarith) (by linarith)
    _ = 77 * (e * T ^ 2 * (N + 1)) := by ring
    _ ≤ T * (e * T ^ 2 * (N + 1)) := mul_le_mul_of_nonneg_right (by linarith) hq
    _ = e * T ^ 3 * (N + 1) := by ring

private theorem distBound_258 {X : Type} [PseudoMetricSpace X] (p₁ p₂ p₃ p₄ p₅ p₆ : X) :
    dist p₁ p₆ ≤ dist p₁ p₂ + dist p₂ p₃ + dist p₃ p₄ + dist p₄ p₅ + dist p₅ p₆ := by
  have h1 := dist_triangle4 p₁ p₂ p₃ p₄
  have h2 := dist_triangle4 p₁ p₄ p₅ p₆
  linarith

private theorem zModLeDist_5 {sd : UltrafilterTendstoAtTopRepData} (hc : w.algebraMapInProof ≤ sd.T) (hinImpl : w.subalgebraInProof sd.ω) {ν ν' : Type} [Fintype ν]
    [Fintype ν'] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {V : ν → MixedSampleSpace → 𝓞 L} {V' : ν' → MixedSampleSpace → 𝓞 L} {x x' : w.W.M.F} (hx : w.SubmoduleZModCondition sd a V x)
    (hx' : w.SubmoduleZModCondition sd a' V' x') {Δ Δ' : Type} [Fintype Δ] [Fintype Δ'] {Z : MixedSampleSpace → Δ} {Z' : MixedSampleSpace → Δ'}
    (hZImpl : Loc Z) (hZ' : Loc Z') (hH : H Z ≤ sd.T ^ 2) (hHImpl : H Z' ≤ sd.T ^ 2) {s s' : ℝ≥0} (hs : s ≤ 1)
    (hs' : s' ≤ 1) :
    ∃ P ∈ sd.ω.S,
      (∀ E : ν × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sd.n), w.ScCondition P sd.n sd.τ E V →
        dist (w.polynomialIdentity P x) (boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sd.n (a i) (E i)) ≤ sd.e) ∧
      (∀ E' : ν' × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sd.n), w.ScCondition P sd.n sd.τ E' V' →
        dist (w.polynomialIdentity P x') (boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sd.n (a' i) (E' i)) ≤ sd.e) ∧
      dist (w.polynomialIdentity P (x ⊞₂ s • entropyFiltration w.W Z)) (w.polynomialIdentity P x ⊞₂ s • w.polynomialIdentity P (entropyFiltration w.W Z)) ≤
        3 * sd.e + 2 * (sd.e * sd.T) ∧
      dist (w.polynomialIdentity P (x' ⊞₂ s' • entropyFiltration w.W Z')) (w.polynomialIdentity P x' ⊞₂ s' • w.polynomialIdentity P (entropyFiltration w.W Z')) ≤
        3 * sd.e + 2 * (sd.e * sd.T) ∧
      dist (x ⊞₂ s • entropyFiltration w.W Z) (x' ⊞₂ s' • entropyFiltration w.W Z') ≤
        dist (w.polynomialIdentity P (x ⊞₂ s • entropyFiltration w.W Z)) (w.polynomialIdentity P (x' ⊞₂ s' • entropyFiltration w.W Z')) + 5 * sd.e + 4 * (sd.e * sd.T) := by
  obtain ⟨-, hxA, hAevalEqRange⟩ := hx
  obtain ⟨-, hxA', hAevalIdentity_68⟩ := hx'
  obtain ⟨rEqZero, hfA, -⟩ := algebraMapIdentity_552 w sd hZImpl hH hs
  obtain ⟨hValueEqZero_26, hNatDegreeEqBy_5, -⟩ := algebraMapIdentity_552 w sd hZ' hHImpl hs'
  have he := sd.valuePos
  have hT : 100 ≤ sd.T := sd.tEqLeSelfPowLe
  have hIndepGt : sd.T ≤ sd.G := sd.maxBound
  have hEBound : sd.e ≤ 1 / sd.T := sd.addLeLog
  have hMulLeOne_5 : sd.e * sd.T ≤ 1 := by rw [le_div_iff₀ (by linarith)] at hEBound; linarith
  have hAlgebraMapLeT : 0 ≤ w.algebraMapInProof := le_trans (Nat.cast_nonneg _) w.cardLeAlgebraMap
  have hR1 : 1 ≤ 10 * (sd.T / sd.e) := by
    have : 1 ≤ sd.T / sd.e := by rw [le_div_iff₀ he]; nlinarith
    linarith
  have hSubalgebraEndMembership : 10 * (sd.T / sd.e) ≤ 10 * (sd.G / sd.e) := by
    have := (div_le_div_iff_of_pos_right he).2 hIndepGt
    linarith
  have hValueNonneg_83 : 0 ≤ w.algebraMapInProof * (sd.T + 1) := mul_nonneg hAlgebraMapLeT (by linarith)
  have hBf : w.algebraMapInProof * (sd.T + 1) ≤ 3000 * w.algebraMapInProof * sd.G := by
    nlinarith [mul_le_mul_of_nonneg_left (show sd.T + 1 ≤ 3000 * sd.G by linarith) hAlgebraMapLeT]
  have hB := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.YxHyxTheory.distGt_9 w sd hinImpl hc hxA hxA' rEqZero hValueEqZero_26 hfA hNatDegreeEqBy_5 hR1 hSubalgebraEndMembership hValueNonneg_83 hBf
  obtain ⟨P, hP, ⟨h1, h2⟩, h3, h4, h5⟩ :=
    TotalDegreeRegularCondition.EvalGtNcardCondition.exists sd.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sd.ω (TotalDegreeRegularCondition.EvalGtNcardCondition.depGt sd.ω hAevalEqRange hAevalIdentity_68) hB) (by norm_num)
  refine ⟨P, hP, h1, h2, ?_, ?_, h5⟩
  · rw [← w.polynomialIdentityEqResidue P s (entropyFiltration w.W Z)]
    exact h3
  · rw [← w.polynomialIdentityEqResidue P s' (entropyFiltration w.W Z')]
    exact h4

theorem distLePow_12 {sd : UltrafilterTendstoAtTopRepData} (hc : w.algebraMapInProof ≤ sd.T) (hinImpl : w.subalgebraInProof sd.ω) {ν ν' : Type} [Fintype ν]
    [Fintype ν'] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {V : ν → MixedSampleSpace → 𝓞 L} {V' : ν' → MixedSampleSpace → 𝓞 L} {x x' : w.W.M.F} (hx : w.SubmoduleZModCondition sd a V x)
    (hx' : w.SubmoduleZModCondition sd a' V' x') {Δ Δ' : Type} [Fintype Δ] [Fintype Δ'] {Z : MixedSampleSpace → Δ} {Z' : MixedSampleSpace → Δ'}
    (hZImpl : Loc Z) (hZ' : Loc Z') (hH : H Z ≤ sd.T ^ 2) (hHImpl : H Z' ≤ sd.T ^ 2) {s s' : ℝ≥0} (hs : s ≤ 1)
    (hs' : s' ≤ 1) {η : ℝ}
    (h : ∀ P ∈ sd.ω.S, ∃ (E : ν × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sd.n))
      (E' : ν' × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sd.n)), w.ScCondition P sd.n sd.τ E V ∧
        w.ScCondition P sd.n sd.τ E' V' ∧
        dist ((boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sd.n (a i) (E i)) ⊞₂ s • w.polynomialIdentity P (entropyFiltration w.W Z))
          ((boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sd.n (a' i) (E' i)) ⊞₂ s' • w.polynomialIdentity P (entropyFiltration w.W Z')) ≤ η) :
    dist (x ⊞₂ s • entropyFiltration w.W Z) (x' ⊞₂ s' • entropyFiltration w.W Z') ≤ η + sd.e * sd.T ^ 2 := by
  obtain ⟨P, hP, h1, h2, h3, h4, h5⟩ := zModLeDist_5 hc hinImpl hx hx' hZImpl hZ' hH hHImpl hs hs'
  obtain ⟨E, E', hE, hEImpl, hη⟩ := h P hP
  have b1Impl : dist (w.polynomialIdentity P x ⊞₂ s • w.polynomialIdentity P (entropyFiltration w.W Z)) ((boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sd.n (a i) (E i)) ⊞₂ s • w.polynomialIdentity P (entropyFiltration w.W Z)) ≤ sd.e := by
    refine (distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h1 E hE
  have b2Impl : dist (w.polynomialIdentity P x' ⊞₂ s' • w.polynomialIdentity P (entropyFiltration w.W Z')) ((boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sd.n (a' i) (E' i)) ⊞₂ s' • w.polynomialIdentity P (entropyFiltration w.W Z')) ≤ sd.e := by
    refine (distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact h2 E' hEImpl
  rw [dist_comm] at b2Impl h4
  have t := distBound_258 (w.polynomialIdentity P (x ⊞₂ s • entropyFiltration w.W Z)) (w.polynomialIdentity P x ⊞₂ s • w.polynomialIdentity P (entropyFiltration w.W Z))
    ((boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sd.n (a i) (E i)) ⊞₂ s • w.polynomialIdentity P (entropyFiltration w.W Z)) ((boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sd.n (a' i) (E' i)) ⊞₂ s' • w.polynomialIdentity P (entropyFiltration w.W Z'))
    (w.polynomialIdentity P x' ⊞₂ s' • w.polynomialIdentity P (entropyFiltration w.W Z')) (w.polynomialIdentity P (x' ⊞₂ s' • entropyFiltration w.W Z'))
  have he := sd.valuePos
  have hT : 100 ≤ sd.T := sd.tEqLeSelfPowLe
  have hk : 13 * sd.e + 8 * (sd.e * sd.T) ≤ sd.e * sd.T ^ 2 := by
    have : 13 + 8 * sd.T ≤ sd.T ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this he.le]
  have s1 := t.trans (add_le_add (add_le_add (add_le_add (add_le_add h3 b1Impl) hη) b2Impl) h4)
  linarith

theorem powLeMatrix_22 {sd : UltrafilterTendstoAtTopRepData} (hc : w.algebraMapInProof ≤ sd.T) (hinImpl : w.subalgebraInProof sd.ω) {ν ν' : Type} [Fintype ν]
    [Fintype ν'] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {V : ν → MixedSampleSpace → 𝓞 L} {V' : ν' → MixedSampleSpace → 𝓞 L} {x x' : w.W.M.F} (hx : w.SubmoduleZModCondition sd a V x)
    (hx' : w.SubmoduleZModCondition sd a' V' x') {Δ Δ' : Type} [Fintype Δ] [Fintype Δ'] {Z : MixedSampleSpace → Δ} {Z' : MixedSampleSpace → Δ'}
    (hZImpl : Loc Z) (hZ' : Loc Z') (hH : H Z ≤ sd.T ^ 2) (hHImpl : H Z' ≤ sd.T ^ 2) {s s' : ℝ≥0} (hs : s ≤ 1)
    (hs' : s' ≤ 1) {N : ℝ} (hN : radius x ≤ N) (hN' : radius x' ≤ N) {η₁ η₂ : ℝ}
    (h : ∀ P ∈ sd.ω.S, ∃ (E : ν × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sd.n))
      (E' : ν' × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sd.n)), w.ScCondition P sd.n sd.τ E V ∧
        w.ScCondition P sd.n sd.τ E' V' ∧
        η₁ ≤ conePairing ((boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sd.n (a i) (E i)) ⊞₂ s • w.polynomialIdentity P (entropyFiltration w.W Z))
          ((boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sd.n (a' i) (E' i)) ⊞₂ s' • w.polynomialIdentity P (entropyFiltration w.W Z')) ∧
        conePairing ((boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sd.n (a i) (E i)) ⊞₂ s • w.polynomialIdentity P (entropyFiltration w.W Z))
          ((boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sd.n (a' i) (E' i)) ⊞₂ s' • w.polynomialIdentity P (entropyFiltration w.W Z')) ≤ η₂) :
    η₁ - sd.e * sd.T ^ 3 * (N + 1) ≤ conePairing (x ⊞₂ s • entropyFiltration w.W Z) (x' ⊞₂ s' • entropyFiltration w.W Z') ∧
      conePairing (x ⊞₂ s • entropyFiltration w.W Z) (x' ⊞₂ s' • entropyFiltration w.W Z') ≤ η₂ + sd.e * sd.T ^ 3 * (N + 1) := by
  obtain ⟨P, hP, h1, h2, h3, h4, h5⟩ := zModLeDist_5 hc hinImpl hx hx' hZImpl hZ' hH hHImpl hs hs'
  obtain ⟨E, E', hE, hEImpl, hη₁, hη₂⟩ := h P hP
  have hSp : P ∈ w.submoduleAddSubmonoid := hinImpl hP
  have he := sd.valuePos
  have hT : 100 ≤ sd.T := sd.tEqLeSelfPowLe
  have hEBound : sd.e ≤ 1 / sd.T := sd.addLeLog
  have hMulLeOne_5 : sd.e * sd.T ≤ 1 := by rw [le_div_iff₀ (by linarith)] at hEBound; linarith
  have inlInr : 0 ≤ N := le_trans (valueNonneg x) hN
  have hMulEqMulNonneg_2 : 0 ≤ sd.e * sd.T := mul_nonneg he.le (by linarith)
  have b1Impl : dist (w.polynomialIdentity P (x ⊞₂ s • entropyFiltration w.W Z)) ((boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sd.n (a i) (E i)) ⊞₂ s • w.polynomialIdentity P (entropyFiltration w.W Z)) ≤ 4 * sd.e + 2 * (sd.e * sd.T) := by
    have hb : dist (w.polynomialIdentity P x ⊞₂ s • w.polynomialIdentity P (entropyFiltration w.W Z)) ((boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sd.n (a i) (E i)) ⊞₂ s • w.polynomialIdentity P (entropyFiltration w.W Z)) ≤ sd.e := by
      refine (distBound _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      exact h1 E hE
    linarith [dist_triangle (w.polynomialIdentity P (x ⊞₂ s • entropyFiltration w.W Z)) (w.polynomialIdentity P x ⊞₂ s • w.polynomialIdentity P (entropyFiltration w.W Z)) ((boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sd.n (a i) (E i)) ⊞₂ s • w.polynomialIdentity P (entropyFiltration w.W Z))]
  have b2Impl : dist (w.polynomialIdentity P (x' ⊞₂ s' • entropyFiltration w.W Z')) ((boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sd.n (a' i) (E' i)) ⊞₂ s' • w.polynomialIdentity P (entropyFiltration w.W Z')) ≤ 4 * sd.e + 2 * (sd.e * sd.T) := by
    have hb : dist (w.polynomialIdentity P x' ⊞₂ s' • w.polynomialIdentity P (entropyFiltration w.W Z')) ((boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sd.n (a' i) (E' i)) ⊞₂ s' • w.polynomialIdentity P (entropyFiltration w.W Z')) ≤ sd.e := by
      refine (distBound _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      exact h2 E' hEImpl
    linarith [dist_triangle (w.polynomialIdentity P (x' ⊞₂ s' • entropyFiltration w.W Z')) (w.polynomialIdentity P x' ⊞₂ s' • w.polynomialIdentity P (entropyFiltration w.W Z')) ((boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sd.n (a' i) (E' i)) ⊞₂ s' • w.polynomialIdentity P (entropyFiltration w.W Z'))]
  have hf := (algebraMapIdentity_552 w sd hZImpl hH hs).2.2
  have hf' := (algebraMapIdentity_552 w sd hZ' hHImpl hs').2.2
  have n1 : radius (x ⊞₂ s • entropyFiltration w.W Z) ≤ N + sd.T := by
    have hd := distBound x (s • entropyFiltration w.W Z) 0 0
    rw [boxEqTop] at hd
    exact hd.trans (add_le_add hN hf)
  have n2Impl : radius (x' ⊞₂ s' • entropyFiltration w.W Z') ≤ N + sd.T := by
    have hd := distBound x' (s' • entropyFiltration w.W Z') 0 0
    rw [boxEqTop] at hd
    exact hd.trans (add_le_add hN' hf')
  have r1 := (w.polynomialIdentityIdentity_4 hSp (x ⊞₂ s • entropyFiltration w.W Z)).2
  have r2 := (w.polynomialIdentityIdentity_4 hSp (x' ⊞₂ s' • entropyFiltration w.W Z')).2
  have hab : |radius (x ⊞₂ s • entropyFiltration w.W Z) - radius ((boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sd.n (a i) (E i)) ⊞₂ s • w.polynomialIdentity P (entropyFiltration w.W Z))| ≤ 4 * sd.e + 2 * (sd.e * sd.T) := by
    rw [← r1]
    exact (abs_dist_sub_le _ _ 0).trans b1Impl
  have hab' : |radius (x' ⊞₂ s' • entropyFiltration w.W Z') - radius ((boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sd.n (a' i) (E' i)) ⊞₂ s' • w.polynomialIdentity P (entropyFiltration w.W Z'))| ≤ 4 * sd.e + 2 * (sd.e * sd.T) := by
    rw [← r2]
    exact (abs_dist_sub_le _ _ 0).trans b2Impl
  have hD3EqAdd : |dist (w.polynomialIdentity P (x ⊞₂ s • entropyFiltration w.W Z)) (w.polynomialIdentity P (x' ⊞₂ s' • entropyFiltration w.W Z')) - dist ((boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sd.n (a i) (E i)) ⊞₂ s • w.polynomialIdentity P (entropyFiltration w.W Z)) ((boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sd.n (a' i) (E' i)) ⊞₂ s' • w.polynomialIdentity P (entropyFiltration w.W Z'))| ≤
      2 * (4 * sd.e + 2 * (sd.e * sd.T)) := by
    have hdd := dist_dist_dist_le (w.polynomialIdentity P (x ⊞₂ s • entropyFiltration w.W Z)) (w.polynomialIdentity P (x' ⊞₂ s' • entropyFiltration w.W Z')) ((boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sd.n (a i) (E i)) ⊞₂ s • w.polynomialIdentity P (entropyFiltration w.W Z)) ((boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sd.n (a' i) (E' i)) ⊞₂ s' • w.polynomialIdentity P (entropyFiltration w.W Z'))
    rw [Real.dist_eq] at hdd
    exact hdd.trans ((add_le_add b1Impl b2Impl).trans (le_of_eq (by ring)))
  have hDr : dist (w.polynomialIdentity P (x ⊞₂ s • entropyFiltration w.W Z)) (w.polynomialIdentity P (x' ⊞₂ s' • entropyFiltration w.W Z')) ≤
      radius (x ⊞₂ s • entropyFiltration w.W Z) + radius (x' ⊞₂ s' • entropyFiltration w.W Z') := by
    rw [← r1, ← r2]
    have := dist_triangle (w.polynomialIdentity P (x ⊞₂ s • entropyFiltration w.W Z)) 0 (w.polynomialIdentity P (x' ⊞₂ s' • entropyFiltration w.W Z'))
    rw [dist_comm (0 : (w.A.res P).M.F)] at this
    exact this
  have key := absLeHab (α := 4 * sd.e + 2 * (sd.e * sd.T)) (γ := 5 * sd.e + 4 * (sd.e * sd.T))
    (valueNonneg _) (valueNonneg _) (valueNonneg _) (valueNonneg _) dist_nonneg dist_nonneg
    (by linarith) (by linarith) hab hab' (w.distBound_24 P _ _) (h5.trans (le_of_eq (by ring))) hD3EqAdd n1 n2Impl hDr
  change |conePairing (x ⊞₂ s • entropyFiltration w.W Z) (x' ⊞₂ s' • entropyFiltration w.W Z') - conePairing ((boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sd.n (a i) (E i)) ⊞₂ s • w.polynomialIdentity P (entropyFiltration w.W Z)) ((boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sd.n (a' i) (E' i)) ⊞₂ s' • w.polynomialIdentity P (entropyFiltration w.W Z'))| ≤ _ at key
  have hK := addLePow_134 he hT hMulLeOne_5 inlInr
  obtain ⟨k1Impl, k2Impl⟩ := abs_le.mp (key.trans hK)
  constructor <;> linarith

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData
