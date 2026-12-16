module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisResidueFamilies.RationalApproximationBounds.DistLeCard2
public import P.GaloisResidueFamilies.RationalApproximationBounds.MatrixBound
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.NegLeNegTransLt2
public import P.GaloisPrimeEstimates.TruncatedTowers.MulBound2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {c : ℕ} {B : ℝ}
  (R : QuantitativeNeZeroSubmoduleDepthData w sc c B)

theorem distLePow_29 {tEq : UltrafilterTendstoAtTopRepData} (hω : tEq.ω = sc.ω) (hlo : tEq.lo = sc.lo) (hY : tEq.Y = sc.Y) {m q : ℕ}
    [NeZero q] (hm : tEq.n ≤ m) (he : tEq.e ≤ sc.e / sc.T ^ 2)
    (hd : (Fintype.card w.D : ℝ) ≤ tEq.τ * sc.lo) {a : MeasurableBddAboveCarrier L}
    (J : w.MulSemiringActionCarrier tEq q a) (hc : 1 ≤ c) (ha : lamInProof w sc c B m a) (hq : IntegralIdentityLogCondition w sc m q) {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) :
    dist (w.pderivIdentity J X) (R.fractionRingAlgebraMap a q X) ≤ sc.e * sc.T ^ 2 := by
  classical
  have hOneLeLo := HnnCastHomApplyTheory.oneBound_42 ha
  obtain ⟨g, invLeInv, -, -⟩ := ha.2.2
  have hcLT : w.algebraMapInProof ^ 10 ≤ sc.T := invLeInv.2.2.2
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hdc : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.cardLeAlgebraMap
  have hc1 : (1 : ℝ) ≤ w.algebraMapInProof := hd1Impl.trans hdc
  have hcTImpl : w.algebraMapInProof ≤ sc.T := (le_self_pow₀ hc1 (by norm_num)).trans hcLT
  have hT := sc.tEqLeSelfPowLe
  have hIndepGt := sc.maxBound
  have hep := sc.valuePos
  have hEBound := sc.addLeLog
  have he0 := tEq.valuePos
  have hT0Impl := tEq.tEqLeSelfPowLe
  have hScEqMulNonneg := tEq.maxBound
  have hTEqIdentity_2 := tEq.addLeLog
  have hLtOfLtOfLeIdentity : 0 < sc.T := by linarith
  have he1 : sc.e ≤ 1 := hEBound.trans (by rw [div_le_one hLtOfLtOfLeIdentity]; linarith)
  have hRpowLeOneOfOneLeOfNonposIdentity : tEq.e ≤ 1 := hTEqIdentity_2.trans (by rw [div_le_one (by linarith)]; linarith)
  have hValueNonneg_2 : ∀ τ : L ≃ₐ[ℚ] L, ∃ ζ : w.NeZeroSubmoduleZModDigitsData sc.ω τ q tEq.n (a τ) tEq.G tEq.G tEq.e tEq.τ tEq.e,
      ζ.Y = (J τ).Y := by
    intro τ
    rw [← hω]
    exact ⟨(J τ).toNeZeroSubmoduleZModDigitsData, rfl⟩
  choose ζ hζ using hValueNonneg_2
  have hptImpl : w.pderivIdentity J X = boxSum Finset.univ fun τ => (ζ τ).Y X := by
    simp only [ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.pderivIdentity, hζ]
  rw [hptImpl]
  obtain ⟨M, hMdefImpl⟩ : ∃ M : ℝ, M = max (tEq.G / tEq.e) (sc.G / sc.e) := ⟨_, rfl⟩
  have hOneBound_23 : tEq.G / tEq.e ≤ M := hMdefImpl ▸ le_max_left _ _
  have hM₁ : sc.G / sc.e ≤ M := hMdefImpl ▸ le_max_right _ _
  have hLeDivSelfIdentity : tEq.G ≤ tEq.G / tEq.e := le_div_self (by linarith) he0 hRpowLeOneOfOneLeOfNonposIdentity
  have logSc : sc.G ≤ sc.G / sc.e := le_div_self (by linarith) hep he1
  have hLeDivSelf : 100 ≤ M := by linarith
  have hΛ : M ^ 20 ≤ sc.ω.Λ := by
    rcases le_total (tEq.G / tEq.e) (sc.G / sc.e) with h | h
    · rw [hMdefImpl, max_eq_right h]; exact sc.hPowBound
    · rw [hMdefImpl, max_eq_left h, ← hω]; exact tEq.hPowBound
  have hOneLePow_2 : 1 ≤ tEq.e * M ^ 3 := by
    have h1 : 1 ≤ M := by linarith
    have h2 : M ≤ M ^ 3 := le_self_pow₀ h1 (by norm_num)
    have h3 : tEq.e * (tEq.G / tEq.e) = tEq.G := by field_simp
    have h4 : tEq.e * M ≤ tEq.e * M ^ 3 := mul_le_mul_of_nonneg_left h2 he0.le
    have h5 : tEq.e * (tEq.G / tEq.e) ≤ tEq.e * M := mul_le_mul_of_nonneg_left hOneBound_23 he0.le
    linarith
  have hOneLeMul_6 : 1 ≤ sc.e * M := by
    have h5 : sc.e * (sc.G / sc.e) ≤ sc.e * M := mul_le_mul_of_nonneg_left hM₁ hep.le
    have h3 : sc.e * (sc.G / sc.e) = sc.G := by field_simp
    linarith
  have hcM : w.algebraMapInProof ≤ M := by linarith
  have hCastNonnegIdentity_26 : tEq.G ≤ M := by linarith
  have hGLeMul : sc.G ≤ M := by linarith
  obtain ⟨cardInProof_133, cardInProof_135⟩ := InvEqOneDivInvNonnegTheory.matrixBound_156 (submoduleInProof_30 := tEq.G) (BbImpl := tEq.G) (e₁ := tEq.e) (e := sc.e) (G := sc.G)
    hd1Impl hdc hcM (by linarith) hCastNonnegIdentity_26 (by linarith) hCastNonnegIdentity_26 he0 hRpowLeOneOfOneLeOfNonposIdentity hOneLePow_2 hep he1 hOneLeMul_6 (by linarith) hGLeMul hLeDivSelf hΛ
    rfl rfl rfl
  have hdT : (Fintype.card w.D : ℝ) ≤ sc.T := hdc.trans hcTImpl
  have hde : (Fintype.card w.D : ℝ) * tEq.e ≤ sc.e / sc.T := by
    calc (Fintype.card w.D : ℝ) * tEq.e ≤ sc.T * (sc.e / sc.T ^ 2) := mul_le_mul hdT he he0.le hLtOfLtOfLeIdentity.le
      _ = sc.e / sc.T := by field_simp
  have hDivLeDivOfNonnegLeftIdentity_2 : sc.e / sc.T ≤ sc.e / 100 := div_le_div_of_nonneg_left hep.le (by norm_num) hT
  have hε : (Fintype.card w.D : ℝ) * tEq.e ≤ 1 / 20 := by linarith
  have hτ : (Fintype.card w.D : ℝ) / sc.lo ≤ tEq.τ := by
    rw [div_le_iff₀ (by linarith)]; exact hd
  have polynomialPadicAlgCl_2 := HnnCastHomApplyTheory.distLeCard_31 R hc ha hq hm hX (fun τ => (ζ τ).Y X)
    (fun τ => ((ζ τ).topInProof_2 X hX).eNNRealLeBall) (fun τ => (ζ τ).approx X hX) (fun τ => (ζ τ).names X hX)
    (fun τ => (J τ).of_applyInProof) (by linarith) (by linarith) he0 hRpowLeOneOfOneLeOfNonposIdentity he0.le he0.le hε hτ rfl rfl rfl cardInProof_133 cardInProof_135
  have hT2Impl : (14 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have hMulLeMulOfNonnegLeftIdentity_20 := mul_le_mul_of_nonneg_left hT2Impl hep.le
  linarith

theorem distLeCard_29 {m q n : ℕ} [NeZero q] {a : MeasurableBddAboveCarrier L} (hc : 1 ≤ c) (ha : lamInProof w sc c B m a) (hq : IntegralIdentityLogCondition w sc m q)
    (hn : n ≤ m) {submoduleInProof_30 BbImpl e₁ τ₁ ε₁ : ℝ} (J : ∀ τ : L ≃ₐ[ℚ] L, w.NeZeroSubmoduleZModDigitsData sc.ω τ q n (a τ) submoduleInProof_30 BbImpl e₁ τ₁ ε₁)
    (hst : ∀ τ, MeasurableCondition n (a τ)) (he₁ : e₁ ≤ 1)
    (hR : submoduleInProof_30 ≤ sc.G) (hBBound_6 : BbImpl ≤ sc.G) (hε : ε₁ ≤ 1 / (20 * Fintype.card w.D)) {X : MixedSampleSpace → expIdentity w.D q}
    (hX : IsUniformLocal X)
    (submoduleZMod_124 : ∀ P ∈ sc.ω.S, ∀ τ : L ≃ₐ[ℚ] L, ∃ E : MixedSampleSpace → ZMod ((P : ℕ) ^ n), w.DigitsCondition P n τ₁ E (w.submoduleInProof_5 τ X)) :
    dist (boxSum Finset.univ fun τ => (J τ).Y X) (R.fractionRingAlgebraMap a q X) ≤
      Fintype.card w.D * (1000 * e₁ + 1000 * binEntropyBound (2 * τ₁) sc.T) + sc.e * sc.T ^ 2 := by
  classical
  have hOneLeLo := HnnCastHomApplyTheory.oneBound_42 ha
  have valuationInProof_91 := HnnCastHomApplyTheory.cardBound_150 hc ha
  obtain ⟨g, invLeInv, -, hdiscInProof_2⟩ := ha.2.2
  have hcLT : w.algebraMapInProof ^ 10 ≤ sc.T := invLeInv.2.2.2
  have hd1Impl : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.oneLeCard
  have hd0Impl : (0 : ℝ) ≤ Fintype.card w.D := by linarith
  have hFderivDistinct : (Fintype.card w.D : ℝ) ≠ 0 := by linarith
  have hdc : (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := w.cardLeAlgebraMap
  have hc1 : (1 : ℝ) ≤ w.algebraMapInProof := hd1Impl.trans hdc
  have hcTImpl : w.algebraMapInProof ≤ sc.T := (le_self_pow₀ hc1 (by norm_num)).trans hcLT
  have hT := sc.tEqLeSelfPowLe
  have hIndepGt := sc.maxBound
  have hep := sc.valuePos
  have hEBound := sc.addLeLog
  have hLtOfLtOfLeIdentity : 0 < sc.T := by linarith
  have he1 : sc.e ≤ 1 := hEBound.trans (by rw [div_le_one hLtOfLtOfLeIdentity]; linarith)
  have hdT : (Fintype.card w.D : ℝ) ≤ sc.T := hdc.trans hcTImpl
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.expLeAdd]; norm_num : ∑ P ∈ sc.ω.S, sc.ω.w P ≠ 0)
  have inlInProof_57 : 0 ≤ τ₁ := by
    obtain ⟨E, hE⟩ := submoduleZMod_124 P₀ hP₀ 1
    exact le_trans (by exact MeasureTheory.measureReal_nonneg) hE.2
  have he0 : 0 ≤ e₁ := by
    by_contra h
    push_neg at h
    obtain ⟨y, -, hy⟩ := (J 1).approx X hX
    linarith [dist_nonneg (x := y) (y := (J 1).Y X)]
  have coefficientNormMvPolynomial : sc.T ≤ sc.T ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hPowIdentity_159 : 0 < sc.e / sc.T ^ 3 := by positivity
  have hPowEqDivLeDivOfNonnegLeft_3 : sc.e / sc.T ^ 3 ≤ sc.e / sc.T := div_le_div_of_nonneg_left hep.le hLtOfLtOfLeIdentity coefficientNormMvPolynomial
  have hByIdentity_618 : sc.e / sc.T ≤ 1 / 100 := by
    rw [div_le_iff₀ hLtOfLtOfLeIdentity]; linarith only [he1, hT]
  obtain ⟨eA, hMaxInProof_8⟩ : ∃ eA : ℝ, eA = max e₁ (sc.e / sc.T ^ 3) := ⟨_, rfl⟩
  have hEALeEq : 0 < eA := hMaxInProof_8 ▸ lt_max_of_lt_right hPowIdentity_159
  have hMaxLeIdentity_7 : eA ≤ 1 := hMaxInProof_8 ▸ max_le he₁ (by linarith)
  have hLeMaxLeftIdentity_29 : e₁ ≤ eA := hMaxInProof_8 ▸ le_max_left _ _
  have hPowEqLeMaxRight_2 : sc.e / sc.T ^ 3 ≤ eA := hMaxInProof_8 ▸ le_max_right _ _
  have hPowEqMaxLe_2 : eA ≤ e₁ + sc.e / sc.T ^ 3 := hMaxInProof_8 ▸ max_le (by linarith) (by linarith)
  have hDistEqTransLe_2 : (Fintype.card w.D : ℝ) * max ε₁ 0 ≤ 1 / 20 := by
    rcases le_total ε₁ 0 with h | h
    · rw [max_eq_right h]; norm_num
    · rw [max_eq_left h]
      have h2 := mul_le_mul_of_nonneg_left hε hd0Impl
      have h3 : (Fintype.card w.D : ℝ) * (1 / (20 * Fintype.card w.D)) = 1 / 20 := by
        field_simp
      linarith
  have hu0 : 0 ≤ sc.e / sc.T := by positivity
  have hPowIdentity_10 : (sc.e / sc.T) ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ hu0 hByIdentity_618 4
  have hu2 : (sc.e / sc.T) ^ 2 ≤ (1 / 100) ^ 2 := pow_le_pow_left₀ hu0 hByIdentity_618 2
  have hCardEqBy : ∀ x : ℝ, 0 ≤ x → x ≤ 2 * (sc.e / sc.T) ^ 4 → binEntropyBound x sc.T ≤ 3 * (sc.e / sc.T) := by
    intro x hx0 hx
    refine ZeroFreeHalfPlane.mulBoundInProof_9 hx0 hu0 (by linarith) hx
      (ZeroFreeHalfPlane.mulBoundInProof_44 hx0 hLtOfLtOfLeIdentity.le ?_)
    have key : (sc.e / sc.T) ^ 4 * sc.T ^ 2 = (sc.e / sc.T) ^ 2 * sc.e ^ 2 := by
      field_simp
    have he2Impl : sc.e ^ 2 ≤ 1 := pow_le_one₀ hep.le he1
    have h1 := mul_le_mul_of_nonneg_right hx (sq_nonneg sc.T)
    calc x * sc.T ^ 2 ≤ 2 * (sc.e / sc.T) ^ 4 * sc.T ^ 2 := h1
      _ = 2 * ((sc.e / sc.T) ^ 2 * sc.e ^ 2) := by rw [mul_assoc, key]
      _ ≤ 2 * ((1 / 100) ^ 2 * 1) := by gcongr
      _ ≤ 1 := by norm_num
  have hLoNonneg_2 : 0 < sc.lo := by linarith
  obtain ⟨τ', matrixInProof_52, hτ', hMatrixCard, heN, hnm⟩ : ∃ τ' matrixInProof_52 : ℝ, (Fintype.card w.D : ℝ) / sc.lo ≤ τ' ∧ 0 ≤ matrixInProof_52 ∧
      matrixInProof_52 ≤ eA + 12 * (sc.e / sc.T) ∧
      ∀ τ, w.NameSpanChartKindData sc.ω n (a τ) τ X ((J τ).Y X) matrixInProof_52 τ' (max ε₁ 0) := by
    rcases le_or_gt ((Fintype.card w.D : ℝ) / sc.lo) τ₁ with hA | hB
    · have hnA : ∀ τ, w.NameSpanChartKindData sc.ω n (a τ) τ X ((J τ).Y X) eA τ₁ (max ε₁ 0) := fun τ =>
        ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.NameSpanChartKindData.mono w ((J τ).names X hX) hLeMaxLeftIdentity_29 le_rfl (le_max_left _ _)
      exact ⟨τ₁, eA, hA, hEALeEq.le, by linarith, hnA⟩
    · have hValueNeZero_26 : 0 ≤ (Fintype.card w.D : ℝ) / sc.lo := by positivity
      have hAddEqLeTrans := sc.hPowBound_2
      have hx0 : 0 ≤ τ₁ + (Fintype.card w.D : ℝ) / sc.lo :=    by linarith
      have hx : τ₁ + (Fintype.card w.D : ℝ) / sc.lo ≤ 2 * (sc.e / sc.T) ^ 4 := by linarith
      have hf := hCardEqBy _ hx0 hx
      have rEqZero : 0 ≤ binEntropyBound (τ₁ + (Fintype.card w.D : ℝ) / sc.lo) sc.T := by unfold binEntropyBound; positivity
      have hs : τ₁ + (Fintype.card w.D : ℝ) / sc.lo ≤ 1 / 2    := by linarith
      have hTn : ∀ P ∈ sc.ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := by
        intro P hP
        have hPY : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
        have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.one_lt.le
        have hl := Real.log_le_log (by linarith) hPY
        have hAlgebraMapNeZero : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
        have hnn : (n : ℝ) ≤ sc.n := by exact_mod_cast hn.trans ha.2.1
        have hnl := sc.hLogLeT
        linarith only [mul_le_mul_of_nonneg_right hnn hAlgebraMapNeZero,
          mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) sc.n), hnl]
      refine ⟨(Fintype.card w.D : ℝ) / sc.lo,
        eA + 4 * binEntropyBound (τ₁ + (Fintype.card w.D : ℝ) / sc.lo) sc.T, le_rfl, by positivity,
        by linarith only [hf],
        fun τ => ?_⟩
      have hW := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.NameSpanChartKindData.negLeNegTransLt w (hst τ) (hdiscInProof_2 τ).2.2 ((J τ).names X hX) (fun P hP => submoduleZMod_124 P hP τ) hTn hs
      exact ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.NameSpanChartKindData.mono w hW (by linarith) le_rfl (le_max_left _ _)
  have hG1Impl : (1 : ℝ) ≤ sc.G := by linarith
  obtain ⟨M, hMdefImpl⟩ : ∃ M : ℝ, M = sc.G / sc.e := ⟨_, rfl⟩
  have logSc : sc.G ≤ M := hMdefImpl ▸ le_div_self (by linarith) hep he1
  have hLeDivSelf : 100 ≤ M := by linarith
  have hΛ : M ^ 20 ≤ sc.ω.Λ := hMdefImpl ▸ sc.hPowBound
  have hOneLeMul_6 : 1 ≤ sc.e * M := by
    have h3 : sc.e * (sc.G / sc.e) = sc.G := by field_simp
    rw [hMdefImpl, h3]; exact hG1Impl
  have hPowEqBy_507 : 1 ≤ eA * M ^ 3 := by
    have hLogLePow_14 : sc.T / sc.e ≤ M := hMdefImpl ▸ div_le_div_of_nonneg_right hIndepGt hep.le
    have h1 : (sc.T / sc.e) ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (by positivity) hLogLePow_14 3
    have h2 : sc.e / sc.T ^ 3 * (sc.T / sc.e) ^ 3 = 1 / sc.e ^ 2 := by
      field_simp
    have h3 : 1 ≤ 1 / sc.e ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have := pow_le_one₀ (n := 2) hep.le he1
      linarith only [this]
    calc (1 : ℝ) ≤ sc.e / sc.T ^ 3 * (sc.T / sc.e) ^ 3 := by rw [h2]; exact h3
      _ ≤ sc.e / sc.T ^ 3 * M ^ 3 := mul_le_mul_of_nonneg_left h1 hPowIdentity_159.le
      _ ≤ eA * M ^ 3 := mul_le_mul_of_nonneg_right hPowEqLeMaxRight_2 (by positivity)
  have hcM : w.algebraMapInProof ≤ M := by linarith
  obtain ⟨cardInProof_133, cardInProof_135⟩ := InvEqOneDivInvNonnegTheory.matrixBound_156 (submoduleInProof_30 := sc.G) (BbImpl := sc.G) (e₁ := eA) (e := sc.e) (G := sc.G)
    hd1Impl hdc hcM hG1Impl logSc (by linarith) logSc hEALeEq hMaxLeIdentity_7 hPowEqBy_507 hep he1 hOneLeMul_6 (by linarith) logSc hLeDivSelf hΛ
    rfl rfl rfl
  have polynomialPadicAlgCl_2 := HnnCastHomApplyTheory.distLeCard_31 R hc ha hq hn hX (fun τ => (J τ).Y X)
    (fun τ => ((J τ).topInProof_2 X hX).eNNRealLeBall) (fun τ => ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w ((J τ).approx X hX) hR hBBound_6 hLeMaxLeftIdentity_29) hnm
    hst hG1Impl (by linarith) hEALeEq hMaxLeIdentity_7 hMatrixCard (le_max_right _ _) hDistEqTransLe_2 hτ' rfl rfl rfl cardInProof_133 cardInProof_135
  have h1 : (Fintype.card w.D : ℝ) * eA ≤ (Fintype.card w.D : ℝ) * e₁ +
      (Fintype.card w.D : ℝ) * (sc.e / sc.T ^ 3) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left hPowEqMaxLe_2 hd0Impl
  have h2 : (Fintype.card w.D : ℝ) * matrixInProof_52 ≤ (Fintype.card w.D : ℝ) * eA +
      12 * ((Fintype.card w.D : ℝ) * (sc.e / sc.T)) := by
    have := mul_le_mul_of_nonneg_left heN hd0Impl
    linarith
  have hCardEqBy_128 : (Fintype.card w.D : ℝ) * (sc.e / sc.T) ≤ sc.e := by
    calc (Fintype.card w.D : ℝ) * (sc.e / sc.T) ≤ sc.T * (sc.e / sc.T) :=
          mul_le_mul_of_nonneg_right hdT hu0
      _ = sc.e := by field_simp
  have hCardIdentity_139 : (Fintype.card w.D : ℝ) * (sc.e / sc.T ^ 3) ≤ sc.e :=
    (mul_le_mul_of_nonneg_left hPowEqDivLeDivOfNonnegLeft_3 hd0Impl).trans hCardEqBy_128
  have hfnImpl : 0 ≤ (Fintype.card w.D : ℝ) * (1000 * binEntropyBound (2 * τ₁) sc.T) := by
    unfold binEntropyBound; positivity
  have hCardEqMulNonneg : 0 ≤ (Fintype.card w.D : ℝ) * e₁ := mul_nonneg hd0Impl he0
  have hT2Impl : (100 : ℝ) ≤ sc.T ^ 2 := by nlinarith only [hT]
  have hMulLeMulOfNonnegLeftIdentity_20 := mul_le_mul_of_nonneg_left hT2Impl hep.le
  have hexpImpl : (Fintype.card w.D : ℝ) * (1000 * e₁ + 1000 * binEntropyBound (2 * τ₁) sc.T) =
      1000 * ((Fintype.card w.D : ℝ) * e₁) + (Fintype.card w.D : ℝ) * (1000 * binEntropyBound (2 * τ₁) sc.T) := by
    ring
  rw [hexpImpl]
  linarith

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData
