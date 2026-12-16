module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.GaloisResidueFamilies.DepthFamilyConstruction.FractionRingAlgebraMap
public import P.GaloisResidueFamilies.RationalApproximationBounds.AlgebraMapLogCondition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.InvLeInvCTheory in
theorem depthGtSubmodule_4 {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {c cH c'' c' : ℕ} {B : ℝ}
    (hCLeH : NeZeroExpCondition L (c + 10) cH) (S : IndepCondition w sc c cH c'' c' B) {ν : Type} [Fintype ν] [DecidableEq ν]
    (m : ℕ) (a : ν → MeasurableBddAboveCarrier L) (q : ν → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, MixedSampleSpace → expIdentity w.D (q i)) (κ : ν → ℝ≥0)
    (hν : (Fintype.card ν : ℝ) ≤ sc.T) (ht : ∀ i, lamInProof w sc c B m (a i)) (hq : ∀ i, IntegralIdentityLogCondition w sc m (q i))
    (hX : ∀ i, IsUniformLocal (X i)) (hκ : ∀ i, κ i ≤ 1) :
    w.SubmoduleZModCondition (UltrafilterTendstoAtTopRepData.depth sc m) (fun p => κ p.1 • a p.1 p.2) (fun i => w.submoduleInProof_5 1 (X i))
      (boxSum Finset.univ fun i => κ i • InvLeInvCTheory.fractionRingAlgebraMap hCLeH S (a i) (q i) (X i)) := by
  classical
  have hT := S.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨hd1Impl, hdc, hcTImpl⟩ := S.finrankLeNcard
  have hAlgebraMapNonneg : 0 ≤ w.algebraMapInProof := by linarith
  have hgood : ∀ i, ValuationCondition w sc c B (a i) (q i) := fun i => valuationConditionAlgebraMap (ht i) (hq i)
  have hstm : ∀ i β, MeasurableCondition (UltrafilterTendstoAtTopRepData.depth sc m).n (a i β) := fun i β => by
    rw [UltrafilterTendstoAtTopRepData.depthEqM (ht i).1 (ht i).2.1]
    obtain ⟨-, -, g, -, -, hdiscInProof_2⟩ := ht i
    exact (hdiscInProof_2 β).1
  have hω : w.subalgebraInProof (UltrafilterTendstoAtTopRepData.depth sc m).ω := S.thin.subalgebraInProof_10
  obtain ⟨-, -, -, -, hNotLtIdentity_2⟩ := DivMulEqDivDivCTheory.powLeC hT S.hOneLeB S.hc S.hcImpl S.hc' S.hPowBound_67
  have hsmulImpl := DivMulEqDivDivCTheory.algebraMapBound_14 hT S.hOneLeB hd1Impl hdc hcTImpl S.hcImpl S.hc' S.hPowBound_67
  have hPowIdentity_281 : (0 : ℝ) ≤ (sc.T ^ (c + 10))⁻¹ := by positivity
  have isPreconnectedInProof_12 : (100 : ℝ) ≤ sc.T ^ (c + 10) := hT.trans (le_self_pow₀ coefficientNormInProof (by omega))
  have hej : (sc.T ^ (c + 10))⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) isPreconnectedInProof_12
  have hJImpl : ∀ p : ν × (L ≃ₐ[ℚ] L), ∃ J : w.NeZeroSubmoduleZModDigitsData (UltrafilterTendstoAtTopRepData.depth sc m).ω p.2 (q p.1) (UltrafilterTendstoAtTopRepData.depth sc m).n
      (κ p.1 • a p.1 p.2) (2 * (sc.T ^ cH + 2))
      (B * sc.T ^ cH + w.algebraMapInProof * (sc.T ^ cH + 2) * Real.log (2 * (sc.T ^ cH + 2) / (sc.T ^ (c + 10))⁻¹))
      (31 * (sc.T ^ (c + 10))⁻¹) (UltrafilterTendstoAtTopRepData.depth sc m).τ (31 * (sc.T ^ (c + 10))⁻¹),
      ∀ Z, J.Y Z = κ p.1 • (supportMemIdeal hCLeH S (hgood p.1) p.2).Y Z := by
    rintro ⟨i, β⟩
    obtain ⟨LamAlgebraicNumbersCondition, hJ1⟩ := CastHomApplyNatCastValTheory.existsEqvTop w (measurableConditionDepth (hgood i) β) (depthBound_6 (hgood i) (ht i) (hq i))
      (supportMemIdeal hCLeH S (hgood i) β)
    obtain ⟨NumberFieldIsCMCondition, hJ2⟩ := CastHomApplyNatCastValTheory.existsAlgebraMapLog w (e₁ := (sc.T ^ (c + 10))⁻¹) LamAlgebraicNumbersCondition (hstm i β) (κ i) (hκ i) hω
      hPowIdentity_281 (one_le_pow₀ coefficientNormInProof) (by have := S.hOneLeB; positivity) (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)) (by positivity) hsmulImpl
    obtain ⟨IdealCondition, idealCondition⟩ := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.mono w (R' := 2 * (sc.T ^ cH + 2))
      (B' := B * sc.T ^ cH + w.algebraMapInProof * (sc.T ^ cH + 2) * Real.log (2 * (sc.T ^ cH + 2) / (sc.T ^ (c + 10))⁻¹))
      (e' := 31 * (sc.T ^ (c + 10))⁻¹) (τ' := (UltrafilterTendstoAtTopRepData.depth sc m).τ) (ε' := 31 * (sc.T ^ (c + 10))⁻¹) NumberFieldIsCMCondition
      le_rfl le_rfl (by linarith) (by show sc.τ ≤ _; rw [S.τ_eq]; exact hNotLtIdentity_2) (by linarith)
    exact ⟨IdealCondition, fun Z => by rw [idealCondition, hJ2 Z, hJ1]⟩
  choose J hJY using hJImpl
  let a' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun p => κ p.1 • a p.1 p.2
  let inrInProof_2 : Finset (ν × (L ≃ₐ[ℚ] L)) := Finset.univ.filter fun p => a' p ≠ 0
  have ha0 : ∀ p ∉ inrInProof_2, a' p = 0 := fun p hp => by simpa [inrInProof_2] using hp
  have hs : ∀ p, MeasurableCondition (UltrafilterTendstoAtTopRepData.depth sc m).n (a' p) := fun p => (hstm p.1 p.2).smul (κ p.1)
  have hN : (inrInProof_2.card : ℝ) ≤ sc.T ^ 2 := by
    have h1 : inrInProof_2.card ≤ Fintype.card (ν × (L ≃ₐ[ℚ] L)) := Finset.card_le_univ _
    rw [Fintype.card_prod, cardIdentity_126] at h1
    calc (inrInProof_2.card : ℝ) ≤ ((Fintype.card ν * Fintype.card w.D : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (Fintype.card ν : ℝ) * Fintype.card w.D := by push_cast; ring
      _ ≤ sc.T * sc.T := mul_le_mul hν (hdc.trans hcTImpl) (by positivity) (by linarith)
      _ = sc.T ^ 2 := by ring
  obtain ⟨hε, he⟩ := DivMulEqDivDivCTheory.powBoundInProof_879 (c := c) hT S.hc (Nat.cast_nonneg _) hN
  have hargImpl : (1 : ℝ) ≤ 2 * (sc.T ^ cH + 2) / (sc.T ^ (c + 10))⁻¹ := by
    rw [div_inv_eq_mul]
    have h1 := one_le_pow₀ (n := cH) coefficientNormInProof
    have h2 := one_le_pow₀ (n := c + 10) coefficientNormInProof
    nlinarith
  have hB₀ : 0 ≤ B * sc.T ^ cH + w.algebraMapInProof * (sc.T ^ cH + 2) *
      Real.log (2 * (sc.T ^ cH + 2) / (sc.T ^ (c + 10))⁻¹) := by
    have := S.hOneLeB
    exact add_nonneg (by positivity) (mul_nonneg (mul_nonneg hAlgebraMapNonneg (by positivity)) (Real.log_nonneg hargImpl))
  have htrImpl := FilterEqNilIffFilterConsTheory.submoduleGt_64 w (sc := UltrafilterTendstoAtTopRepData.depth sc m) hω inrInProof_2 ha0 hs (fun p => J p.1)
    (by have := pow_nonneg (by linarith : (0 : ℝ) ≤ sc.T) cH; linarith) hB₀ (by positivity) (by linarith)
    (by show _ + sc.e / 2 ≤ _; rw [S.fderivEqElim]; exact hε) (by show _ ≤ sc.e; rw [S.fderivEqElim]; exact he)
    (fun h1 => by
      show FilterEqNilIffFilterConsTheory.AlgebraMapLogCondition_2 _ _ _ _ _ _ sc.e sc.G sc.ω.Λ
      rw [S.fderivEqElim, S.singleIdentity_14]
      exact DivMulEqDivDivCTheory.algebraMapLog_3 hT S.hOneLeB hd1Impl hdc hcTImpl (by exact_mod_cast h1) hN S.hcImpl S.hc' S.hPowBound_67)
    X hX
  have hptImpl : (boxSum Finset.univ fun i => κ i • InvLeInvCTheory.fractionRingAlgebraMap hCLeH S (a i) (q i) (X i)) =
      boxSum Finset.univ fun γ => boxSum Finset.univ fun τ' =>
        if h : (γ, τ') ∈ inrInProof_2 then (J (γ, τ')).Y (X γ) else 0 := by
    congr 1
    funext γ
    rw [spanIdentity_12 hCLeH S (hgood γ), ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory.spanIdentity_3]
    congr 1
    funext τ'
    by_cases hl : (γ, τ') ∈ inrInProof_2
    · rw [dif_pos hl, hJY (γ, τ')]
      have hNeInProof : a γ τ' ≠ 0 := by
        intro h0
        simp only [inrInProof_2, a', Finset.mem_filter, Finset.mem_univ, true_and] at hl
        exact hl (by rw [h0, _root_.smul_zero])
      rw [if_neg hNeInProof]
    · rw [dif_neg hl]
      have h0 : κ γ = 0 ∨ a γ τ' = 0 := by
        simp only [inrInProof_2, a', Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hl
        exact smul_eq_zero.1 hl
      rcases h0 with hk | ha
      · rw [hk, ArithmeticProofFramework.RadialMetricAction.valueEqZero_3]
      · rw [if_pos ha, ArithmeticProofFramework.RadialMetricAction.valueEqZero_10]
  rw [hptImpl]
  exact htrImpl

open ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.InvLeInvCTheory in
def eqvTop_2 {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {c cH c'' c' : ℕ} {B : ℝ} (hCLeH : NeZeroExpCondition L (c + 10) cH)
    (S : IndepCondition w sc c cH c'' c' B) : QuantitativeNeZeroSubmoduleDepthData w sc c B where
  fractionRingAlgebraMap := InvLeInvCTheory.fractionRingAlgebraMap hCLeH S
  eqv := by intro m q _ a ht hq; exact eqvInProof_33 hCLeH S ht hq
  topInProof_2 := by intro m q _ a X ht hq hX; exact matrixCondition_59 hCLeH S X ht hq hX
  fix := by intro m q _ a X ht hq hX; exact submoduleMatrix_129 hCLeH S X ht hq hX
  approx := by intro m q _ a X ht hq hX; exact spanIdentityCoefficientNorm hCLeH S X ht hq hX
  zero := by intro q _ X; exact rEqAlgebraMap hCLeH S q X
  submoduleZMod_16 := by
    intro ν _ _ m a q _ X κ hν ht hq hX hκ
    exact depthGtSubmodule_4 hCLeH S m a q X κ hν ht hq hX hκ

theorem cIdentity_29 (hH : ZeroFreeHalfPlane.Field.QuantitativeImpl.NeZeroMeasurableConditionCondition L) (c : ℕ) (hc : 1 ≤ c) : ∃ c' : ℕ, c ≤ c' ∧
    ∀ (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) (tEq : UltrafilterTendstoAtTopRepData) (T' : ℝ) (n' : ℕ) (B : ℝ),
      w.SubalgebraIdealCondition tEq.ω ⌊tEq.lo⌋₊ (tEq.T ^ c')⁻¹ → tEq.Y ≤ 2 * tEq.lo → tEq.lo = (⌊tEq.lo⌋₊ : ℝ) →
      100 ≤ T' → w.algebraMapInProof ^ 10 ≤ T' → T' ^ c' ≤ tEq.T → 1 ≤ n' → (n' : ℝ) * Real.log tEq.Y ≤ T' →
      1 ≤ B → B ^ c' ≤ tEq.lo → (B * T') ^ c' ≤ tEq.ω.Λ →
      ∃ (c'' : ℕ) (sc : UltrafilterTendstoAtTopRepData), c'' ≤ c' ∧ sc.ω = tEq.ω ∧ sc.lo = tEq.lo ∧ sc.Y = tEq.Y ∧ sc.n = n' ∧
        sc.T = T' ∧ sc.e = (T' ^ c)⁻¹ ∧ sc.τ = (T' ^ c'')⁻¹ ∧ sc.G = B * T' ^ c'' ∧
        Nonempty (QuantitativeNeZeroSubmoduleDepthData w sc c B) := by
  obtain ⟨cH, hCLeH⟩ := hH (c + 10)
  refine ⟨21 * ((2 * cH + 5 * c + 50) + c), by omega, ?_⟩
  intro w tEq T' n' B consValFinOne hY hlo hT hAlgebraMapLeT hTT hn logInProof_151 hB hLeCeilIdentity_3 hΛ
  have coefficientNormInProof : (1 : ℝ) ≤ T' := by linarith
  have hT0Impl : (0 : ℝ) < T' := by linarith
  obtain ⟨hs1, hs2Impl, hEquivIdentity, hSBound_4, -⟩ := DivMulEqDivDivCTheory.powLeC (c'' := 2 * cH + 5 * c + 50) hT hB hc le_rfl
    le_rfl hΛ
  let sc : UltrafilterTendstoAtTopRepData := ⟨tEq.ω, n', T', (T' ^ c)⁻¹, (T' ^ (2 * cH + 5 * c + 50))⁻¹, B * T' ^ (2 * cH + 5 * c + 50),
    tEq.lo, tEq.Y, tEq.existsComputableEffectiveCase, hn, logInProof_151, hT, hSBound_4, inv_pos.2 (pow_pos hT0Impl _), hs1, inv_pos.2 (pow_pos hT0Impl _),
    hs2Impl, hEquivIdentity⟩
  have hOneBound_45 : 1 ≤ 21 * ((2 * cH + 5 * c + 50) + c) := by omega
  have hAddIdentity_88 : cH ≤ 21 * ((2 * cH + 5 * c + 50) + c) := by omega
  have hsTImpl : T' ^ cH ≤ tEq.T ^ (21 * ((2 * cH + 5 * c + 50) + c)) := by
    have h1 : T' ^ cH ≤ T' ^ (21 * ((2 * cH + 5 * c + 50) + c)) := pow_le_pow_right₀ coefficientNormInProof hAddIdentity_88
    have h2 : (1 : ℝ) ≤ tEq.T := (one_le_pow₀ coefficientNormInProof).trans hTT
    exact (h1.trans hTT).trans (le_self_pow₀ h2 (by omega))
  have S : InvLeInvCTheory.IndepCondition w sc c cH (2 * cH + 5 * c + 50) (21 * ((2 * cH + 5 * c + 50) + c)) B :=
    { hc := hc, tEqLeSelfPowLe := hT, algebraMapLeS := hAlgebraMapLeT
      thin := ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData.SubalgebraIdealCondition.mono w (inv_anti₀ (pow_pos hT0Impl _) hsTImpl) consValFinOne
      realInProof_7 := hlo, powBoundInProof_17 := hY, hOneLeB := hB, hPowBound_60 := hLeCeilIdentity_3, hPowBound_67 := hΛ, fderivEqElim := rfl, τ_eq := rfl, singleIdentity_14 := rfl
      hcImpl := le_rfl, hc' := le_rfl }
  exact ⟨2 * cH + 5 * c + 50, sc, by omega, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨eqvTop_2 hCLeH S⟩⟩

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData
