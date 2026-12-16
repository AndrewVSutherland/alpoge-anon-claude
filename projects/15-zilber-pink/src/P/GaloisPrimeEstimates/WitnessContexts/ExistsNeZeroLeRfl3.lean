module
public import P.GaloisPrimeEstimates.WitnessContexts.ExistsNeZeroLeRfl5
public import P.GaloisPrimeEstimates.WitnessUpdates.ExistsValuationSubringAlgebraic2
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.LinearIndependentIdentity
public import P.GaloisReductionEstimates.LiftingModels.MulBound
public import P.GaloisPrimeEstimates.ResidueVariableParts.IcoIndicatorLog
public import P.GaloisPrimeEstimates.WitnessContexts.CtxLtMulDivSucc
public import P.GaloisPrimeEstimates.WitnessContexts.NeZeroLeRfl
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.ValuationSubringBound
public import P.GaloisPrimeEstimates.WitnessContexts.FinsuppIdentity
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.LogIdentity
public import P.GaloisPrimeEstimates.WitnessContexts.LogLeMax
public import P.GaloisPrimeEstimates.WitnessContexts.MidBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CtxZpowNonnegTheory
open ArithmeticProofFramework ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem injectiveGt_17 {κ : Type} {Ps : Finset (valuationSubringInProof L)} {n : ℕ} (p : Ps) (j : ℕ) :
    Function.Injective fun α : κ => (inlInr_18 p j α : QuantitativeCarrier κ Ps n) := by
  intro a b h
  simp only [inlInr_18] at h
  split_ifs at h with hj
  · exact Sum.inl_injective h
  · simpa using h

theorem addDistinct_5 {κ : Type} {Ps : Finset (valuationSubringInProof L)} {n : ℕ} (hn : 1 ≤ n) (p : Ps) (a b : κ) :
    (inlInr_18 p n a : QuantitativeCarrier κ Ps n) ≠ inlInr_18 p (2 * n + 1) b := by
  simp only [inlInr_18, if_neg (show n ≠ 0 by omega), if_neg (show 2 * n + 1 ≠ 0 by omega)]
  intro h
  simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem addEqInr {κ : Type} {Ps : Finset (valuationSubringInProof L)} {n : ℕ} (p : Ps) (a : κ) :
    (inlInr_18 p (2 * n + 1) a : QuantitativeCarrier κ Ps n) = Sum.inr (p, a, Fin.last (2 * n)) := by
  simp only [inlInr_18, if_neg (show 2 * n + 1 ≠ 0 by omega)]
  congr
  simp [Nat.mod_eq_of_lt (show 2 * n < 2 * n + 1 by omega)]

theorem inrIdentity_33 {κ : Type} {Ps : Finset (valuationSubringInProof L)} {n : ℕ} (hn : 1 ≤ n) (p : Ps) (a : κ) :
    (inlInr_18 p n a : QuantitativeCarrier κ Ps n) = Sum.inr (p, a, ⟨(n - 1) % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) := by
  simp only [inlInr_18, if_neg (show n ≠ 0 by omega)]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CtxZpowNonnegTheory

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem existsNeZeroLeRfl_4 (hH : NeZeroMeasurableConditionCondition L) : ∃ ctxInProof_2 : ℕ, 10 ≤ ctxInProof_2 ∧ ∀ c₂ : ℕ, ctxInProof_2 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → DepTauCardDepData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.MulSemiringActionCarrier sc (q α) (fun τ' => (leRfl_2 σ (g.leRfl (iA α) (tA α)) (S α) τ').of_applyInProof))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (V : ∀ α, MixedSampleSpace → Θ α) (Ps : Finset (valuationSubringInProof L)) (s : κ → valuationSubringInProof L → ℝ),
      NeZeroSubmoduleExpIdentityPhiData w c sc g σ iA tA S q X V Ps s →
      σ ≠ 1 →
    ∀ U : NeZeroLeRflOfApplyCtxData w c c₂ cF sc g σ iA tA S q J X V Ps, letI := U.lv.letIInProof_74; ∀ p (hp : p ∈ Ps),
      (w.surjectiveIffValuation p).b (U.lv.Λ.mvPolynomialEqAeval U.lv.hExpIdentityIdentity)
          ((w.surjectiveIffValuation p).isUnitIffEval (submoduleInProof_115 w p (fun α => U.lv.hExpIdentityIdentity (inlInr_18 ⟨p, hp⟩ sc.n α)) fun α => (s α p).toNNReal)) ≤
        ∑ α, s α p * (Real.log (quantitativeInProof p : ℝ) + 3 * g.η) + g.β / (4 * sc.T) := by
  classical
  obtain ⟨a₁, ha₁, h₁⟩ := existsNeZeroLeRfl_6 hH
  obtain ⟨a₂, ha₂, h₂⟩ := existsValuationSubringAlgebraic_2 hH
  obtain ⟨a₃, ha₃, h₃⟩ := linearIndependentIdentity hH
  obtain ⟨a₄, h₄⟩ := rangeIoiGe hH
  refine ⟨a₁ + a₂ + a₃ + a₄, by omega, fun c₂ hc₂ cF hcF => ?_⟩
  have h10Impl : 10 ≤ c₂ := by omega
  obtain ⟨b₁, hb₁⟩ := h₁ c₂ (by omega) cF hcF
  obtain ⟨b₂, hb₂⟩ := neZeroLeRfl_8 (L := L) c₂ cF
  obtain ⟨b₃, hMulIdentity_15⟩ := neZeroLeRfl_6 (L := L) c₂ cF h10Impl
  obtain ⟨b₄, hNormLtOne⟩ := neZeroLeRfl_2 (L := L) c₂ cF h10Impl
  obtain ⟨hLe_60, hValuationIdentityIdentity_12⟩ := neZeroLeRfl (L := L) c₂ cF h10Impl
  obtain ⟨b₆, hNormLtOne_2⟩ := neZeroLeRfl_3 (L := L) c₂ cF
  obtain ⟨hPowEqPowLeOne, hValuationIdentityIdentity_9⟩ := InnerPowLePowOfLeOneTheory.logLeMax (L := L) c₂ cF h10Impl
  obtain ⟨b₈, hNormLtOne_3⟩ := ZpowOfNatZpowNegTheory.midBound (L := L) c₂ cF h10Impl
  refine ⟨b₁ + b₂ + b₃ + b₄ + hLe_60 + b₆ + hPowEqPowLeOne + b₈ + 1, ?_⟩
  intro c hc w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s hyp hσ U
  intro p hp
  letI := U.lv.letIInProof_74
  have hn : 1 ≤ sc.n := sc.nBound
  set P : Ps := ⟨p, hp⟩ with hP
  set K := U.ctx p hp with hK
  set pos : κ → QuantitativeCarrier κ Ps sc.n := fun α => inlInr_18 P sc.n α with hpos
  set finiteTypeEqSpec : κ → QuantitativeCarrier κ Ps sc.n := fun α => inlInr_18 P (2 * sc.n + 1) α with hft
  have hInjectiveIdentity_15 : Function.Injective pos := CtxZpowNonnegTheory.injectiveGt_17 P sc.n
  have hftI : Function.Injective finiteTypeEqSpec := CtxZpowNonnegTheory.injectiveGt_17 P (2 * sc.n + 1)
  have hdisj : ∀ a b, pos a ≠ finiteTypeEqSpec b := fun a b => CtxZpowNonnegTheory.addDistinct_5 hn P a b
  have nonnegativeLeMax : ∀ a, U.lv.Λ.part (finiteTypeEqSpec a) = 0 := fun a => by
    rw [show finiteTypeEqSpec a = _ from CtxZpowNonnegTheory.addEqInr P a]
    exact U.lv.existsValuationSubringAlgebraic_2 P a
  have hF := fun a => hb₂ c (by omega) w sc g σ κ iA tA S q J Θ X V Ps s hyp U p hp a
  have hc1 : 1 ≤ c := by omega
  have hTBound_2 : (100 : ℝ) ≤ sc.T := K.hRealBound
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hPowBound_72 : sc.T ≤ g.β := (le_self_pow₀ (by linarith) (by omega)).trans hyp.logBound.1.2.2.2.1
  have filterInProof_54 : (0 : ℝ) ≤ g.β := by linarith
  have hx : 1 < quantitativeInProof_5 g sc.T := by
    unfold quantitativeInProof_5
    have h1 : (1 : ℝ) < g.β * sc.T := by nlinarith
    calc (1 : ℝ) < g.β * sc.T := h1
      _ ≤ (g.β * sc.T) ^ 3 := le_self_pow₀ h1.le (by norm_num)
  have hP2 : 2 ≤ quantitativeInProof p := (p.1.P).2.two_le
  have hZpowNonneg_2 := xLeFind hP2 hx
  have hValueNonneg_44 : 0 < findInProof (quantitativeInProof p) (quantitativeInProof_5 g sc.T) := by
    have : (0 : ℝ) < findInProof (quantitativeInProof p) (quantitativeInProof_5 g sc.T) := by linarith [hZpowNonneg_2.1]
    exact_mod_cast this
  set s₀ := findInProof_2 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n with hs₀
  set ω := findInProof_4 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n with hω
  have hPs : quantitativeInProof p ∣ s₀ := by
    simp only [hs₀, findInProof_2]
    exact dvd_pow hZpowNonneg_2.2.2 (by omega)
  have hSDivisibility : s₀ ∣ ω := by
    simp only [hs₀, hω, findInProof_4]
    exact dvd_mul_right _ _
  have hValueNeZero_18 : ω ≠ 0 := by
    simp only [hω, findInProof_4, findInProof_2]
    positivity
  haveI : NeZero ω := ⟨hValueNeZero_18⟩
  obtain ⟨W, hW⟩ := PiCongrLeftPiEquivPiSubtypeProdTheory.finsuppIdentity U ω
  have evalInProof_31 : IsUniformLocal (fun o γ => U.lv.hExpIdentityIdentity γ o) := PiCongrLeftPiEquivPiSubtypeProdTheory.letIInProof_12 U
  have hcnImpl := hNormLtOne c (by omega) w sc g σ κ iA tA S q J Θ X V Ps s hyp U
  have hnr := hValuationIdentityIdentity_12 c (by omega) w sc g σ κ iA tA S q J Θ X V Ps s hyp U
  have hPosIdentity_9 : ∀ α, K.CardLogCondition (elimFind (Ps := Ps) g sc.T sc.n q (pos α)) := fun α => (hF α).2.2.2.2.1
  have hElimFindIdentity : ∀ α, K.CardLogCondition (elimFind (Ps := Ps) g sc.T sc.n q (finiteTypeEqSpec α)) := fun α => (hF α).2.2.2.2.2.1
  have hPosIdentity : ∀ α, K.NumberFieldCloseLogHeightSetupData (elimFind (Ps := Ps) g sc.T sc.n q (pos α)) := fun α => by
    have e : pos α = Sum.inr (P, α, ⟨(sc.n - 1) % (2 * sc.n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) :=
      CtxZpowNonnegTheory.inrIdentity_33 hn P α
    rw [e]
    exact hNormLtOne_2 c (by omega) w sc g σ κ iA tA S q J Θ X V Ps s hyp U p hp α _
  have hom := fun α => (hMulIdentity_15 c (by omega) w sc g σ κ iA tA S q J Θ X V Ps s hyp U p hp α).1
  have e1 := hb₁ c (by omega) w sc g σ κ iA tA S q J Θ X V Ps s hyp hσ U p hp
  have e2 := h₂ c₂ (by omega) cF hcF w U.sc₂ (logLeFloor g sc.T) sc.T σ p κ K (QuantitativeCarrier κ Ps sc.n)
    (elimFind (Ps := Ps) g sc.T sc.n q) (inlLeRfl g σ sc.n iA tA S) ((U.sc₂.T ^ 5)⁻¹) U.lv.Λ le_rfl (U.hCtxIdentity p hp)
    hcnImpl U.lv.hExpIdentityIdentity evalInProof_31 hnr pos finiteTypeEqSpec hInjectiveIdentity_15 hftI hdisj nonnegativeLeMax s₀ hPs (fun α => ⟨(hF α).2.2.1, (hF α).2.2.2.1⟩)
    hPosIdentity_9 hElimFindIdentity (fun α => (hF α).2.2.2.2.2.2.1) (fun α => by exact_mod_cast (hF α).2.2.2.2.2.2.2.1)
    (fun α => by exact_mod_cast (hF α).2.2.2.2.2.2.2.2) ω W hW hSDivisibility hom
  set s' : κ → ℝ≥0 := fun α => (s α p).toNNReal with hs'
  set valuationSubringInProof_6 : ℝ≥0 := Finset.univ.sup s' with hValuationSubringBound_2
  set t : κ → ℝ≥0 := fun α => s' α / valuationSubringInProof_6 with ht'
  have hle : ∀ α, s' α ≤ valuationSubringInProof_6 := fun α => Finset.le_sup (f := s') (Finset.mem_univ α)
  have ht : ∀ α, t α ≤ 1 := fun α => div_le_one_of_le₀ (hle α) (by positivity)
  have hst : s' = valuationSubringInProof_6 • t := by
    funext α
    simp only [Pi.smul_apply, smul_eq_mul, ht']
    by_cases h0 : valuationSubringInProof_6 = 0
    · have h := hle α
      rw [h0] at h ⊢
      simpa using le_antisymm h (zero_le)
    · rw [mul_div_cancel₀ _ h0]
  have hValuationSubringEqBy : (valuationSubringInProof_6 : ℝ) ≤ g.β * sc.T := by
    have h : valuationSubringInProof_6 ≤ (g.β * sc.T).toNNReal :=
      Finset.sup_le fun α _ => Real.toNNReal_le_toNNReal (hyp.weights α p).2
    have h' := NNReal.coe_le_coe.mpr h
    rwa [Real.coe_toNNReal _ (by positivity)] at h'
  set u := w.resInProof p (K.U.rationalPointEqOne (fun α => elimFind (Ps := Ps) g sc.T sc.n q (pos α)) (K.inlInrLeSelfPow hPosIdentity_9)
    fun α => U.lv.hExpIdentityIdentity (pos α)) with hu
  set finiteIndexInProof_14 : ℝ := (sc.n + 1) * Fintype.card κ * (sc.T ^ 30)⁻¹ +
    2 * Fintype.card κ * (4 * U.sc₂.T ^ (-9 : ℤ)) * radius (w.resInProof p (U.lv.Λ.mvPolynomialEqAeval U.lv.hExpIdentityIdentity)) with hONonneg_3
  have hByIdentity_325 : 0 ≤ finiteIndexInProof_14 := by
    have : (0 : ℝ) ≤ U.sc₂.T := by rw [U.inner.1.2.2.2.2]; positivity
    have h9Impl : (0 : ℝ) ≤ U.sc₂.T ^ (-9 : ℤ) := zpow_nonneg this _
    have : (0 : ℝ) ≤ radius (w.resInProof p (U.lv.Λ.mvPolynomialEqAeval U.lv.hExpIdentityIdentity)) := dist_nonneg
    positivity
  have hchain : conePairing (w.resInProof p (U.lv.Λ.mvPolynomialEqAeval U.lv.hExpIdentityIdentity)) u ≤
      conePairing u (w.resInProof p (U.lv.Λ.mvPolynomialEqAeval (submoduleExpIdentity w U.lv.hExpIdentityIdentity pos W))) + finiteIndexInProof_14 := by
    have := e1; have := e2; simp only [hONonneg_3]; linarith
  set υ : ℝ := ∑ α, (t α : ℝ) * (rangeIoi_2 1 (icoIndicatorLog (logLeFloor g sc.T) (K.iA α) (quantitativeInProof_2 p)) -
    U.sc₂.T ^ (-4 : ℤ)) with hArithmeticIdentity
  have hPosIdentity_2 : IsUniformLocal (fun o α => U.lv.hExpIdentityIdentity (pos α) o) := PiCongrLeftPiEquivPiSubtypeProdTheory.letIInProof_9 U hInjectiveIdentity_15
  have hM := h₄ c₂ (by omega) cF w U.sc₂ (logLeFloor g sc.T) sc.T σ p κ K
    (fun α => elimFind (Ps := Ps) g sc.T sc.n q (pos α)) (K.inlInrLeSelfPow hPosIdentity_9) hPosIdentity
    (fun α => U.lv.hExpIdentityIdentity (pos α)) hPosIdentity_2 t ht
  have e3Impl := h₃ c₂ (by omega) cF hcF w U.sc₂ (logLeFloor g sc.T) sc.T σ p κ K (QuantitativeCarrier κ Ps sc.n)
    (elimFind (Ps := Ps) g sc.T sc.n q) (inlLeRfl g σ sc.n iA tA S) ((U.sc₂.T ^ 5)⁻¹) U.lv.Λ le_rfl (U.hCtxIdentity p hp)
    hcnImpl U.lv.hExpIdentityIdentity evalInProof_31 hnr pos hInjectiveIdentity_15 (K.inlInrLeSelfPow hPosIdentity_9) ω W hW (hPs.trans hSDivisibility) hom u (Or.inr rfl) t ht finiteIndexInProof_14 υ
    hByIdentity_325 hchain hM
  have hR := KerNeTopDvdPrimePowTheory.logIdentity_12 p
  have hErrBound := hValuationIdentityIdentity_9 c (by omega) w sc g σ κ iA tA S q J Θ X V Ps s hyp U p hp
  rw [← hONonneg_3] at hErrBound
  have hslImpl := hNormLtOne_3 c (by omega) w sc g σ κ iA tA S q J Θ X V Ps s hyp U (valuationSubringInProof_6 : ℝ) (NNReal.coe_nonneg valuationSubringInProof_6) hValuationSubringEqBy
  have hENNRealGt : ∀ α, Real.log (quantitativeInProof_2 p) - 3 * g.η ≤
      rangeIoi_2 1 (icoIndicatorLog (logLeFloor g sc.T) (K.iA α) (quantitativeInProof_2 p)) := fun α =>
    (expStrictBound (logLeFloor g sc.T) (K.iA α) hR.1).1
  have he0 : (0 : ℝ) ≤ U.sc₂.T ^ (-4 : ℤ) := zpow_nonneg (by rw [U.inner.1.2.2.2.2]; positivity) _
  have hIp : conePairing (w.resInProof p (U.lv.Λ.mvPolynomialEqAeval U.lv.hExpIdentityIdentity)) (resInProof_3 w p U.lv.hExpIdentityIdentity pos t) ≤
      ∑ α, (t α : ℝ) * (Real.log (quantitativeInProof p : ℝ) + 3 * g.η) + sc.T ^ (-10 : ℤ) := by
    have hsum : ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) - υ ≤
        ∑ α, (t α : ℝ) * (Real.log (quantitativeInProof p : ℝ) + 3 * g.η) + Fintype.card κ * U.sc₂.T ^ (-4 : ℤ) := by
      rw [hArithmeticIdentity, ← Finset.sum_sub_distrib]
      calc _ ≤ ∑ α : κ, ((t α : ℝ) * (Real.log (quantitativeInProof p : ℝ) + 3 * g.η) + U.sc₂.T ^ (-4 : ℤ)) :=
            Finset.sum_le_sum fun α _ => by
              have h1 := mul_le_mul_of_nonneg_left (hENNRealGt α) (NNReal.coe_nonneg (t α))
              have h2 : (t α : ℝ) * U.sc₂.T ^ (-4 : ℤ) ≤ U.sc₂.T ^ (-4 : ℤ) :=
                mul_le_of_le_one_left he0 (by exact_mod_cast ht α)
              rw [hR.2]
              nlinarith
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  have hB := IsGaloisLetITheory.valuationSubringBound w p (fun α => U.lv.hExpIdentityIdentity (pos α)) hPosIdentity_2 (U.lv.Λ.mvPolynomialEqAeval U.lv.hExpIdentityIdentity) s' t valuationSubringInProof_6 hst
  have hsum2 : (valuationSubringInProof_6 : ℝ) * ∑ α, (t α : ℝ) * (Real.log (quantitativeInProof p : ℝ) + 3 * g.η) =
      ∑ α, s α p * (Real.log (quantitativeInProof p : ℝ) + 3 * g.η) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have h := congrArg (fun f => ((f α : ℝ≥0) : ℝ)) hst
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, hs', Real.coe_toNNReal _ (hyp.weights α p).1] at h
    rw [← mul_assoc, ← h]
  have hs0 : (0 : ℝ) ≤ valuationSubringInProof_6 := NNReal.coe_nonneg valuationSubringInProof_6
  calc _ ≤ (valuationSubringInProof_6 : ℝ) * conePairing (w.resInProof p (U.lv.Λ.mvPolynomialEqAeval U.lv.hExpIdentityIdentity)) (resInProof_3 w p U.lv.hExpIdentityIdentity pos t) +
          2 * radius (U.lv.Λ.mvPolynomialEqAeval U.lv.hExpIdentityIdentity).shiftByNegFirstMoment := hB
    _ ≤ (valuationSubringInProof_6 : ℝ) * (∑ α, (t α : ℝ) * (Real.log (quantitativeInProof p : ℝ) + 3 * g.η) + sc.T ^ (-10 : ℤ)) +
          2 * radius (U.lv.Λ.mvPolynomialEqAeval U.lv.hExpIdentityIdentity).shiftByNegFirstMoment := by gcongr
    _ = ∑ α, s α p * (Real.log (quantitativeInProof p : ℝ) + 3 * g.η) +
          ((valuationSubringInProof_6 : ℝ) * sc.T ^ (-10 : ℤ) + 2 * radius (U.lv.Λ.mvPolynomialEqAeval U.lv.hExpIdentityIdentity).shiftByNegFirstMoment) := by
      rw [mul_add, hsum2]; ring
    _ ≤ _ := by linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
