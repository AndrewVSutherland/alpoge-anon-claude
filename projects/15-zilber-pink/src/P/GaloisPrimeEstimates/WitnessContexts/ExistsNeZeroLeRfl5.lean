module
public import P.GaloisPrimeEstimates.WitnessContexts.Submodule
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.ExpIdentityGtX
public import P.GaloisPrimeEstimates.WitnessContexts.CtxLtMulDivSucc
public import P.GaloisPrimeEstimates.WitnessContexts.NeZeroLeRfl2
public import P.GaloisPrimeEstimates.WitnessPrimePowers.OneBound
public import P.PrimeDigitModels.DigitModelConstruction.FlatEqv

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CtxHunifTheory
open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem unfoldInlInrEq {κ : Type} {Ps : Finset (valuationSubringInProof L)} {n : ℕ} (p : Ps) {j j' : ℕ} {α α' : κ}
    (h : (inlInr_18 p j α : QuantitativeCarrier κ Ps n) = inlInr_18 p j' α') : α = α' := by
  unfold inlInr_18 at h
  split_ifs at h <;> simp_all

theorem inlInrEqInr {κ : Type} {Ps : Finset (valuationSubringInProof L)} {n : ℕ} (p : Ps) {j : ℕ} (hj : j ≠ 0) (α : κ) :
    (inlInr_18 p j α : QuantitativeCarrier κ Ps n) =
      Sum.inr (p, α, ⟨(j - 1) % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) := if_neg hj

theorem inlInrDistinct {κ : Type} {Ps : Finset (valuationSubringInProof L)} {n : ℕ} (p : Ps) {j : ℕ} (hj : j ≤ 2 * n) (α : κ) :
    (inlInr_18 p j α : QuantitativeCarrier κ Ps n) ≠ inlInr_18 p (j + 1) α := by
  intro h
  rw [inlInrEqInr p (Nat.succ_ne_zero j)] at h
  by_cases h0 : j = 0
  · subst h0
    simp [inlInr_18] at h
  · rw [inlInrEqInr p h0] at h
    simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and] at h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem cardBound_228 {κ ν : Type} [Fintype κ] [DecidableEq κ] (F : (κ → ν) → ℝ) (a b : κ → ν) (ε : ℝ)
    (h : ∀ (M : Finset κ) (α₀ : κ), α₀ ∉ M →
      F (fun α => if α ∈ M then b α else a α) ≤
        F (Function.update (fun α => if α ∈ M then b α else a α) α₀ (b α₀)) + ε) :
    F a ≤ F b + Fintype.card κ * ε := by
  have key : ∀ M : Finset κ, F a ≤ F (fun α => if α ∈ M then b α else a α) + M.card * ε := by
    intro M
    induction M using Finset.induction_on with
    | empty => simp
    | insert x M hx ih =>
      have h1 := h M x hx
      have e : Function.update (fun α => if α ∈ M then b α else a α) x (b x) =
          fun α => if α ∈ insert x M then b α else a α := by
        funext α
        by_cases hα : α = x
        · subst hα; simp
        · simp [Function.update, hα]
      rw [e] at h1
      rw [Finset.card_insert_of_notMem hx]
      push_cast
      linarith
  have := key Finset.univ
  simpa using this

theorem addBound_410 (G : ℕ → ℝ) (n k : ℕ) (ε : ℝ) (h : ∀ j, n ≤ j → j < n + k → G j ≤ G (j + 1) + ε) :
    G n ≤ G (n + k) + k * ε := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (fun j hj hjk => h j hj (by omega))
    have h2 := h (n + k) (by omega) (by omega)
    show G n ≤ G (n + k + 1) + ((k + 1 : ℕ) : ℝ) * ε
    push_cast
    linarith

theorem expBound_105 (β η a t P : ℝ) (f : ℕ) (hβ : 0 < β) (hf : 1 ≤ f) (hP : 0 < P)
    (expInProof_148 : 16 * Real.exp ((t - a) * η) ≤ P) :
    P ^ (f - 1) * (β * Real.exp (t * η)) ≤ P ^ f * (β * Real.exp (a * η)) / 2 := by
  have hA : 0 ≤ P ^ (f - 1) * (β * Real.exp (a * η)) := by positivity
  have he : Real.exp (t * η) = Real.exp (a * η) * Real.exp ((t - a) * η) := by
    rw [← Real.exp_add]; ring_nf
  have hPf : P ^ f = P ^ (f - 1) * P := by rw [← pow_succ]; congr 1; omega
  rw [he, hPf]
  have h2 : Real.exp ((t - a) * η) ≤ P / 2 := by linarith [Real.exp_pos ((t - a) * η)]
  calc P ^ (f - 1) * (β * (Real.exp (a * η) * Real.exp ((t - a) * η)))
      = (P ^ (f - 1) * (β * Real.exp (a * η))) * Real.exp ((t - a) * η) := by ring
    _ ≤ (P ^ (f - 1) * (β * Real.exp (a * η))) * (P / 2) := mul_le_mul_of_nonneg_left h2 hA
    _ = P ^ (f - 1) * P * (β * Real.exp (a * η)) / 2 := by ring

theorem powBoundInProof_607 (x y P : ℝ) (f : ℕ) (hx : 0 ≤ x) (hf : 1 ≤ f) (hP : 0 < P) (h : 4 * x / P ≤ y) :
    P ^ (f - 1) * x ≤ P ^ f * y / 2 := by
  have hPf : P ^ f = P ^ (f - 1) * P := by rw [← pow_succ]; congr 1; omega
  have hq : 0 ≤ P ^ (f - 1) := by positivity
  have h' : 4 * x ≤ y * P := by rwa [div_le_iff₀ hP] at h
  rw [hPf]
  nlinarith [mul_le_mul_of_nonneg_left h' hq, mul_nonneg hq hx]

theorem unfoldMulLeMulOfNonnegLeftLe (g : TendstoFinsetSumCondition) {i i' : ℕ} (h : i ≤ i') : expInProof_20 g i ≤ expInProof_20 g i' := by
  unfold expInProof_20
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) g.hValuePos_2.le)) g.hValuePos.le

theorem expBound_126 (g : TendstoFinsetSumCondition) (i : ℕ) : g.β ≤ expInProof_20 g i := by
  have := unfoldMulLeMulOfNonnegLeftLe g (Nat.zero_le i)
  simpa [expInProof_20] using this

theorem expIdentity_100 (g : TendstoFinsetSumCondition) (i : ℕ) : Real.exp (-g.η) * expInProof_20 g (i + 1) = expInProof_20 g i := by
  unfold expInProof_20
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  push_cast
  ring

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CtxHunifTheory

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem existsNeZeroLeRfl_6 (hH : NeZeroMeasurableConditionCondition L) : ∃ ctxInProof_2 : ℕ, 10 ≤ ctxInProof_2 ∧ ∀ c₂ : ℕ, ctxInProof_2 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → DepTauCardDepData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.MulSemiringActionCarrier sc (q α) (fun τ' => (leRfl_2 σ (g.leRfl (iA α) (tA α)) (S α) τ').of_applyInProof))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (V : ∀ α, MixedSampleSpace → Θ α) (Ps : Finset (valuationSubringInProof L)) (s : κ → valuationSubringInProof L → ℝ),
      NeZeroSubmoduleExpIdentityPhiData w c sc g σ iA tA S q X V Ps s →
      σ ≠ 1 →
    ∀ U : NeZeroLeRflOfApplyCtxData w c c₂ cF sc g σ iA tA S q J X V Ps, letI := U.lv.letIInProof_74; ∀ p (hp : p ∈ Ps),
      conePairing (w.resInProof p (U.lv.Λ.mvPolynomialEqAeval U.lv.hExpIdentityIdentity))
               (w.resInProof p ((U.ctx p hp).U.rationalPointEqOne _ ((U.ctx p hp).inlInrLeSelfPow fun α => (U.hCtxIdentity p hp).2 _)
                 fun α => U.lv.hExpIdentityIdentity (inlInr_18 ⟨p, hp⟩ sc.n α))) ≤
        conePairing (w.resInProof p (U.lv.Λ.mvPolynomialEqAeval U.lv.hExpIdentityIdentity))
          (w.resInProof p ((U.ctx p hp).U.rationalPointEqOne _ ((U.ctx p hp).inlInrLeSelfPow fun α => (U.hCtxIdentity p hp).2 _)
            fun α => U.lv.hExpIdentityIdentity (inlInr_18 ⟨p, hp⟩ (2 * sc.n + 1) α))) +
        (sc.n + 1) * Fintype.card κ * (sc.T ^ 30)⁻¹ := by

  obtain ⟨isAdicCompleteIdeal_2, hCNotMemAdjoin, hA⟩ := expIdentityGtX_4 hH
  obtain ⟨cBImpl, hCBound_2, hB⟩ := expIdentityGtX_3 hH
  refine ⟨max isAdicCompleteIdeal_2 cBImpl, le_trans (by norm_num) (le_trans hCNotMemAdjoin (le_max_left _ _)), ?_⟩
  intro c₂ hc₂ cF hcF
  obtain ⟨c1, h1⟩ := neZeroLeRfl_3 (L := L) c₂ cF
  obtain ⟨c2, h2⟩ := neZeroLeRfl_5 (L := L) c₂ cF
  obtain ⟨c3Impl, h3⟩ := neZeroLeRfl_4 (L := L) c₂ cF
  obtain ⟨ofNatCond, h4⟩ := HundredInnerTheory.neZeroLeRfl_7 hH c₂ cF
  refine ⟨max (max c1 c2) (max c3Impl ofNatCond), ?_⟩
  intro c hc w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s hyp hσ U
  intro p hp
  letI := U.lv.letIInProof_74
  have hc1 : c1 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hc2Impl : c2 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc3 : c3Impl ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hc4Impl : ofNatCond ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  have hcnImpl := h4 c hc4Impl w sc g σ κ iA tA S q J Θ X V Ps s hyp U
  have hOSubsetK := U.hCtxIdentity p hp
  have hIABound : (U.ctx p hp).iA = iA := U.hCtxEqIA p hp
  have hOne := h3 c hc3 w sc g σ κ iA tA S q J Θ X V Ps s hyp U p hp hσ
  have hn1 : 1 ≤ sc.n := sc.nBound
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have expInProof_150 : Real.exp (g.K * g.η) ≤ sc.T := hyp.logBound.1.2.2.1
  have hf := KerIsPrimeIsPrimeTheory.oneBound_67 p
  have hPosOfMulPosRightIdentity : (0 : ℝ) < quantitativeInProof p := by exact_mod_cast p.1.P.2.pos
  have hQ1Impl : (1 : ℝ) ≤ quantitativeInProof_2 p := one_le_pow₀ (by exact_mod_cast p.1.P.2.one_lt.le)
  have hunif : IsUniformLocal (fun o γ => U.lv.hExpIdentityIdentity γ o) := (ArithmeticProofFramework.ResidueGeometry.LevelLift.indepGt_5 U.lv.hGt_3).1
  have hε : sc.T ^ (-30 : ℤ) = (sc.T ^ 30)⁻¹ := by rw [zpow_neg]; norm_cast
  have hPosIdentity : ∀ k, k ≠ 0 → k ≤ 2 * sc.n + 1 → ∀ α,
      (U.ctx p hp).NumberFieldCloseLogHeightSetupData (elimFind (Ps := Ps) g sc.T sc.n q (inlInr_18 ⟨p, hp⟩ k α)) := by
    intro k hk _ α
    rw [CtxHunifTheory.inlInrEqInr _ hk]
    exact h1 c hc1 w sc g σ κ iA tA S q J Θ X V Ps s hyp U p hp α _
  have hExpEqBy_56 : ∀ i, i ≤ g.K → expInProof_20 g i ≤ g.β * sc.T ^ 2 := by
    intro i hi
    unfold expInProof_20
    refine mul_le_mul_of_nonneg_left ?_ g.hValuePos.le
    calc Real.exp (i * g.η) ≤ Real.exp (g.K * g.η) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) g.hValuePos_2.le)
      _ ≤ sc.T := expInProof_150
      _ ≤ sc.T ^ 2 := by nlinarith
  have expInProof_148 : ∀ α : κ, (16 : ℝ) ≤ quantitativeInProof p := by
    intro α
    have h := (hyp.idealNeZero p hp).2.2.2 α
    have : (1 : ℝ) ≤ Real.exp ((tA α - iA α : ℝ) * g.η) :=
      Real.one_le_exp (mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 (hyp.tiles α).1)) g.hValuePos_2.le)
    linarith
  let F : (κ → QuantitativeCarrier κ Ps sc.n) → ℝ := fun pos =>
    conePairing (w.resInProof p (U.lv.Λ.mvPolynomialEqAeval U.lv.hExpIdentityIdentity))
      (w.resInProof p ((U.ctx p hp).U.rationalPointEqOne (fun α => elimFind (Ps := Ps) g sc.T sc.n q (pos α))
        ((U.ctx p hp).inlInrLeSelfPow fun α => hOSubsetK.2 (pos α)) fun α => U.lv.hExpIdentityIdentity (pos α)))
  have hlev : ∀ j, sc.n ≤ j → j < sc.n + (sc.n + 1) →
      F (fun α => inlInr_18 ⟨p, hp⟩ j α) ≤
        F (fun α => inlInr_18 ⟨p, hp⟩ (j + 1) α) + Fintype.card κ * (sc.T ^ 30)⁻¹ := by
    intro j hj1 hj2
    apply CtxHunifTheory.cardBound_228
    intro M α₀ hα₀
    have hj0 : j ≠ 0 := by omega
    have hxy := CtxHunifTheory.inlInrDistinct (κ := κ) (Ps := Ps) (n := sc.n) ⟨p, hp⟩
      (by omega : j ≤ 2 * sc.n) α₀
    have hinj : Function.Injective (fun α => if α ∈ M then inlInr_18 ⟨p, hp⟩ (j + 1) α
        else (inlInr_18 ⟨p, hp⟩ j α : QuantitativeCarrier κ Ps sc.n)) := by
      intro α α' h
      simp only at h
      split_ifs at h <;> exact CtxHunifTheory.unfoldInlInrEq _ h
    have hy : (inlInr_18 ⟨p, hp⟩ (j + 1) α₀ : QuantitativeCarrier κ Ps sc.n) ∉ Set.range (fun α => if α ∈ M then
        inlInr_18 ⟨p, hp⟩ (j + 1) α else (inlInr_18 ⟨p, hp⟩ j α : QuantitativeCarrier κ Ps sc.n)) := by
      rintro ⟨α, hα⟩
      have e : α = α₀ := by
        simp only at hα
        split_ifs at hα <;> exact CtxHunifTheory.unfoldInlInrEq _ hα
      subst e
      simp only [hα₀, if_false] at hα
      exact hxy hα
    have hpos : (fun α => if α ∈ M then inlInr_18 ⟨p, hp⟩ (j + 1) α
        else (inlInr_18 ⟨p, hp⟩ j α : QuantitativeCarrier κ Ps sc.n)) α₀ = inlInr_18 ⟨p, hp⟩ j α₀ := by
      simp [hα₀]
    have hSPos : ∀ α, (U.ctx p hp).NumberFieldCloseLogHeightSetupData (elimFind (Ps := Ps) g sc.T sc.n q ((fun α => if α ∈ M then
        inlInr_18 ⟨p, hp⟩ (j + 1) α else (inlInr_18 ⟨p, hp⟩ j α : QuantitativeCarrier κ Ps sc.n)) α)) := by
      intro α
      simp only
      split_ifs
      · exact hPosIdentity (j + 1) (by omega) (by omega) α
      · exact hPosIdentity j hj0 (by omega) α
    have hΓ : (elimFind (Ps := Ps) g sc.T sc.n q (inlInr_18 ⟨p, hp⟩ (j + 1) α₀) : ℝ) * (U.ctx p hp).Γ ≤
        elimFind (Ps := Ps) g sc.T sc.n q (inlInr_18 ⟨p, hp⟩ j α₀) := by
      exact_mod_cast h2 c hc2Impl w sc g σ κ iA tA S q J Θ X V Ps s hyp U p hp α₀ j (by omega)
    have submoduleZMod_126 : ∀ m μ, (icoIndicatorLog (logLeFloor g sc.T) ((U.ctx p hp).iA α₀) (quantitativeInProof_2 p) m μ : ℝ) ≠ 0 →
        expInProof_20 g (iA α₀ + 1) ≤ μ ∧ μ ≤ expInProof_20 g (iA α₀) * quantitativeInProof_2 p * Real.exp (-g.η) := by
      intro m μ hm
      have hP := (expStrictBound (logLeFloor g sc.T) ((U.ctx p hp).iA α₀) hQ1Impl).2.2.2 m μ
        (fun h => hm (by rw [h, NNReal.coe_zero]))
      rw [hIABound] at hP
      exact ⟨hP.1.le, hP.2⟩
    have hLoNonneg_2 : 0 ≤ expInProof_20 g (iA α₀) := le_trans g.hValuePos.le (CtxHunifTheory.expBound_126 g _)
    rcases Nat.lt_or_ge j (sc.n + 1) with hjn | hjn
    ·
      have hj : j = sc.n := by omega
      subst hj
      have := hA c₂ (le_trans (le_max_left _ _) hc₂) cF hcF w U.sc₂ (logLeFloor g sc.T) sc.T σ p κ (U.ctx p hp)
        (QuantitativeCarrier κ Ps sc.n) (elimFind (Ps := Ps) g sc.T sc.n q) (inlLeRfl g σ sc.n iA tA S) _ U.lv.Λ le_rfl
        hOSubsetK hcnImpl.1 U.lv.hExpIdentityIdentity hunif hcnImpl.2
        (inlInr_18 ⟨p, hp⟩ sc.n α₀) (inlInr_18 ⟨p, hp⟩ (sc.n + 1) α₀) (expInProof_20 g (iA α₀)) (expInProof_20 g (tA α₀))
        hxy hσ (CtxHunifTheory.expBound_126 g _) (CtxHunifTheory.unfoldMulLeMulOfNonnegLeftLe g (hyp.tiles α₀).1)
        (hExpEqBy_56 _ (hyp.tiles α₀).2)
        (hPosIdentity _ hj0 (by omega) α₀) (hPosIdentity _ (by omega) (by omega) α₀) hΓ
        _ hinj hSPos α₀ hpos hy _ _ submoduleZMod_126 (hOne α₀).2.1
        (CtxHunifTheory.unfoldMulLeMulOfNonnegLeftLe g (Nat.le_succ _))
        (by
          have := CtxHunifTheory.expBound_105 g.β g.η (iA α₀) (tA α₀) (quantitativeInProof p) (logIdealRingHom p) g.hValuePos hf hPosOfMulPosRightIdentity
            ((hyp.idealNeZero p hp).2.2.2 α₀)
          unfold expInProof_20 quantitativeInProof_2
          exact this)
        (le_of_eq (by show _ = Real.exp (-g.η) * _ * _; ring))
      rw [hε] at this
      exact this
    ·
      obtain ⟨r, hr⟩ : ∃ r, j = sc.n + 1 + r := ⟨j - (sc.n + 1), by omega⟩
      subst hr
      have hrn : r < sc.n := by omega
      have hO := (hOne α₀).2.2 r hrn
      rw [show sc.n + 2 + r = sc.n + 1 + r + 1 by ring] at hO
      have modularGroup : 4 ≤ quantitativeInProof p := by
        have := expInProof_148 α₀
        exact_mod_cast (by linarith : (4 : ℝ) ≤ quantitativeInProof p)
      have hiL := expBound_34 g (iA α₀) (quantitativeInProof p) modularGroup
      have := hB c₂ (le_trans (le_max_right _ _) hc₂) cF hcF w U.sc₂ (logLeFloor g sc.T) sc.T σ p κ (U.ctx p hp)
        (QuantitativeCarrier κ Ps sc.n) (elimFind (Ps := Ps) g sc.T sc.n q) (inlLeRfl g σ sc.n iA tA S) _ U.lv.Λ le_rfl
        hOSubsetK hcnImpl.1 U.lv.hExpIdentityIdentity hunif hcnImpl.2
        (inlInr_18 ⟨p, hp⟩ (sc.n + 1 + r) α₀) (inlInr_18 ⟨p, hp⟩ (sc.n + 1 + r + 1) α₀)
        (expInProof_20 g (logInProof_30 g (iA α₀) (quantitativeInProof p))) (expInProof_20 g (iA α₀))
        hxy hσ (CtxHunifTheory.expBound_126 g _) (CtxHunifTheory.unfoldMulLeMulOfNonnegLeftLe g (Nat.sub_le _ _))
        (hExpEqBy_56 _ ((hyp.tiles α₀).1.trans (hyp.tiles α₀).2))
        (hPosIdentity _ hj0 (by omega) α₀) (hPosIdentity _ (by omega) (by omega) α₀) hΓ
        _ hinj hSPos α₀ hpos hy _ _ submoduleZMod_126 hO
        (le_of_eq (CtxHunifTheory.expIdentity_100 g (iA α₀)).symm)
        (mul_le_of_le_one_right (mul_nonneg hLoNonneg_2 (by linarith))
          (Real.exp_le_one_iff.2 (by linarith [g.hValuePos_2, (logLeFloor g sc.T).hValuePos_2])))
        (by
          have := CtxHunifTheory.powBoundInProof_607 (expInProof_20 g (iA α₀)) (expInProof_20 g (logInProof_30 g (iA α₀) (quantitativeInProof p))) (quantitativeInProof p) (logIdealRingHom p)
            hLoNonneg_2 hf hPosOfMulPosRightIdentity hiL.1
          unfold quantitativeInProof_2
          rw [mul_comm (expInProof_20 g (iA α₀))]
          exact this)
      rw [hε] at this
      exact this
  have hch := CtxHunifTheory.addBound_410 (fun j => F (fun α => inlInr_18 ⟨p, hp⟩ j α)) sc.n (sc.n + 1) _ hlev
  rw [show sc.n + (sc.n + 1) = 2 * sc.n + 1 by ring] at hch
  have e : ((sc.n + 1 : ℕ) : ℝ) * (Fintype.card κ * (sc.T ^ 30)⁻¹) =
      (sc.n + 1) * Fintype.card κ * (sc.T ^ 30)⁻¹ := by push_cast; ring
  rw [e] at hch
  exact hch

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
