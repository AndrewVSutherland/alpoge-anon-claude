module
public import P.GaloisPrimeEstimates.WitnessContexts.Submodule
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.Mono
public import P.GaloisPrimeEstimates.WitnessContexts.CtxLtMulDivSucc
public import P.GaloisPrimeEstimates.WitnessContexts.NeZeroLeRfl

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CtxReduceCtorEqTheory
open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem hiInProof_3 {g : TendstoFinsetSumCondition} {ν : Type} {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {x y : ν}
    {τ : L ≃ₐ[ℚ] L} {lo hi : ℝ} (h : InvNonnegCondition (g := g) a x y τ lo hi) (hβ : 0 < g.β) (hη : 0 < g.η)
    (hhi : hi ≤ lo) (hi' : ℝ) : InvNonnegCondition (g := g) a x y τ lo hi' := by
  obtain ⟨A, B, h1, h2, h3, h4, h5⟩ := h
  refine ⟨A, B, h1, h2, h3, h4, fun i => ?_⟩
  obtain ⟨e1, e2, e3Impl, e4⟩ := h5 i
  refine ⟨e1, e2, e3Impl, fun hNeInProof => ?_⟩
  obtain ⟨l1, l2Impl⟩ := e4 hNeInProof
  have hlt : expInProof_20 g i < expInProof_20 g (i + 1) := by
    unfold expInProof_20
    have hi : (i : ℝ) * g.η < ((i + 1 : ℕ) : ℝ) * g.η := by push_cast; nlinarith
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hi) hβ
  exact absurd (l2Impl.trans (hhi.trans l1)) (not_le.mpr hlt)

theorem inrModLt {κ : Type} {Ps : Finset (valuationSubringInProof L)} {n : ℕ} (p : Ps) (j : ℕ) (α : κ) :
    inlInr_18 (n := n) p (j + 1) α = Sum.inr (p, α, ⟨j % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) := by
  simp [inlInr_18]

theorem unfoldInl_4 {κ : Type} {Ps : Finset (valuationSubringInProof L)} {n : ℕ} (p : Ps) {j j' : ℕ} {α α' : κ}
    (hj : j ≤ 2 * n + 1) (hj' : j' ≤ 2 * n + 1) (h : inlInr_18 (n := n) p j α = inlInr_18 p j' α') :
    j = j' ∧ α = α' := by
  unfold inlInr_18 at h
  split_ifs at h with h1 h2 h2 <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and, reduceCtorEq] at h
  all_goals first
    | exact ⟨by omega, h⟩
    | (obtain ⟨hα, hm⟩ := h
       rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm
       exact ⟨by omega, hα⟩)

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.CtxReduceCtorEqTheory

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem existsNeZeroLeRfl_2 (hH : NeZeroMeasurableConditionCondition L) : ∃ ctxInProof_2 : ℕ, 10 ≤ ctxInProof_2 ∧ ∀ c₂ : ℕ, ctxInProof_2 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → DepTauCardDepData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.MulSemiringActionCarrier sc (q α) (fun τ' => (leRfl_2 σ (g.leRfl (iA α) (tA α)) (S α) τ').of_applyInProof))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (V : ∀ α, MixedSampleSpace → Θ α) (Ps : Finset (valuationSubringInProof L)) (s : κ → valuationSubringInProof L → ℝ),
      NeZeroSubmoduleExpIdentityPhiData w c sc g σ iA tA S q X V Ps s →
      σ ≠ 1 →
    ∀ U : NeZeroLeRflOfApplyCtxData w c c₂ cF sc g σ iA tA S q J X V Ps, letI := U.lv.letIInProof_74; ∀ p (hp : p ∈ Ps),
      (w.surjectiveIffValuation p).b (U.lv.Λ.mvPolynomialEqAeval U.lv.hExpIdentityIdentity)
          ((w.surjectiveIffValuation p).isUnitIffEval (submoduleInProof_115 w p (fun α => U.lv.hExpIdentityIdentity (inlInr_18 ⟨p, hp⟩ 0 α)) fun α => (s α p).toNNReal)) ≤
        (w.surjectiveIffValuation p).b (U.lv.Λ.mvPolynomialEqAeval U.lv.hExpIdentityIdentity)
          ((w.surjectiveIffValuation p).isUnitIffEval (submoduleInProof_115 w p (fun α => U.lv.hExpIdentityIdentity (inlInr_18 ⟨p, hp⟩ sc.n α)) fun α => (s α p).toNNReal)) +
        ∑ α, (sc.n : ℝ) * (16 * Real.log (g.β * sc.T ^ 61) * (5 * expInProof_20 g (iA α) / (quantitativeInProof p : ℝ)) +
          g.β * (sc.T ^ 50)⁻¹) := by
  obtain ⟨hHdownTransitionMap, -, hdownImpl⟩ := transitionMapImpl hH
  refine ⟨max 10 hHdownTransitionMap, le_max_left _ _, fun c₂ hc₂ cF hcF => ?_⟩
  have hLeMaxRightIdentity_12 : hHdownTransitionMap ≤ c₂ := (le_max_right _ _).trans hc₂
  have hLeMaxLeftIdentity_17 : 10 ≤ c₂ := (le_max_left _ _).trans hc₂
  obtain ⟨c₁, h₁⟩ := neZeroLeRfl_3 (L := L) c₂ cF
  obtain ⟨c₃, h₃⟩ := neZeroLeRfl_5 (L := L) c₂ cF
  obtain ⟨c₄, h₄⟩ := neZeroLeRfl_4 (L := L) c₂ cF
  obtain ⟨diagonalInProof_6, h₅⟩ := neZeroLeRfl_2 (L := L) c₂ cF hLeMaxLeftIdentity_17
  obtain ⟨c₆, h₆⟩ := neZeroLeRfl (L := L) c₂ cF hLeMaxLeftIdentity_17
  refine ⟨max (max c₁ c₃) (max c₄ (max diagonalInProof_6 c₆)), ?_⟩
  intro c hc w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s hyp hσ U
  letI := U.lv.letIInProof_74
  intro p hp
  have hc₁ : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hc₃ : c₃ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc₄ : c₄ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hAddIdentity_14 : diagonalInProof_6 ≤ c := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hc
  have hValueNeZero_19 : c₆ ≤ c := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hc
  have hcard := h₅ c hAddIdentity_14 w sc g σ κ iA tA S q J Θ X V Ps s hyp U
  have sqrtLog_7 := h₆ c hValueNeZero_19 w sc g σ κ iA tA S q J Θ X V Ps s hyp U
  have hOSubsetK := U.hCtxIdentity p hp
  have hLeTransIdentity_9 : (100 : ℝ) ≤ sc.T := (U.ctx p hp).hRealBound
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hLtOfLtOfLeIdentity : (0 : ℝ) < sc.T := by linarith
  have hPowEqLeTrans_42 : sc.T ^ 39 ≤ g.β := by
    have h3 := (U.ctx p hp).logBound.1.2.2.2.1
    rw [(U.ctx p hp).T_eq, ← pow_mul] at h3
    exact (pow_le_pow_right₀ coefficientNormInProof (by omega)).trans h3
  have hExpPosIdentity : 0 < g.β := lt_of_lt_of_le (by positivity) hPowEqLeTrans_42
  have hValuePos_37 : 0 < g.η := lt_of_lt_of_le (inv_pos.mpr hLtOfLtOfLeIdentity) (U.ctx p hp).eta
  let pPImpl : Ps := ⟨p, hp⟩
  let st : κ → ℝ≥0 := fun α => (s α p).toNNReal
  let F : (κ → QuantitativeCarrier κ Ps sc.n) → ℝ := fun pos =>
    (w.surjectiveIffValuation p).b (U.lv.Λ.mvPolynomialEqAeval U.lv.hExpIdentityIdentity) (posInProof w p U.lv.hExpIdentityIdentity pos st)
  let dimInProof : κ → ℝ := fun α => 16 * Real.log (g.β * sc.T ^ 61) * (5 * expInProof_20 g (iA α) / (quantitativeInProof p : ℝ)) +
    g.β * (sc.T ^ 50)⁻¹
  have hstepImpl : ∀ j < sc.n, ∀ (α₀ : κ) (pos : κ → QuantitativeCarrier κ Ps sc.n), Function.Injective pos →
      pos α₀ = inlInr_18 pPImpl j α₀ → inlInr_18 pPImpl (j + 1) α₀ ∉ Set.range pos →
      F pos ≤ F (Function.update pos α₀ (inlInr_18 pPImpl (j + 1) α₀)) + dimInProof α₀ := by
    intro j hj α₀ pos hinj hpos hy
    have modularGroup : 4 ≤ quantitativeInProof p := by
      have expInProof_148 := (hyp.idealNeZero p hp).2.2.2 α₀
      have he : 1 ≤ Real.exp (((tA α₀ : ℝ) - iA α₀) * g.η) :=
        Real.one_le_exp (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (hyp.tiles α₀).1)) hValuePos_37.le)
      have h4 : (4 : ℝ) ≤ (quantitativeInProof p : ℝ) := by simp only [quantitativeInProof]; linarith
      exact_mod_cast h4
    have hPowEqBy_7 := (h₄ c hc₄ w sc g σ κ iA tA S q J Θ X V Ps s hyp U p hp hσ α₀).1 j hj
    have hLamNonneg_2 : 0 ≤ 5 * expInProof_20 g (iA α₀) / (quantitativeInProof p : ℝ) :=
      div_nonneg (mul_nonneg (by norm_num) (mul_nonneg hExpPosIdentity.le (Real.exp_pos _).le)) (Nat.cast_nonneg _)
    obtain ⟨hi, hLeMaxLeftIdentity_9, hhi⟩ : ∃ hi : ℝ, InvNonnegCondition (g := logLeFloor g sc.T) (inlLeRfl g σ sc.n iA tA S)
        (inlInr_18 pPImpl j α₀) (inlInr_18 pPImpl (j + 1) α₀) σ g.β hi ∧ hi ≤ 5 * expInProof_20 g (iA α₀) / (quantitativeInProof p : ℝ) := by
      rcases Nat.eq_zero_or_pos (logInProof_30 g (iA α₀) (quantitativeInProof p)) with h0 | h0
      · refine ⟨0, CtxReduceCtorEqTheory.hiInProof_3 hPowEqBy_7 hExpPosIdentity hValuePos_37 ?_ 0, hLamNonneg_2⟩
        rw [h0]
        simp [expInProof_20]
      · exact ⟨_, hPowEqBy_7, (expBound_34 g (iA α₀) (quantitativeInProof p) modularGroup).2 h0⟩
    have hPosIdentity : (U.ctx p hp).NumberFieldCloseLogHeightSetupData (elimFind (Ps := Ps) g sc.T sc.n q (inlInr_18 pPImpl (j + 1) α₀)) := by
      rw [CtxReduceCtorEqTheory.inrModLt]
      exact h₁ c hc₁ w sc g σ κ iA tA S q J Θ X V Ps s hyp U p hp α₀ _
    have hsucc : (elimFind (Ps := Ps) g sc.T sc.n q (inlInr_18 pPImpl (j + 1) α₀) : ℝ) * (U.ctx p hp).Γ ≤
        elimFind (Ps := Ps) g sc.T sc.n q (inlInr_18 pPImpl j α₀) := by
      exact_mod_cast h₃ c hc₃ w sc g σ κ iA tA S q J Θ X V Ps s hyp U p hp α₀ j (by omega)
    have differentiableOnEqExp := (hOSubsetK.2 (inlInr_18 pPImpl j α₀)).2.2
    have hxy : inlInr_18 pPImpl j α₀ ≠ inlInr_18 pPImpl (j + 1) α₀ := fun h =>
      absurd (CtxReduceCtorEqTheory.unfoldInl_4 (n := sc.n) pPImpl (by omega) (by omega) h).1 (by omega)
    have hst : ∀ α, (st α : ℝ) ≤ (logLeFloor g sc.T).β * sc.T := fun α => by
      simp only [st, Real.coe_toNNReal']
      exact max_le (hyp.weights α p).2 (mul_nonneg hExpPosIdentity.le hLtOfLtOfLeIdentity.le)
    have hd := hdownImpl c₂ hLeMaxRightIdentity_12 cF hcF w U.sc₂ (logLeFloor g sc.T) sc.T σ p κ (U.ctx p hp) (QuantitativeCarrier κ Ps sc.n)
      (elimFind (Ps := Ps) g sc.T sc.n q) (inlLeRfl g σ sc.n iA tA S) (U.sc₂.T ^ 5)⁻¹ U.lv.Λ le_rfl hOSubsetK
      hcard U.lv.hExpIdentityIdentity (IsUniformLocal.computableGt (E := fun o γ => U.lv.hExpIdentityIdentity γ o) (E' := fun o α => V α o) U.lv.hGt_3) sqrtLog_7
      (inlInr_18 pPImpl j α₀) (inlInr_18 pPImpl (j + 1) α₀) g.β hi (5 * expInProof_20 g (iA α₀) / (quantitativeInProof p : ℝ)) hxy hσ hPowEqLeTrans_42
      hLeMaxLeftIdentity_9 le_rfl hhi hLamNonneg_2 hPosIdentity hsucc differentiableOnEqExp pos hinj α₀ hpos hy st hst
    have hz : sc.T ^ (-50 : ℤ) = (sc.T ^ 50)⁻¹ := by rw [zpow_neg]; norm_cast
    have hTrueIdentity : (logLeFloor g sc.T).β = g.β := rfl
    rw [hTrueIdentity, hz] at hd
    simp only [F, dimInProof]
    linarith
  let naturalInProof_83 : ℕ → Finset κ → κ → QuantitativeCarrier κ Ps sc.n := fun j M α =>
    if α ∈ M then inlInr_18 pPImpl (j + 1) α else inlInr_18 pPImpl j α
  have hInjectiveEqBy_23 : ∀ j M, j < sc.n → Function.Injective (naturalInProof_83 j M) := by
    intro j M hj α α' h
    simp only [naturalInProof_83] at h
    split_ifs at h <;> exact (CtxReduceCtorEqTheory.unfoldInl_4 (n := sc.n) pPImpl (by omega) (by omega) h).2
  have hlevel : ∀ j < sc.n, ∀ M : Finset κ, F (naturalInProof_83 j ∅) ≤ F (naturalInProof_83 j M) + ∑ α ∈ M, dimInProof α := by
    intro j hj M
    refine Finset.induction_on M (by simp) ?_
    intro a M ha ih
    have hupd : Function.update (naturalInProof_83 j M) a (inlInr_18 pPImpl (j + 1) a) = naturalInProof_83 j (insert a M) := by
      funext α
      by_cases h : α = a
      · subst h
        simp [naturalInProof_83]
      · simp [naturalInProof_83, Function.update_of_ne h, Finset.mem_insert, h]
    have hpa : naturalInProof_83 j M a = inlInr_18 pPImpl j a := by simp [naturalInProof_83, ha]
    have hy : inlInr_18 pPImpl (j + 1) a ∉ Set.range (naturalInProof_83 j M) := by
      rintro ⟨α, hα⟩
      simp only [naturalInProof_83] at hα
      split_ifs at hα with hMMembership
      · obtain ⟨-, rfl⟩ := CtxReduceCtorEqTheory.unfoldInl_4 (n := sc.n) pPImpl (by omega) (by omega) hα
        exact ha hMMembership
      · exact absurd (CtxReduceCtorEqTheory.unfoldInl_4 (n := sc.n) pPImpl (by omega) (by omega) hα).1 (by omega)
    have h1 := hstepImpl j hj a (naturalInProof_83 j M) (hInjectiveEqBy_23 j M hj) hpa hy
    rw [hupd] at h1
    rw [Finset.sum_insert ha]
    linarith
  have hDimEqBy_5 : ∀ j ≤ sc.n, F (naturalInProof_83 0 ∅) ≤ F (naturalInProof_83 j ∅) + (j : ℝ) * ∑ α, dimInProof α := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hlevel j (by omega) Finset.univ
      have h3 : naturalInProof_83 j Finset.univ = naturalInProof_83 (j + 1) ∅ := by
        funext α
        simp [naturalInProof_83]
      rw [h3] at h2
      have h4 : ((j + 1 : ℕ) : ℝ) * ∑ α, dimInProof α = (j : ℝ) * ∑ α, dimInProof α + ∑ α, dimInProof α := by
        push_cast
        ring
      rw [h4]
      linarith
  have hfin := hDimEqBy_5 sc.n le_rfl
  have h0 : naturalInProof_83 0 ∅ = fun α => inlInr_18 pPImpl 0 α := by
    funext α
    simp [naturalInProof_83]
  have hn : naturalInProof_83 sc.n ∅ = fun α => inlInr_18 pPImpl sc.n α := by
    funext α
    simp [naturalInProof_83]
  rw [h0, hn] at hfin
  rw [← Finset.mul_sum]
  exact hfin

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
