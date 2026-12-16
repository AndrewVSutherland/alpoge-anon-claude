module
public import P.GaloisPrimeEstimates.WitnessContexts.NeZeroLeRflOfApplyCtxData
public import P.GaloisPrimeEstimates.WitnessPrimePowers.FinrankLePow
public import P.GaloisPrimeEstimates.WitnessPrimePowers.SubmoduleMatrixGtPart
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.MeasurableConditionCone

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace LeUTwoLeTheory

variable {w : PairMemDomUpperData L} {c : ℕ} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA tA : κ → ℕ} {S : κ → DepTauCardDepData g} {q : κ → ℕ} [∀ α, NeZero (q α)] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
  [∀ α, DecidableEq (Θ α)] {X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)} {V : ∀ α, MixedSampleSpace → Θ α} {Ps : Finset (valuationSubringInProof L)}
  {s : κ → valuationSubringInProof L → ℝ}

theorem topEqLam (h : NeZeroSubmoduleExpIdentityPhiData w c sc g σ iA tA S q X V Ps s) :
    1 ≤ g.β ∧ (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof ∧ 100 ≤ w.algebraMapInProof ∧ w.algebraMapInProof ^ 10 ≤ sc.T := by
  obtain ⟨⟨⟨_, _⟩, hW⟩, withTopInProof_6⟩ := h.logBound
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  exact ⟨(one_le_pow₀ coefficientNormInProof).trans hW.2.2.1, w.cardLeAlgebraMap, w.algebraMapInProof_5.hundred, withTopInProof_6.2.2⟩

theorem cardBound_19 (h : NeZeroSubmoduleExpIdentityPhiData w c sc g σ iA tA S q X V Ps s) :
    (Fintype.card w.D : ℝ) ≤ sc.T ∧ (Fintype.card w.D : ℝ) ^ 2 * 100 ≤ sc.T := by
  obtain ⟨_, algebraMapInProof_150, hLogEqBy_80, frameInProof_19⟩ := topEqLam h
  have hL1Impl : (1 : ℝ) ≤ w.algebraMapInProof := by linarith
  have hd0Impl : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  refine ⟨algebraMapInProof_150.trans ((le_self_pow₀ hL1Impl (by norm_num)).trans frameInProof_19), ?_⟩
  have h8Impl : (100 : ℝ) ≤ w.algebraMapInProof ^ 8 := hLogEqBy_80.trans (le_self_pow₀ hL1Impl (by norm_num))
  have h2 : (Fintype.card w.D : ℝ) ^ 2 ≤ w.algebraMapInProof ^ 2 := pow_le_pow_left₀ hd0Impl algebraMapInProof_150 2
  calc (Fintype.card w.D : ℝ) ^ 2 * 100 ≤ w.algebraMapInProof ^ 2 * w.algebraMapInProof ^ 8 :=
        mul_le_mul h2 h8Impl (by norm_num) (by positivity)
    _ = w.algebraMapInProof ^ 10 := by ring
    _ ≤ sc.T := frameInProof_19

theorem cardLePow_32 (h : NeZeroSubmoduleExpIdentityPhiData w c sc g σ iA tA S q X V Ps s) :
    (Fintype.card (QuantitativeCarrier κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 / 2 := by
  obtain ⟨_, algebraMapInProof_150, hLogEqBy_80, frameInProof_19⟩ := topEqLam h
  have hT : (10 : ℝ) ^ 20 ≤ sc.T := by
    have : (100 : ℝ) ^ 10 ≤ w.algebraMapInProof ^ 10 := pow_le_pow_left₀ (by norm_num) hLogEqBy_80 10
    nlinarith
  have hd : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10) := by
    rw [← w.cardEqFinrank]
    have hL0Impl : (0 : ℝ) ≤ w.algebraMapInProof := by linarith
    have hc : w.algebraMapInProof = (w.algebraMapInProof ^ 10) ^ ((1 : ℝ) / 10) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0Impl]; norm_num
    calc (Fintype.card w.D : ℝ) ≤ w.algebraMapInProof := algebraMapInProof_150
      _ = (w.algebraMapInProof ^ 10) ^ ((1 : ℝ) / 10) := hc
      _ ≤ sc.T ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow (by positivity) frameInProof_19 (by norm_num)
  exact h.cardLePow_9 hT hd (RpowLeRpowOfExponentGeNotNonemptyTheory.logBound_88 sc).2.2

end LeUTwoLeTheory

theorem neZeroLeRfl_6 :
  ∀ c₂ cF : ℕ, 10 ≤ c₂ → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → DepTauCardDepData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.MulSemiringActionCarrier sc (q α) (fun τ' => (leRfl_2 σ (g.leRfl (iA α) (tA α)) (S α) τ').of_applyInProof))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (V : ∀ α, MixedSampleSpace → Θ α) (Ps : Finset (valuationSubringInProof L)) (s : κ → valuationSubringInProof L → ℝ),
      NeZeroSubmoduleExpIdentityPhiData w c sc g σ iA tA S q X V Ps s →
    ∀ U : NeZeroLeRflOfApplyCtxData w c c₂ cF sc g σ iA tA S q J X V Ps, ∀ p (hp : p ∈ Ps), ∀ α : κ,
      (Fintype.card w.D : ℝ) * (findInProof_4 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n : ℕ) ≤
          U.sc₂.τ * (elimFind (Ps := Ps) g sc.T sc.n q (inlInr_18 ⟨p, hp⟩ sc.n α) : ℕ) / 4 ∧
        (Fintype.card w.D : ℝ) * ((U.ctx p hp).Γ : ℕ) ≤ U.sc₂.τ * (q α : ℕ) / 4 := by
  intro c₂ cF _
  refine ⟨20, fun c hc w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s h U p hp α => ?_⟩
  obtain ⟨hAddBound_15, -, -, -⟩ := LeUTwoLeTheory.topEqLam h
  obtain ⟨hdT, -⟩ := LeUTwoLeTheory.cardBound_19 h
  obtain ⟨-, -, ⟨-, hτ, -⟩, -⟩ := U.inner
  set n := sc.n with hn
  set d : ℝ := (Fintype.card w.D : ℝ) with hd
  have hd0Impl : 0 ≤ d := Nat.cast_nonneg _
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have filterInProof_54 : 0 < g.β := g.hValuePos
  set B : ℝ := g.β * sc.T with hB
  have hTB : sc.T ≤ B := le_mul_of_one_le_left (by linarith) hAddBound_15
  have expInProof_153 : g.β ≤ B := le_mul_of_one_le_right filterInProof_54.le (by linarith)
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB0 : (0 : ℝ) < B := by linarith
  have hdB : d ≤ B := hdT.trans hTB
  have hP : ((quantitativeInProof p : ℕ) : ℝ) ≤ sc.T := h.oneLtHaveIMem p hp
  have hP2 : 2 ≤ quantitativeInProof p := (p.1.P).2.two_le
  have hx : 1 < quantitativeInProof_5 g sc.T := by
    show 1 < (g.β * sc.T) ^ 3
    exact one_lt_pow₀ (by linarith) (by norm_num)
  obtain ⟨hEvalNeZero, hMvPowerSeriesIdentity, -⟩ := xLeFind hP2 hx
  set G := findInProof (quantitativeInProof p) (quantitativeInProof_5 g sc.T) with hG
  have hG1Impl : (1 : ℝ) ≤ G := hx.le.trans hEvalNeZero
  have hG0Impl : (0 : ℝ) < G := by linarith
  have branchInProof_26 : (G : ℝ) ≤ B ^ 4 := by
    have h3 : ((quantitativeInProof p : ℕ) : ℝ) * quantitativeInProof_5 g sc.T ≤ B * B ^ 3 :=
      mul_le_mul (hP.trans hTB) le_rfl (by unfold quantitativeInProof_5; positivity) hB0.le
    have : (B : ℝ) * B ^ 3 = B ^ 4 := by ring
    linarith
  have hY : (1 : ℝ) ≤ sc.Y ^ n := one_le_pow₀ (by linarith [(RpowLeRpowOfExponentGeNotNonemptyTheory.logBound_88 sc).1])
  have hq : ∀ k : ℕ, k ≤ c * (n + 1) → B ^ k ≤ (q α : ℝ) := by
    intro k hk
    calc B ^ k ≤ B ^ (c * (n + 1)) := pow_le_pow_right₀ hB1 hk
      _ ≤ sc.Y ^ n * B ^ (c * (n + 1)) := le_mul_of_one_le_left (by positivity) hY
      _ ≤ (q α : ℝ) := h.side α
  have hcnImpl : 8 * n + 19 ≤ c * (n + 1) := by
    have := Nat.mul_le_mul_right (n + 1) hc
    omega
  have hNormLePadicAlgCl : 4 * d * g.β ≤ 4 * B ^ 2 := by
    have := mul_le_mul hdB expInProof_153 filterInProof_54.le hB0.le
    nlinarith
  have inlInProof_57 : 0 ≤ U.sc₂.τ := (inv_nonneg.mpr filterInProof_54.le).trans hτ
  refine ⟨?_, ?_⟩
  · have hNLeP : elimFind (Ps := Ps) g sc.T sc.n q (inlInr_18 ⟨p, hp⟩ sc.n α) =
        findInProof_3 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n (q α) sc.n := by
      have hn0Impl : sc.n ≠ 0 := by have := sc.nBound; omega
      have hm : (sc.n - 1) % (2 * sc.n + 1) + 1 = sc.n := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp [inlInr_18, hn0Impl, elimFind, hm]
    rw [hNLeP]
    have hb := (findBound (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n (q α) sc.n).2
    simp only [findInProof_2, Nat.cast_pow] at hb
    rw [← hG, ← hn] at hb
    set AevalMatrixCondition_2 : ℝ := (findInProof_3 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n (q α) sc.n : ℝ) with findQuantitative
    have h1 : (G : ℝ) ^ (2 * n + 4) ≤ B ^ (8 * n + 16) := by
      calc (G : ℝ) ^ (2 * n + 4) ≤ (B ^ 4) ^ (2 * n + 4) := pow_le_pow_left₀ hG0Impl.le branchInProof_26 _
        _ = B ^ (8 * n + 16) := by rw [← pow_mul]; ring_nf
    have h2 : (G : ℝ) ^ (2 * n + 3) ≤ B ^ (8 * n + 18) := by
      calc (G : ℝ) ^ (2 * n + 3) ≤ (G : ℝ) ^ (2 * n + 4) := pow_le_pow_right₀ hG1Impl (by omega)
        _ ≤ B ^ (8 * n + 16) := h1
        _ ≤ B ^ (8 * n + 18) := pow_le_pow_right₀ hB1 (by omega)
    have hkeyImpl : 4 * d * g.β * (G : ℝ) ^ (2 * n + 4) + (G : ℝ) ^ (2 * n + 3) ≤ (q α : ℝ) := by
      have e1 : 4 * d * g.β * (G : ℝ) ^ (2 * n + 4) ≤ 4 * B ^ 2 * B ^ (8 * n + 16) :=
        mul_le_mul hNormLePadicAlgCl h1 (by positivity) (by positivity)
      have e2 : (4 : ℝ) * B ^ 2 * B ^ (8 * n + 16) + B ^ (8 * n + 18) ≤ B ^ (8 * n + 19) := by
        have : B ^ (8 * n + 19) = B * B ^ (8 * n + 18) := by ring
        have : (4 : ℝ) * B ^ 2 * B ^ (8 * n + 16) = 4 * B ^ (8 * n + 18) := by ring
        have : (0 : ℝ) ≤ B ^ (8 * n + 18) := by positivity
        nlinarith
      linarith [hq (8 * n + 19) hcnImpl]
    have hsplit : (G : ℝ) ^ (n + 3) * (G : ℝ) ^ n = (G : ℝ) ^ (2 * n + 3) := by ring
    have hPowEqBy_150 : 4 * d * g.β * (G : ℝ) ^ (n + 4) ≤ AevalMatrixCondition_2 := by
      have : 4 * d * g.β * (G : ℝ) ^ (n + 4) * (G : ℝ) ^ n ≤ AevalMatrixCondition_2 * (G : ℝ) ^ n := by
        have : 4 * d * g.β * (G : ℝ) ^ (n + 4) * (G : ℝ) ^ n = 4 * d * g.β * (G : ℝ) ^ (2 * n + 4) := by ring
        linarith
      exact le_of_mul_le_mul_right this (by positivity)
    have hom : ((findInProof_4 (quantitativeInProof p) (quantitativeInProof_5 g sc.T) sc.n : ℕ) : ℝ) = (G : ℝ) ^ (n + 4) := by
      simp only [findInProof_4, findInProof_2, Nat.cast_mul, Nat.cast_pow]; rw [← hG, ← hn]; ring
    rw [hom]
    calc d * (G : ℝ) ^ (n + 4) = g.β⁻¹ * (d * g.β * (G : ℝ) ^ (n + 4)) := by field_simp
      _ ≤ U.sc₂.τ * (AevalMatrixCondition_2 / 4) := mul_le_mul hτ (by linarith) (by positivity) inlInProof_57
      _ = U.sc₂.τ * AevalMatrixCondition_2 / 4 := by ring
  · rw [U.hCtxEqFind p hp, ← hG]
    have hkeyImpl : 4 * d * g.β * (G : ℝ) ≤ (q α : ℝ) := by
      have e1 : 4 * d * g.β * (G : ℝ) ≤ 4 * B ^ 2 * B ^ 4 := mul_le_mul hNormLePadicAlgCl branchInProof_26 hG0Impl.le (by positivity)
      have e2 : (4 : ℝ) * B ^ 2 * B ^ 4 ≤ B ^ 7 := by
        have : B ^ 7 = B * B ^ 6 := by ring
        have : (4 : ℝ) * B ^ 2 * B ^ 4 = 4 * B ^ 6 := by ring
        have : (0 : ℝ) ≤ B ^ 6 := by positivity
        nlinarith
      linarith [hq 7 (by omega)]
    calc d * (G : ℝ) = g.β⁻¹ * (d * g.β * (G : ℝ)) := by field_simp
      _ ≤ U.sc₂.τ * ((q α : ℝ) / 4) := mul_le_mul hτ (by linarith) (by positivity) inlInProof_57
      _ = U.sc₂.τ * (q α : ℝ) / 4 := by ring

theorem neZeroLeRfl_2 :
  ∀ c₂ cF : ℕ, 10 ≤ c₂ → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → DepTauCardDepData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.MulSemiringActionCarrier sc (q α) (fun τ' => (leRfl_2 σ (g.leRfl (iA α) (tA α)) (S α) τ').of_applyInProof))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (V : ∀ α, MixedSampleSpace → Θ α) (Ps : Finset (valuationSubringInProof L)) (s : κ → valuationSubringInProof L → ℝ),
      NeZeroSubmoduleExpIdentityPhiData w c sc g σ iA tA S q X V Ps s →
    ∀ U : NeZeroLeRflOfApplyCtxData w c c₂ cF sc g σ iA tA S q J X V Ps,
      (Fintype.card (QuantitativeCarrier κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 := by
  intro c₂ cF _
  refine ⟨0, fun c _ w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s h U => ?_⟩
  have h4 : (0 : ℝ) ≤ sc.T ^ 4 := by have := sc.tEqLeSelfPowLe; positivity
  linarith [LeUTwoLeTheory.cardLePow_32 h]

open Classical in
theorem neZeroLeRfl :
  ∀ c₂ cF : ℕ, 10 ≤ c₂ → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → DepTauCardDepData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.MulSemiringActionCarrier sc (q α) (fun τ' => (leRfl_2 σ (g.leRfl (iA α) (tA α)) (S α) τ').of_applyInProof))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, MixedSampleSpace → expIdentity w.D (q α)) (V : ∀ α, MixedSampleSpace → Θ α) (Ps : Finset (valuationSubringInProof L)) (s : κ → valuationSubringInProof L → ℝ),
      NeZeroSubmoduleExpIdentityPhiData w c sc g σ iA tA S q X V Ps s →
    ∀ U : NeZeroLeRflOfApplyCtxData w c c₂ cF sc g σ iA tA S q J X V Ps, letI := U.lv.letIInProof_74;
      radius (U.lv.Λ.mvPolynomialEqAeval U.lv.hExpIdentityIdentity) ^ 2 ≤ sc.T ^ 6 := by
  intro c₂ cF _
  refine ⟨0, fun c _ w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s h U => ?_⟩
  letI := U.lv.letIInProof_74
  obtain ⟨-, hFinrankEqBy_12⟩ := LeUTwoLeTheory.cardBound_19 h
  obtain ⟨⟨-, hn₂, -, hPowBound_84, -⟩, -⟩ := U.inner
  have hX : IsUniformLocal (fun t γ => U.lv.hExpIdentityIdentity γ t) :=
    ExportDependsOnTheory.submoduleSubmoduleHA (E := fun t γ => U.lv.hExpIdentityIdentity γ t) (E' := fun t α => V α t) U.lv.hGt_3
  have hγ : ∀ γ, IsUniformLocal (U.lv.hExpIdentityIdentity γ) := (iffCardSubmoduleIndep.mp hX).1
  rw [(CoeffCondition.FamImpl.spanIdentity_43 U.lv.Λ U.lv.hExpIdentityIdentity hX).2.2.2]
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  obtain ⟨-, hLLeY, -⟩ := RpowLeRpowOfExponentGeNotNonemptyTheory.logBound_88 sc
  have hnl0 : 0 ≤ (sc.n : ℝ) * Real.log sc.Y := by positivity
  have hM : 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 ≤ sc.T ^ 2 := by
    have e1 : (Fintype.card w.D : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log sc.Y) ≤ (sc.T / 100) * sc.T :=
      mul_le_mul (by linarith) sc.hLogLeT hnl0 (by linarith)
    nlinarith
  calc ∑ γ, radius (U.lv.Λ.part γ (U.lv.hExpIdentityIdentity γ)) ^ 2 ≤ ∑ antidiagonalTupleInProof_6 : QuantitativeCarrier κ Ps sc.n, sc.T ^ 2 := by
        refine Finset.sum_le_sum fun γ _ => ?_
        have := U.lv.Λ.powEqFinrank γ (U.lv.hExpIdentityIdentity γ) (hγ γ)
        rw [hn₂, hPowBound_84] at this
        linarith
    _ = (Fintype.card (QuantitativeCarrier κ Ps sc.n) : ℝ) * sc.T ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ sc.T ^ 4 / 2 * sc.T ^ 2 := by
        have := LeUTwoLeTheory.cardLePow_32 h
        have : (0 : ℝ) ≤ sc.T ^ 2 := by positivity
        nlinarith
    _ ≤ sc.T ^ 6 := by
        have : (0 : ℝ) ≤ sc.T ^ 6 := by positivity
        nlinarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
