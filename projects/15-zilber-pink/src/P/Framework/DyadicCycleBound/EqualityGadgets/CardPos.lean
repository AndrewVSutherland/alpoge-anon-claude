module

public import P.Framework.DyadicCycleBound.EqualityGadgets.LoadState
public import P.Framework.DyadicCycleBound.EqualityGadgets.HKOpt

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {hyp : ZeroRelativeInequalityAtSubmodule_2 → AddMonoidAlgebraData → ℕ → Prop} {D IsSymmSubCondition X : Type} [Fintype D] [Fintype IsSymmSubCondition] [Fintype X]

lemma cardIdentity_111 : card (FrameCondition D IsSymmSubCondition) = 2 * (card D * card D) + card IsSymmSubCondition := by
  simp [FrameCondition]

lemma cardIdentity_137 : card (subringMvPowerSeries D IsSymmSubCondition) + card (TwoFamGenSymData D IsSymmSubCondition) = 640 * card (D × FrameCondition D IsSymmSubCondition × FrameCondition D IsSymmSubCondition) ∧
    card (TwoFamGenSymData D IsSymmSubCondition) ≤ card (subringMvPowerSeries D IsSymmSubCondition) := by
  have h := Fintype.card_of_bijective (elimSubtype (D := D) (IsSymmSubCondition := IsSymmSubCondition))
  rw [Fintype.card_sum, Fintype.card_sum] at h
  have e : card (subringMvPowerSeries D IsSymmSubCondition) = card (isLeftIsRight D IsSymmSubCondition) * 640 + card (TwoFamGenSymData D IsSymmSubCondition) * 1279 := by
    rw [Fintype.card_congr ((Equiv.sumSigmaDistrib fun q : isLeftIsRight D IsSymmSubCondition ⊕ TwoFamGenSymData D IsSymmSubCondition =>
      Fin (q.elim (fun _ => 640) fun _ => 1279)).trans
      ((Equiv.sigmaEquivProd (isLeftIsRight D IsSymmSubCondition) (Fin 640)).sumCongr
        (Equiv.sigmaEquivProd (TwoFamGenSymData D IsSymmSubCondition) (Fin 1279)))),
      Fintype.card_sum, Fintype.card_prod (isLeftIsRight D IsSymmSubCondition), Fintype.card_prod (TwoFamGenSymData D IsSymmSubCondition), Fintype.card_fin,
      Fintype.card_fin]
  omega

private lemma logPos_3 {d : ℕ} (hd : 0 < d) :
    ∃ a σ, 2 ^ a = 2 * (d * d) + σ ∧ 2 ^ a ≤ 8 * (d * d) ∧ 2 ^ a ≤ 2 * σ := by
  obtain ⟨q, hq⟩ : ∃ q, q = d * d := ⟨_, rfl⟩
  have hq0Impl : 0 < q := hq ▸ Nat.mul_pos hd hd
  have h1 : 4 * q < 2 ^ (Nat.log 2 (4 * q) + 1) := Nat.lt_pow_succ_log_self one_lt_two _
  have h2 := Nat.pow_log_le_self 2 (by omega : 4 * q ≠ 0)
  rw [pow_succ] at h1
  rw [← hq]
  refine ⟨Nat.log 2 (4 * q) + 1, 2 ^ Nat.log 2 (4 * q) * 2 - 2 * q, ?_⟩
  rw [pow_succ]
  omega

section Count
variable (h8Impl : card (FrameCondition D IsSymmSubCondition) ≤ 8 * (card D * card D)) (h2 : card (FrameCondition D IsSymmSubCondition) ≤ 2 * card IsSymmSubCondition)

include h8Impl in
lemma cardBound_180 : 40960 * card (subringMvPowerSeries D IsSymmSubCondition) ≤ (40960 * card D) ^ 5 := by
  have h := (cardIdentity_137 (D := D) (IsSymmSubCondition := IsSymmSubCondition)).1
  have : card (subringMvPowerSeries D IsSymmSubCondition) ≤ 640 * card (D × FrameCondition D IsSymmSubCondition × FrameCondition D IsSymmSubCondition) := by omega
  simp only [Fintype.card_prod] at this
  nlinarith [Nat.mul_le_mul_left (card D) (Nat.mul_le_mul h8Impl h8Impl), Nat.zero_le (card D ^ 5)]

include h8Impl h2 in
lemma cardBound_191 :
    (card (subringMvPowerSeries D IsSymmSubCondition) : ℝ) ≤ (1 - 4 * 40960⁻¹) * 640 * card (D × FrameCondition D IsSymmSubCondition × FrameCondition D IsSymmSubCondition) := by
  have h := (cardIdentity_137 (D := D) (IsSymmSubCondition := IsSymmSubCondition)).1
  have hk : card (D × FrameCondition D IsSymmSubCondition × FrameCondition D IsSymmSubCondition) ≤ 16 * card (TwoFamGenSymData D IsSymmSubCondition) := by
    simp only [Fintype.card_prod]
    nlinarith [Nat.mul_le_mul_left (card D) (Nat.mul_le_mul h8Impl h2)]
  rify at h hk
  rw [show (1 - 4 * (40960 : ℝ)⁻¹) * 640 = 640 - 1 / 16 by norm_num]
  linarith

end Count

private lemma mulGt_54 {oneLeMulOfOneLeOfOneLe s : ℕ} {π : D → Equiv.Perm X} (h : SubmoduleFinrankBoundCondition_2 oneLeMulOfOneLeOfOneLe s π) :
    SubmoduleFinrankBoundCondition_2 oneLeMulOfOneLeOfOneLe s fun k : subringMvPowerSeries D IsSymmSubCondition => sumLeIsNonarchimedean π k.1 true * (sumLeIsNonarchimedean π k.1 false)⁻¹ := by
  obtain ⟨Y, _, e, hY, hπ⟩ := h
  have eqnCutSubIff : ∀ l : FrameCondition D IsSymmSubCondition, degreeEqValuation π l ∈ subgroupEquiv_3 e := by
    rintro (l | l)
    exacts [hπ _, one_mem _]
  have hvs : ∀ (q : isLeftIsRight D IsSymmSubCondition ⊕ TwoFamGenSymData D IsSymmSubCondition) b, sumLeIsNonarchimedean π q b ∈ subgroupEquiv_3 e := by
    rintro (k | g) (_ | _)
    exacts [eqnCutSubIff _, mul_mem (eqnCutSubIff _) (hπ _), hπ _, hπ _]
  exact ⟨Y, _, e, hY, fun k => mul_mem (hvs _ _) (inv_mem (hvs _ _))⟩

private lemma mulLePow_62 {x x' d L c : ℕ} {δ Ψ toAffinePoint_50 Φ toExtInProof : ℝ} (hδ : 0 ≤ δ) (hx : x' ≤ toExtInProof)
    (hΦ : x * d * Ψ ≤ Φ) (h : x' * L ^ 2 * toAffinePoint_50 ≤ (1 + δ) * x * Ψ + c * x' ^ 2) :
    x' * (d * (L * L) : ℕ) * toAffinePoint_50 ≤ (1 + δ) * Φ + (d * c : ℕ) * toExtInProof ^ 2 := by
  push_cast
  have hd : (0 : ℝ) ≤ d := d.cast_nonneg
  have h1 := mul_le_mul_of_nonneg_left h hd
  have h2 : (1 + δ) * (x * d * Ψ) ≤ (1 + δ) * Φ := mul_le_mul_of_nonneg_left hΦ (by linarith)
  have h3 : (x' : ℝ) ^ 2 ≤ toExtInProof ^ 2 := pow_le_pow_left₀ x'.cast_nonneg hx 2
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hd c.cast_nonneg)
  linarith

private lemma powBoundInProof_898 {u B : ℕ} {δ Φ toExtInProof : ℝ} (hValueNonneg : 0 ≤ δ) (hδ : δ ≤ 1) (hClosedBallMembership : 0 ≤ toExtInProof)
    (hX : toExtInProof ≤ B) (hΦ : Φ ≤ B ^ 2) : (1 + δ) * Φ + u * toExtInProof ^ 2 ≤ ((u + 2) * B : ℕ) ^ 2 := by
  push_cast
  have hB : (0 : ℝ) ≤ B := hClosedBallMembership.trans hX
  have hu : (0 : ℝ) ≤ u := u.cast_nonneg
  have h1 : (1 + δ) * Φ ≤ 2 * B ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hΦ (by linarith : (0 : ℝ) ≤ 1 + δ),
      mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - δ) (sq_nonneg (B : ℝ))]
  have h2 : (u : ℝ) * toExtInProof ^ 2 ≤ u * B ^ 2 := by gcongr
  nlinarith [mul_nonneg (mul_nonneg hu (by linarith : (0 : ℝ) ≤ u + 3)) (sq_nonneg (B : ℝ)),
    sq_nonneg (B : ℝ)]

private lemma addLePow_120 {x A m u c t : ℕ} {δ y Ψ Φ toExtInProof : ℝ} (hValueNonneg : 0 ≤ δ) (hδ : 4 * δ ≤ 1)
    (hΨ : 0 ≤ Ψ) (hΦ : 0 ≤ Φ) (hx : x ≤ toExtInProof) (hy0 : 0 ≤ y) (hy : y ≤ toExtInProof)
    (hm : m ≤ (1 - 4 * δ) * 640 * A) (ht : u + 2 * (m * c) ≤ t)
    (h : x * A * Ψ ≤ (1 + δ) * Φ + u * toExtInProof ^ 2) :
    x * m * ((1 + δ) * (Ψ / 640) + c * x + c * y) ≤ (1 - δ) * Φ + t * toExtInProof ^ 2 := by
  have hx0 : (0 : ℝ) ≤ x := x.cast_nonneg
  have hmcImpl : (0 : ℝ) ≤ m * c := mul_nonneg m.cast_nonneg c.cast_nonneg
  have hu0 : (0 : ℝ) ≤ u := u.cast_nonneg
  have ht' : ((u + 2 * (m * c) : ℕ) : ℝ) ≤ t := by exact_mod_cast ht
  push_cast at ht'
  have e1 : (1 - 4 * δ) * (1 + δ) ≤ 1 := by nlinarith
  have e2 : (1 - 4 * δ) * (1 + δ) ^ 2 ≤ 1 - δ := by nlinarith [mul_nonneg hValueNonneg (mul_nonneg hValueNonneg hValueNonneg)]
  have s1 := mul_le_mul_of_nonneg_left hm (mul_nonneg hx0 hΨ)
  have s2 := mul_le_mul_of_nonneg_left h (by nlinarith : 0 ≤ (1 + δ) * (1 - 4 * δ))
  have s3Impl := mul_le_mul_of_nonneg_right e2 hΦ
  have s4Impl := mul_le_mul_of_nonneg_right e1 (mul_nonneg hu0 (sq_nonneg toExtInProof))
  have cardGt := mul_le_mul_of_nonneg_left (mul_self_le_mul_self hx0 hx) hmcImpl
  have synthInstanceCheckSynthOrder := mul_le_mul_of_nonneg_left (mul_le_mul hx hy hy0 (hx0.trans hx)) hmcImpl
  have valuationSubringMembership := mul_le_mul_of_nonneg_right ht' (sq_nonneg toExtInProof)
  have hLamIdentity_5 := mul_le_mul_of_nonneg_left s1 (by linarith : (0 : ℝ) ≤ 1 + δ)
  linarith

private lemma cardBound_148 {X' C L : Type} [Fintype X'] [Fintype C] [Nonempty C] [Fintype L]
    (hL : 2 ≤ card L) (ε : X' × (C → L) ≃ X) : card X' * 2 ≤ card X := by
  rw [← Fintype.card_congr ε, Fintype.card_prod, Fintype.card_fun]
  exact Nat.mul_le_mul_left _ (hL.trans (Nat.le_self_pow Fintype.card_ne_zero _))

lemma existsCardMerge (hh : ∀ 𝓕 p j, hyp 𝓕 p j → submoduleZModIdentity 𝓕 p j) {a : ℕ} (hL : card (FrameCondition D IsSymmSubCondition) = 2 ^ a)
    (hL2 : 2 ≤ card (FrameCondition D IsSymmSubCondition))
    (mvPolynomialInProof_4 : (card (subringMvPowerSeries D IsSymmSubCondition) : ℝ) ≤ (1 - 4 * 40960⁻¹) * 640 * card (D × FrameCondition D IsSymmSubCondition × FrameCondition D IsSymmSubCondition)) (c : ℕ) :
    ∃ t f, OrderReductionHypothesesSubmodule hyp D (subringMvPowerSeries D IsSymmSubCondition) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  have hδ : (0 : ℝ) < 40960⁻¹ := by norm_num
  have hCStrictBound_2 : card (zMod a) = card (FrameCondition D IsSymmSubCondition) := by rw [hL]; simp
  obtain ⟨c₁, h₁⟩ := condLeCard D (zMod a) (FrameCondition D IsSymmSubCondition) (Fin (2 * card D + 1)) (by simp)
    (Fintype.equivOfCardEq hCStrictBound_2) c hδ
  obtain ⟨c₂, h₂⟩ := star D IsSymmSubCondition c₁ hδ
  obtain ⟨t, ht⟩ : ∃ t, t = c₁ + (c₁ * c₂ + c₂) + (card D + 1) +
    (card D * c₁ + 2 * (card (subringMvPowerSeries D IsSymmSubCondition) * c₂)) + (6 + c₂ * (card D * c₁ + 3)) := ⟨_, rfl⟩
  refine ⟨t, Module.finrank (ZMod 2) (Fin (2 * card D + 1) → zMod a), ?_⟩
  rintro 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B toExtInProof Φ ok hy hk sd hΦ ⟨X, _, _, π, Ψ, hCommState, sym, evalEqOne, contDiffAtIdentity⟩
  obtain ⟨X', _, _, π', ε, v, lift, sym'⟩ :=
    hPowIdentity_7.unfold (F := Fin (2 * card D + 1) → zMod a) sym (sd.mulLtPow (c := card D) (by omega))
  have mulMemOfReal := cardBound_148 (by rwa [hCStrictBound_2]) ε
  have hClosedBallMembership : (0 : ℝ) ≤ card X := (card X).cast_nonneg
  have hX' : (card X' : ℝ) * 2 ≤ card X := by exact_mod_cast mulMemOfReal
  have hValuePos_32 : (card X' : ℝ) ≤ toExtInProof := by linarith [(card X').cast_nonneg (α := ℝ)]
  have hCardEqNodes : card X' ≤ B := by exact_mod_cast hValuePos_32.trans sd.nodes
  have hAevalGt_2 : c₂ * (c₁ * (K + 1) + 1) ≤ t * (K + 1) :=
    calc c₂ * (c₁ * (K + 1) + 1) ≤ (c₁ * c₂ + c₂) * (K + 1) := by nlinarith [Nat.zero_le (c₂ * K)]
      _ ≤ t * (K + 1) := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨toAffinePoint_50, ns', hStateLift⟩ :=
    h₁ 𝒜 X X' π π' ε v nR N K B Ψ lift evalEqOne (sd.addStrictBound_2 (by omega)) (contDiffAtIdentity.trans hΦ)
  have hA : card (D × FrameCondition D IsSymmSubCondition × FrameCondition D IsSymmSubCondition) = card D * (card (FrameCondition D IsSymmSubCondition) * card (FrameCondition D IsSymmSubCondition)) := by
    simp only [Fintype.card_prod]
  have evalEqSuccAbove := mulLePow_62 (d := card D) hδ.le hValuePos_32 contDiffAtIdentity hStateLift
  have tb := powBoundInProof_898 (u := card D * c₁) hδ.le (by norm_num) (by linarith) sd.nodes hΦ
  have s₁ := h₂ 𝒜 X' π' nR (N + 6 * B) (c₁ * (K + 1)) ((card D * c₁ + 2) * B) toAffinePoint_50 ok (by omega)
    (hh _ _ _ (hy _ (by omega) (by omega))) ns' (lt_of_le_of_lt hAevalGt_2 sd.load)
    (by rw [hA]; exact evalEqSuccAbove.trans tb)
    sd.indexBound (sd.mulBoundInProof_59 (Nat.mul_le_mul (by omega) hCardEqNodes) (by omega))
  obtain ⟨Y, _, e, hY, hc⟩ := mulGt_54 (IsSymmSubCondition := IsSymmSubCondition) sym'
  refine ⟨X', _, ‹_›, _, _, by linarith,
    ⟨Y, _, e, hY.trans (Nat.le_mul_of_pos_left _ (by omega)), hc⟩,
    (s₁.valuationLtOne_3 (Equiv.refl _)).mono (by omega) ?_ ?_ hAevalGt_2 le_rfl, ?_⟩
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hCardEqNodes)) _
  · have h1 : c₂ * ((card D * c₁ + 2) * B + card X') ≤ c₂ * (card D * c₁ + 3) * B :=
      calc _ ≤ c₂ * ((card D * c₁ + 2) * B + B) := by gcongr
        _ = _ := by ring
    have h2 : (6 + c₂ * (card D * c₁ + 3)) * B ≤ t * B := Nat.mul_le_mul_right _ (by omega)
    have h3 : (6 + c₂ * (card D * c₁ + 3)) * B = 6 * B + c₂ * (card D * c₁ + 3) * B := by ring
    omega
  · exact addLePow_120 (u := card D * c₁) hδ.le (by norm_num) ns'.valueNonneg_3
      (le_trans (mul_nonneg (by positivity) evalEqOne.valueNonneg_3) contDiffAtIdentity) hValuePos_32 (by positivity)
      (sd.inlLeCard (by omega)) mvPolynomialInProof_4 (by omega) (by rw [hA]; exact evalEqSuccAbove)

lemma cardPos_5 (hh : ∀ 𝓕 p j, hyp 𝓕 p j → submoduleZModIdentity 𝓕 p j) (D : Type) [Fintype D]
    (hD : 0 < card D) :
    ∃ σ, 0 < card (subringMvPowerSeries D (Fin σ)) ∧ 40960 * card (subringMvPowerSeries D (Fin σ)) ≤ (40960 * card D) ^ 5 ∧
      ∀ c, ∃ t f, OrderReductionHypothesesSubmodule hyp D (subringMvPowerSeries D (Fin σ)) 1 (1 - 40960⁻¹) (1 / 2) c t f := by
  obtain ⟨a, σ, h1, h2, h3⟩ := logPos_3 hD
  have hL : card (FrameCondition D (Fin σ)) = 2 ^ a := by rw [cardIdentity_111, Fintype.card_fin, h1]
  have h8Impl : card (FrameCondition D (Fin σ)) ≤ 8 * (card D * card D) := hL ▸ h2
  have h2' : card (FrameCondition D (Fin σ)) ≤ 2 * card (Fin σ) := by rw [hL, Fintype.card_fin]; exact h3
  have hL2 : 2 ≤ card (FrameCondition D (Fin σ)) := by
    have := Nat.mul_pos hD hD
    rw [cardIdentity_111]; omega
  have hP : 0 < card (D × FrameCondition D (Fin σ) × FrameCondition D (Fin σ)) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    exact Nat.mul_pos hD (Nat.mul_pos (by omega) (by omega))
  obtain ⟨h4, h5⟩ := cardIdentity_137 (D := D) (IsSymmSubCondition := Fin σ)
  exact ⟨σ, by omega, cardBound_180 h8Impl, fun c => existsCardMerge hh hL hL2 (cardBound_191 h8Impl h2') c⟩

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
