module

public import P.Framework.DyadicCycleBound.ParameterChoices.OfNatCond

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LtMulDivSuccLogMonoRightTheory

variable {V : Val} {frameInProof : Frame} {x c c₂ C C' T h i₀ i₁ v₀ K n : ℕ}

def integralIdentity (W k : ℕ) : ℕ := W * 2 ^ (2 * k) * (k + 1)

def GenElimCondition (V : Val) (frameInProof : Frame) (T h i₀ i₁ K b μ e A E D k₀ W₀ v₁ : ℕ) : Prop :=
  ∀ i W k, i₀ ≤ i → k₀ < k → k ≤ T → W₀ ≤ W → v₁ ≤ integralIdentity W k → D * integralIdentity W k ≤ 2 ^ T →
    ∃ W', W ≤ W' ∧ integralIdentity W k ≤ integralIdentity W' (k / μ) ∧ 2 * integralIdentity W' (k / μ) ≤ A * integralIdentity W k ∧
      ∀ p : AddBoxData, i + (p.epImpl + E) ≤ i₁ → CardBoxCondition frameInProof T h (i + e) p W' (2 ^ (2 * (k / μ))) (b * (k / μ)) →
        CardBoxCondition frameInProof T h i (p + bkImpl K E (D * integralIdentity W k)) W (2 ^ (2 * k)) (b * k)

lemma mulLeCard_2 {γ L k k' : ℕ} (hValuePos_30 : 0 < γ) (hLNonneg : 0 < L) (h : L * γ ≤ 2 ^ k') (hk : k' ≤ k) :
    ∃ B G, 0 < B ∧ 0 < G ∧ L * 2 ^ k' ≤ B ∧ γ * B ≤ 2 ^ (2 * k') ∧
      G * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) ∧ 4 * 2 ^ (2 * k) ≤ G * (γ * B) ∧
      G * (γ * B) ≤ 8 * 2 ^ (2 * k) := by
  have hM : γ ≤ 2 ^ (2 * k') := (Nat.le_mul_of_pos_left γ hLNonneg).trans
    (h.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have e : 2 ^ (2 * (k - k') + 3) * 2 ^ (2 * k') = 8 * 2 ^ (2 * k) := by
    rw [← pow_add, show 2 * (k - k') + 3 + 2 * k' = 2 * k + 3 by omega, pow_add]; ring
  have hb : γ ≤ γ * (2 ^ (2 * k') / γ) := Nat.le_mul_of_pos_right γ (Nat.div_pos hM hValuePos_30)
  have hm := Nat.div_add_mod (2 ^ (2 * k')) γ
  have hl := Nat.mod_lt (2 ^ (2 * k')) hValuePos_30
  have hd := Nat.mul_div_le (2 ^ (2 * k')) γ
  refine ⟨2 ^ (2 * k') / γ, 2 ^ (2 * (k - k') + 3), Nat.div_pos hM hValuePos_30, by positivity,
    (Nat.le_div_iff_mul_le hValuePos_30).2 ?_, hd, e, ?_, ?_⟩
  · rw [two_mul, pow_add]; linarith [Nat.mul_le_mul_left (2 ^ k') h]
  · nlinarith [Nat.mul_le_mul_left (2 ^ (2 * (k - k') + 3))
      (show 2 ^ (2 * k') ≤ 2 * (γ * (2 ^ (2 * k') / γ)) by linarith)]
  · rw [← e]; exact Nat.mul_le_mul_left _ hd

def leMulOfPosLeft (C μ : ℕ) : ℕ := 2 * μ * ofNatCond_2 C + 1

lemma addBound_58 {μ X k k' : ℕ} (valueNeZero_2 : 0 < μ) (mvPolynomialInProof : 0 < k') (h1 : μ * k' ≤ k) (h2 : k ≤ 2 * μ * k')
    (hX : (4 * ofNatCond_2 C + 2) * μ ≤ X) : ofNatCond_2 C * k + 1 ≤ leMulOfPosLeft C μ * k' ∧
      leMulOfPosLeft C μ * k' + ofNatCond_2 C * k + 1 ≤ X * k' ∧
      leMulOfPosLeft C μ * (k' + 1) ≤ 2 * (2 * ofNatCond_2 C + 1) * (k + 1) := by
  unfold leMulOfPosLeft
  generalize ofNatCond_2 C = c at *
  have a4Impl : μ ≤ μ * k' := Nat.le_mul_of_pos_right μ mvPolynomialInProof
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [Nat.mul_le_mul_left c h1, Nat.mul_le_mul_left c h2,
    Nat.mul_le_mul_right k' hX, Nat.mul_le_mul_left c (a4Impl.trans h1)]

set_option maxHeartbeats 1000000 in
lemma existsLogCard (H : ValFrameCondition_2 x c c₂ C) (H' : SecNilIsNilpotentSecData x C C') (E : FrameFlatCondition V frameInProof x C T h i₀ i₁ v₀ K n)
    (c1 : 1 ≤ c) (ofRealIdentity : c ≤ x) (xC : x ≤ C) (hOneBound_57 : 1 ≤ c₂) {r μ l w₀ Λ κ k₀ W₀ v₁ : ℕ} (tendstoGtAtTop : 0 < r)
    (valueNeZero_2 : 0 < μ) (hX : (4 * ofNatCond_2 C + 2) * μ ≤ x ^ r) (hl : Nat.log 2 T + 3 ≤ l) (hn : n ∣ w₀)
    (hw₀ : C' * (7 * T) ^ 5 ≤ w₀) (hT₀ : T ≤ w₀) (hΛ : logLeNatAbs (x ^ l * w₀ * (x ^ r * (ofNatCond_2 C * T))) ≤ Λ)
    (hκ : κ * μ ≤ k₀) (hOneStrictBound_3 : n ≤ κ) (hCardBound_13 : r * C + 1 ≤ κ)
    (leMulOfPosLeft_2 : leMulOfPosLeft C μ * (4 * (x ^ l * w₀) * c₂ ^ r) ≤ 2 ^ κ) (hW₁ : 2 ^ (T / 2 + C) ≤ W₀)
    (hW₂ : 2 ^ (T / 2 + C') ≤ W₀) (hv₁ : (C' + 1) * v₀ ≤ v₁) :
    GenElimCondition V frameInProof T h i₀ i₁ K (ofNatCond_2 C) μ (3 * r) (32 * (2 * ofNatCond_2 C + 1) * c ^ r) (3 * r + 3 * l)
      ((r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ * (8 * leMulOfPosLeft C μ * x ^ r * ofNatCond_2 C)) k₀ W₀ v₁ := by
  intro i W k hi hk hkT hW hvImpl hD
  have n0 := E.2.2.2.1
  have K0 := E.2.2.2.2.2.1
  have hderivPowAt := E.2.2.1
  have x0 : 0 < x := by omega
  have addSubgroupInProof_2 := Nat.pow_le_pow_left ofRealIdentity r
  have hPowEqPowPos_31 : 0 < c ^ r := pow_pos (by omega) r
  have SubmoduleMatrixCondition_2 : 0 < c₂ ^ r := pow_pos (by omega) r
  have hLeAddLeftIdentity_5 : 60 ≤ ofNatCond_2 C := by unfold ofNatCond_2; omega
  have hOneBoundIdentity : 0 < Λ := (oneBound_45 _).trans hΛ
  obtain ⟨k', hk'⟩ : ∃ k', k / μ = k' := ⟨_, rfl⟩
  rw [hk']
  have realInProof_88 : μ * k' ≤ k := hk' ▸ Nat.mul_div_le k μ
  have hk2Impl : k < μ * (k' + 1) := hk' ▸ Nat.lt_mul_div_succ k valueNeZero_2
  have hHkIdentity_3 : κ ≤ k' := hk' ▸ (Nat.le_div_iff_mul_le valueNeZero_2).2 (by omega)
  have hkkImpl : k' ≤ k := hk' ▸ Nat.div_le_self k μ
  have mvPolynomialInProof : 0 < k' := by omega
  have hμ1 : μ ≤ μ * k' := Nat.le_mul_of_pos_right μ mvPolynomialInProof
  obtain ⟨L1, L2, SubmoduleFinrankCondition⟩ := addBound_58 (C := C) (X := x ^ r) valueNeZero_2 mvPolynomialInProof realInProof_88 (by linarith) hX
  obtain ⟨w, hLe_49, zMod_269, hwCImpl, complexInProof_8, hwc⟩ :=
    mulLeAdd_16 (C := C) (r := r) n0 (by omega : n ≤ k') (by omega)
  set L := leMulOfPosLeft C μ with hL
  have hLNonneg : 0 < L := by rw [hL]; unfold leMulOfPosLeft; omega
  have hValuePos_27 : 0 < x ^ l * w₀ := by have := Nat.le_mul_of_pos_left w₀ (pow_pos x0 l); omega
  obtain ⟨B, G, constantZeroImpl, EvalEvalCondition, hlowerEq, pushNeg_4, hG, hG1Impl, hG2Impl⟩ := mulLeCard_2 (γ := 4 * (x ^ l * w₀) * c₂ ^ r)
    (L := L) (Nat.mul_pos (by omega) SubmoduleMatrixCondition_2) hLNonneg (leMulOfPosLeft_2.trans (Nat.pow_le_pow_right (by norm_num) hHkIdentity_3)) hkkImpl
  obtain ⟨R, hR⟩ : ∃ R, 8 * L * x ^ r * ofNatCond_2 C * integralIdentity W k = R := ⟨_, rfl⟩
  rw [mul_assoc _ (8 * L * x ^ r * ofNatCond_2 C), hR] at hD ⊢
  have hPowBound_81 : k + 1 ≤ L * k' := by have := Nat.mul_le_mul_right k hLeAddLeftIdentity_5; omega
  have hwTImpl : w ≤ ofNatCond_2 C * T := by have := Nat.mul_le_mul_left (ofNatCond_2 C) (hkkImpl.trans hkT); omega
  have hv₀ : (C' + 1) * v₀ ≤ integralIdentity W k := hv₁.trans hvImpl
  have hvol : integralIdentity W k ≤ W * (L * w) * (G * (4 * (x ^ l * w₀) * c₂ ^ r * B)) := by
    have := Nat.mul_le_mul_left W (Nat.mul_le_mul (hPowBound_81.trans (Nat.mul_le_mul_left L complexInProof_8))
      (show 2 ^ (2 * k) ≤ G * (4 * (x ^ l * w₀) * c₂ ^ r * B) by omega))
    unfold integralIdentity; linarith
  have dualInProof_80 : W * L * (G * (4 * (x ^ l * w₀) * c₂ ^ r * B)) * (x ^ r * w) ≤ R := by
    have := Nat.mul_le_mul_left (ofNatCond_2 C) (show k' ≤ k + 1 by omega)
    have := Nat.mul_le_mul_left (W * L * x ^ r)
      (Nat.mul_le_mul (show w ≤ ofNatCond_2 C * (k + 1) by omega) hG2Impl)
    rw [← hR]; unfold integralIdentity; linarith
  have hs2Impl : x ^ r * w + 4 * k' + (2 * k + 3) ≤ 2 * (x ^ r * w) := by
    have := Nat.mul_le_mul_left (x ^ r) complexInProof_8; have := Nat.mul_le_mul_right k hLeAddLeftIdentity_5; omega
  have hZImpl : c₂ ^ r * G * (2 * B) ≤ 4 * 2 ^ (2 * k) := by
    linarith [Nat.mul_le_mul_left (c₂ ^ r * G * B) (show 1 ≤ x ^ l * w₀ by omega)]
  have h8Impl : 2 ^ (2 * k + 3) = 8 * 2 ^ (2 * k) := by rw [pow_add]; ring
  have hCardEqMulLeMulLeft_2 := Nat.le_mul_of_pos_right (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) hOneBoundIdentity
  have hXC : C ≤ (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ := by
    have := Nat.le_mul_of_pos_left C tendstoGtAtTop; omega
  have hPowEqBy_411 : 2 * C' ≤ (r * C + 2 + 2 * C' * l + 3 * 10 ^ 8) * Λ := by
    have := Nat.le_mul_of_pos_right (2 * C') (show 0 < l by omega); omega
  have hcoverAdm := Nat.mul_le_mul_right v₀ (show C' ≤ C' + 1 by omega)
  have hxv := Nat.le_mul_of_pos_left (W * (L * w) * (G * (4 * (x ^ l * w₀) * c₂ ^ r * B)))
    (pow_pos x0 r)
  have ofComplexInProof_7 := Nat.mul_le_mul_left (8 * (W * L * ofNatCond_2 C * 2 ^ (2 * k)))
    (Nat.mul_le_mul addSubgroupInProof_2 (show k' ≤ k + 1 by omega))
  have hLogIdentity_13 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 2 * k' ≤ 4 * k' by omega)
  have realInProof_81 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 2 * k + 3 ≤ 3 * T by omega)
  have hsA := Nat.mul_le_mul_left (10 ^ 8 * W * (c₂ ^ r * G * (2 * B) * (x ^ l * w₀)))
    (Nat.mul_le_mul (show L + 1 ≤ 2 * L by omega) hs2Impl)
  have haAImpl := Nat.mul_le_mul_left (10 * L * W * (c₂ ^ r * G * (2 * B) * (x ^ l * w₀))) hs2Impl
  have e1 : c ^ r * (W * L * G) * 2 ^ (2 * k') * (k' + 1) =
      8 * 2 ^ (2 * k) * (c ^ r * W * L * (k' + 1)) := by rw [← hG]; ring
  have e2 : c ^ r * (W * L * G) * 2 ^ (2 * k') * (ofNatCond_2 C * k') =
      8 * 2 ^ (2 * k) * (c ^ r * W * L * (ofNatCond_2 C * k')) := by rw [← hG]; ring
  have hle (q : AddBoxData) : q.Le q := ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩
  refine ⟨c ^ r * (W * L * G), ?_, ?_, ?_, fun p hp submoduleInProof_39 => ?_⟩
  · linarith [Nat.le_mul_of_pos_left (W * L * G) hPowEqPowPos_31,
      Nat.le_mul_of_pos_right W (Nat.mul_pos hLNonneg EvalEvalCondition)]
  · have := Nat.le_mul_of_pos_left (L * (k' + 1)) hPowEqPowPos_31
    have := Nat.mul_le_mul_left L (show k' ≤ k' + 1 by omega)
    have := Nat.mul_le_mul_left (W * 2 ^ (2 * k))
      (show k + 1 ≤ 8 * (c ^ r * (L * (k' + 1))) by omega)
    unfold integralIdentity; rw [e1]; linarith
  · have := Nat.mul_le_mul_left (16 * c ^ r * (W * 2 ^ (2 * k))) SubmoduleFinrankCondition
    unfold integralIdentity; rw [e1]; linarith
  have S := frameInProof_55 H E c1 ofRealIdentity xC hOneBound_57 (U := W * L * G) (N := 2 * (2 * B * (x ^ l * w₀))) hLe_49 zMod_269
    hwCImpl hwc hi (by omega) (by linarith)
    (by linarith [Nat.le_mul_of_pos_right W (Nat.mul_pos hLNonneg EvalEvalCondition)])
    (by linarith [Nat.mul_le_mul constantZeroImpl (hT₀.trans (Nat.le_mul_of_pos_left w₀ (pow_pos x0 l)))])
    (by have := Nat.le_mul_of_pos_left v₀ (Nat.succ_pos C'); linarith)
    (by linarith) (by rw [e2, ← hR]; unfold integralIdentity; linarith)
    ((Nat.mul_le_mul_right R hXC).trans hD)
    ((powLePowLeftSuccLeSuccLe ((Nat.mul_le_mul_left _ hwTImpl).trans (Nat.le_mul_of_pos_left _ hValuePos_27))).trans hΛ) submoduleInProof_39
  have Bd := frameInProof_47 H' E (i := i + (p.epImpl + 3 * r)) (W := W * L)
    (N := 2 * (c₂ ^ r * G * (2 * B)))
    (τ := 2 * k + 3) (w := w₀ * (x ^ r * w)) (R := R) (by omega) (by omega) hl (by positivity)
    (by omega) (by omega) x0 (hn.mul_right _)
    (hw₀.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos x0 r) (by omega))))
    (hW₂.trans (hW.trans (Nat.le_mul_of_pos_right W hLNonneg))) (by linarith) (by linarith)
    (le_trans (le_of_eq (by ring)) ((Nat.mul_le_mul_right R hPowEqBy_411).trans hD))
    ((powLePowLeftSuccLeSuccLe ((mul_assoc _ _ _).symm.le.trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hwTImpl)))).trans hΛ)
  have Rx := frameInProof_60 (G := c₂ ^ r * G) (β := x ^ l * w₀) (L := L) (B := B) (n := 2 * B) (d := k')
    (τ₁ := 4 * k') (τ₂ := 2 * k + 3) (s := 2 * 10 ^ 8 * R) (a := 10 * R) (b := x ^ r * w)
    (b' := ofNatCond_2 C * k) (N := 2 ^ (2 * k)) (W := W) (p := p + bkImpl K (3 * r) ((r * C + 2) * Λ * R))
    (q := bkImpl K (3 * l) (2 * C' * l * Λ * R)) (Nat.mul_pos SubmoduleMatrixCondition_2 EvalEvalCondition) hValuePos_27 constantZeroImpl (by linarith) L1
    (L2.trans (Nat.mul_le_mul_left _ complexInProof_8)) (by omega)
    (by linarith [Nat.mul_le_mul_left (4 * B * (x ^ l * w₀)) SubmoduleMatrixCondition_2, Nat.zero_le (B * (x ^ l * w₀))])
    (hZImpl.trans (by rw [h8Impl]; omega))
    (by linarith) (by linarith)
    (HFCondition.mono S (hle _) (frameFlat E.1 hi (by simp only [addIdentity_91, bkImpl]; omega))
      (le_of_eq (by ring)) le_rfl le_rfl le_rfl)
    (HFCondition.mono Bd (hle _) (frameFlat E.1 (by simp only [addIdentity_91, bkImpl]; omega)
      (by simp only [addIdentity_91, bkImpl]; omega))
      le_rfl (le_of_eq (by ring)) le_rfl (mul_assoc _ _ _).le)
    (frameFlat E.1 hi (by simp only [addIdentity_91, bkImpl]; omega))
  refine CardBoxCondition.mono Rx ?_ (frameFlat E.1 hi (by simp only [addIdentity_91, bkImpl]; omega)) le_rfl le_rfl le_rfl
  have := Nat.le_mul_of_pos_left R (Nat.mul_pos K0 hOneBoundIdentity)
  simp only [AddBoxData.Le, addIdentity_91, addIdentity_92, addIdentity_95, addIdentity_114, addIdentity_103, bkImpl]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [Nat.zero_le (Λ * R)]

end LtMulDivSuccLogMonoRightTheory
end
end ArithmeticProofFramework.DyadicCycleBound
