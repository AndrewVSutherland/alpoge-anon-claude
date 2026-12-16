module

public import P.Framework.DyadicCycleBound.ParameterChoices.BoxUse
import P.Framework.DyadicCycleBound.ParameterChoices.Frame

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

lemma isHomogeneousEqMatrix (H : ValFrameCondition_2 x c c₂ C) (E : FrameFlatCondition V frameInProof x C T h i₀ i₁ v₀ K n) (c1 : 1 ≤ c) (ofRealIdentity : c ≤ x)
    (hOneBound_57 : 1 ≤ c₂) {k w Λ R : ℕ} {p : AddBoxData} (hn : n ∣ w) (hn' : 48 * n ≤ w) (r : ℕ) :
    ∀ i U N τ, i₀ ≤ i → i + (3 * r + p.epImpl) ≤ i₁ →
    c₂ ^ r * N ≤ 2 ^ k → 2 * k ≤ τ → C * (τ + r * C + 1) ≤ w → 2 ^ (T / 2 + C) ≤ U →
    C * (c ^ r * (c₂ ^ r * U * N)) ≤ 2 ^ T → T ≤ N → v₀ ≤ c₂ ^ r * U * N * w →
    c₂ ^ r * U * N * (x ^ r * w) ≤ R →
    logLeNatAbs (x ^ r * w) ≤ Λ → HFCondition frameInProof T h (i + 3 * r) p (c ^ r * U) (c₂ ^ r * N) (τ + r * C) w →
    HFCondition frameInProof T h i (⟨3 * r, r * (C * K * R * Λ), r * (C * K * R * Λ), 0, r * (x * R)⟩ + p)
      (c₂ ^ r * U) N τ (x ^ r * w) := by
  have n0 : 0 < n := E.2.2.2.1
  have x1 : 1 ≤ x := c1.trans ofRealIdentity
  induction r with
  | zero =>
    intro i U N τ hi hi' _ _ _ _ _ _ _ _ _ B
    have constantZeroImpl : HFCondition frameInProof T h i p U N τ w := by simpa using B
    refine HFCondition.mono constantZeroImpl ?_ (frameFlat E.1 hi (by simp only [addIdentity_91]; omega)) (by simp) le_rfl le_rfl
      (by simp)
    simp only [AddBoxData.Le, addIdentity_91, addIdentity_92, addIdentity_95, addIdentity_114, addIdentity_103]; omega
  | succ r ih =>
    intro i U N τ hi hi' hN hk hw hU hV hT hvImpl hR hΛ B
    have hValuationIdentity_7 := Nat.le_mul_of_pos_left w (Nat.one_le_pow r x x1)
    have hExpLeMul_4 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right x1 (Nat.le_succ r))
    have hlg := (powLePowLeftSuccLeSuccLe hExpLeMul_4).trans hΛ
    have hc2Impl : 0 < c₂ ^ (r + 1) := Nat.one_le_pow _ _ hOneBound_57
    have hR2Impl : x * (c₂ ^ (r + 1) * U * N * (x ^ r * w)) ≤ R := Eq.trans_le (by ring) hR
    have aevalPderiv_4 := (Nat.le_mul_of_pos_left _ x1).trans hR2Impl
    have I := ih (i + 3) (c * U) (c₂ * N) (τ + C) (by omega) (by omega) (Eq.trans_le (by ring) hN)
      (by omega) (Eq.trans_le (by ring) hw) (hU.trans (Nat.le_mul_of_pos_left U c1))
      (Eq.trans_le (by ring) hV) (hT.trans (Nat.le_mul_of_pos_left N hOneBound_57))
      (hvImpl.trans ((Nat.le_mul_of_pos_left _ c1).trans_eq (by ring)))
      (Eq.trans_le (by ring) ((Nat.mul_le_mul_right _ ofRealIdentity).trans hR2Impl)) hlg
      (by convert B using 1 <;> ring)
    have J := H V frameInProof T h i₀ i₁ v₀ K n E i (c₂ ^ (r + 1) * U) _ N k τ (x ^ r * w) _ hi (by omega)
      ((Nat.le_mul_of_pos_left N hc2Impl).trans hN) hk
      ((Nat.mul_le_mul_left C (Nat.add_le_add_right (Nat.le_add_right _ _) 1)).trans (hw.trans hValuationIdentity_7))
      (hn.mul_left _) (hn'.trans hValuationIdentity_7) (hU.trans (Nat.le_mul_of_pos_left U hc2Impl))
      ((Nat.mul_le_mul_left C (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ c1))).trans hV)
      (hT.trans (Nat.le_mul_of_pos_right N (by omega))) (hvImpl.trans (Nat.mul_le_mul_left _ hValuationIdentity_7))
      (le_of_eq (by ring)) I
    have := Nat.mul_le_mul (Nat.mul_le_mul_left (C * K) aevalPderiv_4) hlg
    have := Nat.mul_le_mul_left x aevalPderiv_4
    refine HFCondition.mono J ?_ (frameFlat E.1 hi (by simp only [addIdentity_91]; omega)) le_rfl le_rfl le_rfl
      (le_of_eq (by ring))
    simp only [AddBoxData.Le, addIdentity_91, addIdentity_92, addIdentity_95, addIdentity_114, addIdentity_103, insInProof, add_one_mul]; omega

def ofNatCond_2 (C : ℕ) : ℕ := 5 * C + 60

lemma mulLeAdd_16 {k r : ℕ} (n0 : 0 < n) (hn : n ≤ k) (hr : r * C + 1 ≤ k) :
    ∃ w, n ∣ w ∧ 48 * n ≤ w ∧ C * (4 * k + r * C + 1) ≤ w ∧ k ≤ w ∧
      4 * k + r * C + w + 2 * (2 * k) + 3 ≤ ofNatCond_2 C * k := by
  refine ⟨n * ((5 * C + 48) * k / n + 1), dvd_mul_right _ _, ?_⟩
  have h1 := Nat.lt_mul_div_succ ((5 * C + 48) * k) n0
  have h2 := Nat.mul_div_le ((5 * C + 48) * k) n
  have h3 : C * (4 * k + r * C + 1) ≤ C * (5 * k) := Nat.mul_le_mul_left _ (by omega)
  unfold ofNatCond_2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [(C * k).zero_le]

lemma frameInProof_55 (H : ValFrameCondition_2 x c c₂ C) (E : FrameFlatCondition V frameInProof x C T h i₀ i₁ v₀ K n) (c1 : 1 ≤ c) (ofRealIdentity : c ≤ x)
    (xC : x ≤ C)
    (hOneBound_57 : 1 ≤ c₂) {i U N k r w Λ R : ℕ} {p : AddBoxData} (hn : n ∣ w) (hn' : 48 * n ≤ w)
    (hw : C * (4 * k + r * C + 1) ≤ w) (hw' : 4 * k + r * C + w + 2 * (2 * k) + 3 ≤ ofNatCond_2 C * k)
    (hi : i₀ ≤ i) (hi' : i + (3 * r + p.epImpl) ≤ i₁) (hN : c₂ ^ r * N ≤ 2 ^ (2 * k))
    (hU : 2 ^ (T / 2 + C) ≤ U) (hadmImpl : T ≤ N)
    (hvImpl : v₀ ≤ c₂ ^ r * U * N * w) (hR : c₂ ^ r * U * N * (x ^ r * w) ≤ R)
    (hR' : c ^ r * U * 2 ^ (2 * k) * (ofNatCond_2 C * k) ≤ R) (hT : C * R ≤ 2 ^ T) (hΛ : logLeNatAbs (x ^ r * w) ≤ Λ)
    (B : CardBoxCondition frameInProof T h (i + 3 * r) p (c ^ r * U) (2 ^ (2 * k)) (ofNatCond_2 C * k)) :
    HFCondition frameInProof T h i (p + bkImpl K (3 * r) ((r * C + 2) * Λ * R)) (c₂ ^ r * U) N (4 * k) (x ^ r * w) := by
  have finsuppStrictBound : 0 < w := by have := E.2.2.2.1; omega
  have hValueNonneg_39 : 0 < Λ := (oneBound_45 _).trans hΛ
  have B1Impl := HFCondition.mono (q := p + ⟨0, R, R + R, 0, 0⟩) (CardBoxCondition.isPullbackSpec (k := 2 * k) B le_rfl hw')
    (by simp only [AddBoxData.Le, addIdentity_91, addIdentity_92, addIdentity_95, addIdentity_114, addIdentity_103]; omega)
    (frameFlat E.1 (by omega) (by simp only [addIdentity_91]; omega)) le_rfl hN le_rfl le_rfl
  have hV := (Nat.mul_le_mul_right (c₂ ^ r * U * N) (Nat.pow_le_pow_left ofRealIdentity r)).trans
    ((Nat.le_mul_of_pos_right _ finsuppStrictBound).trans (Eq.trans_le (by ring) hR))
  have I := isHomogeneousEqMatrix H E c1 ofRealIdentity hOneBound_57 (k := 2 * k) hn hn' r i U N (4 * k) hi (by simp only [addIdentity_91]; omega)
    hN (by omega) hw hU ((Nat.mul_le_mul_left C hV).trans hT) hadmImpl hvImpl hR hΛ B1Impl
  have := Nat.le_mul_of_pos_left R (Nat.mul_pos E.2.2.2.2.2.1 hValueNonneg_39)
  have := Nat.le_mul_of_pos_left R hValueNonneg_39
  have := Nat.mul_le_mul_left r (Nat.mul_le_mul_right R (xC.trans (Nat.le_mul_of_pos_right C hValueNonneg_39)))
  have : K * ((r * C + 2) * Λ * R) = r * (C * K * R * Λ) + 2 * (K * Λ * R) := by ring
  have : (r * C + 2) * Λ * R = r * (C * Λ * R) + 2 * (Λ * R) := by ring
  refine HFCondition.mono I ?_ (frameFlat E.1 hi (by simp only [addIdentity_91, bkImpl]; omega)) le_rfl le_rfl le_rfl
    le_rfl
  simp only [AddBoxData.Le, addIdentity_91, addIdentity_92, addIdentity_95, addIdentity_114, addIdentity_103, bkImpl]; omega

lemma frameInProof_47 (H : SecNilIsNilpotentSecData x C C') (E : FrameFlatCondition V frameInProof x C T h i₀ i₁ v₀ K n) {i W N τ w l Λ R : ℕ}
    (hi : i₀ ≤ i) (hi' : i + 3 * l ≤ i₁) (hl : Nat.log 2 T + 3 ≤ l) (inlInr_2 : 0 < N)
    (hN : N ≤ 2 ^ (3 * T)) (hτ : τ ≤ 3 * T)
    (x1 : 1 ≤ x) (hn : n ∣ w) (hw : C' * (7 * T) ^ 5 ≤ w) (hW : 2 ^ (T / 2 + C') ≤ W)
    (hvImpl : C' * v₀ ≤ W * N * (x ^ l * w)) (hR : W * N * (x ^ l * w) ≤ R) (hT : C' * (2 * R) ≤ 2 ^ T)
    (hΛ : logLeNatAbs (x ^ l * w) ≤ Λ) :
    HFCondition frameInProof T h i (bkImpl K (3 * l) (2 * C' * l * Λ * R)) W N τ (x ^ l * w) := by
  have SubgroupEquivSubCondition : 10 ^ 8 ≤ T := E.2.2.1
  have integerInProof_15 := Nat.le_pow_clog one_lt_two N
  have hkN := ClogLePowClogTheory.clogLeMul inlInr_2
  have hk3 := (Nat.clog_le_iff_le_pow one_lt_two).2 hN
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log 2 (Nat.clog 2 N) + 1 := ⟨_, rfl⟩
  have := Nat.log_mul_base (n := T * 2) one_lt_two (by omega)
  have := Nat.log_mul_base (n := T) one_lt_two (by omega)
  have := Nat.log_mono_right (b := 2) (by omega : Nat.clog 2 N ≤ T * 2 * 2)
  obtain ⟨d, rfl⟩ : ∃ d, l = L + d := ⟨l - L, by omega⟩
  have hX : x ^ (L + d) * w = x ^ L * (x ^ d * w) := by ring
  have hv2Impl := (Nat.mul_le_mul_right (x ^ (L + d) * w) (Nat.mul_le_mul_left W hkN)).trans
    (Eq.trans_le (by ring) (Nat.mul_le_mul_left 2 hR))
  have J := H V frameInProof T h i₀ i₁ v₀ K n E i W N _ τ (x ^ d * w) L
    (W * 2 ^ Nat.clog 2 N * (x ^ (L + d) * w)) hi (by omega) hL integerInProof_15
    ((Nat.mul_le_mul_left C' (Nat.pow_le_pow_left (by omega) 5)).trans
      (hw.trans (Nat.le_mul_of_pos_left w (Nat.one_le_pow d x x1))))
    (hn.mul_left _) (le_of_eq (by rw [hX])) (by rw [hX]; gcongr) (hvImpl.trans (by gcongr))
    ((Nat.mul_le_mul_left C' hv2Impl).trans hT)
  rw [← hX] at J
  have hValueNonneg_39 : 0 < Λ := (oneBound_45 _).trans hΛ
  have :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (C' * K) (Nat.le_add_right L d)) hv2Impl) hΛ
  have := (Nat.mul_le_mul (Nat.mul_le_mul_left C' (Nat.le_add_right L d)) hv2Impl).trans
    (Nat.le_mul_of_pos_right _ hValueNonneg_39)
  have : C' * K * (L + d) * (2 * R) * Λ = K * (2 * C' * (L + d) * Λ * R) := by ring
  have : C' * (L + d) * (2 * R) * Λ = 2 * C' * (L + d) * Λ * R := by ring
  refine HFCondition.mono J ?_ (frameFlat E.1 hi (by simp only [bkImpl]; omega)) le_rfl le_rfl le_rfl le_rfl
  simp only [AddBoxData.Le, cInProof_2, bkImpl]; omega

end LtMulDivSuccLogMonoRightTheory
end
end ArithmeticProofFramework.DyadicCycleBound
