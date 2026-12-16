module

public import P.Framework.DyadicCycleBound.ParameterChoices.ValFrameCondition2
public import P.Framework.DyadicCycleBound.ParameterChoices.CardSubmodule
import P.Framework.DyadicCycleBound.ParameterChoices.LogLePow

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def ValFrameCondition (e x C C' : ℕ) : Prop := ∀ (V : Val) (frameInProof : Frame) (T h i₀ i₁ v₀ K n : ℕ),
  FrameFlatCondition V frameInProof x C T h i₀ i₁ v₀ K n →
  ∀ (i W k k₀ z lam v : ℕ), i₀ ≤ i → i + lam ≤ i₁ → k ≤ T → k ^ 2 ≤ z ^ e → C' ≤ z →
    (Nat.log 2 T + 2) ^ C' ≤ lam →
    C' * (n + (Nat.log 2 T + 2) ^ 2) ≤ k₀ → W * 2 ^ (2 * k) * (k + 1) ≤ v →
    2 ^ (T / 2 + 2 * k + k₀) * T ^ C' ≤ v →
    C' * v₀ ≤ v → z ^ 2 * lam * v ≤ 2 ^ T →
    CardBoxCondition frameInProof T h i ⟨lam, z ^ 2 * lam * K * v, z ^ 2 * lam * K * v * (k₀ + 1) ^ 2, 0, z ^ 2 * lam * v⟩
      W (2 ^ (2 * k)) k

private lemma uniformBoundsLeCard {a b c l : ℕ} (h : 1 ≤ l) :
    a + 2 * b * (l + 1) + c ≤ (a + 4 * b + c) * l := by
  nlinarith

private lemma factorialBoundPolynomialIdentityLe {r l : ℕ} (h : 1 ≤ l) : l * (3 * r + 3 * (l + 1)) ≤ (3 * r + 6) * l ^ 2 := by
  nlinarith [Nat.mul_le_mul_left (r * l) h, Nat.mul_le_mul_left l h]

open LtMulDivSuccLogMonoRightTheory in
theorem totalDegreeEqZero {e x c c₂ C C' : ℕ} (h0 : 1 ≤ e) (h1 : 2 ≤ c) (h2 : c ^ e ≤ x) (h3 : c₂ ^ 2 ≤ 2 ^ C)
    (h4 : x ≤ C) (h5 : 2 ≤ c₂) (H : ValFrameCondition_2 x c c₂ C) (H' : SecNilIsNilpotentSecData x C C') : ∃ C'', ValFrameCondition e x C C'' := by
  have ofRealIdentity : c ≤ x := (Nat.le_self_pow (by omega) c).trans h2
  obtain ⟨r, μ, tendstoGtAtTop, μ2, hX, hA⟩ :=
    evalEqDerivative (32 * (2 * ofNatCond_2 C + 1)) (4 * ofNatCond_2 C + 2) (by omega) (by omega) (by omega) h2
  set A := 32 * (2 * ofNatCond_2 C + 1) * c ^ r with gam_3
  set P := leMulOfPosLeft C μ * 4 * c₂ ^ r with hNatDegreeLeN
  set g := 2 * x + (C' + 1) + 11
  set G := g + x ^ r * ofNatCond_2 C + 1 + 1 with hG
  set D1 := 8 * leMulOfPosLeft C μ * x ^ r * ofNatCond_2 C with hD1
  set γ := r * C + 1 + P + g with hγ
  set δ := (r * C + 2 + 4 * C' + 3 * 10 ^ 8) * G ^ 3 * D1 with hδ
  set C'' := γ * μ + A + (δ + 4) + (3 * r + 8) + 2 * (C' + 1) + C with hC
  refine ⟨C'', ?_⟩
  intro V frameInProof T h i₀ i₁ v₀ K n E i W k k₀ z lam v hi hilImpl hk hLogLeZ_2 hz hlam hk₀ hvImpl hv' hv₀ hT'
  set l := Nat.log 2 T + 2 with hl
  set w := n * ((C' + 1) * (7 * T) ^ 5)
  set M := 2 ^ (2 * k) * (k + 1) with hMdImpl
  rw [mul_assoc] at hvImpl
  obtain ⟨hF, -, SubgroupEquivSubCondition, n0, tNotMem, K0, -⟩ := id E
  have expLeNorm : 3 ≤ l := by have := Nat.log_pos (b := 2) (n := T) (by norm_num) (by omega); omega
  have hT : T ≤ 2 ^ l :=
    (Nat.lt_pow_succ_log_self (by norm_num) T).le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have lp : ∀ a ≤ C'', l ^ a ≤ lam := fun a ha => (Nat.pow_le_pow_right (by omega) ha).trans hlam
  have nlImpl : 0 < n + l ^ 2 := by omega
  have hFinrankEqBy_2 : C'' ≤ k₀ := (Nat.le_mul_of_pos_right _ nlImpl).trans hk₀
  have hb := powBoundInProof_341 (x := x) (a := C' + 1) expLeNorm hT tNotMem
  have hw1 : (C' + 1) * (7 * T) ^ 5 ≤ w := Nat.le_mul_of_pos_left _ n0
  have hP : P + g * l ≤ γ * (n + l ^ 2) := by
    have : l ≤ n + l ^ 2 := (Nat.le_self_pow (n := 2) (by norm_num) l).trans (Nat.le_add_left _ _)
    calc _ ≤ P * (n + l ^ 2) + g * (n + l ^ 2) :=
          Nat.add_le_add (Nat.le_mul_of_pos_right _ nlImpl) (Nat.mul_le_mul_left _ this)
      _ ≤ _ := by rw [← add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have hy : x ^ (l + 1) * w * (x ^ r * (ofNatCond_2 C * T)) ≤ 2 ^ ((g + x ^ r * ofNatCond_2 C + 1) * l) := by
    calc _ ≤ 2 ^ (g * l) * (2 ^ (x ^ r * ofNatCond_2 C * l) * 2 ^ l) := by
          rw [← mul_assoc (x ^ r)]
          exact Nat.mul_le_mul hb (Nat.mul_le_mul ((Nat.lt_pow_self (by norm_num)).le.trans
            (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ (by omega)))) hT)
      _ = _ := by ring
  have leMulOfPosLeft_2 : leMulOfPosLeft C μ * (4 * (x ^ (l + 1) * w) * c₂ ^ r) ≤ 2 ^ (γ * (n + l ^ 2)) :=
    calc _ = P * (x ^ (l + 1) * w) := by rw [hNatDegreeLeN]; ring
      _ ≤ 2 ^ P * 2 ^ (g * l) := Nat.mul_le_mul (Nat.lt_pow_self (by norm_num)).le hb
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos hP
  have subgroupInProof_24 := existsLogCard (l := l + 1) (w₀ := w) (κ := γ * (n + l ^ 2)) (k₀ := k₀)
    (W₀ := 2 ^ (T / 2 + k₀)) H H' E (by omega) ofRealIdentity h4 (by omega)
    tendstoGtAtTop (by omega) hX (by omega) (Dvd.intro _ rfl)
    ((Nat.mul_le_mul_right _ (Nat.le_succ C')).trans hw1)
    (((by omega : T ≤ 7 * T).trans (Nat.le_self_pow (n := 5) (by norm_num) _)).trans
      ((Nat.le_mul_of_pos_left _ (by omega)).trans hw1))
    (logLePow (by omega) hy)
    (by rw [mul_right_comm]; exact (Nat.mul_le_mul_right _ (by omega)).trans hk₀)
    ((Nat.le_add_right n _).trans (Nat.le_mul_of_pos_left _ (by omega)))
    ((by omega : r * C + 1 ≤ γ).trans (Nat.le_mul_of_pos_right _ nlImpl)) leMulOfPosLeft_2
    (Nat.pow_le_pow_right two_pos (by omega)) (Nat.pow_le_pow_right two_pos (by omega)) le_rfl
  rw [← gam_3, ← hG, ← hD1] at subgroupInProof_24
  generalize hDd : (r * C + 2 + 2 * C' * (l + 1) + 3 * 10 ^ 8) * (G ^ 3 * l ^ 3) * D1 = D at subgroupInProof_24
  have hA2 : 2 ≤ A := (by omega : 2 ≤ 32 * (2 * ofNatCond_2 C + 1)).trans
    (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega)))
  have hDBound_2 : 4000 * (ofNatCond_2 C + 1) ≤ D := by
    rw [← hDd, hD1]; unfold leMulOfPosLeft
    have : 1 ≤ G ^ 3 * l ^ 3 := Nat.mul_pos (pow_pos (by omega) 3) (pow_pos (by omega) 3)
    have : 1 ≤ x ^ r := Nat.one_le_pow _ _ (by omega)
    calc 4000 * (ofNatCond_2 C + 1) ≤ 3 * 10 ^ 8 * 1 * (8 * 1 * 1 * ofNatCond_2 C) := by unfold ofNatCond_2; omega
      _ ≤ _ := by gcongr <;> omega
  have hDl : D ≤ lam := by
    rw [← hDd]
    calc _ ≤ (r * C + 2 + 4 * C' + 3 * 10 ^ 8) * l * (G ^ 3 * l ^ 3) * D1 := by
          gcongr; exact uniformBoundsLeCard (by omega)
      _ = δ * l ^ 4 := by rw [hδ]; ring
      _ ≤ l ^ δ * l ^ 4 := Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le
      _ ≤ lam := by rw [← pow_add]; exact lp _ (by omega)
  have hgr : A ^ (Nat.log μ k + 1) ≤ z ^ 2 := logLePow_9 h0 hA hLogLeZ_2 (by omega) (by omega)
  have hj : (Nat.log μ k + 1) * (3 * r + 3 * (l + 1)) ≤ lam := by
    have := (Nat.log_anti_left (n := k) (by norm_num) μ2).trans (Nat.log_mono_right (b := 2) hk)
    calc _ ≤ l * (3 * r + 3 * (l + 1)) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (3 * r + 6) * l ^ 2 := factorialBoundPolynomialIdentityLe (by omega)
      _ ≤ l ^ (3 * r + 6) * l ^ 2 := Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le
      _ ≤ lam := by rw [← pow_add]; exact lp _ (by omega)
  have hM : 0 < M := by positivity
  have hPolynomialGtAlgebraMap : 2 ^ (T / 2 + k₀) ≤ v / M := (Nat.le_div_iff_mul_le hM).2 (by
    calc _ = 2 ^ (T / 2 + 2 * k + k₀) * (k + 1) := by rw [hMdImpl]; ring
      _ ≤ 2 ^ (T / 2 + 2 * k + k₀) * T ^ C'' := Nat.mul_le_mul_left _
          ((by rw [sq]; have := Nat.mul_le_mul_left T (by omega : 2 ≤ T); omega :
            k + 1 ≤ T ^ 2).trans (Nat.pow_le_pow_right (by omega) (by omega)))
      _ ≤ v := hv')
  have hValuationPolynomial : integralIdentity (v / M) k = v / M * M := by unfold integralIdentity; rw [mul_assoc]
  have h6Impl := Nat.div_mul_le_self v M
  have h7 := Nat.lt_div_mul_add (a := v) hM
  have h8Impl : M ≤ v / M * M := Nat.le_mul_of_pos_left _ (Nat.one_le_two_pow.trans hPolynomialGtAlgebraMap)
  rw [← hValuationPolynomial] at h6Impl h7 h8Impl
  have h9Impl : 2 * ((C' + 1) * v₀) ≤ v := by
    rw [← mul_assoc]; exact (Nat.mul_le_mul_right _ (by omega)).trans hv₀
  have hExpLeMul_4 := Nat.mul_le_mul (Nat.mul_le_mul hgr hDl) h6Impl
  have submoduleInProof_11 := subgroupIffMatrix subgroupInProof_24 hF (by omega) (by omega) (by omega) hA2 hDBound_2 (Nat.log μ k + 1) i (v / M) k hi
    (by omega) (Nat.lt_pow_succ_log_self (by omega) k) hk hPolynomialGtAlgebraMap (by omega) (hExpLeMul_4.trans hT')
  have hK : K * _ ≤ z ^ 2 * lam * K * v := (Nat.mul_le_mul_left K hExpLeMul_4).trans_eq (by ring)
  exact CardBoxCondition.mono submoduleInProof_11 (by unfold AddBoxData.Le; exact ⟨hj, hK, Nat.mul_le_mul_right _ hK, le_rfl, hExpLeMul_4⟩)
    (frameFlat hF hi hilImpl) ((Nat.le_div_iff_mul_le hM).2 hvImpl) le_rfl
    (Nat.le_mul_of_pos_left _ (by unfold ofNatCond_2; omega))

end
end ArithmeticProofFramework.DyadicCycleBound
