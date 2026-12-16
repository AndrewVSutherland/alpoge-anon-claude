module

public import P.Framework.DyadicCycleBound.EqualityGadgets.HKOpt
public import P.Framework.DyadicCycleBound.EqualityGadgets.EquivEqCard
import P.Framework.DyadicCycleBound.EqualityGadgets.ExistsCardComm
import P.Framework.DyadicCycleBound.EqualityGadgets.CardPos
import P.Framework.DyadicCycleBound.EqualityGadgets.ExistsElimCardLam
import P.Framework.DyadicCycleBound.EqualityGadgets.DerivIdealSheafIteratePowLe

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D D' D'' : Type} [Fintype D] [Fintype D'] [Fintype D''] {hyp : ZeroRelativeInequalityAtSubmodule_2 → AddMonoidAlgebraData → ℕ → Prop}

lemma SubgroupEquivSubmoduleCondition.reflImpl : SubgroupEquivSubmoduleCondition hyp D D 0 1 1 := iffForallCongrExistsCongr.2 fun c => ⟨_, _, OrderReductionHypothesesSubmodule.reflImpl c⟩

lemma SubgroupEquivSubmoduleCondition.trans {e e' l l' w w'} (h : SubgroupEquivSubmoduleCondition hyp D D' e l w) (h' : SubgroupEquivSubmoduleCondition hyp D' D'' e' l' w')
    (hAlgebraMapNeZero : 0 ≤ l) (hl : 0 ≤ l') (hw0 : 0 < w) (hw : w ≤ 1) :
    SubgroupEquivSubmoduleCondition hyp D D'' (e + e') (l' * l) (w' * w) := iffForallCongrExistsCongr.2 fun c => by
  obtain ⟨a, f, h₁⟩ := iffForallCongrExistsCongr.1 h c
  obtain ⟨b, g, h₂⟩ := iffForallCongrExistsCongr.1 h' a
  obtain ⟨m, t, hc⟩ := existsExistsNatGeCastNonneg hAlgebraMapNeZero hl hw0 a b
  exact ⟨t, g + f, h₁.trans h₂ hc hAlgebraMapNeZero hw0.le hw⟩

private lemma cardPos_12 (hh : ∀ 𝓕 p j, hyp 𝓕 p j → submoduleZModIdentity 𝓕 p j) (D : Type) [Fintype D]
    (hD : 0 < card D) (j : ℕ) :
    ∃ (D' : Type) (_ : Fintype D'), 0 < card D' ∧ 40960 * card D' ≤ (40960 * card D) ^ 5 ^ j ∧
      SubgroupEquivSubmoduleCondition hyp D D' j ((1 - (40960 : ℝ)⁻¹) ^ j) ((1 / 2) ^ j) := by
  induction j with
  | zero =>
    exact ⟨D, inferInstance, hD, by rw [pow_zero, pow_one], by simpa only [pow_zero] using SubgroupEquivSubmoduleCondition.reflImpl⟩
  | succ j ih =>
    obtain ⟨D', _, hD', hle, algebraMapInProof_147⟩ := ih
    obtain ⟨σ, hpos, hle', hst⟩ := cardPos_5 hh D' hD'
    refine ⟨_, inferInstance, hpos, hle'.trans ?_, ?_⟩
    · rw [pow_succ 5 j, pow_mul]
      exact Nat.pow_le_pow_left hle 5
    · rw [pow_succ', pow_succ']
      exact algebraMapInProof_147.trans (iffForallCongrExistsCongr.2 hst) (pow_nonneg (by norm_num) _) (by norm_num) (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num))

private lemma mulLePow_35 {e p k g d : ℕ} (he : 2 ≤ e)
    (hk : (2 + 2 * (6 * e + 2) * p + 4 * p) ^ 2 ≤ k)
    (hg : g ^ (2 * p) ≤ 2 ^ k) (hd : e * d ≤ (e * (6 * (4 ^ (k.sqrt + 1) * g))) ^ p) :
    2 * d ≤ 2 ^ k := by
  have hs : 2 + 2 * (6 * e + 2) * p + 4 * p ≤ k.sqrt := Nat.le_sqrt'.2 hk
  have hq := Nat.sqrt_le' k
  have key : (6 * e + 2 * (k.sqrt + 1)) * (2 * p) ≤ k := by
    nlinarith [Nat.mul_le_mul_left k.sqrt hs, Nat.mul_le_mul_right ((12 * e + 4) * p)
      (show 1 ≤ k.sqrt by omega), sq k.sqrt]
  have h6Impl : e * 6 ≤ 2 ^ (6 * e) := by
    have h1 : e < 2 ^ e := Nat.lt_two_pow_self
    have h3 : 2 ^ 3 ≤ 2 ^ (5 * e) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [show 6 * e = e + 5 * e by ring, pow_add]
    nlinarith
  have hY : e * (6 * 4 ^ (k.sqrt + 1)) ≤ 2 ^ (6 * e + 2 * (k.sqrt + 1)) := by
    rw [pow_add 2 (6 * e), pow_mul 2 2, ← mul_assoc]
    exact Nat.mul_le_mul h6Impl (by norm_num)
  have hsq : (e * d) ^ 2 ≤ (2 ^ k) ^ 2 := calc
    (e * d) ^ 2 ≤ ((e * (6 * (4 ^ (k.sqrt + 1) * g))) ^ p) ^ 2 := Nat.pow_le_pow_left hd 2
    _ = (e * (6 * 4 ^ (k.sqrt + 1))) ^ (2 * p) * g ^ (2 * p) := by ring
    _ ≤ (2 ^ (6 * e + 2 * (k.sqrt + 1))) ^ (2 * p) * 2 ^ k :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hY _) hg
    _ ≤ 2 ^ k * 2 ^ k := by
      rw [← pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) key)
    _ = (2 ^ k) ^ 2 := by ring
  have := (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).1 hsq
  nlinarith

private lemma pEqInl {k : ℕ} (hD : 0 < card D) (hk : 2 * card D ≤ 2 ^ k) :
    ∃ r, 0 < r ∧ 2 ^ k ≤ 4 * card (Σ _ : D, Fin r) ∧
      Nonempty ((Σ _ : D, Fin r) × Bool ↪ zMod k) := by
  obtain ⟨r, hr⟩ : ∃ r, r = 2 ^ k / (2 * card D) := ⟨_, rfl⟩
  have h1 := Nat.div_add_mod (2 ^ k) (2 * card D)
  have h2 := Nat.mod_lt (2 ^ k) (show 0 < 2 * card D by omega)
  have h3 : 0 < r := hr ▸ Nat.div_pos hk (by omega)
  rw [← hr] at h1
  have h5 : 2 * card D * r ≤ 2 ^ k := le_of_le_of_eq (Nat.le_add_right _ _) h1
  refine ⟨r, h3, ?_, Function.Embedding.nonempty_of_card_le ?_⟩ <;>
    simp only [Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, Fintype.card_bool, Fintype.card_fun, ZMod.card] <;> nlinarith

theorem inlStrictBound (hC : LamEquivCondition) : EquivPermCondition_3 := by
  intro C
  obtain ⟨lam, hlam⟩ := hC C
  have hR : (0 : ℝ) < 192 * lam + 24 := by positivity
  obtain ⟨j, hj⟩ :=
    exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (16 * (192 * lam + 24)) by positivity)
    (show (1 : ℝ) - 40960⁻¹ < 1 by norm_num)
  refine ⟨2 * 5 ^ (j + 1), (2 + 2 * (6 * 40960 + 2) * 5 ^ (j + 1) + 4 * 5 ^ (j + 1)) ^ 2,
    fun k hk G _ fl β ld hG hPolynomialDvdG hβ hLdNonneg => ?_⟩
  obtain ⟨f₁, hf₁⟩ := hlam k (k.sqrt + 1) (card G) β (ld + 1) (Nat.lt_succ_sqrt k).le hβ hLdNonneg
  haveI : Nonempty G := Fintype.card_pos_iff.1 hG
  haveI : Nonempty (Fin (2 * 4 ^ (k.sqrt + 1))) := ⟨⟨0, by positivity⟩⟩
  have hFactorialIdentity : card (elimCard (Fin (2 * 4 ^ (k.sqrt + 1))) G) = 6 * (4 ^ (k.sqrt + 1) * card G) := by
    rw [cardIdentity_57, Fintype.card_fin]; ring
  have h4 : 0 < 4 ^ (k.sqrt + 1) * card G := by positivity
  obtain ⟨D', _, hD', hcard, m₁⟩ := cardPos_12 (hyp := fun 𝓕 p j => submoduleZModIdentity 𝓕 p j ∧ RelativeInequalityAtEquivCondition 𝓕 p j fl β ld)
    (fun _ _ _ h => h.1) (elimCard (Fin (2 * 4 ^ (k.sqrt + 1))) G) (by omega) (j + 1)
  rw [hFactorialIdentity] at hcard
  obtain ⟨r, hr, hDirIdentity, ⟨port⟩⟩ := pEqInl hD' (mulLePow_35 (by norm_num) hk hPolynomialDvdG hcard)
  have m₂ : SubgroupEquivSubmoduleCondition (fun 𝓕 p j => submoduleZModIdentity 𝓕 p j ∧ RelativeInequalityAtEquivCondition 𝓕 p j fl β ld) D' (Σ _ : D', Fin r) 0 2 1 :=
    iffForallCongrExistsCongr.2 fun c => (existsCardComm D' hr c).imp fun t h => ⟨0, h⟩
  have m₃ : SubgroupEquivSubmoduleCondition (fun 𝓕 p j => submoduleZModIdentity 𝓕 p j ∧ RelativeInequalityAtEquivCondition 𝓕 p j fl β ld) (Σ _ : D', Fin r)
      (elimCard (Fin (2 * 4 ^ (k.sqrt + 1))) G) 1 (192 * lam + 24) 1 :=
    iffForallCongrExistsCongr.2 fun c => existsElimCardLam _ hDirIdentity port (fun _ _ _ h => h.2) hf₁ c
  have hx := pow_nonneg (show (0 : ℝ) ≤ 1 - 40960⁻¹ by norm_num) j
  have hw := pow_le_one₀ (n := j) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  obtain ⟨c, f, hs⟩ := iffForallCongrExistsCongr.1 ((m₁.trans m₂ (pow_nonneg (by norm_num) _) (by norm_num)
    (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))).trans m₃ (by positivity) hR.le
    (by positivity)
    (by rw [one_mul]; exact pow_le_one₀ (by norm_num) (by norm_num))) 0
  have hAlgebraMapIdentity_12 := (lt_div_iff₀ (by positivity)).1 hj
  obtain ⟨C', hC'⟩ :=
    hs.oneLtLog (by rw [pow_succ]; nlinarith) (by rw [one_mul, one_mul, pow_succ]; nlinarith)
  exact ⟨_, inferInstance, C', f, _, by rw [hFactorialIdentity]; omega, hC'⟩

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
