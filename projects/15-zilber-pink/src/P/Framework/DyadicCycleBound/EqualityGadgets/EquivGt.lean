module

public import P.Framework.DyadicCycleBound.EqualityGadgets.OrderReductionHypotheses
public import Q.WittVectorsAndTensors.TensorValuationMetrics.SumBoundExistsPowLtOfLtOne
import P.Framework.DyadicCycleBound.EqualityGadgets.CondLeSum
import P.Framework.DyadicCycleBound.EqualityGadgets.ElimEqAdd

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
open LamEquivCondition

private def LocPosCondition_2 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H] (g : G → H)
    (m c₀ : ℕ) : Prop :=
  ∀ (E : Type) [Fintype E] (loc : E → H), ∃ (pos : ℕ → E → H) (mv : ℕ → E → Option G),
    pos 0 = loc ∧ (∀ i e, pos (i + 1) e = pos i e + (mv i e).elim 0 g) ∧
    card G * ∑ u, ∑ o, (∑ i : Fin m, subgroupEquivEval fun e => pos i e = u ∧ mv i e = some o) ^ 2 ≤
      2 * (1000 * ∑ u, subgroupEquivEval (loc · = u) ^ 2 + c₀) ∧
    ∀ v, card H * subgroupEquivEval (pos m · = v) ^ 2 ≤ 1000 * ∑ u, subgroupEquivEval (loc · = u) ^ 2 + c₀

private lemma existsZModLoc {k a : ℕ} (hk : k ≤ a * a) :
    ∃ (g : Fin (2 * 4 ^ a) → zMod k) (m c₀ : ℕ), LocPosCondition_2 g m c₀ := by
  obtain ⟨g, m, C, hC⟩ := @IntegralBoundCenCondition.sumBoundExistsPowLtOfLtOne ⟨ZMod 2⟩ a k hk
  refine ⟨g, m, C, fun E _ loc => ?_⟩
  obtain ⟨pos, mv, h0, h1, h2, h3⟩ := hC E loc
  refine ⟨pos, mv, h0, h1, ?_, fun v => ?_⟩
  · rw [Fintype.card_fin, mul_assoc]
    exact Nat.mul_le_mul_left 2 (by simpa only [depIdentity_3] using h2)
  · simpa [depIdentity_3] using h3 v

private lemma equivGt_4 {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    {g : G → H} {m c₀ : ℕ} (hb : LocPosCondition_2 g m c₀) {C d β ld : ℕ} (hβ : 0 < β)
    (hC : ld * d ≤ C * β) :
    submoduleResidueField (fun o => Equiv.addRight (g o)) d β ld (4000 + C ^ 2 * 4000) := by
  have hH : 0 < card H := Fintype.card_pos
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * (card H * card H) + card H * β := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 8 * m + 9 + card H * (t + 2) + 2 * c₀ +
    C ^ 2 * (2 * c₀ + 2 * (card H * t ^ 2)) := ⟨_, rfl⟩
  refine ⟨c, fun J _ a b => ?_⟩
  have hcJ : (8 * m + 9) * (card J + 1) + card H * (t + 2) * (card J + 1) ≤
      c * (card J + 1) := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  have mulLePow_27 : ∀ p : J × Bool → Prop, subgroupEquivEval p ≤ card J * 2 := fun p => by
    unfold subgroupEquivEval; exact (card_filter_le _ _).trans_eq (by simp)
  obtain ⟨pos, mv, h0, h1, h2, h3⟩ := hb (J × Bool) fun e => cond e.2 a b e.1
  beta_reduce at h2 h3
  obtain ⟨cc, hcc⟩ := cardBound_97 (pos m)
  obtain ⟨v₀, -, hv₀⟩ := exists_max_image univ (fun u => subgroupEquivEval (pos m · = u)) univ_nonempty
  obtain ⟨r, hr1, hr2Impl⟩ := vLeSum (subgroupEquivEval (pos m · = v₀) + 2 * (card H * card H)) hH hβ
  obtain ⟨s, inj, hs⟩ := cardLeN (r := r) (p := pos m) (c := fun e => cc e.1) fun u w =>
    Nat.le_of_mul_le_mul_left
      (((hcc u w).trans (by have := hv₀ u (mem_univ _); omega)).trans hr1) hH
  have hX : card H * (r * β) ≤ subgroupEquivEval (pos m · = v₀) + t := by omega
  have hLogLeAbcStatement : card H * (r * β) ≤ card J * 2 + t := hX.trans (by have := mulLePow_27 (pos m · = v₀); omega)
  have hS := condLeSum a b
  refine ⟨r, fun p => ∑ i : Fin m, subgroupEquivEval fun e => pos i e = p.1 ∧ mv i e = some p.2, ?_, fun p => ?_,
    ?_, fun 𝓦 Λ cl hContinuousEqContinuousOfFinite => ?_⟩
  · have := (Nat.le_mul_of_pos_right r hβ).trans ((Nat.le_mul_of_pos_left _ hH).trans hLogLeAbcStatement)
    nlinarith [Nat.le_mul_of_pos_left t hH, Nat.zero_le (card H * (t + 2) * card J)]
  · refine (sum_le_sum fun i _ => mulLePow_27 _).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    nlinarith [Nat.zero_le (m * card J), Nat.zero_le (card H * (t + 2) * (card J + 1))]
  · dsimp only
    have k := powBoundInProof_360 (M := subgroupEquivEval (pos m · = v₀)) hC hX
    have k2Impl : C ^ 2 * (2 * (card H * subgroupEquivEval (pos m · = v₀) ^ 2) + 2 * (card H * t ^ 2)) ≤
        C ^ 2 * (4000 * (∑ u, subgroupEquivEval (a · = u) ^ 2 + ∑ u, subgroupEquivEval (b · = u) ^ 2) +
          (2 * c₀ + 2 * (card H * t ^ 2))) :=
      Nat.mul_le_mul_left _ (by have := h3 v₀; omega)
    nlinarith [Nat.zero_le (card H * (t + 2)), Nat.zero_le m]
  · have hw := cardEqPos (𝓦 := 𝓦) g h1 m
    rw [h0] at hw
    obtain ⟨f, hf, he⟩ := elimEqAdd_4 (c := cc) hw inj hs cl hContinuousEqContinuousOfFinite
    refine ⟨f, hf.mono ?_ fun _ => le_rfl, he⟩
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    nlinarith [Nat.mul_le_mul_left (card H) hLogLeAbcStatement, Nat.zero_le (card H * t * card J)]

theorem equivGt : LamEquivCondition := fun C => ⟨4000 + C ^ 2 * 4000, fun k a d β ld hk hβ hC => by
  obtain ⟨g, m, c₀, hb⟩ := existsZModLoc hk
  exact ⟨_, equivGt_4 hb hβ hC⟩⟩

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
