module

public import P.Framework.DyadicCycleBound.SparseCompaction.BoxEmpty
public import P.Framework.DyadicCycleBound.SortingByKeys.Submodule
import P.Framework.DyadicCycleBound.SortingByKeys.CardLeMul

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
attribute [local instance] Val.aevalEqZero_2
open CompUnusedVariablesTheory

theorem cardSubmodule_5 (T k : ℕ) (Q J submoduleSubmonoidEnd Kv : Type) [Fintype Q] [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv]
    (hJImpl : card J ≤ 2 ^ k) :
    SubmoduleCardCondition_4 (card Q * card J * (card Kv + 2 * k + 3)) 0
      (card Q * card J * (card Kv + 2 * k + 2))
      (submoduleInProof_87 (T := T) (Q := Q) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv))
      (submoduleInProof_148 (Q := Q) (J := J) (submoduleSubmonoidEnd := Unit ⊕ submoduleSubmonoidEnd) (Kv := Kv ⊕ Bool × Fin (k + 1))) := by
  obtain ⟨A, _, L, r, hA, hL, hs, e⟩ := elimIdentity_21 (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv) hJImpl
  exact ((SubmoduleCardCondition_10.inlMemInr Q ⟨A, _, L, fun z i => z (r i), hA, hL, hs, fun i => Comp.CompCondition.existsArithmeticAbelianHeights _, e⟩).prodGt_18
    T).mono (mul_assoc ..).ge le_rfl (mul_assoc ..).ge

private lemma powBoundInProof_657 {G β L n d b τ₁ τ₂ : ℕ} (EvalEvalCondition : 0 < G) (hValuePos_27 : 0 < β) (n0 : 0 < n)
    (hLNonneg : 0 < L * d) (hb : L * d ≤ b) :
    1 + (10 ^ 7 * (G * n * β * b) +
        L * (G * (n * β * (5 * (d + τ₁) + 3)) + G * n * (5 * (d + τ₂) + 3))) ≤
      10 ^ 8 * (L + 1) * (G * n * β) * (b + τ₁ + τ₂) ∧
    1 + L * (2 * (G * n * β * b) + (G * (n * β * τ₁) + G * n * τ₂)) ≤
      10 * L * (G * n * β) * (b + τ₁ + τ₂) := by
  have hL : 0 < L := Nat.pos_of_ne_zero (by rintro rfl; simp at hLNonneg)
  have hd := (Nat.le_mul_of_pos_left d hL).trans hb
  have hU : G * n ≤ G * n * β := Nat.le_mul_of_pos_right _ hValuePos_27
  simp only [show ∀ x, G * (n * β * x) = G * n * β * x from fun x => by ring]
  generalize hw : b + τ₁ + τ₂ = w
  have P : 0 < G * n * β * w := Nat.mul_pos (by positivity) (by omega)
  generalize G * n * β = V at hU P ⊢
  have k1Impl : V * (5 * (d + τ₁) + 3) ≤ V * (8 * w) := Nat.mul_le_mul_left _ (by omega)
  have k2Impl : G * n * (5 * (d + τ₂) + 3) ≤ V * (8 * w) := Nat.mul_le_mul hU (by omega)
  have k3 : V * (2 * b + τ₁) ≤ V * (3 * w) := Nat.mul_le_mul_left _ (by omega)
  have k4 : G * n * τ₂ ≤ V * w := Nat.mul_le_mul hU (by omega)
  constructor <;> nlinarith [Nat.mul_le_mul_left L (add_le_add k1Impl k2Impl),
    Nat.mul_le_mul_left L (add_le_add k3 k4), Nat.mul_le_mul_left L P]

theorem cardSubmodule_6 {T G β L B n d b τ₁ τ₂ : ℕ} (Q J submoduleSubmonoidEnd Kv : Type) [Fintype Q] [Fintype J]
    [Fintype submoduleSubmonoidEnd] [Fintype Kv] (EvalEvalCondition : 0 < G) (hValuePos_27 : 0 < β) (constantZeroImpl : 0 < B) (hJImpl : card J ≤ G * B * β)
    (hvImpl : card submoduleSubmonoidEnd + card Kv + 1 ≤ L * d) (hb : L * d + card submoduleSubmonoidEnd + card Kv + 1 ≤ b)
    (hn : B + L * 2 ^ d ≤ n) (h1 : n * β ≤ 2 ^ τ₁) (h2 : G * n ≤ 2 ^ τ₂) :
    SubmoduleCardCondition_4 (10 ^ 8 * (L + 1) * card Q * (G * n * β) * (b + τ₁ + τ₂)) 0
      (10 * L * card Q * (G * n * β) * (b + τ₁ + τ₂))
      (submoduleInProof_148 (T := T) (Q := Q) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv))
      (both
        (submoduleInProof_87 (Q := Q × Fin L × Fin G) (J := Fin (2 * (n * β))) (submoduleSubmonoidEnd := Fin τ₁) (Kv := Fin b))
        (submoduleInProof_87 (Q := Q × Fin L) (J := Fin (2 * (G * n))) (submoduleSubmonoidEnd := Fin τ₂) (Kv := Fin (β * b)))) := by
  obtain _ | G := G; · omega
  obtain _ | β := β; · omega
  obtain _ | B := B; · omega
  have bkImpl := powBoundInProof_657 (L := L) (n := n) (b := b) (d := d) (τ₁ := τ₁) (τ₂ := τ₂) EvalEvalCondition hValuePos_27
    (by omega) (by omega) (by omega)
  have H := ((deductionInProof (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv) (L := L) (B := B) (toLexInProof_3 b d h1)
    (toLexInProof_3 ((β + 1) * b) d h2) hJImpl (by omega) (by omega) hn).inlMemInr Q).target
    (fun y k => y (Sum.elim (fun p => (p.1.1, p.1.2.1, .inl (p.1.2.2, p.2)))
      (fun p => (p.1.1, p.1.2, .inr p.2)) k)) (fun _ => Comp.CompCondition.existsArithmeticAbelianHeights _)
    (g' := evalEqZero
      (existsCardValuationCondition (Q × Fin L × Fin (G + 1))
        (PrImpl (J := Fin (2 * (n * (β + 1)))) (submoduleSubmonoidEnd := Fin τ₁) (Kv := Fin b)))
      (existsCardValuationCondition (Q × Fin L)
        (PrImpl (J := Fin (2 * ((G + 1) * n))) (submoduleSubmonoidEnd := Fin τ₂) (Kv := Fin ((β + 1) * b)))))
    fun y => by simp [existsCardValuationCondition, evalEqZero, prod_mul_distrib, Fintype.prod_prod_type]
  refine SubmoduleCardCondition_4.mono ?_ ((Nat.mul_le_mul_left (card Q) bkImpl.1).trans_eq (by ring)) le_rfl
    ((Nat.mul_le_mul_left (card Q) bkImpl.2).trans_eq (by ring))
  obtain ⟨A, _, L', r, hA, hL, hs, hr, e⟩ := H.prodGt_18 T
  exact ⟨A, _, L', r, hA, hL, hs, hr, fun x =>
    (e x).trans (by simp only [both, submoduleInProof_87, evalEqZero, existsCardValuationCondition, prod_mul_distrib])⟩

end
end ArithmeticProofFramework.DyadicCycleBound
