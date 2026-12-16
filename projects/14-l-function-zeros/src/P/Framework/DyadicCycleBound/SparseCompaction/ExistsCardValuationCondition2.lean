module
public import P.Framework.DyadicCycleBound.SparseCompaction.BoxEmpty
public import P.Framework.DyadicCycleBound.SparseCompaction.ValuationConditionGt
import P.Framework.DyadicCycleBound.SparseCompaction.MatrixEqFinitePlace
import P.Framework.DyadicCycleBound.SparseCompaction.ExistsCardValuationCondition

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

private lemma powBoundInProof_493 (j : ℕ) : (j + 1) ^ 6 * 2 ^ j ≤ 64 * 8 ^ j := by
  have h3 : (j + 1) ^ 3 ≤ 8 * 2 ^ j := by
    rcases lt_or_ge j 3 with h | h
    · interval_cases j <;> norm_num
    · induction j, h using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        have : (n + 1 + 1) ^ 3 ≤ 2 * (n + 1) ^ 3 := by nlinarith [Nat.mul_le_mul hn hn]
        have e := pow_succ 2 n
        omega
  calc (j + 1) ^ 6 * 2 ^ j = ((j + 1) ^ 3) ^ 2 * 2 ^ j := by ring
    _ ≤ (8 * 2 ^ j) ^ 2 * 2 ^ j := by gcongr
    _ = 64 * 8 ^ j := by
      rw [show (8 : ℕ) ^ j = (2 ^ j) ^ 3 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      ring

private lemma prodIdentity_51 {a j n : ℕ} (h : n ≤ 2 ^ j * a) {J submoduleSubmonoidEnd Kv : Type} (y : J × IntermediateFieldSubmoduleRangeData.snocLast submoduleSubmonoidEnd Kv → F) :
    (∏ κ : Fin (j + 1), if IntermediateFieldSubmoduleRangeData.MvPolynomialSubringCondition a κ n then PrImpl y else 1) = PrImpl y := by
  obtain ⟨κ, hκ⟩ := IntermediateFieldSubmoduleRangeData.existsFinrankBoundLtSuccOfLe h
  rcases (show PrImpl y = 1 ∨ PrImpl y = 0 by unfold PrImpl adjoinEqTop; split_ifs <;> simp) with h1 | h0
  · simp [h1]
  · rw [h0]
    exact Finset.prod_eq_zero (Finset.mem_univ κ) (by simp [hκ])

theorem existsCardValuationCondition_2 : ∃ c, ∀ (T W a j k : ℕ) (Q J submoduleSubmonoidEnd Kv : Type) [Fintype Q] [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv],
    card Q ≤ W → card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T → 2 * j ≤ T →
    T ≤ a * (card submoduleSubmonoidEnd + card Kv + 1) →
    ∃ (Q' J' : Type) (_ : Fintype Q') (_ : Fintype J') (ValuationCondition : (zMod T × Q × J → F) → Prop),
      card J' ≤ c * (j + 1) * 2 ^ j * a ∧ 2 ^ j * card Q' ≤ c * (j + 1) ^ 4 * W ∧
      (∀ S, wt S ≤ a * W * 2 ^ T → ValuationCondition S) ∧
      SubmoduleCardCondition_4 (c * 8 ^ j * W * a * (card submoduleSubmonoidEnd + card Kv + k + 1)) 0 (c * 8 ^ j * W * a * (card submoduleSubmonoidEnd + card Kv + 1))
        (fun x : zMod T → Q × J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F =>
          adjoinEqTop (ValuationCondition fun p => x p.1 (p.2.1, p.2.2, .inl (.inl true))) * submoduleInProof_87 x)
        (submoduleInProof_87 (Q := Q') (J := J') (submoduleSubmonoidEnd := Fin j ⊕ submoduleSubmonoidEnd) (Kv := Kv)) := by
  obtain ⟨cbImpl, hb⟩ := IntermediateFieldSubmoduleRangeData.existsCardValuationCondition
  refine ⟨128 * (cbImpl + 1) ^ 2, ?_⟩
  intro T W a j k Q J submoduleSubmonoidEnd Kv _ _ _ _ hQ hJImpl ha hW hWT hjT hEqInProof_37
  rcases isEmpty_or_nonempty (Q × J) with hNeInProof | hNeInProof
  ·
    refine ⟨Empty, Empty, inferInstance, inferInstance, fun _ => True, by simp, by simp, fun _ _ => trivial, ?_⟩
    refine SubmoduleCardCondition_4.mono (s := 0) (α := 0) (a := 0) ?_ (Nat.zero_le _) le_rfl (Nat.zero_le _)
    convert SubmoduleCardCondition_4.comp (T := T) (g := submoduleInProof_87 (Q := Empty) (J := Empty) (submoduleSubmonoidEnd := Fin j ⊕ submoduleSubmonoidEnd) (Kv := Kv))
      (fun (_ : Q × J × IntermediateFieldSubmoduleRangeData.snocLast submoduleSubmonoidEnd Kv → F) (k : Empty × Empty × IntermediateFieldSubmoduleRangeData.snocLast (Fin j ⊕ submoduleSubmonoidEnd) Kv) => k.1.elim)
      (fun k => k.1.elim) using 1
    funext x
    simp only [submoduleInProof_87, Finset.univ_eq_empty, Finset.prod_empty, Finset.prod_const_one, oneIdentity_4, one_mul]
    refine Finset.prod_eq_one fun g _ => Finset.prod_eq_one fun q _ => IntermediateFieldSubmoduleRangeData.oneIdentity_42 fun i => ?_
    exact (hNeInProof.false (q, i)).elim
  have hj : ∀ κ : Fin (j + 1), (κ : ℕ) ≤ j := fun κ => Nat.lt_succ_iff.mp κ.2
  have hjW : 2 ^ j ≤ W := le_trans (Nat.pow_le_pow_right two_pos (by omega)) hW
  have a0 : 0 < a := by
    have : 0 < card J := Fintype.card_pos_iff.mpr ⟨hNeInProof.some.2⟩
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at hJImpl; omega
    · exact h
  have h6Impl := powBoundInProof_493 j
  choose Q₁ J₁ logMvPolynomial hInsertEqImage G Z hQ₁ hJ₁ hG hZImpl injectiveAlgebraMap_27 using fun κ : Fin (j + 1) =>
    hb T W a j k κ Q J submoduleSubmonoidEnd Kv hQ hJImpl ha a0 (hj κ) hW hWT hEqInProof_37
  have hN : ∀ κ : Fin (j + 1), 2 ^ (j - κ) * card (J₁ κ) ≤ cbImpl * (j + 1) * 2 ^ j * a := fun κ => by
    have e : 2 ^ (j - κ) * 2 ^ (κ : ℕ) = 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel (hj κ)]
    calc 2 ^ (j - κ) * card (J₁ κ) ≤ 2 ^ (j - κ) * (cbImpl * (j + 1) * 2 ^ (κ : ℕ) * a) :=
          Nat.mul_le_mul_left _ (hJ₁ κ)
      _ = cbImpl * (j + 1) * (2 ^ (j - κ) * 2 ^ (κ : ℕ)) * a := by ring
      _ = cbImpl * (j + 1) * 2 ^ j * a := by rw [e]
  choose m ρ hm hρ using fun κ : Fin (j + 1) =>
    IntermediateFieldSubmoduleRangeData.elimEqProd_3 (Q := Q₁ κ) (J := J₁ κ) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv) (hj κ) (hN κ)
  haveI : Nonempty (Q × J × IntermediateFieldSubmoduleRangeData.snocLast submoduleSubmonoidEnd Kv) := ⟨(hNeInProof.some.1, hNeInProof.some.2, IntermediateFieldSubmoduleRangeData.arithmeticActionImpl)⟩
  refine ⟨Σ κ : Fin (j + 1), Fin (m κ), Fin (cbImpl * (j + 1) * 2 ^ j * a), inferInstance, inferInstance,
    fun S => ∀ κ, G κ S, ?_, ?_, fun S hS κ => hG κ S hS, ?_⟩
  · rw [Fintype.card_fin]
    gcongr
    nlinarith
  · rw [Fintype.card_sigma, Finset.mul_sum]
    calc ∑ κ, 2 ^ j * card (Fin (m κ)) ≤ ∑ _κ : Fin (j + 1), (cbImpl + 1) * (j + 1) ^ 3 * W := by
          refine Finset.sum_le_sum fun κ _ => ?_
          rw [Fintype.card_fin]
          have h1 := hm κ
          have h2 := hQ₁ κ
          have h3 : W ≤ (j + 1) ^ 3 * W := Nat.le_mul_of_pos_left W (by positivity)
          nlinarith
      _ = (cbImpl + 1) * (j + 1) ^ 4 * W := by simp; ring
      _ ≤ 128 * (cbImpl + 1) ^ 2 * (j + 1) ^ 4 * W := by gcongr; nlinarith
  ·
    have hCardIdentity_158 : card (IntermediateFieldSubmoduleRangeData.snocLast submoduleSubmonoidEnd Kv) ≤ 2 * (card submoduleSubmonoidEnd + card Kv + 1) := by simp; omega
    have realInProof_73 : ∀ κ : Fin (j + 1), card (Q₁ κ) * card (J₁ κ) ≤ cbImpl ^ 2 * (j + 1) ^ 4 * W * a := fun κ =>
      calc card (Q₁ κ) * card (J₁ κ) ≤ card (Q₁ κ) * (cbImpl * (j + 1) * 2 ^ (κ : ℕ) * a) :=
            Nat.mul_le_mul_left _ (hJ₁ κ)
        _ = cbImpl * (j + 1) * a * (2 ^ (κ : ℕ) * card (Q₁ κ)) := by ring
        _ ≤ cbImpl * (j + 1) * a * (cbImpl * (j + 1) ^ 3 * W) := Nat.mul_le_mul_left _ (hQ₁ κ)
        _ = cbImpl ^ 2 * (j + 1) ^ 4 * W * a := by ring
    have h5 : (j + 1) ^ 5 ≤ 64 * 8 ^ j :=
      ((Nat.pow_le_pow_right (Nat.succ_pos j) (by norm_num : 5 ≤ 6)).trans
        (Nat.le_mul_of_pos_right _ (by positivity))).trans h6Impl
    let r : (Q × J × IntermediateFieldSubmoduleRangeData.snocLast submoduleSubmonoidEnd Kv ⊕ (Σ κ : Fin (j + 1), Q₁ κ × J₁ κ × IntermediateFieldSubmoduleRangeData.snocLast submoduleSubmonoidEnd Kv) → F) →
        (Σ κ : Fin (j + 1), Fin (m κ)) × Fin (cbImpl * (j + 1) * 2 ^ j * a) × IntermediateFieldSubmoduleRangeData.snocLast (Fin j ⊕ submoduleSubmonoidEnd) Kv → F :=
      fun y q => (ρ q.1.1 (q.1.2, q.2.1, q.2.2)).elim id fun p => y (.inr ⟨q.1.1, p⟩)
    refine IntermediateFieldSubmoduleRangeData.mulGt_15 (A := Σ κ : Fin (j + 1), Q₁ κ × J₁ κ × IntermediateFieldSubmoduleRangeData.snocLast submoduleSubmonoidEnd Kv)
      (P := fun x => ∀ κ, G κ fun p => x p.1 (p.2.1, p.2.2, IntermediateFieldSubmoduleRangeData.arithmeticActionImpl))
      (fun x g p => Z p.1 x g p.2) ?_ ?_ r ?_ ?_
    · rw [Fintype.card_sigma]
      calc ∑ κ, card (Q₁ κ × J₁ κ × IntermediateFieldSubmoduleRangeData.snocLast submoduleSubmonoidEnd Kv)
          ≤ ∑ _κ : Fin (j + 1), cbImpl ^ 2 * (j + 1) ^ 4 * W * a * (2 * (card submoduleSubmonoidEnd + card Kv + 1)) := by
            refine Finset.sum_le_sum fun κ _ => ?_
            rw [Fintype.card_prod, Fintype.card_prod, ← mul_assoc]
            exact Nat.mul_le_mul (realInProof_73 κ) hCardIdentity_158
        _ = 2 * cbImpl ^ 2 * (j + 1) ^ 5 * W * a * (card submoduleSubmonoidEnd + card Kv + 1) := by simp; ring
        _ ≤ 2 * cbImpl ^ 2 * (64 * 8 ^ j) * W * a * (card submoduleSubmonoidEnd + card Kv + 1) := by gcongr
        _ ≤ 128 * (cbImpl + 1) ^ 2 * 8 ^ j * W * a * (card submoduleSubmonoidEnd + card Kv + 1) := by
            rw [show 2 * cbImpl ^ 2 * (64 * 8 ^ j) = 128 * cbImpl ^ 2 * 8 ^ j by ring]
            gcongr
            omega
    · have H := StarCastGtCondition.inlMemInr fun κ : Fin (j + 1) => (StarCastGtCondition.subringLinearMap (I := Unit) (injectiveAlgebraMap_27 κ)).supportEqAlgebraMap
        (Sum.map id fun p => (⟨κ, p⟩ : Σ κ : Fin (j + 1), Q₁ κ × J₁ κ × IntermediateFieldSubmoduleRangeData.snocLast submoduleSubmonoidEnd Kv))
      refine H.mono ?_ (by simp) fun _ x => ?_
      · simp only [Fintype.card_fin]
        calc (j + 1) * (cbImpl * (j + 1) ^ 5 * 2 ^ j * W * a * (card submoduleSubmonoidEnd + card Kv + k + 1))
            = cbImpl * ((j + 1) ^ 6 * 2 ^ j) * W * a * (card submoduleSubmonoidEnd + card Kv + k + 1) := by ring
          _ ≤ cbImpl * (64 * 8 ^ j) * W * a * (card submoduleSubmonoidEnd + card Kv + k + 1) := by gcongr
          _ ≤ 128 * (cbImpl + 1) ^ 2 * 8 ^ j * W * a * (card submoduleSubmonoidEnd + card Kv + k + 1) := by
            rw [show cbImpl * (64 * 8 ^ j) = 64 * cbImpl * 8 ^ j by ring]
            gcongr
            all_goals nlinarith
      · rw [prodIdentity]
        refine propextExactsEq ?_
        simp only [Sum.map_inl, Sum.map_inr, id, funext_iff, Sigma.forall, forall_and]
        exact and_congr_right fun _ => forall_swap
    · intro q
      rcases h : ρ q.1.1 (q.1.2, q.2.1, q.2.2) with v | p
      · exact ⟨Classical.arbitrary _, fun _ => v, fun y => by simp [r, h]⟩
      · exact ⟨.inr ⟨q.1.1, p⟩, id, fun y => by simp [r, h]⟩
    · intro x hx
      symm
      calc submoduleInProof_87 (T := T) (fun h => r (Sum.elim (x h) ((fun x g p => Z p.1 x g p.2) x h)))
          = ∏ g, ∏ κ, ∏ b : Fin (m κ), PrImpl (fun p => (ρ κ (b, p)).elim id (Z κ x g)) := by
            unfold submoduleInProof_87
            refine Finset.prod_congr rfl fun g _ => ?_
            rw [Fintype.prod_sigma]
            rfl
        _ = ∏ g, ∏ κ, ∏ q, PrImpl (fun p => Z κ x g (q, p)) := by simp only [hρ]
        _ = ∏ κ, submoduleInProof_87 (Z κ x) := by unfold submoduleInProof_87; rw [Finset.prod_comm]
        _ = ∏ κ : Fin (j + 1), ∏ g, ∏ q,
              (if IntermediateFieldSubmoduleRangeData.MvPolynomialSubringCondition a κ (wt fun i => x g (q, i, IntermediateFieldSubmoduleRangeData.arithmeticActionImpl)) then PrImpl (fun p => x g (q, p)) else 1) :=
            Finset.prod_congr rfl fun κ _ => hZImpl κ x (hx κ)
        _ = ∏ g, ∏ q, ∏ κ : Fin (j + 1),
              (if IntermediateFieldSubmoduleRangeData.MvPolynomialSubringCondition a κ (wt fun i => x g (q, i, IntermediateFieldSubmoduleRangeData.arithmeticActionImpl)) then PrImpl (fun p => x g (q, p)) else 1) := by
            rw [Finset.prod_comm]
            exact Finset.prod_congr rfl fun g _ => Finset.prod_comm
        _ = submoduleInProof_87 x := by
            unfold submoduleInProof_87
            refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun q _ => prodIdentity_51 ?_ _
            exact (Finset.card_filter_le _ _).trans (Finset.card_univ.trans_le hJImpl)

end
end ArithmeticProofFramework.DyadicCycleBound
