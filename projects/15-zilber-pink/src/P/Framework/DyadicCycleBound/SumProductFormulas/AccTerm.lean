module
public import P.Framework.DyadicCycleBound.SumProductFormulas.CutOutInWeight
import P.Framework.DyadicCycleBound.SumProductFormulas.AddIdentity

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical AbsProdMapDomainRingHomTheory
open Fintype (card)
noncomputable section

structure FamElimInrDepNilData (X : Type) (J z : ℕ) where
  t : Fin J → X → ℤ
  h : Fin J → ℤ
  dg : Bool → Fin (z + 1) → X → SignType

abbrev BsImpl (J z : ℕ) := Fin J ⊕ Option (Fin 3 × Fin (z + 1))

variable {X Bl : Type} {J z : ℕ}
def FamElimInrDepNilData.signType (B : FamElimInrDepNilData X J z) (lo hi : ℕ) (c : Fin 3) (k : Fin (z + 1)) (x : X) : SignType × ℤ :=
  ![(B.dg false k x, (lo : ℤ) - k.1), (B.dg true k x, -((hi : ℤ) + k.1)), (-B.dg false k x, (lo : ℤ) - k.1)] c
def FamElimInrDepNilData.term (B : FamElimInrDepNilData X J z) (lo hi i : ℕ) (I : X → Prop) (x : X) : BsImpl J z → submoduleInProof_3 :=
  Sum.elim (fun j => (B.t j x : submoduleInProof_3) * mono i (1, -B.h j)) fun o =>
    o.elim (adjoinEqTop (I x)) fun d => mono i (B.signType lo hi d.1 d.2 x)
def FamElimInrDepNilData.Spec (B : FamElimInrDepNilData X J z) (lo hi acc : ℕ) (I : X → Prop) : Prop :=
  (∀ j, -(lo : ℤ) ≤ B.h j ∧ B.h j < hi) ∧ ∀ x, (adjoinEqTop (I x) : ℚ) = ∑ j, (2 : ℚ) ^ B.h j * B.t j x +
      ∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) + ∑ k, ((B.dg true k x : ℤ) : ℚ) * 2 ^ (hi + k.1) ∧
    |∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)| ≤ 1 / 2 ^ acc

private lemma absDivAbsOfPos {E : ℤ} {lo acc : ℕ} (h : |(E : ℚ) / 2 ^ lo| ≤ 1 / 2 ^ acc) (hz : lo ≤ acc + z) :
    |E| ≤ 2 ^ z := by
  have h2 : (0 : ℚ) < 2 ^ acc := by positivity
  rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ lo), div_le_div_iff₀ (by positivity) h2, one_mul] at h
  have h3 : (2 : ℚ) ^ lo ≤ 2 ^ z * 2 ^ acc := by
    rw [← pow_add, add_comm]; exact pow_le_pow_right₀ one_le_two hz
  have : |(E : ℚ)| ≤ 2 ^ z := le_of_mul_le_mul_right (h.trans h3) h2
  exact_mod_cast this

theorem existsValuationConditionSpec {I : X → Prop} {_ : DecidablePred I} {ValuationCondition : (X → ℤ) → Prop} {lo hi acc : ℕ}
    (h : MvPolynomialHouseExpHouseData (fun x => if I x then 1 else 0) ValuationCondition J lo hi acc z) (hz : lo ≤ acc + z) :
    ∃ B : FamElimInrDepNilData X J z, (∀ j, ValuationCondition (B.t j)) ∧ B.Spec lo hi acc I := by
  obtain ⟨t, e, E, Z, h1, h2⟩ := h
  choose contDiffAtInProof hSubmoduleIdentity_3 using fun x => expBound_5 (absDivAbsOfPos (h2 x).2.1 hz)
  choose derivationInProof_3 cardinalInProof_2 using fun x => expBound_5 (h2 x).2.2
  have toNNRealInProof : ∀ x, ∑ k : Fin (z + 1), ((contDiffAtInProof x k : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) = (E x : ℚ) / 2 ^ lo := by
    intro x; rw [hSubmoduleIdentity_3 x]; push_cast; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, mul_div_assoc]
  have sZ : ∀ x, ∑ k : Fin (z + 1), ((derivationInProof_3 x k : ℤ) : ℚ) * 2 ^ (hi + k.1) = 2 ^ hi * (Z x : ℚ) := by
    intro x; rw [cardinalInProof_2 x]; push_cast; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_add]; ring
  refine ⟨⟨t, e, fun c k x => cond c (derivationInProof_3 x k) (contDiffAtInProof x k)⟩, fun j => (h1 j).1, fun j => (h1 j).2, fun x => ?_⟩
  dsimp only
  simp only [Bool.cond_false, Bool.cond_true, toNNRealInProof, sZ]
  refine ⟨?_, (h2 x).2.1⟩
  rw [← (h2 x).1]; by_cases hx : I x <;> simp [adjoinEqTop, hx]

def mulEqZero [Fintype Bl] (st : Bl → BsImpl J z) (c : Fin 3) : ℕ := #{b | ∃ k, st b = .inr (some (c, k))}
def CharZeroCondition_4 [Fintype Bl] (κ : ℕ) (s : addMonoidAlgebra) (st : Bl → BsImpl J z) : Prop :=
  s.elim ((∀ b, st b ≠ .inr none) ∧ mulEqZero st 2 = 0 ∧ mulEqZero st 0 ≤ κ ∧ mulEqZero st 1 ≤ κ) fun c =>
    cond c ((∀ b, st b ≠ .inr none) ∧ mulEqZero st 2 = 0 ∧ mulEqZero st 0 ≤ κ ∧ κ < mulEqZero st 1)
      ((∀ b j, st b ≠ .inl j) ∧ mulEqZero st 1 = 0 ∧ κ < mulEqZero st 0)
def FamElimInrDepNilData.matrixNeNatAbs [Fintype Bl] (B : FamElimInrDepNilData X J z) (lo hi i κ : ℕ) (I : X → Prop) (x : Bl → X) (s : addMonoidAlgebra) : submoduleInProof_3 :=
  ∑ st : Bl → BsImpl J z, adjoinEqTop (CharZeroCondition_4 κ s st) * ∏ b, B.term lo hi i I (x b) (st b)

private def InrInlCondition_8 (c : Fin 3) (s : BsImpl J z) : Prop := ∃ k, s = .inr (some (c, k))
private def InlInrCondition_5 (s : BsImpl J z) : Prop := (∀ j, s ≠ .inl j) ∧ ¬ InrInlCondition_8 1 s
private def InrCondition_2 (s : BsImpl J z) : Prop := s ≠ .inr none ∧ ¬ InrInlCondition_8 2 s

section values
variable {B : FamElimInrDepNilData X J z} {lo hi acc i : ℕ} {I : X → Prop}

private def FamElimInrDepNilData.oneInProof (B : FamElimInrDepNilData X J z) (lo : ℕ) (x : X) : ℚ := ∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)

private lemma termEqPow_2 (x : X) (j : Fin J) : ev (B.term lo hi i I x (.inl j)) = 2 ^ B.h j * B.t j x := by
  simp [FamElimInrDepNilData.term, searchProcedureMvPolynomial, depMemFinsupp_2, submoduleEqZ_3, mul_comm]
private lemma termIdentity_2 (x : X) : ev (B.term lo hi i I x (.inr none)) = adjoinEqTop (I x) := by
  simp [FamElimInrDepNilData.term, someEq]
private lemma termEqPow (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (0, k)))) = ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) := by
  simp [FamElimInrDepNilData.term, FamElimInrDepNilData.signType, depMemFinsupp_2]
private lemma termEqPow_3 (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (1, k)))) = ((B.dg true k x : ℤ) : ℚ) * 2 ^ (hi + k.1) := by
  simp [FamElimInrDepNilData.term, FamElimInrDepNilData.signType, depMemFinsupp_2, ← zpow_natCast]
private lemma termEqPow_4 (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (2, k)))) = -(((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)) := by
  simp [FamElimInrDepNilData.term, FamElimInrDepNilData.signType, depMemFinsupp_2]

private lemma sumEqInl_2 (f : BsImpl J z → ℚ) : ∑ s, f s = ∑ j, f (.inl j) + (f (.inr none) +
    (∑ k, f (.inr (some (0, k))) + ∑ k, f (.inr (some (1, k))) + ∑ k, f (.inr (some (2, k))))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_three]

private lemma termEqCond (x : X) (v : Bool) :
    ∑ s, adjoinEqTop (v = decide (InrInlCondition_8 0 s)) * (adjoinEqTop (InlInrCondition_5 s) * ev (B.term lo hi i I x s)) =
      cond v (B.oneInProof lo x) (adjoinEqTop (I x) - B.oneInProof lo x) := by
  rw [sumEqInl_2]
  simp only [termEqPow_2, termIdentity_2, termEqPow, termEqPow_3, termEqPow_4]
  cases v <;> simp [InrInlCondition_8, InlInrCondition_5, FamElimInrDepNilData.oneInProof, adjoinEqTop]
  ring

private lemma inrConditionEqCond (h : B.Spec lo hi acc I) (x : X) (v : Bool) :
    ∑ s, adjoinEqTop (v = decide (InrInlCondition_8 0 s)) * (adjoinEqTop (InrCondition_2 s) * ev (B.term lo hi i I x s)) =
      cond v (B.oneInProof lo x) (adjoinEqTop (I x) - B.oneInProof lo x) := by
  rw [sumEqInl_2]
  simp only [termEqPow_2, termIdentity_2, termEqPow, termEqPow_3, termEqPow_4]
  cases v
  · have e := (h.2 x).1
    simp only [adjoinEqTop] at e
    simp at e
    simp [InrInlCondition_8, InrCondition_2, FamElimInrDepNilData.oneInProof, adjoinEqTop]
    linarith
  · simp [InrInlCondition_8, InrCondition_2, FamElimInrDepNilData.oneInProof, adjoinEqTop]

private lemma termInProof_5 (x : X) {s : BsImpl J z} (hs : InrInlCondition_8 1 s) : AddMonoidAlgebraCondition_2 hi (ev (B.term lo hi i I x s)) := by
  obtain ⟨k, rfl⟩ := hs
  rw [termEqPow_3]
  refine ⟨(B.dg true k x : ℤ) * 2 ^ k.1, ?_⟩
  push_cast; rw [zpow_natCast, pow_add]; ring

private lemma termInProof_3 (h : B.Spec lo hi acc I) (x : X) (s : BsImpl J z) :
    AddMonoidAlgebraCondition_2 (-lo) (ev (B.term lo hi i I x s)) := by
  have hE : ∀ k : Fin (z + 1), AddMonoidAlgebraCondition_2 (-lo) (((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)) := fun k =>
    ⟨(B.dg false k x : ℤ) * 2 ^ k.1, by push_cast; rw [zpow_sub₀ two_ne_zero, zpow_neg, zpow_natCast, zpow_natCast]; ring⟩
  rcases s with j | _ | ⟨c, k⟩
  · rw [termEqPow_2]
    refine ⟨2 ^ (B.h j + lo).toNat * B.t j x, ?_⟩
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (by linarith [(h.1 j).1]), ← mul_assoc, ← zpow_add₀ two_ne_zero]
    ring_nf
  · rw [termIdentity_2]; exact destZpowAdd (exactsInProof _) (by simp)
  · fin_cases c
    · show AddMonoidAlgebraCondition_2 _ (ev (B.term lo hi i I x (.inr (some (0, k)))))
      exact (termEqPow x k).symm ▸ hE k
    · show AddMonoidAlgebraCondition_2 _ (ev (B.term lo hi i I x (.inr (some (1, k)))))
      exact destZpowAdd (termInProof_5 x ⟨k, rfl⟩) (by omega)
    · show AddMonoidAlgebraCondition_2 _ (ev (B.term lo hi i I x (.inr (some (2, k)))))
      rw [termEqPow_4]
      have := someInProof_2 someInProof (hE k)
      rwa [zero_sub] at this

private lemma termInProof_2 (x : X) (s : BsImpl J z) : CoeffSupportCondition i (i + 1) (B.term lo hi i I x s) := by
  rcases s with j | _ | d
  · exact (CoeffSupportCondition.natAbsMvPolynomial _).mul (monoInProof_3 _ le_rfl (Nat.lt_succ_self i))
  · exact (SignTypeExactsCondition.adjoinEqTop _).epImpl
  · exact monoInProof_3 _ le_rfl (Nat.lt_succ_self i)

variable [Fintype Bl] {κ : ℕ}

private lemma termInProof_4 (x : Bl → X) (s : addMonoidAlgebra) : ev (B.matrixNeNatAbs lo hi i κ I x s) =
    ∑ st : Bl → BsImpl J z, adjoinEqTop (CharZeroCondition_4 κ s st) * ∏ b, ev (B.term lo hi i I (x b) (st b)) := by
  rw [FamElimInrDepNilData.matrixNeNatAbs, ev, coeffSumIdentity]
  refine Finset.sum_congr rfl fun st _ => ?_
  change ev _ = _
  rw [searchProcedureMvPolynomial, someEq, coeffIdentity_16]

private lemma unfoldEqInProof_16 (st : Bl → BsImpl J z) (c : Fin 3) : mulEqZero st c = #{b | InrInlCondition_8 c (st b)} := by
  unfold mulEqZero InrInlCondition_8; convert rfl

private lemma sumEqMul_8 (w : ℕ → Prop) (L : BsImpl J z → Prop) (g : Bl → BsImpl J z → ℚ) :
    ∑ st : Bl → BsImpl J z, adjoinEqTop ((∀ b, L (st b)) ∧ w (mulEqZero st 0)) * ∏ b, g b (st b) =
      ∑ S : Bl → Bool, adjoinEqTop (w #{b | S b = true}) *
        ∏ b, ∑ s, adjoinEqTop (S b = decide (InrInlCondition_8 0 s)) * (adjoinEqTop (L s) * g b s) := by
  simp_rw [← sumIdentity_8, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun st _ => ?_
  simp_rw [Finset.prod_mul_distrib, prodIdentity]
  have e : ∀ S : Bl → Bool, (∀ b, S b = decide (InrInlCondition_8 0 (st b))) ↔ S = fun b => decide (InrInlCondition_8 0 (st b)) :=
    fun S => funext_iff.symm
  simp_rw [propextExactsEq (e _), mul_left_comm _ (adjoinEqTop (_ = _)), sumIdentity_4, ← mul_assoc, mulIdentity_11, unfoldEqInProof_16]
  simp [and_comm]

private lemma iffAcc {st : Bl → BsImpl J z} {c : Fin 3} : mulEqZero st c = 0 ↔ ∀ b, ¬ InrInlCondition_8 c (st b) := by
  rw [unfoldEqInProof_16, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp

private lemma condStrictBound (x : Bl → X) : ev (B.matrixNeNatAbs lo hi i κ I x (some false)) =
    ∑ S : Bl → Bool, adjoinEqTop (κ < #{b | S b = true}) *
      ∏ b, cond (S b) (B.oneInProof lo (x b)) (adjoinEqTop (I (x b)) - B.oneInProof lo (x b)) := by
  rw [termInProof_4]
  have e : ∀ st : Bl → BsImpl J z, CharZeroCondition_4 κ (some false) st ↔ (∀ b, InlInrCondition_5 (st b)) ∧ κ < mulEqZero st 0 := by
    intro st
    simp only [CharZeroCondition_4, Option.elim_some, Bool.cond_false, InlInrCondition_5, iffAcc, forall_and, and_assoc]
  simp_rw [propextExactsEq (e _)]
  rw [sumEqMul_8 (κ < ·) InlInrCondition_5 fun b s => ev (B.term lo hi i I (x b) s)]
  simp_rw [termEqCond]

private lemma condBound (h : B.Spec lo hi acc I) (x : Bl → X) :
    ev (B.matrixNeNatAbs lo hi i κ I x none) + ev (B.matrixNeNatAbs lo hi i κ I x (some true)) =
    ∑ S : Bl → Bool, adjoinEqTop (#{b | S b = true} ≤ κ) *
      ∏ b, cond (S b) (B.oneInProof lo (x b)) (adjoinEqTop (I (x b)) - B.oneInProof lo (x b)) := by
  rw [termInProof_4, termInProof_4, ← Finset.sum_add_distrib]
  have e : ∀ st : Bl → BsImpl J z, (adjoinEqTop (CharZeroCondition_4 κ none st) : ℚ) + adjoinEqTop (CharZeroCondition_4 κ (some true) st) =
      adjoinEqTop ((∀ b, InrCondition_2 (st b)) ∧ mulEqZero st 0 ≤ κ) := by
    intro st
    by_cases hc : mulEqZero st 1 ≤ κ
    · rw [valueEqZero_9 (p := CharZeroCondition_4 κ (some true) st) fun ha => absurd ha.2.2.2 (not_lt.mpr hc), add_zero]
      exact propextExactsEq (by simp [CharZeroCondition_4, InrCondition_2, hc, iffAcc, forall_and, and_assoc])
    · rw [valueEqZero_9 (p := CharZeroCondition_4 κ none st) fun ha => hc ha.2.2.2, zero_add]
      exact propextExactsEq (by simp [CharZeroCondition_4, InrCondition_2, not_le.mp hc, iffAcc, forall_and, and_assoc])
  simp_rw [← add_mul, e]
  rw [sumEqMul_8 (· ≤ κ) InrCondition_2 fun b s => ev (B.term lo hi i I (x b) s)]
  simp_rw [inrConditionEqCond h]

private lemma sumIdentity_338 (h : B.Spec lo hi acc I) (x : Bl → X) :
    ∑ s, ev (B.matrixNeNatAbs lo hi i κ I x s) = adjoinEqTop (∀ b, I (x b)) := by
  rw [sumEqAdd, ← add_assoc, condBound h, condStrictBound, ← Finset.sum_add_distrib]
  have e : ∀ n : ℕ, (adjoinEqTop (n ≤ κ) : ℚ) + adjoinEqTop (κ < n) = 1 := fun n => by
    rcases le_or_gt n κ with hn | hn
    · simp [adjoinEqTop, hn, hn.not_gt]
    · simp [adjoinEqTop, hn, hn.not_ge]
  simp_rw [← add_mul, e, one_mul]
  rw [sumIdentity_8 (fun b v => cond v (B.oneInProof lo (x b)) (adjoinEqTop (I (x b)) - B.oneInProof lo (x b)))]
  simp [prodIdentity]

private lemma cardAcc (h : B.Spec lo hi acc I) (x : Bl → X) :
    |ev (B.matrixNeNatAbs lo hi i κ I x (some false))| ≤ 2 ^ (2 * card Bl) / 2 ^ (acc * κ) := by
  set g : Bl → addMonoidAlgebra → ℚ := fun b t => t.elim (adjoinEqTop (I (x b)) - B.oneInProof lo (x b)) fun c => cond c 0 (B.oneInProof lo (x b))
  have hs : ∀ b, ∑ t, g b t = adjoinEqTop (I (x b)) := fun b => by simp [g]
  have e := condInProof_3 (fun S : Bl → Bool => (adjoinEqTop (κ < #{b | S b = true}) : ℚ)) g
  simp only [hs, decide_eq_true_eq] at e
  rw [condStrictBound]
  refine (congrArg abs e).symm.le.trans (cardDivLeOne g (fun b => ?_) fun b => (h.2 (x b)).2)
  rw [hs]; unfold adjoinEqTop; split_ifs <;> simp

private lemma cardInProof_76 (h : B.Spec lo hi acc I) (x : Bl → X) (s : addMonoidAlgebra) {n : ℕ}
    (hn : ∀ st : Bl → BsImpl J z, CharZeroCondition_4 κ s st → n ≤ mulEqZero st 1) :
    AddMonoidAlgebraCondition_2 (hi * n - lo * card Bl) (ev (B.matrixNeNatAbs lo hi i κ I x s)) := by
  rw [termInProof_4]
  refine sumMembership_7 fun st _ => ?_
  by_cases ha : CharZeroCondition_4 κ s st
  · rw [oneIdentity_2 ha, one_mul]
    have hk : ∀ b, AddMonoidAlgebraCondition_2 ((if InrInlCondition_8 1 (st b) then (hi : ℤ) else 0) - lo) (ev (B.term lo hi i I (x b) (st b))) := by
      intro b
      split_ifs with hb
      · exact destZpowAdd (termInProof_5 _ hb) (by omega)
      · rw [zero_sub]; exact termInProof_3 h _ _
    refine destZpowAdd (sumMemProd_2 _ hk) ?_
    have hn' := hn st ha
    rw [unfoldEqInProof_16] at hn'
    rw [Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
    have : (hi : ℤ) * n ≤ #{b | InrInlCondition_8 1 (st b)} * hi := by rw [mul_comm]; gcongr
    linarith
  · rw [valueEqZero_9 ha, zero_mul]; exact someInProof
end values

theorem termSumInProof [Fintype Bl] {B : FamElimInrDepNilData X J z} {lo hi acc D i κ : ℕ} {I : X → Prop} (h : B.Spec lo hi acc I)
    {p : AddMonoidAlgebraData} (h1 : p.e + 2 * card Bl ≤ acc * κ) (h2 : lo * card Bl ≤ p.b) (h3 : p.ζ + lo * card Bl ≤ hi * κ)
    (x : Bl → X) (h4 : ∀ s, idealEqLog D (B.matrixNeNatAbs lo hi i κ I x s) ≤ 2 ^ p.m) :
    ConstVarSaturationData D i p (∀ b, I (x b)) (B.matrixNeNatAbs lo hi i κ I x) := by
  have h2' : (lo : ℤ) * card Bl ≤ p.b := by exact_mod_cast h2
  have h3Impl : (p.ζ : ℤ) + lo * card Bl ≤ hi * κ := by exact_mod_cast h3
  refine ⟨fun s => CoeffSupportCondition.mprInProof fun st _ => (SignTypeExactsCondition.adjoinEqTop _).epImpl.mul (CoeffSupportCondition.inlMemInr fun b _ => termInProof_2 _ _),
    by rw [sumIdentity_338 h x]; rfl, (cardAcc h x).trans ?_,
    destZpowAdd (cardInProof_76 h x _ fun _ _ => Nat.zero_le _) (by push_cast; linarith),
    destZpowAdd (cardInProof_76 h x _ fun st hst => hst.2.2.2.le) (by linarith), h4⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ one_le_two (by omega)

end
end ArithmeticProofFramework.DyadicCycleBound
