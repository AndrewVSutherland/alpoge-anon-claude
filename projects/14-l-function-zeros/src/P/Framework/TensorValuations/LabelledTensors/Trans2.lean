module

public import P.Framework.TensorValuations.LabelledTensors.OfIsomorphic

@[expose] public section


open Finset Filter Topology

namespace ArithmeticProofFramework

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

def MaxConditionCondition (H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ H ∧ MaxCondition ((q : ℚ) • S) T

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} {H H' : ℝ}

theorem MaxCondition.applyIteCast [Nonempty V] (c : ℤ) (S : (∀ v, X v) → ℚ) : MaxCondition ((c : ℚ) • S) S := by
  obtain ⟨o⟩ := ‹Nonempty V›
  exact MaxCondition.intermediateFieldGt (fun v _ => if v = o then c else 1) (fun _ x => x) fun x => by
    simp [apply_ite (Int.cast : ℤ → ℚ), Finset.prod_ite_eq']

theorem MaxConditionCondition.logBound_2 (h : MaxConditionCondition H S T) : 1 ≤ H := by
  obtain ⟨q, hq, hH, -⟩ := h
  exact le_trans (by exact_mod_cast hq) hH

theorem MaxCondition.onePos (h : MaxCondition S T) (hH : 1 ≤ H) : MaxConditionCondition H S T :=
  ⟨1, one_pos, by simpa using hH, by simpa using h⟩

theorem IsRationalTensorRestriction.existsCardPosCard [Nonempty V] (h : IsRationalTensorRestriction S T) : ∃ H, MaxConditionCondition H S T := by
  obtain ⟨q, hq, h⟩ := h.cardPos_6
  exact ⟨_, q ^ Fintype.card V, pow_pos hq _, le_rfl, by rwa [Nat.cast_pow]⟩

theorem MaxConditionCondition.mono (h : MaxConditionCondition H S T) (hH : H ≤ H') : MaxConditionCondition H' S T := by
  obtain ⟨q, hq, hHImpl, h⟩ := h
  exact ⟨q, hq, hHImpl.trans hH, h⟩

protected theorem MaxConditionCondition.trans (h : MaxConditionCondition H S T) (h' : MaxConditionCondition H' T U) : MaxConditionCondition (H * H') S U := by
  obtain ⟨q, hq, hH, A, hA⟩ := h
  obtain ⟨q', hq', hHImpl, h'⟩ := h'
  have h1 : MaxCondition ((q' : ℚ) • (q : ℚ) • S) ((q' : ℚ) • T) :=
    ⟨A, fun x => by rw [Pi.smul_apply, hA x, smulApplySmulEqMulEq, Pi.smul_apply]⟩
  refine ⟨q * q', by positivity, ?_, ?_⟩
  · push_cast
    exact mul_le_mul hH hHImpl (by positivity) ((Nat.cast_nonneg _).trans hH)
  · simpa [smul_smul, mul_comm] using h1.trans h'

theorem MaxConditionCondition.leRfl_5 (h : MaxConditionCondition H S T) (h' : MaxCondition T U) : MaxConditionCondition H S U := by
  simpa using h.trans (h'.onePos le_rfl)

theorem MaxCondition.leMulOfOneLeRightZeroLeOne (h : MaxCondition S T) (h' : MaxConditionCondition H T U) : MaxConditionCondition H S U := by
  simpa using (h.onePos le_rfl).trans h'

protected theorem MaxConditionCondition.kroneckerMapEqTrace {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S' : (∀ v, X' v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} (h : MaxConditionCondition H S T) (h' : MaxConditionCondition H' S' T') :
    MaxConditionCondition (H * H') (tensorKroneckerProduct S S') (tensorKroneckerProduct T T') := by
  obtain ⟨q, hq, hH, h⟩ := h
  obtain ⟨q', hq', hHImpl, h'⟩ := h'
  refine ⟨q * q', by positivity, ?_, ?_⟩
  · push_cast
    exact mul_le_mul hH hHImpl (by positivity) ((Nat.cast_nonneg _).trans hH)
  · convert MaxCondition.kroneckerMapEqTrace h h' using 1
    funext z
    simp [tensorKroneckerProduct]
    ring

protected theorem MaxConditionCondition.integralInProof {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type}
    [∀ i v, Fintype (Y i v)] {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ}
    {H : ι → ℝ} (h : ∀ i, MaxConditionCondition (H i) (S i) (T i)) :
    MaxConditionCondition (∏ i, H i) (integralInProof S) (integralInProof T) := by
  choose q hq hH h using h
  refine ⟨∏ i, q i, Finset.prod_pos fun i _ => hq i, ?_, ?_⟩
  · push_cast
    exact Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => hH i
  · convert MaxCondition.integralInProof h using 1
    funext z
    simp [integralInProof, Finset.prod_mul_distrib]

protected theorem MaxConditionCondition.finrankEqSubmodule (h : MaxConditionCondition H S T) (n : ℕ) : MaxConditionCondition (H ^ n) (tensorPower n S) (tensorPower n T) := by
  have := MaxConditionCondition.integralInProof (X := fun _ : Fin n => X) (Y := fun _ : Fin n => Y) fun _ => h
  rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this

theorem MaxConditionCondition.existsEqAddOfLeNeIff [Nonempty V] (hT : Integral T) (h0 : T ≠ 0) (hH : ∀ y, |(T y : ℝ)| ≤ H)
    {m n : ℕ} (h : m ≤ n) : MaxConditionCondition (H ^ (n - m)) (tensorPower m T) (tensorPower n T) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨y, hy⟩ := Function.ne_iff.mp h0
  obtain ⟨t, ht⟩ := hT y
  have ht0Impl : t ≠ 0 := by rintro rfl; simp [ht] at hy
  have hMaxConditionIdentity : MaxCondition ((t : ℚ) ^ k • tensorPower m T) (tensorKroneckerProduct (tensorPower m T) (tensorPower k T)) :=
    MaxCondition.sub' (fun v z => (z, fun _ => y v)) fun x => by simp [tensorKroneckerProduct, tensorPower, ht, mul_comm]
  have e : ((t.sign ^ k : ℤ) : ℚ) * (t : ℚ) ^ k = ((t.natAbs ^ k : ℕ) : ℚ) := by
    rw [← Int.cast_pow, ← Int.cast_mul, ← mul_pow, Int.sign_mul_self_eq_natAbs]
    norm_cast
  refine ⟨t.natAbs ^ k, pow_pos (Int.natAbs_pos.mpr ht0Impl) k, ?_, ?_⟩
  · rw [Nat.add_sub_cancel_left]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by simpa [ht] using hH y) k
  · rw [← e, ← smul_smul]
    exact (MaxCondition.applyIteCast _ _).trans (hMaxConditionIdentity.trans (singleEqMul T m k).2)

theorem univSumProdType [Nonempty V] {A : Type} [Fintype A] [DecidableEq A]
    (B : ∀ v, X v → A × Y v → ℚ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    applyTensorMaps B (tensorKroneckerProduct (equalityTensor (A := A) univ) T) x = ∑ a, applyTensorMaps (fun v x y => B v x (a, y)) T x := by
  obtain ⟨o⟩ := ‹Nonempty V›
  simp only [applyTensorMaps, tensorKroneckerProduct]
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective (fun p v => (p.1, p.2 v)) ?_ _ _ ?_ fun p => ?_
  · intro p p' hp
    exact Prod.ext (congrArg Prod.fst (congrFun hp o) :)
      (funext fun v => (congrArg Prod.snd (congrFun hp v) :))
  · intro z hz
    have hc : ¬∀ u ∈ univ, ∀ v ∈ univ, (z u).1 = (z v).1 := fun hallImpl => hz ⟨((z o).1,
      fun v => (z v).2), funext fun v => Prod.ext (hallImpl o (mem_univ _) v (mem_univ _)) rfl⟩
    simp only [equalityTensor, hc, ite_false, zero_mul, mul_zero]
  · simp [equalityTensor]

theorem MaxCondition.existsSpanUniv [Nonempty V] {A : Type} [Fintype A] [DecidableEq A]
    (h : MaxCondition S (tensorKroneckerProduct (equalityTensor (A := A) univ) T)) :
    ∃ R : A → (∀ v, X v) → ℚ, S = ∑ a, R a ∧ ∀ a, MaxCondition (R a) T := by
  obtain ⟨B, hB⟩ := h
  refine ⟨fun a => applyTensorMaps (fun v x y => (B v x (a, y) : ℚ)) T, funext fun x => ?_,
    fun a => ⟨fun v x y => B v x (a, y), fun _ => rfl⟩⟩
  rw [hB x, univSumProdType, Finset.sum_apply]

end ArithmeticProofFramework
