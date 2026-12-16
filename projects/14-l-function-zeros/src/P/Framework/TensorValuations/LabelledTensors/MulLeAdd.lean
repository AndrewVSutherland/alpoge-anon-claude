module

public import P.Framework.TensorValuations.LabelledTensors.RecGt
public import P.Framework.TensorValuations.LabelSpaceGeometry.EvalLePow
import P.Framework.TensorValuations.LabelledTensors.SubUnivNonempty
import P.Framework.TensorValuations.LabelledTensors.IteEqRightSumUnivThree
import P.Framework.TensorValuations.LabelledTensors.ZeroLocusNeEval

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

namespace TensorValuation
variable {P : Type} (F : TensorValuation P)

theorem differentialEqAevalAeval {M : Type} [Fintype M] [DecidableEq M] (T : M → (∀ v, X v) → ℚ) (y : V → P)
    (S : Finset V) (hS : S.Nonempty) {s : ℝ} (h : ∀ m, T m ≠ 0 ∧ s ≤ F.val (labelledTensor (T m) y))
    (m₀ : M) :
    s + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤
      F.val (labelledTensor (fun z : ∀ v, X v × M => ∑ m, if (∀ u ∈ S, (z u).2 = m) ∧ (∀ u ∉ S, (z u).2 = m₀)
        then T m fun v => (z v).1 else 0) y) := by
  have : Nonempty M := ⟨m₀⟩
  refine (L2Point.logLePolynomial_2 F T y hS h).trans (F.mono _ _ y
    (IsRationalTensorRestriction.sub' (fun v a => (a.1, if v ∈ S then a.2 else m₀)) fun z => ?_) fun h0 => ?_)
  · simp +contextual [L2Point.subInProof_61]
  · obtain ⟨x, hx⟩ := Function.ne_iff.1 (h m₀).1
    have := congrFun h0 fun v => (x v, m₀)
    rw [L2Point.sumEqSingleIteEqLeftGt hS T (z := fun v => (x v, m₀)) (m := m₀) fun _ _ => rfl] at this
    exact hx this

private theorem insertBound (y : V → P) {S A : Finset V} (hS : S.Nonempty) (hSA : S ⊆ A)
    (q : V) :
    L2Point.subInProof_111 F y (insert q A) - L2Point.subInProof_111 F y A ≤
      L2Point.subInProof_111 F y (insert q S) - L2Point.subInProof_111 F y S := by
  have h1 := F.polynomialBound (M := Bool) (equalityTensor (A := Bool) A) y S hS (fun _ b => b)
    (fun x hx u hu v hvImpl => by
      unfold equalityTensor at hx
      split_ifs at hx with H
      · exact H u (hSA hu) v (hSA hvImpl)
      · exact absurd rfl hx) q
  have h2 : F.val (labelledTensor (equalityTensor (A := Bool) (insert q A)) y) ≤ F.val (labelledTensor (fun z : V → Bool × Bool =>
      if ∀ u ∈ S, (z u).1 = (z q).2 then equalityTensor (A := Bool) A (fun v => (z v).1) else 0) y) := by
    refine F.mono _ _ y (IsRationalTensorRestriction.sub' (fun _ b => (b, b)) fun x => ?_) (neIffArbitrary _)
    obtain ⟨s, hs⟩ := hS
    have hA := fun u (hu : u ∈ S) => hSA hu
    simp only [equalityTensor]
    split_ifs <;> first | rfl | grind
  rw [F.logCard_2] at h2
  have h3 := h2.trans h1
  rw [F.logCard_2] at h3
  simp only [Fintype.card_bool, Nat.cast_ofNat] at h3
  unfold L2Point.subInProof_111
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  linarith

theorem addBound_141 (y : V → P) (S T : Finset V) (h : (S ∩ T).Nonempty) :
    (F.g fun v : (S ∪ T : Finset V) => y v) + (F.g fun v : (S ∩ T : Finset V) => y v) ≤
      (F.g fun v : S => y v) + F.g fun v : T => y v := by
  have key : ∀ B : Finset V, L2Point.subInProof_111 F y (B ∪ S) - L2Point.subInProof_111 F y S ≤
      L2Point.subInProof_111 F y (B ∪ (S ∩ T)) - L2Point.subInProof_111 F y (S ∩ T) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | insert q B _ ih =>
      rw [insert_union, insert_union]
      have := F.insertBound y (A := B ∪ S) (h.mono subset_union_right)
        (union_subset_union_right inter_subset_left) q
      linarith
  have := key T
  rw [union_eq_left.2 inter_subset_right, union_comm] at this
  unfold L2Point.subInProof_111 at this
  linarith

theorem mulLeAdd_17 (a b c : P) : 2 * F.g ![a, b, c] ≤ F.d a b + F.d b c + F.d c a := by
  refine ProdIteEqNatDegreeProdLeTheory.aLeB_2 (c := F.d a b + F.d b c + F.d c a) fun n => ?_
  have h := L2Point.logBound_155 F ![a, b, c] (2 ^ n - 1)
  change F.g ![a, b, c] * _ ≤ (F.d a b + F.d b c + F.d c a) * _ at h
  have hk : ((2 ^ n - 1 : ℕ) : ℝ) + 1 = 2 ^ n := by
    rw [Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    ring
  have hl : Real.log (2 * ((2 ^ n - 1 : ℕ) : ℝ) + 1) ≤ (n + 1) * Real.log 2 := by
    have e : Real.log ((2 : ℝ) ^ (n + 1)) = (n + 1) * Real.log 2 := by
      rw [Real.log_pow]
      push_cast
      ring
    rw [← e, pow_succ]
    exact Real.log_le_log (by positivity) (by linarith)
  rw [hk, Real.log_pow] at h
  have hP := add_nonneg (add_nonneg (F.valueNonneg_14 a b) (F.valueNonneg_14 b c)) (F.valueNonneg_14 c a)
  have := mul_le_mul_of_nonneg_left hl hP
  refine le_of_mul_le_mul_right ?_ (Real.log_pos one_lt_two)
  linarith

end TensorValuation

end ArithmeticProofFramework
