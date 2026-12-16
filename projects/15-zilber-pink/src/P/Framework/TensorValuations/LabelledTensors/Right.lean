module

public import P.Framework.TensorValuations.LabelledTensors.Trans2

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

def CardAccCondition (θ acc J H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (R : ι → (∀ v, X v) → ℚ) (c : ι → ℝ) (Z : (∀ v, X v) → ℤ),
    (Fintype.card ι : ℝ) ≤ J ∧ (∀ i, MaxConditionCondition H (R i) T ∧ ∀ x, |(R i x : ℝ)| ≤ H) ∧
    ∀ x, |θ * S x - ∑ i, c i * R i x - Z x| ≤ acc

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}
  {H H' θ acc acc' J J' : ℝ}

theorem CardAccCondition.mono (h : CardAccCondition θ acc J H S T) (ha : acc ≤ acc') (hJImpl : J ≤ J') (hH : H ≤ H') :
    CardAccCondition θ acc' J' H' S T := by
  obtain ⟨ι, _, R, c, W, hι, hR, hx⟩ := h
  exact ⟨ι, _, R, c, W, hι.trans hJImpl, fun i => ⟨(hR i).1.mono hH, fun x => ((hR i).2 x).trans hH⟩,
    fun x => (hx x).trans ha⟩

theorem CardAccCondition.right (h : CardAccCondition θ acc J H S T) (h' : MaxConditionCondition H' T U) :
    CardAccCondition θ acc J (H * H') S U := by
  obtain ⟨ι, _, R, c, W, hι, hR, hx⟩ := h
  exact ⟨ι, _, R, c, W, hι, fun i => ⟨(hR i).1.trans h', fun x => ((hR i).2 x).trans
    (le_mul_of_one_le_right (zero_le_one.trans (hR i).1.logBound_2) h'.logBound_2)⟩, hx⟩

theorem MaxConditionCondition.accInProof_2 (h : MaxConditionCondition H S T) (hS : ∀ x, |(S x : ℝ)| ≤ H) (θ : ℝ) :
    CardAccCondition θ 0 1 H S T :=
  ⟨Unit, inferInstance, fun _ => S, fun _ => θ, 0, by simp, fun _ => ⟨h, hS⟩, fun x => by simp⟩

theorem CardAccCondition.accCard {κ : Type} [Fintype κ] {S' : κ → (∀ v, X v) → ℚ} {c : κ → ℝ}
    {W : (∀ v, X v) → ℤ} (h : ∀ x, |θ * S x - ∑ k, c k * S' k x - W x| ≤ acc)
    (h' : ∀ k, CardAccCondition (c k) acc' J H (S' k) T) :
    CardAccCondition θ (acc + Fintype.card κ * acc') (Fintype.card κ * J) H S T := by
  choose ι _ R d Z hι hR hx using h'
  refine ⟨Σ k, ι k, inferInstance, fun p => R p.1 p.2, fun p => d p.1 p.2,
    fun x => W x + ∑ k, Z k x, ?_, fun p => hR p.1 p.2, fun x => ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum]
    simpa using sum_le_sum fun k (_ : k ∈ univ) => hι k
  · convert (abs_add_le _ _).trans (add_le_add (h x) ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun k (_ : k ∈ univ) => hx k x))) using 2
    · simp only [Fintype.sum_sigma, sum_sub_distrib]
      push_cast
      ring
    · simp

@[simp, norm_cast] theorem sIdentity_49 (s : SignType) : ((s : ℚ) : ℝ) = s := by
  cases s <;> simp

theorem prodLeOne_5 (s : V → SignType) : |∏ v, (s v : ℝ)| ≤ 1 := by
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun v _ => by rcases s v with _ | _ | _ <;> simp

theorem cardEqSum_8 (A : ∀ v, X v → Y v → SignType) (T : (∀ v, Y v) → ℚ) (x) :
    (cardInProof_7 A T x : ℝ) = ∑ y : ∀ v, Y v, (∏ v, (A v (x v) (y v) : ℝ)) * T y := by
  simp [cardInProof_7, applyTensorMaps]

theorem cardInProof_40 (A : ∀ v, X v → Y v → SignType) (T : (∀ v, Y v) → ℚ) :
    MaxCondition (cardInProof_7 A T) T :=
  ⟨fun v a b => A v a b, fun x => by simp only [cardInProof_7, SignType.intCast_cast]⟩

theorem absSumLeSumAbsSumLeSum_2 (A : ∀ v, X v → Y v → SignType) (f : (∀ v, Y v) → ℝ) (x : ∀ v, X v) :
    |∑ y : ∀ v, Y v, (∏ v, (A v (x v) (y v) : ℝ)) * f y| ≤ ∑ y, |f y| :=
  (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun y _ => by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (prodLeOne_5 _)

theorem cardInProof_52 (A : ∀ v, X v → Y v → SignType) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    |(cardInProof_7 A T x : ℝ)| ≤ ∑ y, |(T y : ℝ)| := by
  rw [cardEqSum_8]
  exact absSumLeSumAbsSumLeSum_2 A _ x

theorem SignTypeCardCondition.accInProof_2 {J : ℕ} (h : SignTypeCardCondition θ acc J S T) (hH : 1 ≤ H)
    (hT : ∑ y, |(T y : ℝ)| ≤ H) : CardAccCondition θ acc J H S T := by
  obtain ⟨A, e, W, hx⟩ := h
  exact ⟨Fin J, inferInstance, fun j => cardInProof_7 (A j) T, fun j => (2 ^ e j)⁻¹, W, by simp,
    fun j => ⟨(cardInProof_40 _ _).onePos hH, fun x => (cardInProof_52 _ _ x).trans hT⟩,
    fun x => by simpa only [div_eq_inv_mul] using hx x⟩

theorem CardAccCondition.cardInProof_7 {N : ℝ} (h : CardAccCondition θ acc J H T U) (A : ∀ v, X v → Y v → SignType)
    (hN : 1 ≤ N) (hc : (Fintype.card (∀ v, Y v) : ℝ) ≤ N) (ha : 0 ≤ acc) :
    CardAccCondition θ (N * acc) J (N * H) (cardInProof_7 A T) U := by
  obtain ⟨ι, _, R, c, W, hι, hR, hx⟩ := h
  have key : ∀ (f : (∀ v, Y v) → ℝ) (b : ℝ), 0 ≤ b → (∀ y, |f y| ≤ b) → ∀ x : ∀ v, X v,
      |∑ y : ∀ v, Y v, (∏ v, (A v (x v) (y v) : ℝ)) * f y| ≤ N * b := fun f b hb hf x =>
    (absSumLeSumAbsSumLeSum_2 A f x).trans <| (sum_le_sum fun y _ => hf y).trans <| by
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc hb
  have hH i : 0 ≤ H := zero_le_one.trans (hR i).1.logBound_2
  refine ⟨ι, _, fun i => ArithmeticProofFramework.cardInProof_7 A (R i), c,
    fun x => ∑ y, (∏ v, (A v (x v) (y v) : ℤ)) * W y, hι, fun i => ⟨((cardInProof_40 A _).leMulOfOneLeRightZeroLeOne
      (hR i).1).mono (le_mul_of_one_le_left (hH i) hN), fun x => ?_⟩, fun x => ?_⟩
  · rw [cardEqSum_8]
    exact key _ _ (hH i) (hR i).2 x
  · convert key _ _ ha hx x using 2
    simp only [cardEqSum_8, mul_sum]
    rw [sum_comm]
    push_cast [SignType.intCast_cast]
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sub, mul_sub, mul_sum]
    ring_nf

theorem CardAccCondition.intermediateFieldGt {X' : V → Type} [∀ v, Fintype (X' v)] {S' : (∀ v, X' v) → ℚ}
    (h : CardAccCondition θ acc J H S' T) (a : ∀ v, X v → SignType) (g : ∀ v, X v → X' v)
    (hS : ∀ x, S x = (∏ v, (a v (x v) : ℚ)) * S' fun v => g v (x v)) : CardAccCondition θ acc J H S T := by
  obtain ⟨ι, _, R, c, W, hι, hR, hx⟩ := h
  have hp (x : ∀ v, X v) : |∏ v, (a v (x v) : ℝ)| ≤ 1 := prodLeOne_5 _
  refine ⟨ι, _, fun i x => (∏ v, (a v (x v) : ℚ)) * R i fun v => g v (x v), c,
    fun x => (∏ v, (a v (x v) : ℤ)) * W fun v => g v (x v), hι, fun i => ⟨(MaxCondition.intermediateFieldGt
      (fun v y => a v y) g fun x => by simp [SignType.intCast_cast]).leMulOfOneLeRightZeroLeOne (hR i).1,
      fun x => ?_⟩, fun x => ?_⟩
  · push_cast [sIdentity_49]
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hp x) |>.trans ((hR i).2 _)
  · convert mul_le_of_le_one_left (abs_nonneg _) (hp x) |>.trans (hx fun v => g v (x v)) using 1
    rw [hS, ← abs_mul]
    push_cast [SignType.intCast_cast, sIdentity_49]
    simp only [mul_sub, mul_sum]
    ring_nf

end ArithmeticProofFramework
