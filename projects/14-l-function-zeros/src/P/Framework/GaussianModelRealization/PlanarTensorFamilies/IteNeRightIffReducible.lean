module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.IsLeftSumBool

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.BlankFlatTheory.subringInProof_5
variable {H : PostCarrier_2} {K K' : Type} [Fintype K] [Fintype K']

open Classical in
@[reducible] def symDistinct (K : Type) [Fintype K] (P : subringInProof_5 H K') : subringInProof_5 H K where
  O := P.O
  Z := (P.Z × K') × K
  T a b k x := if b.2 = k then P.T a b.1.1 b.1.2 x else 0
  w := P.w

@[reducible] def intermediateFieldGt (Y : subringInProof_5 H K) {ι : Type} [Fintype ι] (J : ι → Y.O) : subringInProof_5 H K where
  O := ι
  Z := Y.Z
  T i := Y.T (J i)
  w i := Y.w (J i)

theorem symDistinct_2 (P P' : subringInProof_5 H K') : ((P ⊞ P').symDistinct K).MeasureSubgroupEquivCondition (P.symDistinct K ⊞ P'.symDistinct K) := by
  refine .iteMulIteNeRightIff id (fun ((b, k), k') => b.map (fun z => ((z, k), k')) fun z => ((z, k), k'))
    (fun a b => ?_) fun _ => le_rfl
  rcases a with a | a <;> rcases b with ⟨⟨b | b, _⟩, _⟩ <;> funext k x <;> simp [subringInProof_5.add]

variable (Y : subringInProof_5 H K) {ι : Type} [Fintype ι] (J : ι → Y.O)

@[reducible] def triImpl : subringInProof_5 H K where
  O := Y.O ⊕ ι
  Z := Y.Z ⊕ (Y.Z × K) × K
  T | .inl a, .inl b => Y.T a b
    | .inl a, .inr b => (Y.symDistinct K).T a b
    | .inr _, .inl _ => 0
    | .inr i, .inr b => ((Y.intermediateFieldGt J).symDistinct K).T i b
  w := Sum.elim Y.w (Y.intermediateFieldGt J).w

theorem triSymDistinct : (triImpl Y J).MeasureSubgroupEquivCondition (Y.symDistinct K ⊞ Y.intermediateFieldGt J) := by
  classical
  refine ⟨Sum.elim (fun a a' => if a' = .inl a then 1 else 0)
      fun i a' => (if a' = .inl (J i) then 1 else 0) - if a' = .inr i then 1 else 0,
    Sum.elim (fun b => Sum.elim (fun c => if c.1.1 = b ∧ c.1.2 = c.2 then 1 else 0)
      fun b' => if b' = b then 1 else 0) fun c => Sum.elim (fun c' => if c' = c then 1 else 0) 0,
    fun a b k x => ?_, fun a a' h => ?_⟩
  · simp only [Fintype.sum_sum_type, mul_assoc, ← mul_sum]
    rcases a with a | i <;> rcases b with b | c <;> simp [triImpl, subringInProof_5.add] <;>
      first
      | rw [sum_eq_single c (fun b _ hb => by simp [hb]) (by simp)]; simp
      | rw [sum_eq_single ((b, k), k) (fun ⟨⟨_, _⟩, _⟩ _ _ => by grind) (by simp)]; simp
  · rcases a with a | i <;> rcases a' with a' | a' <;> simp_all [triImpl, subringInProof_5.add]

variable {F : Flat} {h s G : ℝ}

theorem symDistinctTri (hG : 0 < G) : Le F h s G 1 (Y ⊞ (Y.intermediateFieldGt J).symDistinct K) (triImpl Y J) := fun Z => by
  rw [one_mul]
  refine (addBound_166 F (triImpl Y J ⊞ Z) (Sum.elim (Sum.elim 1 0) 1) (Sum.elim (Sum.elim 0 1) 0) 1
      (fun a b k x hx => ?_) hG).trans'
    (MeasureSubgroupEquivCondition.sumLeCard F (.iteMulIteNeRightIff id id (fun a b => ?_) fun _ => le_rfl) hG) <;>
    rcases a with (a | a) | a <;> rcases b with (b | b) | b <;> (try funext k x) <;>
    simp_all [triImpl, subringInProof_5.add]

theorem valuationBound_3 (hG : 0 < G) : Le F h s G 1 (Y ⊞ (Y.intermediateFieldGt J).symDistinct K) (Y.symDistinct K ⊞ Y.intermediateFieldGt J) :=
  (symDistinctTri Y J hG).mulOneInProof_2 (triSymDistinct Y J) zero_le_one hG

end ArithmeticProofFramework.FlatRealization.BlankFlatTheory.subringInProof_5
