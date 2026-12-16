module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ResidualByPow

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsPretransitiveSegmentTheory
variable {V X I J P G : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Group G] [MulAction G I]

theorem sumGtGt {W Y M : Type} [Fintype W] [DecidableEq W] [Fintype Y] [Fintype M] [DecidableEq M]
    (S : (W → Y) → ℚ) (j : (W → Y) → M) (q : W) :
    IsRationalTensorRestriction S fun z : W → Y × M =>
      if j (fun v => (z v).1) = (z q).2 then S fun v => (z v).1 else 0 := by
  have h := IsRationalTensorRestriction.sumGt_2 (X := fun _ : W => Y) q (fun _ (_ : M) => (1 : ℚ))
    fun m x => if j x = m then S x else 0
  simp only [one_mul, sum_ite_eq, mem_univ, ite_true] at h
  exact h

theorem univErase_11 {W M : Type} [Fintype W] [DecidableEq W] [DecidableEq M] {p u : W} (hu : u ≠ p)
    (z : W → M) :
    equalityTensor (univ.erase p) z = if ∀ a, a ≠ p → z a = z u then 1 else 0 := by
  simp only [equalityTensor, mem_erase, mem_univ, and_true]
  congr 1
  exact propext ⟨fun h a ha => h a ha u hu, fun h a ha b hb => (h a ha).trans (h b hb).symm⟩

variable (F : TensorValuation P) (w : J → G) (T : (V → X) → ℚ) (u : V) (c : X → I) (y : V → P) (q p : P)

theorem polynomialStarIdentity (o : Option (Option V)) {b : P}
    (h : (Set.range fun v : (univ.erase o : Finset _) => elimInProof_27 q p y v) = Set.range (elimInProof_20 b y)) :
    F.val (labelledTensor (tensorKroneckerProduct (starIdentity T u c) (equalityTensor (A := J) (univ.erase o))) (elimInProof_27 q p y)) ≤
      F.val (labelledTensor (starIdentity T u c) (elimInProof_27 q p y)) + F.g (elimInProof_20 b y) * Real.log (Fintype.card J) := by
  exact (F.mulLeMax _ _ _).trans (by rw [F.logCard_2, F.leAntisymmLogEq h])

theorem polynomialBound_7 :
    F.val (labelledTensor (residualByPow w T u c) (elimInProof_27 q p y)) ≤
      F.val (labelledTensor (starIdentity T u c) (elimInProof_27 q p y)) + F.g (elimInProof_20 q y) * Real.log (Fintype.card J) := by
  refine le_trans (F.finrankBound (sumGtGt _ (fun z => (z (some (some u))).2) none) _) <| le_trans
    (F.finrankBound (IsRationalTensorRestriction.sub' (fun a z => a.elim ((z.1.1.1, (w z.2)⁻¹ • z.1.1.2), z.2) fun _ => z.1) ?_) _)
    (polynomialStarIdentity F T u c y q p (some none) ?_)
  · intro z
    simp only [residualByPow, starIdentity, tensorKroneckerProduct, univErase_11 (u := some (some u)) (p := some none) (by simp),
      Option.forall, Option.elim, eq_inv_smul_iff, mul_ite, mul_one, mul_zero, ← ite_and]
    congr 1
    grind
  · ext; simp [Option.exists]

theorem polynomialBound_19 (hG : MatrixAlgCondition G T u c) :
    F.val (labelledTensor (residualByPow w T u c) (elimInProof_27 q p y)) ≤
      F.val (labelledTensor (starIdentity T u c) (elimInProof_27 q p y)) + F.g (elimInProof_20 p y) * Real.log (Fintype.card J) := by
  choose r hr hc using hG
  refine le_trans (F.finrankBound (sumGtGt _ (fun z => (z (some (some u))).2) (some none)) _) <| le_trans
    (F.finrankBound (IsRationalTensorRestriction.sub' (fun a z => a.elim z.1 fun b => b.elim ((z.1.1.1, w z.2 • z.1.1.2), z.2)
      fun v => ((r (w z.1.2) v z.1.1.1, z.1.1.2), z.1.2)) ?_) _)
    (polynomialStarIdentity F T u c y q p none ?_)
  · intro z
    simp only [residualByPow, starIdentity, tensorKroneckerProduct, univErase_11 (u := some (some u)) (p := none) (by simp),
      Option.forall, Option.elim, hc, mul_ite, mul_one, mul_zero, ← ite_and]
    split_ifs with h1 h2 h2
    · exact (hr (w (z (some (some u))).1.2) _).symm.trans
        (congrArg T (funext fun v => by rw [h1.2.1 v]))
    all_goals grind [smul_left_cancel_iff]
  · ext; simp [Option.exists]

end ArithmeticProofFramework.FlatRealization.IsPretransitiveSegmentTheory
