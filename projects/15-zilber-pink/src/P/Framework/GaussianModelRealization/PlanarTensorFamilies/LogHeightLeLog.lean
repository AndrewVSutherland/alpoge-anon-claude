module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.ResidualByPow

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsPretransitiveSegmentTheory
variable {V X I P : Type} [Fintype V] [DecidableEq V] [Fintype X] [Fintype I] [DecidableEq I]
variable (T : (V → X) → ℚ) (u : V) (c : X → I)

section getDNone
variable (F : TensorValuation P) (y : V → P) (q p : P)

theorem polynomialBound_9 :
    F.val (labelledTensor T y) ≤ F.val (labelledTensor (sMul T u c) (elimInProof_20 (y u) y)) := by
  have e : elimInProof_20 (y u) y = y ∘ fun o => o.getD u := by funext o; cases o <;> rfl
  rw [e]
  exact F.valueNonnegNeIffLe _ T _ (fun _ _ => 1) (fun _ x => (x, c x)) (fun z => by simp [sMul]) y

theorem starIdentityIdentity :
    F.val (labelledTensor (starIdentity T u c) (elimInProof_27 q p y)) ≤ F.val (labelledTensor (starIdentity T u c) (elimInProof_27 p q y)) := by
  have e :
      elimInProof_27 p q y = elimInProof_27 q p y ∘ fun o => o.elim (some none) (·.elim none (some ∘ some)) := by
    funext o; rcases o with _ | _ | v <;> rfl
  rw [e]
  exact F.valueNonnegNeIffLe _ _ _ (fun _ _ => 1) (fun _ x => x) (fun z => by
    simp only [starIdentity, prod_const_one, one_mul]; exact if_congr and_comm rfl rfl) _

theorem polynomialBound_23 :
    F.val (labelledTensor (starIdentity T u c) (elimInProof_27 (y u) p y)) ≤ F.val (labelledTensor (sMul T u c) (elimInProof_20 p y)) := by
  have e : elimInProof_27 (y u) p y = elimInProof_20 p y ∘ fun o => o.elim (some u) id := by
    funext o; rcases o with _ | _ | v <;> rfl
  rw [e, ← F.push']
  refine F.valueNonnegNeIffLe id _ _ (fun o w => if o = some u ∧ c (w (some (some u))).1 ≠ (w none).2
    then 0 else 1) (fun o w => w (some o)) (fun w => ?_) _
  rw [Fintype.prod_eq_single (some u) (fun o h => by simp [h])]
  simp only [push, starIdentity, sMul, id]
  split_ifs <;> simp_all

theorem polynomialBound_28 :
    F.val (labelledTensor (starIdentity T u c) (elimInProof_27 p p y)) ≤ F.val (labelledTensor (sMul T u c) (elimInProof_20 p y)) := by
  have e : elimInProof_27 p p y = elimInProof_20 p y ∘ fun o => o.elim none id := by
    funext o; rcases o with _ | _ | v <;> rfl
  rw [e, ← F.push']
  refine F.valueNonnegNeIffLe id _ _ (fun o w => if o = none ∧ (w (some none)).2 ≠ (w none).2
    then 0 else 1) (fun o w => w (some o)) (fun w => ?_) _
  rw [Fintype.prod_eq_single none (fun o h => by simp [h])]
  simp only [push, starIdentity, sMul, id]
  split_ifs <;> simp_all
end getDNone

variable (F : Flat)

theorem convexOnGtPolynomial {W : Type} {Y : Option W → Type} [Fintype W] [DecidableEq W]
    [∀ o, Fintype (Y o)] (S : (∀ o, Y o) → ℚ) (y : W → EuclideanPlane) :
    ConvexOn ℝ Set.univ fun q => F.val (labelledTensor S (elimInProof_20 q y)) := by
  refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
  have e : elimInProof_20 (s • a + t • b) y = s • elimInProof_20 a y + t • elimInProof_20 b y := by
    funext o; cases o <;> simp [Convex.combo_self hst]
  simpa only [e] using (F.polynomialGt S).2 trivial trivial hs ht hst

theorem logHeightLeLog {y : V → EuclideanPlane} {a b : EuclideanPlane} (ha : a ∈ segment ℝ (y u) b) :
    F.val (labelledTensor (starIdentity T u c) (elimInProof_27 a b y)) ≤ F.val (labelledTensor (sMul T u c) (elimInProof_20 b y)) :=
  ((convexOnGtPolynomial F (starIdentity T u c) (elimInProof_20 b y)).le_on_segment trivial trivial ha).trans
    (max_le (polynomialBound_23 T u c F.toTensorValuation y b) (polynomialBound_28 T u c F.toTensorValuation y b))

end ArithmeticProofFramework.FlatRealization.IsPretransitiveSegmentTheory
