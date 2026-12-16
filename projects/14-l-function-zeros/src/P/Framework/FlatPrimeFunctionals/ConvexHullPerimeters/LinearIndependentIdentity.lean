module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.PolynomialDistinct
import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.SLePolynomial
import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.NodeGtAdd

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem linearIndependentIdentity (F : Flat) [Nonempty V] {T : FamImpl B Z W V X} (h0 : T ≠ 0) (y : V → EuclideanPlane) (s : ℝ)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (pos : A → EuclideanPlane),
      Function.Surjective node →
      s + (∑ b, sinInProof (reduceOrder node pos b)) * Real.log (Fintype.card W) ≤
        F.val (labelledTensor (T.inrNode node) (Sum.elim y pos)))
    {ε : ℝ} (hε : 0 < ε) : ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧
      (T.finrankEqSubmodule ν).fderivEqMul u θ ≠ 0 ∧ ν * (s - ε) ≤ F.val (labelledTensor ((T.finrankEqSubmodule ν).fderivEqMul u θ) y) := by
  rcases (vleftNonneg y).lt_or_eq with hy | hy
  · obtain ⟨ν, hν, u, θ, hθ, hNeInProof, hle⟩ := polynomialDistinct_2 F h0 hy hε
    exact ⟨ν, hν, u, θ, hθ, hNeInProof, le_trans (by gcongr; exact IsCompactConvexHullConvexHullMinTheory.sLePolynomial F h0 hy h) hle⟩
  inhabit V
  obtain ⟨p, rfl⟩ : ∃ p, y = fun _ => p := ⟨y default, funext fun v => dist_le_zero.1 <|
    (distBound_47 (Set.finite_range y).isBounded ⟨v, rfl⟩ ⟨default, rfl⟩).trans (vleftEqRange y ▸ hy).ge⟩
  have hs := h B id (fun _ => p) Function.surjective_id
  rw [sum_eq_zero fun b _ => by
    rw [reduceOrder, (show {a | id a = b}.Nonempty from ⟨b, rfl⟩).image_const, valueEqZero_55],
    zero_mul, add_zero, F.const _ _ fun u v => by cases u <;> cases v <;> rfl] at hs
  obtain ⟨u, θ, hθ, hNeInProof⟩ := IsCompactConvexHullConvexHullMinTheory.valueNeZero_165 (PosIsBoundedTheory.valueNeZero_8 h0 1)
  refine ⟨1, one_pos, u, θ, hθ, hNeInProof, ?_⟩
  rw [F.const _ _ fun _ _ => rfl, Nat.cast_one, one_mul]
  linarith

end ArithmeticProofFramework.FlatRealization
