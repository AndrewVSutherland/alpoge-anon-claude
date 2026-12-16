module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.Polynomial
public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.PolynomialLeLog
import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.ElimPos
import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.NodeGtAdd

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem polynomialDistinct_6 (F : Flat) {T : FamImpl B Z W V X} {y : V → EuclideanPlane} (h0 : T ≠ 0)
    (hy : 0 < Flat.Vleft y) {D : NodePosSigmaData B} {ε γ₀ : ℝ} (hD : D.ValuationCondition ε γ₀) (hγ : 0 < γ₀)
    (hR : ∀ b, D.valuationIdentity_11 b ⊆ zModGtAdd y) {κ e₀ : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      e₀ + κ * ∑ b, (sinInProof (D.valuationIdentity_11 b) - sinInProof (D.posNode t b)) ≤
        polynomialInProof_2 F T y fun b => convexHull ℝ (D.posNode t b))
    {ε' : ℝ} (hε' : 0 < ε') (q : ℕ) (hq : 0 < q) :
    ∃ N > 0, q ∣ N ∧ ∃ t : SignTypeValCondition D (Fin N → Z) (Fin N → W), t.recInProof (T.finrankEqSubmodule N) ≠ 0 ∧
      (∀ i, κ * N * D.filterAffineMap i ≤ t.evalNeTop i) ∧
      ∑ b, t.sumSmallGt b + N * (e₀ - ε') ≤
        F.val (labelledTensor (t.recInProof (T.finrankEqSubmodule N)) (D.elimPos_2 y)) := by
  obtain ⟨n, hn, t, hact, hslImpl, hvalImpl⟩ := UnusedSectionVarsConvexHullTheory.polynomialDistinct_3 F (T := T.finrankEqSubmodule q)
    (PosIsBoundedTheory.valueNeZero_8 h0 q) hy hD hγ hR (κ := q * κ) (e₀ := q * e₀)
    (mul_nonneg q.cast_nonneg hκ) (fun t ψ hA => by
      rw [ψ.pow]
      simp only [UnusedSectionVarsConvexHullTheory.posNode_2]
      linarith [mul_le_mul_of_nonneg_left
        ((h (fun j => t j) fun j => (t j).2).trans (polynomialBound_20 F hA)) q.cast_nonneg])
    (mul_pos (Nat.cast_pos.2 hq) hε')
  obtain ⟨t', hInrIdentity_5, hUnpairPairIdentity, hres⟩ := UnusedSectionVarsConvexHullTheory.existsInlInr t
    ((Equiv.curry _ _ Z).symm.trans (finProdFinEquiv.arrowCongr (.refl Z)))
    (fun w k => w (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    (fun _ x k => x (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    fun z w x => UnusedSectionVarsConvexHullTheory.equivIdentity_7 T n q z w x
  refine ⟨n * q, Nat.mul_pos hn hq, dvd_mul_left q n, t', IsRationalTensorRestriction.lamNeZero hres hact,
    fun i => by rw [hUnpairPairIdentity]; push_cast; linarith [hslImpl i], ?_⟩
  simp only [hInrIdentity_5]
  push_cast
  linarith [F.toTensorValuation.finrankBound hres (D.elimPos_2 y)]

end ArithmeticProofFramework.FlatRealization
