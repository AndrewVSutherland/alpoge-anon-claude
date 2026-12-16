module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.NodeConvexHull
import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.NodeGtAdd

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IsCompactConvexHullConvexHullMinTheory
variable {B Z W V : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] (F : Flat) {T : FamImpl B Z W V X} {y : V → EuclideanPlane}
  (h0 : T ≠ 0) (hy : 0 < Flat.Vleft y) {D : NodePosSigmaData B} {ε γ₀ : ℝ} (hD : D.ValuationCondition ε γ₀)
include h0 hy hD

theorem nodeGt (hR : ∀ b, D.valuationIdentity_11 b ⊆ zModGtAdd y) (N n : ℕ) :
    NodePolynomialCondition F.toTensorValuation ((T.finrankEqSubmodule N).kroneckerMapEqTrace (T.finrankEqSubmodule n)) y D.node D.pos
      ((N + n) * polynomialInProof_2 F T y fun b => convexHull ℝ (D.valuationIdentity_11 b)) fun b => sinInProof (D.valuationIdentity_11 b) := by
  have hB : IsCompactConvexCondition (zModGtAdd y) fun b => convexHull ℝ (D.valuationIdentity_11 b) := fun b =>
    ⟨(isLeftIdentity hD b).convexHull, (toFiniteImage D b).isCompact_convexHull (𝕜 := ℝ),
      convex_convexHull ℝ _,
      convexHull_min (hR b) (convex_convexHull ℝ _)⟩
  obtain ⟨ψ, hψ, hvImpl⟩ := existsMatrixIsUnit F h0 hy hB
  have hN := PosIsBoundedTheory.valueNeZero_8 h0 N
  have hn := PosIsBoundedTheory.valueNeZero_8 h0 n
  have := IntegralIdentityLogCondition.subtypeGt F hy hψ (valueNeZero_9 hN hn) (subsetConvexHull y) D.node
    (fun a => ⟨D.pos a, hR _ ⟨a, rfl, rfl⟩⟩) fun a => subset_convexHull ℝ _ ⟨a, rfl, rfl⟩
  simp only [ψ.mul _ hN hn, ψ.pow, hvImpl, ← add_mul, convexHullIdentity (toFiniteImage D _).isBounded] at this
  exact this

theorem polynomialBound_49 (hγ : 0 < γ₀) {K : B → Set EuclideanPlane} (hK : IsCompactConvexCondition (zModGtAdd y) K)
    (algebraMapInProof_152 : ∀ b, D.valuationIdentity_11 b ⊆ K b)
    {δ θ κ : ℝ} (hδ : 0 ≤ δ) (hκ : 0 ≤ κ) (sinInProof_6 : κ * ∑ b, sinInProof (K b) ≤ θ)
    (hθ : ∀ K' : B → Set EuclideanPlane, IsCompactConvexCondition (zModGtAdd y) K' → (∀ b, K' b ⊆ K b) →
      δ ≤ ∑ b, (sinInProof (K b) - sinInProof (K' b)) →
      polynomialInProof_2 F T y K + θ ≤ polynomialInProof_2 F T y K') (t : D.J → ℝ) (ht : ∀ j, t j ∈ Set.Icc (0 : ℝ) 1) :
    polynomialInProof_2 F T y K - κ * δ + κ * ∑ b, (sinInProof (D.valuationIdentity_11 b) - sinInProof (D.posNode t b)) ≤
      polynomialInProof_2 F T y fun b => convexHull ℝ (D.posNode t b) := by
  obtain ⟨hK', hsub⟩ := convexHullInclusion hK (posNode_3 D t) (posNode_4 hD hγ t) fun b =>
    (posNodeSubsetConvexHull hD ht b).trans (convexHull_min (algebraMapInProof_152 b) (hK b).2.2.1)
  have hd : ∑ b, (sinInProof (D.valuationIdentity_11 b) - sinInProof (D.posNode t b)) ≤
      ∑ b, (sinInProof (K b) - sinInProof (convexHull ℝ (D.posNode t b))) :=
    sum_le_sum fun b _ => by
      rw [convexHullIdentity (posNode_3 D t b).isBounded]
      linarith [eqEmptyOrNonemptyValueNonnegLe (algebraMapInProof_152 b) (hK b).2.1.isBounded]
  by_cases h : δ ≤ ∑ b, (sinInProof (K b) - sinInProof (convexHull ℝ (D.posNode t b)))
  · have h1 : ∑ b, (sinInProof (K b) - sinInProof (convexHull ℝ (D.posNode t b))) ≤ ∑ b, sinInProof (K b) :=
      sum_le_sum fun b _ => by linarith [valueNonneg_37 (hK' b).2.1.isBounded]
    linarith [hθ _ hK' hsub h, mul_le_mul_of_nonneg_left (hd.trans h1) hκ, mul_nonneg hκ hδ]
  · linarith [polynomialBound_12 F h0 hy hK' hK hsub,
      mul_le_mul_of_nonneg_left (hd.trans (not_le.1 h).le) hκ]

theorem addLePolynomial [Nonempty V] (hγ : 0 < γ₀) (hR : ∀ b, D.valuationIdentity_11 b ⊆ zModGtAdd y)
    {s κ e₀ : ℝ} {q : ℕ}
    (hq : 0 < q) (hκ : 0 ≤ κ) (flatVleft_3 : Flat.Vleft y * Real.log (Fintype.card Z) ≤ κ * q * γ₀)
    (hs : s + (∑ b, sinInProof (D.valuationIdentity_11 b)) * Real.log (Fintype.card W) ≤
      F.val (labelledTensor (T.inrNode D.node) (Sum.elim y D.pos)))
    (he : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      e₀ + κ * ∑ b, (sinInProof (D.valuationIdentity_11 b) - sinInProof (D.posNode t b)) ≤
        polynomialInProof_2 F T y fun b => convexHull ℝ (D.posNode t b))
    {ε' : ℝ} (hε' : 0 < ε') :
    s + q * (e₀ - ε') ≤ (q + 1) * (polynomialInProof_2 F T y fun b => convexHull ℝ (D.valuationIdentity_11 b)) +
      (1 + Fintype.card B) * ε * Real.log (Fintype.card Z) := by
  have hc : ∀ (Y : Type) [Fintype Y] (k : ℕ), Real.log (Fintype.card (Fin k → Y)) =
      k * Real.log (Fintype.card Y) := fun Y _ k => by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  obtain ⟨r, hr⟩ := exists_nat_gt (2 * (Fintype.card D.C * (Flat.Vleft y * Real.log 2)) / (q * ε'))
  have hr0 : (0 : ℝ) < r := lt_of_le_of_lt (by positivity) hr
  obtain ⟨N, hN, ⟨m, rfl⟩, t, hact, hslImpl, hvalImpl⟩ :=
    polynomialDistinct_6 F h0 hy hD hγ hR hκ he (half_pos hε') (q * r)
      (Nat.mul_pos hq (Nat.cast_pos.1 hr0))
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero (by rintro rfl; simp at hN)
  have hDistEqHcover := polynomialLeLog F hD (T.finrankEqSubmodule (q * r * m)) (T.finrankEqSubmodule (r * m)) (PosIsBoundedTheory.valueNeZero_8 h0 _) y
    (flatBound_2 hD hR) t hact (nodeGt F h0 hy hD hR _ _) fun i => by
      have := mul_le_mul_of_nonneg_left (flatVleft_3.trans (mul_le_mul_of_nonneg_left (hD.hLe_35 i)
        (by positivity))) (by positivity : (0 : ℝ) ≤ r * m)
      have := hslImpl i
      rw [hc]
      push_cast at *
      linarith
  have := polynomialBound_22 F T D.node (r * m) (Sum.elim y D.pos)
  have := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ r * m)
  have := (div_lt_iff₀ (by positivity : (0 : ℝ) < q * ε')).1 hr
  have := mul_le_mul_of_nonneg_right hm (by positivity : (0 : ℝ) ≤ r * (q * ε'))
  rw [hc, hc] at hDistEqHcover
  push_cast at *
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < r * m)
  linarith

omit hD in
theorem sLePolynomial [Nonempty V] {s : ℝ}
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (pos : A → EuclideanPlane),
      Function.Surjective node →
      s + (∑ b, sinInProof (reduceOrder node pos b)) * Real.log (Fintype.card W) ≤
        F.val (labelledTensor (T.inrNode node) (Sum.elim y pos))) : s ≤ polynomialInProof_2 F T y fun _ => zModGtAdd y := by
  obtain ⟨K, hK, hzeroZMOD, hminImpl⟩ := polynomialBound_18 F h0 hy
  rw [← hzeroZMOD]
  refine le_of_forall_pos_le_add fun e he => ?_
  have hL : 0 ≤ Real.log (Fintype.card Z) := Real.log_natCast_nonneg _
  have hd : 0 < 2 + (1 + Fintype.card B) * Real.log (Fintype.card Z) := by positivity
  set e1 := e / (2 + (1 + Fintype.card B) * Real.log (Fintype.card Z))
  have he1 : 0 < e1 := div_pos he hd
  obtain ⟨g, hg, hcap⟩ := valuationConditionSubsetValuation K (fun b => ⟨(hK b).1, (hK b).2.1, (hK b).2.2.1⟩) he1
  set c := Flat.Vleft y * (1 + Real.log (Fintype.card Z)) / g with h2
  have hc : 0 < c := by positivity
  obtain ⟨θ, hθ, hMulIdentity_20⟩ := hminImpl (e1 / c) (by positivity)
  have hV : 0 ≤ ∑ b, sinInProof (K b) := sum_nonneg fun b _ => valueNonneg_37 (hK b).2.1.isBounded
  obtain ⟨q, hq⟩ := exists_nat_gt (c * (∑ b, sinInProof (K b)) / θ)
  have hq0Impl : (0 : ℝ) < q := lt_of_le_of_lt (by positivity) hq
  obtain ⟨S, hS, errInProof_14⟩ := polynomialBound_21 F h0 hy hK (ε := e1 / (2 * q + 1)) (by positivity)
  obtain ⟨D, hD, numInProof_5⟩ := hcap S fun b => (hS b).2
  have hR : ∀ b, D.valuationIdentity_11 b ⊆ K b := fun b => (numInProof_5 b).2
  have hP := polynomialBound_12 F h0 hy (convexHullInclusion hK (fun b => (S b).finite_toSet)
    (fun b => Finset.coe_nonempty.2 (hS b).1) fun b => (hS b).2).1
    (convexHullInclusion hK (toFiniteImage D) (isLeftIdentity hD) hR).1 fun b => convexHull_mono (numInProof_5 b).1
  have := addLePolynomial F h0 hy hD hg (fun b => (hR b).trans (hK b).2.2.2) (Nat.cast_pos.1 hq0Impl)
    (κ := c / q) (by positivity)
    (by rw [div_mul_cancel₀ _ hq0Impl.ne', h2, div_mul_cancel₀ _ hg.ne']; nlinarith)
    (h D.A D.node D.pos hD.gEqInl) (polynomialBound_49 F h0 hy hD hg hK hR (by positivity) (by positivity)
      (by rw [div_mul_eq_mul_div, div_le_iff₀ hq0Impl]; linarith [(div_lt_iff₀ hθ).1 hq]) hMulIdentity_20)
    (ε' := e1 / (2 * q + 1)) (by positivity)
  have : (q : ℝ) * (c / q * (e1 / c)) = e1 := by field_simp
  have : (2 * q + 1) * (e1 / (2 * q + 1)) = e1 := by field_simp
  have : e1 * (2 + (1 + Fintype.card B) * Real.log (Fintype.card Z)) = e := div_mul_cancel₀ _ hd.ne'
  nlinarith [mul_le_mul_of_nonneg_left (hP.trans errInProof_14) (by positivity : (0 : ℝ) ≤ q + 1)]

end ArithmeticProofFramework.FlatRealization.IsCompactConvexHullConvexHullMinTheory
