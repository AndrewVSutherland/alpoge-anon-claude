module

public import P.Framework.TensorValuations.LabelSpaceGeometry.FlatAndLiouvilleCertificate
import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.MulLeRange
import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.SinTwoPiPos

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace Flat
open FlatRealization FlatRealization.SinCosTheory ForAllDataTranscendentalCondition.StarCondition Real
variable {V : Type} [Fintype V] [Nonempty V]

omit [Nonempty V] in
private theorem vleftEqRange_4 (y : V → EuclideanPlane) : Vleft y = sinInProof (Set.range y) := by
  simp [Vleft, sinInProof, rangeEqCos]

theorem vleftIdentity_6 (y : V → EuclideanPlane) : Vleft (fun v => -y v) = Vleft y := by
  have h θ : valueEqZero_7 (Set.range fun v => -y v) θ = valueEqZero_7 (Set.range y) (θ + π) := by
    simp [rangeEqCos, cos_add_pi, sin_add_pi]
  rw [vleftEqRange_4, vleftEqRange_4, sinInProof, sinInProof]
  simp_rw [h]
  rw [intervalIntegral.integral_comp_add_right (valueEqZero_7 (Set.range y)), zero_add, add_comm (2 * π),
    (periodicInProof _).intervalIntegral_add_eq π 0, zero_add]

private noncomputable def maximalIdealIdentity (y : V → EuclideanPlane) (δ : ℝ) (q : V × Bool × Bool) : EuclideanPlane :=
  y q.1 + !₂[if q.2.1 then δ else -δ, if q.2.2 then δ else -δ]

omit [Nonempty V] in
private theorem addLeRange_2 (y : V → EuclideanPlane) {δ : ℝ} (hδ : 0 ≤ δ) (v : V) (θ : ℝ) :
    cosSin θ (y v) + δ ≤ valueEqZero_7 (Set.range (maximalIdealIdentity y δ)) θ := by
  have key (x : ℝ) : (if decide (0 ≤ x) then δ else -δ) * x = δ * |x| := by
    by_cases h : 0 ≤ x
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (not_le.mp h)]
  have h1 : 1 ≤ |cos θ| + |sin θ| := by
    nlinarith [sq_abs (cos θ), sq_abs (sin θ), sin_sq_add_cos_sq θ, abs_nonneg (cos θ),
      abs_nonneg (sin θ)]
  have := cosSinLeRange (maximalIdealIdentity y δ) (v, decide (0 ≤ cos θ), decide (0 ≤ sin θ)) θ
  simp only [maximalIdealIdentity, cosSinIdentity_3, cosSinEqCos, key] at this
  nlinarith

private theorem rangeBound_33 (y : V → EuclideanPlane) {δ : ℝ} (hδ : 0 ≤ δ) :
    sinInProof (Set.range (maximalIdealIdentity y δ)) ≤ sinInProof (Set.range y) + π * (2 * δ) := by
  refine addBound_65 (isBoundedRange _) (isBoundedRange y) 0 (2 * δ) fun θ => ?_
  have hb (b : Bool) (x : ℝ) (hx : |x| ≤ 1) : (if b then δ else -δ) * x ≤ δ := by
    cases b <;> simp <;> nlinarith [(abs_le.mp hx).1, (abs_le.mp hx).2]
  refine rangeLeC fun q => ?_
  simp only [maximalIdealIdentity, cosSinIdentity_3, cosSinEqCos, cosSinEqZero]
  linarith [cosSinLeRange y q.1 θ, hb q.2.1 _ (abs_cos_le_one θ), hb q.2.2 _ (abs_sin_le_one θ)]

theorem rangeLeVleft (y : V → EuclideanPlane) {ε : ℝ} (hε : 0 < ε) : ∃ (n : ℕ) (v : ℕ → EuclideanPlane),
    Set.range y ⊆ convexHull ℝ (v '' Set.Iic n) ∧
    ∑ i ∈ range n, dist (v i) (v (i + 1)) + dist (v n) (v 0) ≤ 2 * (Vleft y + ε) := by
  have hδ : 0 ≤ ε / (2 * π) := by positivity
  obtain ⟨n, p, hpn, hvar, valuationAlgebraMap_5⟩ :=
    rangeIdentity_55 (maximalIdealIdentity y (ε / (2 * π))) (by positivity : 0 < ε / (2 * π))
  refine ⟨n, p, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine pMemConvexHull ((Set.finite_Iic n).image p) fun θ => ?_
    obtain ⟨i, hi, h⟩ := valuationAlgebraMap_5 θ
    exact ⟨p i, ⟨i, hi, rfl⟩, by linarith [addLeRange_2 y hδ v θ]⟩
  · have hs : ∑ i ∈ range n, dist (p i) (p (i + 1)) = ∑ i ∈ range n, ‖p (i + 1) - p i‖ :=
      sum_congr rfl fun i _ => by rw [dist_comm, dist_eq_norm]
    have e : π * (2 * (ε / (2 * π))) = ε := by field_simp
    rw [hpn, dist_self, add_zero, vleftEqRange_4, hs]
    linarith [rangeBound_33 y hδ, rangeLeMul_4 (isBoundedRange _) hvar]

private theorem rangeEqMidpoint (y : V → EuclideanPlane) (θ : ℝ) : ∃ q : V × V,
    valueEqZero_7 (Set.range y) θ + valueEqZero_7 (Set.range y) (θ + π) =
      2 * cosSin θ (midpoint ℝ (y q.1) (-y q.2)) := by
  obtain ⟨P, hP, -⟩ := atTopIdentity y
  obtain ⟨⟨u, hu⟩, -⟩ := hP θ
  obtain ⟨⟨w, hw⟩, -⟩ := hP (θ + π)
  refine ⟨(u, w), ?_⟩
  rw [(hP θ).posEqCosSin, (hP (θ + π)).posEqCosSin, ← hu, ← hw, cosSinIdentity_2]
  simp [cosSin, midpoint_eq_smul_add]
  ring

omit [Fintype V] [Nonempty V] in
private theorem sumBound_109 {n : ℕ} (e : Fin n → EuclideanPlane) (b : Fin n → Bool) (θ : ℝ) :
    4 * cosSin θ (-(∑ i, (1 / 4 : ℝ) • e i) + ∑ i, (if b i then (1 / 2 : ℝ) • e i else 0)) ≤
      ∑ i, |cosSin θ (e i)| := by
  let L : EuclideanPlane →+ ℝ := AddMonoidHom.mk' (cosSin θ) (cosSinIdentity_3 θ)
  have hL (p : EuclideanPlane) : cosSin θ p = L p := rfl
  have h (i : Fin n) : 4 * cosSin θ (if b i then (1 / 2 : ℝ) • e i else 0) -
      4 * cosSin θ ((1 / 4 : ℝ) • e i) ≤ |cosSin θ (e i)| := by
    split_ifs <;> simp only [cosSinIdentity_4, cosSinEqZero] <;>
      linarith [le_abs_self (cosSin θ (e i)), neg_le_abs (cosSin θ (e i))]
  refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => h i)
  simp only [hL, map_add, map_neg, map_sum]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum]
  ring

theorem convexHullLeSum (y : V → EuclideanPlane) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (c : EuclideanPlane) (s : Fin n → EuclideanPlane),
    (∀ b : Fin n → Bool, c + ∑ i, (if b i then s i else 0) ∈
      convexHull ℝ (Set.range fun p : V × V => midpoint ℝ (y p.1) (-y p.2))) ∧
      Vleft y - ε ≤ ∑ i, ‖s i‖ := by
  obtain ⟨n, p, hpn, hvar, valuationAlgebraMap_5⟩ := rangeIdentity_55 y (by positivity : 0 < ε / π)
  set e : Fin n → EuclideanPlane := fun i => p (i + 1) - p i
  have hsum (f : EuclideanPlane → ℝ) : ∑ i, f (e i) = ∑ i ∈ range n, f (p (i + 1) - p i) :=
    Fin.sum_univ_eq_sum_range (fun i => f (p (i + 1) - p i)) n
  refine ⟨n, -(∑ i, (1 / 4 : ℝ) • e i), fun i => (1 / 2 : ℝ) • e i, fun b => ?_, ?_⟩
  · refine pMemConvexHull (Set.finite_range _) fun θ => ?_
    obtain ⟨q, hq⟩ := rangeEqMidpoint y θ
    refine ⟨_, ⟨q, rfl⟩, ?_⟩
    have := sumBound_109 e b θ
    rw [hsum fun x => |cosSin θ x|] at this
    linarith [hvar θ]
  · have hw (φ : ℝ) : 2 * (valueEqZero_7 (Set.range y) φ + valueEqZero_7 (Set.range y) (φ + π)) ≤
        ∑ i ∈ range n, |cosSin φ (p (i + 1) - p i)| + 4 * (ε / π) := by
      obtain ⟨i, hi, h1⟩ := valuationAlgebraMap_5 φ
      obtain ⟨j, hj, h2⟩ := valuationAlgebraMap_5 (φ + π)
      have := mulLeRange (fun k => cosSin φ (p k)) (congrArg (cosSin φ) hpn) hi hj
      simp only [← cosSinIdentity, cosSinIdentity_2] at this h2
      linarith [le_abs_self (cosSin φ (p i - p j)), cosSinIdentity φ (p i) (p j)]
    have e2 : π * (4 * (ε / π)) / 2 = 2 * ε := by field_simp; ring
    simp only [norm_smul, ← mul_sum, hsum (‖·‖), vleftEqRange_4]
    norm_num
    linarith [mulLeRange_2 (isBoundedRange y) hw]

end Flat

end ArithmeticProofFramework
