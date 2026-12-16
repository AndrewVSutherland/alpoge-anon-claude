module

public import P.FlatIntegralEstimates.TelescopingBounds.FoundationsLemmas
public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.Range
import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.RangeLeMul

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open Flat (Vleft)
open SinCosTheory hiding continuousInProof_3
variable {V V' : Type} [Fintype V] [Fintype V']

theorem vleftEqRange (y : V → EuclideanPlane) : Vleft y = sinInProof (Set.range y) := by
  simp only [Flat.Vleft, sinInProof, rangeEqCos]

section sets
variable {K K' : Set EuclideanPlane}

theorem continuousInProof_3 (hK : Bornology.IsBounded K) : Continuous (valueEqZero_7 K) :=
  SinCosTheory.continuousInProof_3 hK

theorem valueEqZero_55 (p : EuclideanPlane) : sinInProof {p} = 0 := by
  simp only [sinInProof, cosSinIdentity_5, cosSinEqZero_2, zero_div]

private theorem sinEqZero : sinInProof ∅ = 0 := by simp [sinInProof, emptyIdentity_4]

private theorem addBoundHKLe (h : K ⊆ K') (hNeInProof : K.Nonempty)
    (hK' : Bornology.IsBounded K') : sinInProof K ≤ sinInProof K' := by
  simpa using addBound_65 (hK'.subset h) hK' 0 0 fun θ => by
    simpa [cosSinEqZero] using cBoundHKLe h hNeInProof hK' θ

theorem valueNonneg_37 (hK : Bornology.IsBounded K) : 0 ≤ sinInProof K := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact sinEqZero.ge
  · exact (valueEqZero_55 p).ge.trans (addBoundHKLe (by simpa using hp) ⟨p, rfl⟩ hK)

theorem eqEmptyOrNonemptyValueNonnegLe (h : K ⊆ K') (hK' : Bornology.IsBounded K') : sinInProof K ≤ sinInProof K' := by
  rcases K.eq_empty_or_nonempty with rfl | hNeInProof
  · exact sinEqZero.le.trans (valueNonneg_37 hK')
  · exact addBoundHKLe h hNeInProof hK'

theorem convexHullIdentity (hK : Bornology.IsBounded K) : sinInProof (convexHull ℝ K) = sinInProof K := by
  rw [sinInProof, sinInProof, convexHullIdentity_2 hK]

private theorem rangeEqDist (p q : EuclideanPlane) : sinInProof (Set.range ![p, q]) = dist p q := by
  simp only [sinInProof, rangeEqMax, maxEqDist]; ring

theorem distBound_47 (hK : Bornology.IsBounded K) {p q : EuclideanPlane} (hp : p ∈ K) (hq : q ∈ K) :
    dist p q ≤ sinInProof K := by
  rw [← rangeEqDist]
  exact eqEmptyOrNonemptyValueNonnegLe (Set.range_subset_iff.2 fun i => by fin_cases i <;> simpa) hK

open Pointwise in
theorem addIdentity_94 (hK : Bornology.IsBounded K) (hK' : Bornology.IsBounded K') (h : K.Nonempty)
    (h' : K'.Nonempty) : sinInProof (K + K') = sinInProof K + sinInProof K' := by
  simp only [sinInProof, hasFiniteSupportGt hK hK' h h']
  rw [intervalIntegral.integral_add ((continuousInProof_3 hK).intervalIntegrable _ _)
    ((continuousInProof_3 hK').intervalIntegrable _ _), add_div]

open Pointwise in
theorem mulIdentity_326 (hK : Bornology.IsBounded K) {t : ℝ} (ht : 0 ≤ t) : sinInProof (t • K) = t * sinInProof K := by
  simp only [sinInProof, mulIdentity_294 K ht, intervalIntegral.integral_const_mul]; ring

theorem addBound_43 (hK' : Bornology.IsBounded K') {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ p ∈ K, ∃ q ∈ K', dist p q ≤ δ) : sinInProof K ≤ sinInProof K' + Real.pi * δ := by
  rcases K.eq_empty_or_nonempty with rfl | hNeInProof
  · rw [sinEqZero]; exact add_nonneg (valueNonneg_37 hK') (mul_nonneg Real.pi_pos.le hδ)
  have hK : Bornology.IsBounded K := hK'.cthickening.subset fun p hp =>
    let ⟨q, hq, hd⟩ := h p hp; Metric.mem_cthickening_of_dist_le p q δ K' hq hd
  refine addBound_65 hK hK' 0 δ fun θ => cBound_4 hNeInProof fun p hp => ?_
  obtain ⟨q, hq, hd⟩ := h p hp
  linarith [cosSinBound_3 θ p q, cosSinBound hK' hq θ, cosSinEqZero θ]

theorem subBound_15 (hK : Bornology.IsBounded K) (hNeInProof : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset EuclideanPlane, S.Nonempty ∧ (S : Set EuclideanPlane) ⊆ K ∧ sinInProof K - ε ≤ sinInProof S := by
  obtain ⟨t, htKImpl, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded
    (hK.isCompact_closure.totallyBounded.subset subset_closure) (ε / Real.pi) (by positivity)
  have isOpenMemTarget : ∀ p ∈ K, ∃ q ∈ (htf.toFinset : Set EuclideanPlane), dist p q ≤ ε / Real.pi := fun p hp => by
    obtain ⟨q, hq, hpq⟩ := Set.mem_iUnion₂.1 (hcov hp)
    exact ⟨q, by simpa using hq, (Metric.mem_ball.1 hpq).le⟩
  obtain ⟨p, hp⟩ := hNeInProof
  refine ⟨htf.toFinset, ?_, by simpa using htKImpl, ?_⟩
  · obtain ⟨q, hq, -⟩ := isOpenMemTarget p hp
    exact ⟨q, by simpa using hq⟩
  · have := addBound_43 (Finset.finite_toSet _).isBounded (by positivity) isOpenMemTarget
    have e : Real.pi * (ε / Real.pi) = ε := by field_simp
    linarith

end sets

theorem rangeEqVleft (y : V → EuclideanPlane) : rangeInProof_19 y + rangeInProof_18 y = Vleft y := by
  rw [vleftEqRange, sinInProof, rangeInProof_19, rangeInProof_18, ← add_div, intervalIntegral.integral_add_adjacent_intervals] <;>
    exact (continuousRange y).intervalIntegrable _ _

theorem vleftNonneg (y : V → EuclideanPlane) : 0 ≤ Vleft y := by
  rw [vleftEqRange]; exact valueNonneg_37 (isBoundedRange y)

theorem vleftBound (y : V → EuclideanPlane) (y' : V' → EuclideanPlane)
    (h : ∀ v, y v ∈ convexHull ℝ (Set.range y')) : Vleft y ≤ Vleft y' := by
  rw [vleftEqRange, vleftEqRange, ← convexHullIdentity (isBoundedRange y')]
  exact eqEmptyOrNonemptyValueNonnegLe (Set.range_subset_iff.2 h) (isBounded_convexHull.2 (isBoundedRange y'))

theorem vleftIdentity_2 (y : V → EuclideanPlane) (y' : V' → EuclideanPlane) (h : Set.range y = Set.range y') :
    Vleft y = Vleft y' := by
  rw [vleftEqRange, vleftEqRange, h]

theorem vleftIdentity_4 (y : V → EuclideanPlane) {t : ℝ} (ht : 0 ≤ t) : Vleft (fun v => t • y v) = t * Vleft y := by
  rw [vleftEqRange, vleftEqRange, ← mulIdentity_326 (isBoundedRange y) ht, Set.smul_set_range]

theorem vleftIdentity_3 (y : V → EuclideanPlane) (c : EuclideanPlane) : Vleft (fun v => y v + c) = Vleft y := by
  cases isEmpty_or_nonempty V
  · exact congrArg Vleft (funext fun v => isEmptyElim v)
  rw [vleftEqRange, vleftEqRange, sinInProof, sinInProof]
  simp only [rangeIdentity_62]
  rw [intervalIntegral.integral_add ((continuousRange y).intervalIntegrable _ _)
    ((continuousGtCosSin c).intervalIntegrable _ _), cosSinEqZero_2, add_zero]

theorem vleftEqZero (p : EuclideanPlane) : Vleft (fun _ : V => p) = 0 := by
  cases isEmpty_or_nonempty V
  · rw [vleftEqRange, Set.range_eq_empty, sinEqZero]
  · rw [vleftEqRange, Set.range_const, valueEqZero_55]

theorem vleftBound_2 (y y' : V → EuclideanPlane) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ v, dist (y v) (y' v) ≤ δ) :
    Vleft y ≤ Vleft y' + Real.pi * δ := by
  rw [vleftEqRange, vleftEqRange]
  exact addBound_43 (isBoundedRange y') hδ (by rintro _ ⟨v, rfl⟩; exact ⟨y' v, ⟨v, rfl⟩, h v⟩)

theorem vleftEqDist (p q : EuclideanPlane) : Vleft ![p, q] = dist p q := by rw [vleftEqRange, rangeEqDist]

theorem vleftEqDist_2 (p q r : EuclideanPlane) : Vleft ![p, q, r] = (dist p q + dist q r + dist r p) / 2 := by
  have hc : ∀ d, Continuous fun θ => |cosSin θ d| := fun d => (continuousGtCosSin d).abs
  have h2 := mulEqIntegral (isBoundedRange ![p, q, r])
  simp only [rangeEqCosSin] at h2
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add, intervalIntegral.integral_add,
    cosSinEqNorm, cosSinEqNorm, cosSinEqNorm] at h2
  · rw [vleftEqRange, dist_eq_norm, dist_eq_norm, dist_eq_norm]; linarith
  all_goals first
    | exact ((hc _).add (hc _)).intervalIntegrable _ _
    | exact (hc _).intervalIntegrable _ _

private theorem distIdentity_35 (a b c d : ℝ) :
    dist (!₂[a, b] : EuclideanPlane) !₂[c, d] = √((d - b) ^ 2 + (a - c) ^ 2) := by
  rw [dist_eq_norm, normEqPow]; congr 1; simp; ring

theorem vleftEqPow {a a' c c' L : ℝ} (ha : a ≤ a') (hc : c ≤ c') (hL : 0 ≤ L) :
    Vleft ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]] =
      ((a' - a) + (c' - c) + √(L ^ 2 + (a - c) ^ 2) + √(L ^ 2 + (a' - c') ^ 2)) / 2 := by
  have h2 := mulEqIntegral_2 (isBoundedRange ![!₂[a, 0], !₂[a', 0], !₂[c, L], !₂[c', L]])
    (-(Real.pi / 2))
  rw [integralIdentity_10 (b := -(Real.pi / 2) + Real.pi) (by linarith [Real.pi_pos])
      fun θ hθ => rangeEqMax_6 ha hc
        (Real.cos_nonneg_of_mem_Icc ⟨hθ.1, by linarith [hθ.2]⟩),
    integralIdentity_10 (b := -(Real.pi / 2) + Real.pi + Real.pi) (by linarith [Real.pi_pos])
      fun θ hθ => rangeEqMax_2 ha hc
        (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hθ.1]) (by linarith [hθ.2])),
    maxEqSin, maxEqSin, distIdentity_35, distIdentity_35,
    show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring] at h2
  rw [vleftEqRange]; simp at h2 ⊢; linarith

theorem powBoundInProof_105 {L x : ℝ} (hL : 0 < L) :
    L + x ^ 2 / (2 * L) - x ^ 4 / (8 * L ^ 3) ≤ √(L ^ 2 + x ^ 2) ∧
      √(L ^ 2 + x ^ 2) ≤ L + x ^ 2 / (2 * L) := by
  set r := √(L ^ 2 + x ^ 2)
  have hsq : r ^ 2 = L ^ 2 + x ^ 2 := Real.sq_sqrt (by positivity)
  have hs : 0 ≤ r - L := by nlinarith [Real.sqrt_nonneg (L ^ 2 + x ^ 2), sq_nonneg x]
  have hx : x ^ 2 = 2 * L * (r - L) + (r - L) ^ 2 := by linear_combination -hsq
  constructor
  · have e : x ^ 2 / (2 * L) - x ^ 4 / (8 * L ^ 3) =
        (r - L) - (r - L) ^ 3 / (2 * L ^ 2) - (r - L) ^ 4 / (8 * L ^ 3) := by
      rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx]; field_simp; ring
    have : 0 ≤ (r - L) ^ 3 / (2 * L ^ 2) := by positivity
    have : 0 ≤ (r - L) ^ 4 / (8 * L ^ 3) := by positivity
    linarith
  · have : r - L ≤ x ^ 2 / (2 * L) := by
      rw [le_div_iff₀ (by positivity), hx]; nlinarith [sq_nonneg (r - L)]
    linarith

theorem rangeBound_15 (k : V → EuclideanPlane) (i : V) : k i 1 ≤ rangeInProof_19 k := by
  have := integralBound_4 Real.pi_pos.le (continuousGtCosSin (k i)) (continuousRange k)
    fun θ _ => cosSinLeRange k i θ
  rw [cosSinEqMul] at this
  rw [rangeInProof_19]; linarith

theorem rangeBound_21 (k : V → EuclideanPlane) (i : V) : -k i 1 ≤ rangeInProof_18 k := by
  have := integralBound_4 (a := Real.pi) (b := 2 * Real.pi) (by linarith [Real.pi_pos])
    (continuousGtCosSin (k i))
    (continuousRange k) fun θ _ => cosSinLeRange k i θ
  rw [cosSinEqMul_2] at this
  rw [rangeInProof_18]; linarith

theorem rangeIdentity_64 [Nonempty V] (k : V → EuclideanPlane) (c : EuclideanPlane) :
    rangeInProof_19 (fun v => k v + c) = rangeInProof_19 k + c 1 := by
  simp only [rangeInProof_19, rangeIdentity_62]
  rw [intervalIntegral.integral_add ((continuousRange k).intervalIntegrable _ _)
    ((continuousGtCosSin c).intervalIntegrable _ _), cosSinEqMul]; ring

theorem vleftEqRange_2 (k : V → EuclideanPlane) {a a' d : ℝ} (h : ∀ i, a ≤ k i 0 ∧ k i 0 ≤ a' ∧ -d ≤ k i 1)
    (ha : ∃ i, k i 0 = a) (ha' : ∃ i, k i 0 = a') :
    Vleft (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = rangeInProof_19 k + d + (a' - a) / 2 := by
  obtain ⟨i, hi⟩ := ha
  have haaImpl : a ≤ a' := hi ▸ (h i).2.1
  have hupImpl : rangeInProof_19 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = rangeInProof_19 k := by
    rw [rangeInProof_19, rangeInProof_19, integralIdentity_10 Real.pi_pos.le fun θ hθ => rangeIdentity_68 k
      (fun i => (h i).2.2) ⟨i, hi⟩ ha' (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)]
  have hlowImpl : rangeInProof_18 (Sum.elim k ![!₂[a, -d], !₂[a', -d]]) = d + (a' - a) / 2 := by
    rw [rangeInProof_18, integralIdentity_10 (a := Real.pi) (b := 2 * Real.pi) (by linarith [Real.pi_pos])
      fun θ hθ => rangeEqMax_3 k h (by
        have := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 hθ.1) (by linarith [hθ.2])
        rw [Real.sin_sub_pi] at this; linarith),
      two_mul, maxEqSin, distIdentity_35]
    simp [Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.2 haaImpl)]; ring
  rw [← rangeEqVleft, hupImpl, hlowImpl]; ring

theorem vleftBound_4 (base : V → EuclideanPlane) (k : V' → EuclideanPlane) {ϖ Y H δ : ℝ} (hH : 0 < H) (hϖ : 0 ≤ ϖ)
    (hY : 0 ≤ Y) (hb : ∀ v, base v 1 = 0 ∧ -ϖ ≤ base v 0 ∧ base v 0 ≤ Y) (h0 : ∃ i, k i = 0)
    (hk : ∀ i, k i 0 ≤ 0 ∧ ‖k i‖ ≤ δ) :
    Vleft (fun o : Option V => o.elim !₂[0, H] base) + rangeInProof_19 k - δ * (Y / H) ^ 2 - δ * (ϖ / H) ≤
      Vleft (Sum.elim base fun i => !₂[0, H] + k i) := by
  obtain ⟨i0, hi0Impl⟩ := h0
  have : Nonempty V' := ⟨i0⟩
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hi0Impl ▸ (hk i0).2)
  set A := fun o : Option V => o.elim !₂[0, H] base
  set B := Sum.elim base fun i => !₂[0, H] + k i
  set φ := min (Y / H) (Real.pi / 2)
  set ψ := min (ϖ / H) (Real.pi / 2)
  have hφ : 0 ≤ φ := le_min (by positivity) (by positivity)
  have hψ : 0 ≤ ψ := le_min (by positivity) (by positivity)
  have hφψ : φ ≤ Real.pi - ψ := by
    linarith [min_le_right (Y / H) (Real.pi / 2), min_le_right (ϖ / H) (Real.pi / 2)]
  have mono := rangeBound_19 base k !₂[0, H] ⟨i0, hi0Impl⟩
  let f θ := valueEqZero_7 (Set.range B) θ - valueEqZero_7 (Set.range A) θ - valueEqZero_7 (Set.range k) θ
  have hf : Continuous f := ((continuousRange B).sub (continuousRange A)).sub
    (continuousRange k)
  have i1Impl := mulLeIntegral hφ hf fun θ hθ => show -(δ * (Y / H)) ≤ f θ by
    linarith [mono θ, rangeLeMul_5 hk hθ.1 (hθ.2.trans (min_le_left _ _))
      (hθ.2.trans (min_le_right _ _))]
  have i2Impl := mulLeIntegral hφψ hf fun θ hθ => show 0 ≤ f θ by
    linarith [rangeBound_20 base k !₂[0, H] (θ := θ) fun v =>
      cosSinBound_4 hH hϖ hY (hb v) hθ.1 hθ.2]
  have i3Impl := mulLeIntegral (by linarith : Real.pi - ψ ≤ Real.pi) hf fun θ _ =>
    show -δ ≤ f θ by linarith [mono θ, rangeBound_9 (fun i => (hk i).2) θ]
  have hi : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b := fun a b =>
    hf.intervalIntegrable a b
  have total : ∫ θ in (0)..Real.pi, f θ = 2 * (rangeInProof_19 B - rangeInProof_19 A - rangeInProof_19 k) := by
    simp only [f, rangeInProof_19]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub] <;> first
      | exact (continuousRange _).intervalIntegrable _ _
      | exact ((continuousRange _).sub (continuousRange _)).intervalIntegrable _ _
      | ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 φ) (hi φ Real.pi),
    ← intervalIntegral.integral_add_adjacent_intervals (hi φ (Real.pi - ψ)) (hi _ Real.pi)] at total
  have low : rangeInProof_18 A ≤ rangeInProof_18 B := by
    rw [rangeInProof_18, rangeInProof_18]; gcongr
    exact integralBound_4 (by linarith [Real.pi_pos]) (continuousRange A)
      (continuousRange B) fun θ _ => mono θ
  have e1 : φ * (δ * (Y / H)) ≤ δ * (Y / H) ^ 2 := by
    nlinarith [min_le_left (Y / H) (Real.pi / 2), mul_nonneg hδ (div_nonneg hY hH.le)]
  have e2 : ψ * δ ≤ δ * (ϖ / H) := by nlinarith [min_le_left (ϖ / H) (Real.pi / 2)]
  rw [← rangeEqVleft A, ← rangeEqVleft B]
  nlinarith

theorem vleftIdentity_5 (y : V → EuclideanPlane) {u v : V} {H : ℝ} (hu : y u = 0) (hvImpl : y v = !₂[0, H])
    (hy : ∀ w, 0 ≤ y w 0 ∧ 0 ≤ y w 1 ∧ y w 1 ≤ H) (b : EuclideanPlane) (hb : b 0 ≤ 0 ∧ 0 ≤ b 1 ∧ b 1 ≤ H) :
    Vleft (fun o : Option V => o.elim b y) - Vleft y = Vleft ![0, !₂[0, H], b] - H := by
  have e := rangeIdentity_51 y hu hvImpl hy b hb
  have key := le_antisymm
    (subBound_13 (isBoundedRange _) (isBoundedRange _) (isBoundedRange _)
      (isBoundedRange _) fun θ => (e θ).le)
    (subBound_13 (isBoundedRange _) (isBoundedRange _) (isBoundedRange _)
      (isBoundedRange _) fun θ => (e θ).ge)
  have hH : 0 ≤ H := by simpa [hvImpl] using (hy v).2.1
  have hE : Vleft ![(0 : EuclideanPlane), !₂[0, H]] = H := by
    rw [vleftEqDist, dist_comm, dist_zero_right, normEqPow]; simp [Real.sqrt_sq hH]
  rw [vleftEqRange, vleftEqRange, vleftEqRange, key, ← vleftEqRange ![(0 : EuclideanPlane), !₂[0, H]], hE]

theorem existsFlat_3 (F : Flat) (h : F.IsPositivelyHomogeneous) : ∃ G : Flat, G.IsPositivelyHomogeneous ∧
    ∀ x : LabelledTensor EuclideanPlane, G.val x = F.val { x with y := fun v => !₂[x.y v 0, -x.y v 1] } := by
  let r : EuclideanPlane → EuclideanPlane := fun p => !₂[p 0, -p 1]
  have hr : ∀ p q, dist (r p) (r q) = dist p q := fun p q => by
    rw [distIdentity_35, dist_eq_norm, normEqPow]; congr 1; simp; ring
  have hs : ∀ (t : ℝ) (p : EuclideanPlane), r (t • p) = t • r p := fun t p => by
    ext i; fin_cases i <;> simp [r]
  refine ⟨⟨F.toTensorValuation.comapSubmodule r, fun p q => by rw [TensorValuation.comapSubmoduleIdentity_4, F.d_eq_dist, hr]⟩, fun x t ht => ?_,
    fun x => rfl⟩
  change F.val _ = t * F.val _
  simp only [Function.comp_def, hs]
  exact h { x with y := fun v => r (x.y v) } t ht

end ArithmeticProofFramework.FlatRealization
