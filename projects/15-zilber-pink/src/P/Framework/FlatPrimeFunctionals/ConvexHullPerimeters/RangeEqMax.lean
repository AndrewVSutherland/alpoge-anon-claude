module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.Range

@[expose] public section

open Bornology Real
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SinCosTheory

theorem cosSinIdentity_3 (θ : ℝ) (p q : EuclideanPlane) : cosSin θ (p + q) = cosSin θ p + cosSin θ q := by
  simp only [cosSin, PiLp.add_apply]; ring

theorem cosSinIdentity (θ : ℝ) (p q : EuclideanPlane) : cosSin θ (p - q) = cosSin θ p - cosSin θ q := by
  simp only [cosSin, PiLp.sub_apply]; ring

theorem cosSinIdentity_4 (θ t : ℝ) (p : EuclideanPlane) : cosSin θ (t • p) = t * cosSin θ p := by
  simp only [cosSin, PiLp.smul_apply, smul_eq_mul]; ring

theorem cosSinEqZero (θ : ℝ) : cosSin θ 0 = 0 := by
  simp [cosSin]

theorem cosSinEqCos (θ a b : ℝ) : cosSin θ !₂[a, b] = a * cos θ + b * sin θ := by
  simp [cosSin]

theorem cosSinIdentity_2 (θ : ℝ) (p : EuclideanPlane) : cosSin (θ + π) p = -cosSin θ p := by
  simp only [cosSin, cos_add_pi, sin_add_pi]; ring

theorem normEqPow_2 (p : EuclideanPlane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem normEqPow (p : EuclideanPlane) : ‖p‖ = √(p 0 ^ 2 + p 1 ^ 2) := by
  rw [← normEqPow_2, sqrt_sq (norm_nonneg p)]

theorem cosSinLeNorm (θ : ℝ) (p : EuclideanPlane) : |cosSin θ p| ≤ ‖p‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg p)
  rw [normEqPow_2, cosSin]
  nlinarith [sin_sq_add_cos_sq θ, sq_nonneg (p 0 * sin θ - p 1 * cos θ)]

theorem cosSinBound_3 (θ : ℝ) (p q : EuclideanPlane) : cosSin θ p ≤ cosSin θ q + dist p q := by
  have h := (abs_le.1 (cosSinLeNorm θ (p - q))).2
  rw [cosSinIdentity] at h
  rw [dist_eq_norm]; linarith

theorem continuousGtCosSin (p : EuclideanPlane) : Continuous fun θ => cosSin θ p := by
  unfold cosSin; fun_prop

theorem continuousCosSin (θ : ℝ) : Continuous (cosSin θ) := by
  unfold cosSin; fun_prop

theorem cosSinBound_2 (θ θ' : ℝ) (p : EuclideanPlane) :
    cosSin θ p ≤ cosSin θ' p + 2 * ‖p‖ * dist θ θ' := by
  have a := mul_le_mul (PiLp.norm_apply_le p 0) (abs_cos_sub_cos_le θ θ') (abs_nonneg _)
    (norm_nonneg p)
  have b := mul_le_mul (PiLp.norm_apply_le p 1) (abs_sin_sub_sin_le θ θ') (abs_nonneg _)
    (norm_nonneg p)
  rw [Real.norm_eq_abs, ← abs_mul] at a b
  rw [Real.dist_eq]; simp only [cosSin]
  linarith [le_abs_self (p 0 * (cos θ - cos θ')), le_abs_self (p 1 * (sin θ - sin θ'))]

section sets
variable {K K' : Set EuclideanPlane} {θ : ℝ}

theorem bddAboveCosSin (hK : IsBounded K) (θ : ℝ) : BddAbove (cosSin θ '' K) := by
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  exact ⟨R, Set.forall_mem_image.2 fun p hp =>
    (le_abs_self _).trans ((cosSinLeNorm θ p).trans (hR p hp))⟩

theorem cosSinBound (hK : IsBounded K) {p : EuclideanPlane} (hp : p ∈ K) (θ : ℝ) : cosSin θ p ≤ valueEqZero_7 K θ :=
  le_csSup (bddAboveCosSin hK θ) (Set.mem_image_of_mem _ hp)

theorem cBound_4 (hNeInProof : K.Nonempty) {c : ℝ} (h : ∀ p ∈ K, cosSin θ p ≤ c) : valueEqZero_7 K θ ≤ c :=
  csSup_le (hNeInProof.image _) (Set.forall_mem_image.2 h)

theorem emptyIdentity_4 : valueEqZero_7 ∅ = fun _ => 0 := by
  funext θ; simp [valueEqZero_7]

theorem cBoundHKLe (h : K ⊆ K') (hNeInProof : K.Nonempty) (hK' : IsBounded K') (θ : ℝ) :
    valueEqZero_7 K θ ≤ valueEqZero_7 K' θ :=
  cBound_4 hNeInProof fun p hp => cosSinBound hK' (h hp) θ

theorem cosSinIdentity_5 (p : EuclideanPlane) (θ : ℝ) : valueEqZero_7 {p} θ = cosSin θ p := by
  simp [valueEqZero_7]

theorem periodicInProof (K : Set EuclideanPlane) : Function.Periodic (valueEqZero_7 K) (2 * π) := fun θ => by
  have h : cosSin (θ + 2 * π) = cosSin θ := by funext p; simp [cosSin]
  simp only [valueEqZero_7, h]

theorem continuousInProof_3 (hK : IsBounded K) : Continuous (valueEqZero_7 K) := by
  rcases K.eq_empty_or_nonempty with rfl | hNeInProof
  · rw [emptyIdentity_4]; exact continuous_const
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  refine (LipschitzWith.of_le_add_mul' (2 * R) fun θ θ' =>
    cBound_4 hNeInProof fun p hp => ?_).continuous
  nlinarith [cosSinBound_2 θ θ' p, cosSinBound hK hp θ', hR p hp, dist_nonneg (x := θ) (y := θ')]

open Pointwise in
theorem hasFiniteSupportGt (hK : IsBounded K) (hK' : IsBounded K') (h : K.Nonempty) (h' : K'.Nonempty)
    (θ : ℝ) : valueEqZero_7 (K + K') θ = valueEqZero_7 K θ + valueEqZero_7 K' θ := by
  unfold valueEqZero_7
  rw [← Set.image2_add, Set.image_image2_distrib (cosSinIdentity_3 θ), Set.image2_add]
  exact csSup_add (h.image _) (bddAboveCosSin hK θ) (h'.image _) (bddAboveCosSin hK' θ)

open Pointwise in
theorem mulIdentity_294 (K : Set EuclideanPlane) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) : valueEqZero_7 (t • K) θ = t * valueEqZero_7 K θ := by
  have h : cosSin θ '' (t • K) = t • (cosSin θ '' K) := by
    rw [← Set.image_smul, ← Set.image_smul, Set.image_image, Set.image_image]
    simp [cosSinIdentity_4]
  rw [valueEqZero_7, h, Real.sSup_smul_of_nonneg ht, smul_eq_mul, valueEqZero_7]

theorem convexHullIdentity_2 (hK : IsBounded K) : valueEqZero_7 (convexHull ℝ K) = valueEqZero_7 K := by
  funext θ
  rcases K.eq_empty_or_nonempty with rfl | hNeInProof
  · simp
  refine le_antisymm (cBound_4 (hNeInProof.mono (subset_convexHull ℝ K)) fun p hp => ?_)
    (cBoundHKLe (subset_convexHull ℝ K) hNeInProof (isBounded_convexHull.2 hK) θ)
  have hc : Convex ℝ {q : EuclideanPlane | cosSin θ q ≤ valueEqZero_7 K θ} :=
    convex_halfSpace_le ⟨cosSinIdentity_3 θ, fun t q => cosSinIdentity_4 θ t q⟩ _
  exact convexHull_min (fun q hq => cosSinBound hK hq θ) hc hp

end sets

section families
variable {V : Type} [Fintype V] {θ : ℝ}

theorem isBoundedRange (y : V → EuclideanPlane) : IsBounded (Set.range y) :=
  (Set.finite_range y).isBounded

theorem cosSinLeRange (y : V → EuclideanPlane) (v : V) (θ : ℝ) : cosSin θ (y v) ≤ valueEqZero_7 (Set.range y) θ :=
  cosSinBound (isBoundedRange y) (Set.mem_range_self v) θ

omit [Fintype V] in
theorem rangeLeC [Nonempty V] {y : V → EuclideanPlane} {c : ℝ} (h : ∀ v, cosSin θ (y v) ≤ c) :
    valueEqZero_7 (Set.range y) θ ≤ c :=
  cBound_4 (Set.range_nonempty y) (Set.forall_mem_range.2 h)

theorem continuousRange (y : V → EuclideanPlane) : Continuous (valueEqZero_7 (Set.range y)) :=
  continuousInProof_3 (isBoundedRange y)

omit [Fintype V] in
theorem rangeEqCos (y : V → EuclideanPlane) (θ : ℝ) :
    valueEqZero_7 (Set.range y) θ = ⨆ v, (y v 0 * cos θ + y v 1 * sin θ) := by
  rw [valueEqZero_7, ← Set.range_comp]; rfl

theorem rangeIdentity_62 [Nonempty V] (y : V → EuclideanPlane) (c : EuclideanPlane) (θ : ℝ) :
    valueEqZero_7 (Set.range fun v => y v + c) θ = valueEqZero_7 (Set.range y) θ + cosSin θ c := by
  refine le_antisymm (rangeLeC fun v => ?_) (le_sub_iff_add_le.1 (rangeLeC fun v => ?_))
  · rw [cosSinIdentity_3]; linarith [cosSinLeRange y v θ]
  · have h := cosSinLeRange (fun v => y v + c) v θ
    simp only [cosSinIdentity_3] at h; linarith

theorem rangeEqMax_4 [Nonempty V] (y : V → EuclideanPlane) (b : EuclideanPlane) (θ : ℝ) :
    valueEqZero_7 (Set.range fun o : Option V => o.elim b y) θ
      = max (cosSin θ b) (valueEqZero_7 (Set.range y) θ) := by
  refine le_antisymm (rangeLeC fun o => ?_) (max_le ?_ ?_)
  · cases o with
    | none => exact le_max_left _ _
    | some v => exact (cosSinLeRange y v θ).trans (le_max_right _ _)
  · exact cosSinLeRange (fun o : Option V => o.elim b y) none θ
  · exact rangeLeC fun v => cosSinLeRange (fun o : Option V => o.elim b y) (some v) θ

theorem rangeEqMax (p q : EuclideanPlane) (θ : ℝ) :
    valueEqZero_7 (Set.range ![p, q]) θ = max (cosSin θ p) (cosSin θ q) := by
  refine le_antisymm (rangeLeC fun i => ?_)
    (max_le (cosSinLeRange ![p, q] 0 θ) (cosSinLeRange ![p, q] 1 θ))
  fin_cases i <;> simp

theorem rangeEqMax_5 (p q r : EuclideanPlane) (θ : ℝ) :
    valueEqZero_7 (Set.range ![p, q, r]) θ = max (cosSin θ p) (max (cosSin θ q) (cosSin θ r)) := by
  refine le_antisymm (rangeLeC fun i => ?_)
    (max_le (cosSinLeRange ![p, q, r] 0 θ)
      (max_le (cosSinLeRange ![p, q, r] 1 θ) (cosSinLeRange ![p, q, r] 2 θ)))
  fin_cases i <;> simp

end families

end ArithmeticProofFramework.FlatRealization.SinCosTheory
