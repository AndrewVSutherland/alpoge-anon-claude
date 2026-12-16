import P.ShafarevichVarieties.CompactComplexManifolds.Regular
set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory
open scoped ContDiff
open SmoothHypersurfaces SmoothHypersurfaces.Hodge

namespace ProjectiveVarieties.Hodge

namespace J0Impl
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem logHeightBound {A : Set (E n)} {α : E n → V →L[ℂ] V} (h : IsCompactContDiffCondition A α) : ∃ a ≥ (0 : ℝ), ∀ y, ‖α y‖ ≤ a := by
  obtain ⟨a, ha⟩ := h.1.exists_bound_of_continuousOn h.2.1.continuous.continuousOn
  refine ⟨max a 0, le_max_right _ _, fun y => ?_⟩
  by_cases m : y ∈ A
  · exact (ha y m).trans (le_max_left _ _)
  · rw [h.2.2 y m, norm_zero]
    exact le_max_right _ _

theorem mulBoundInProof_396 {A : Set (E n)} {α : E n → V →L[ℂ] V} (h : IsCompactContDiffCondition A α) {a : ℝ} (a0 : 0 ≤ a) (ha : ∀ y, ‖α y‖ ≤ a) {f : E n → V}
    (hf : ContinuousOn f A) {b : ℝ} (b0Impl : 0 ≤ b) (hb : ∫ y in A, ‖f y‖ ^ 2 ≤ b ^ 2) : l2Impl (fun y => α y (f y)) ≤ a * b := by
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg a0 b0Impl, ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := A) fun y m => by simp [h.2.2 y m], mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (sq_nonneg a))
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun y => sq_nonneg _)
    (Integrable.const_mul ((hf.norm.pow 2).integrableOn_compact h.1) _) (Eventually.of_forall fun y => ?_)
  show ‖α y (f y)‖ ^ 2 ≤ a ^ 2 * ‖f y‖ ^ 2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((α y).le_of_opNorm_le (ha y) _) 2

theorem partBound {A A' : Set (E n)} {f : E n → V} (h : IsCompactContDiffCondition A' f) : ∫ y in A, ‖f y‖ ^ 2 ≤ l2Impl f ^ 2 := by
  have i : Integrable fun y => ‖f y‖ ^ 2 := (h.2.1.continuous.norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.intro h.1 fun y m => by simp [h.2.2 y m])
  exact (setIntegral_le_integral i (Eventually.of_forall fun y => sq_nonneg _)).trans
    (Real.sq_sqrt (integral_nonneg fun y => sq_nonneg _)).ge

theorem fderivBound (valuationLtOne_3 : SubmonoidEtaleCoordinatesCondition_3) {A U : Set (E n)} {α : E n → V →L[ℂ] V} (h : IsCompactContDiffCondition A α) (o : IsOpen U) (s : A ⊆ U) {f : E n → V}
    (hf : ContDiffOn ℝ ∞ f U) : IsCompactContDiffCondition A fun y => α y (f y) :=
  (valuationLtOne_3.2 n V A U f h.1 o s hf).2 (V →L[ℂ] V) V (ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ) α h

end J0Impl

open J0Impl in
theorem pderivGtAddBoundMap : MatrixConditionSubmonoidSingleData → SubmonoidConditionRepCondition → SubmonoidEtaleCoordinatesCondition_3 → ContinuousEtaleCoordinatesCondition → EtaleCoordinatesTargetCondition := by
  intro _ pderivGt valuationLtOne_3 nlImpl n V _ _ _ G Z K c A α β sc sub tα tβ
  obtain ⟨a, a0, ha⟩ := logHeightBound tα
  obtain ⟨b, b0Impl, hb⟩ := logHeightBound tβ
  obtain ⟨C, C0, hC⟩ := (nlImpl n V G Z K).2.2.1 c A sc tα.1 sub
  obtain ⟨-, -, addBound, zMod_4⟩ := pderivGt n V G Z
  refine ⟨C * a * (b * √C), by positivity, fun F M M0 hF => ?_⟩
  have smImpl : ∀ s, ContDiffOn ℝ ∞ (G.rep (K.ι s) c) c.target := fun s y m =>
    ((addBound _ ((K.range _).1 ⟨s, rfl⟩)).2 c sc y m).1.contDiffWithinAt
  have t1 : ∀ s, IsCompactContDiffCondition A fun z => β z (G.rep (K.ι s) c z) := fun s => fderivBound valuationLtOne_3 tβ c.open_target sub (smImpl s)
  have t2 : ∀ s, IsCompactContDiffCondition A fun y => α y (F (fun z => β z (G.rep (K.ι s) c z)) y) := fun s => by
    obtain ⟨A', t⟩ := (hF A _ (t1 s)).1
    exact fderivBound valuationLtOne_3 tα isOpen_univ (Set.subset_univ _) t.2.1.contDiffOn
  have ex : ∀ s, ∃ s', K.ι s' = addIdentity_66 G c α F β (K.ι s) := fun s => (K.range _).2 (zMod_4 c A _ sc sub (t2 s)).1
  choose T hT using ex
  have lin : ∀ (k : ℂ) s s', T (k • s + s') = k • T s + T s' := fun k s s' => K.inj (by
    have e : (fun z => β z (G.rep (K.ι (k • s + s')) c z)) =
        k • (fun z => β z (G.rep (K.ι s) c z)) + fun z => β z (G.rep (K.ι s') c z) := by
      funext z
      simp only [NormedAddCommGroupNormedSpaceCond.rep, map_add, map_smul, Pi.add_apply, Pi.smul_apply]
    rw [map_add, map_smul, hT, hT, hT, addIdentity_66, addIdentity_66, addIdentity_66, e, (hF A _ (t1 s)).2.2 A _ k (t1 s')]
    funext x
    by_cases m : x ∈ c.source
    · simp only [NormedAddCommGroupNormedSpaceCond.ext, Pi.add_apply, Pi.smul_apply, Set.indicator_of_mem m, map_add, map_smul]
    · simp only [NormedAddCommGroupNormedSpaceCond.ext, Pi.add_apply, Pi.smul_apply, Set.indicator_of_notMem m, smul_zero, add_zero])
  have z : T 0 = 0 := by
    have := lin (-1) 0 0
    rwa [smul_zero, add_zero, neg_one_smul, neg_add_cancel] at this
  let L : K.S →ₗ[ℂ] K.S :=
    { toFun := T
      map_add' := fun s s' => by simpa only [one_smul] using lin 1 s s'
      map_smul' := fun k s => by simpa only [add_zero, z, RingHom.id_apply] using lin k s 0 }
  have valuationLePow : ∀ s, ‖L s‖ ≤ C * a * (b * √C) * M * ‖s‖ := fun s => by
    obtain ⟨⟨A', t⟩, h2, -⟩ := hF A _ (t1 s)
    have h1 := (hC (T s)).2 _ (t2 s) (hT s)
    have h3 := mulBoundInProof_396 tα a0 ha t.2.1.continuous.continuousOn (Real.sqrt_nonneg _) (partBound t)
    have h4 := mulBoundInProof_396 tβ b0Impl hb ((smImpl s).continuousOn.mono sub) (b := √C * ‖s‖) (by positivity)
      (by rw [mul_pow, Real.sq_sqrt C0]; exact (hC s).1)
    refine (h1.trans (mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left
      (h2.trans (mul_le_mul_of_nonneg_left h4 M0)) a0)) C0)).trans_eq ?_
    ring
  exact ⟨L.mkContinuous _ valuationLePow, L.mkContinuous_norm_le (by positivity) valuationLePow, hT⟩

end ProjectiveVarieties.Hodge
