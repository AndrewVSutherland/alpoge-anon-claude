import P.EffectiveAbelianVarieties.AnalyticCones.NumberFieldPrimeCondition2
import P.EffectiveAbelianVarieties.AnalyticCones.OneLeFinrank

namespace AlgebraicNumberSetting.PadicAlgClNormedFieldTheory

open NumberField Module IntermediateField Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

def evalGtIdentity (p : ℕ) [Fact p.Prime] : Set (PadicAlgCl p) := {ζ | ∃ N, ¬ p ∣ N ∧ ζ ^ N = 1}

theorem normEqOne_10 {ζ : PadicAlgCl p} {N : ℕ} (hN : ¬ p ∣ N) (h : ζ ^ N = 1) : ‖ζ‖ = 1 := by
  have h0 : N ≠ 0 := by rintro rfl; simp at hN
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) h0).1 (by rw [← norm_pow, h, norm_one])

theorem oneLeNorm_15 {ζ ξ : PadicAlgCl p} {N : ℕ} (hN : ¬ p ∣ N) (h : ζ ^ N = 1) (h' : ξ ^ N = 1)
    (hNeInProof : ζ ≠ ξ) : 1 ≤ ‖ζ - ξ‖ := by
  by_contra h1
  have h2 := normEqOne_10 hN h'
  have h0 : ξ ≠ 0 := by rintro rfl; simp at h2
  have h3 : (ζ / ξ) ^ N = 1 := by rw [div_pow, h, h', div_one]
  have h4 : ‖ζ / ξ - 1‖ < 1 := by rwa [div_sub_one h0, norm_div, h2, div_one, ← not_le]
  have h5 : ζ / ξ - 1 ≠ 0 := fun h => hNeInProof ((div_eq_one_iff_eq h0).1 (sub_eq_zero.1 h))
  generalize ζ / ξ = η at *
  have h6Impl : ∀ i : ℕ, ‖η ^ i - 1‖ < 1 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show η ^ (i + 1) - 1 = η * (η ^ i - 1) + (η - 1) by ring]
      exact normLtC (by rwa [norm_mul, normEqOne_10 hN h3, one_mul]) h4
  have h7 : ∑ i ∈ Finset.range N, η ^ i = 0 := by
    have := geom_sum_mul η N
    rw [h3, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right h5
  have h8Impl := sumEqRange_2 (Finset.range N) one_pos fun i _ => h6Impl i
  rw [Finset.sum_sub_distrib, h7] at h8Impl
  exact hN (padicAlgClIff.1 (by simpa using h8Impl))

theorem powEqNorm_3 {x : PadicAlgCl p} {N : ℕ} (hN : N ≠ 0) (h : ‖x ^ N - 1‖ < 1) :
    ∃ ζ, ζ ^ N = 1 ∧ ‖x - ζ‖ < 1 := by
  by_contra h1
  have hm : (X ^ N - C 1 : (PadicAlgCl p)[X]).Monic := monic_X_pow_sub_C 1 hN
  have h2 := (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic hm x
  simp only [eval_sub, eval_pow, eval_X, eval_C] at h2
  rw [h2] at h
  refine absurd h (not_lt.2 (Multiset.prod_induction (fun y : PadicAlgCl p => 1 ≤ ‖y‖) _
    (fun a b ha hb => ?_) (by simp) fun a ha => ?_))
  · rw [norm_mul]; exact one_le_mul_of_one_le_of_one_le ha hb
  · obtain ⟨ζ, h3, rfl⟩ := Multiset.mem_map.1 ha
    have h4 := (mem_roots hm.ne_zero).1 h3
    simp only [IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at h4
    exact not_lt.1 fun h5 => h1 ⟨ζ, h4, h5⟩

theorem normEqPadicAlgCl_4 (E : IntermediateField ℚ_[p] (PadicAlgCl p)) {x : PadicAlgCl p}
    (hx : x ∈ adjoin E (evalGtIdentity p)) : ∃ a : E, ‖x‖ = ‖(a : PadicAlgCl p)‖ := by
  obtain ⟨T, hT, hx⟩ := exists_finset_of_mem_adjoin hx
  have : Algebra.IsAlgebraic E (PadicAlgCl p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) _
  have : FiniteDimensional E (adjoin E (T : Set (PadicAlgCl p))) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  generalize hL : adjoin E (T : Set (PadicAlgCl p)) = L at *
  have fIdentity := algHom_ext_of_eq_adjoin E (K := PadicAlgCl p) hL.symm
  have hsub : (T : Set (PadicAlgCl p)) ⊆ L := hL ▸ subset_adjoin E _
  have iso : ∀ (σ : L →ₐ[E] PadicAlgCl p) (y : L), ‖σ y‖ = ‖(y : PadicAlgCl p)‖ := by
    intro σ y
    have h1 := minpoly.algHom_eq (σ.restrictScalars ℚ_[p]) σ.injective y
    have h2 := minpoly.algHom_eq (L.val.restrictScalars ℚ_[p]) L.val.injective y
    exact congrArg spectralValue (h1.trans h2.symm)
  let M : Submonoid L :=
    { carrier := {y | ∃ N, ¬ p ∣ N ∧ y ^ N = 1}
      one_mem' := ⟨1, hp.out.not_dvd_one, one_pow _⟩
      mul_mem' := by
        rintro a b ⟨N, h1, h2⟩ ⟨N', h3, h4⟩
        refine ⟨N * N', fun h => (hp.out.dvd_mul.1 h).elim h1 h3, ?_⟩
        rw [mul_pow, pow_mul, h2, mul_comm N, pow_mul, h4, one_pow, one_pow, one_mul] }
  have hM : ∀ (σ : L →ₐ[E] PadicAlgCl p) (y : M), ‖σ y‖ = 1 := by
    rintro σ ⟨y, N, h1, h2⟩
    exact normEqOne_10 h1 (by rw [← map_pow, h2, map_one])
  by_contra h
  have := sumLtPow_2 (fun σ : L →ₐ[E] PadicAlgCl p => (σ : L →* PadicAlgCl p).comp M.subtype)
    le_rfl (fun σ y => (hM σ y).le) (fun σ τ hNeInProof => ?_) _ Finset.univ (fun σ => σ ⟨x, hx⟩) ‖x‖ rfl
    (fun y => ?_) L.val (Finset.mem_univ _)
  · simp at this
  · by_contra h1
    refine hNeInProof (fIdentity fun t ht => ?_)
    obtain ⟨N, h2, h3⟩ := hT ht
    have h4 : (⟨t, hsub ht⟩ : L) ^ N = 1 := Subtype.ext h3
    by_contra h5
    refine h1 ⟨⟨⟨t, hsub ht⟩, N, h2, h4⟩, ?_⟩
    rw [one_mul]
    have h6Impl : ∀ σ : L →ₐ[E] PadicAlgCl p, σ ⟨t, hsub ht⟩ ^ N = 1 := fun σ =>
      (map_pow σ _ N).symm.trans ((congrArg σ h4).trans (map_one σ))
    exact oneLeNorm_15 h2 (h6Impl σ) (h6Impl τ) h5
  · change ‖∑ σ : L →ₐ[E] PadicAlgCl p, σ ⟨x, hx⟩ * σ y‖ < _
    refine lt_of_le_of_ne (infinitePlaceLeLogHeight _ (norm_nonneg _) fun σ _ => ?_) fun h1 => h ?_
    · rw [norm_mul, hM, mul_one, iso]
    · refine ⟨Algebra.trace E L (⟨x, hx⟩ * y), ?_⟩
      rw [← h1]
      congr 1
      simp only [← map_mul]
      exact (trace_eq_sum_embeddings (PadicAlgCl p)).symm

theorem normIdentity_117 {k : Type} [Field k] [CharZero k] (ι : k →+* PadicAlgCl p) {a : PadicAlgCl p}
    (ha : a ∈ adjoin ℚ_[p] (Set.range ι)) : ∃ w, ‖a‖ = ‖ι w‖ := by
  have h1 : ∀ q : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) q ∈ ι.fieldRange.topologicalClosure := by
    intro q
    refine (Padic.denseRange_ratCast p).induction_on q
      (isClosed_closure.preimage (continuous_algebraMap _ _)) fun r => ?_
    exact ι.fieldRange.le_topologicalClosure ⟨r, by simp⟩
  have h2 : a ∈ closure (Set.range ι) :=
    (adjoin_le_iff (T := ι.fieldRange.topologicalClosure.toIntermediateField h1)).2
      ι.fieldRange.le_topologicalClosure ha
  rcases eq_or_ne a 0 with rfl | h0
  · exact ⟨0, by simp⟩
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ := Metric.mem_closure_iff.1 h2 _ (norm_pos_iff.2 h0)
  exact ⟨w, (normIdentity_7 (by rwa [dist_eq_norm] at hw)).symm⟩

theorem intermediateFieldInProof_22 : NumberFieldPrimeCondition_31 := by
  intro k _ p hp e z hz
  have : IsAlgClosure ℚ AlgebraicNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgebraicNumbers := IsAlgClosure.isGalois ℚ AlgebraicNumbers
  let ι : k →+* PadicAlgCl p := e.comp (algebraMap k AlgebraicNumbers)
  let E := adjoin ℚ_[p] (Set.range ι)
  have : Algebra.IsAlgebraic E (PadicAlgCl p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) _
  have : IsAlgClosure E (PadicAlgCl p) := ⟨inferInstance, inferInstance⟩
  have : IsGalois E (PadicAlgCl p) := IsAlgClosure.isGalois _ _
  suffices h : e z ∈ adjoin E (evalGtIdentity p) by
    obtain ⟨a, ha⟩ := normEqPadicAlgCl_4 E h
    obtain ⟨w, hw⟩ := normIdentity_117 ι a.2
    exact ⟨w, ha.trans hw⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup (adjoin E (evalGtIdentity p)), mem_fixedField_iff]
  intro γ hγ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hγ
  have iso : ∀ x, ‖γ x‖ = ‖x‖ := fun x =>
    (spectralNorm_eq_of_equiv (γ.restrictScalars ℚ_[p]) x).symm
  let _ : Algebra AlgebraicNumbers (PadicAlgCl p) := e.toAlgebra
  have : IsScalarTower ℚ AlgebraicNumbers (PadicAlgCl p) :=
    IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let φ : AlgebraicNumbers →ₐ[ℚ] PadicAlgCl p := ((γ : PadicAlgCl p →+* PadicAlgCl p).comp e).toRatAlgHom
  have h3 : ∀ x, e (φ.restrictNormal' AlgebraicNumbers x) = γ (e x) := fun x => φ.restrictNormal_commutes AlgebraicNumbers x
  let g : DualCondition k := ⟨(φ.restrictNormal' AlgebraicNumbers).toRingEquiv, fun w hw => e.injective
    ((h3 w).trans (γ.commutes ⟨e w, subset_adjoin _ _ ⟨⟨w, hw⟩, rfl⟩⟩))⟩
  have h4 : ∀ x, e (g.1 x) = γ (e x) := h3
  rw [← h4, hz g fun x hx => ?_]
  rw [pow_one, map_sub, h4]
  rcases hx.eq_or_lt with h5 | h5
  · have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
    have : NumberField ℚ⟮x⟯ := ⟨⟩
    obtain ⟨N, h6Impl, h7, -, h8Impl⟩ := normLtOne (e.comp (algebraMap ℚ⟮x⟯ AlgebraicNumbers))
    obtain ⟨ζ, h9Impl, h10Impl⟩ := powEqNorm_3 h6Impl (h8Impl ⟨x, mem_adjoin_simple_self ℚ x⟩ h5)
    replace h10Impl : ‖e x - ζ‖ < 1 := h10Impl
    have h11Impl := valuationLtOne_19 ((iso _).trans_lt h10Impl) h10Impl
    rwa [map_sub, hγ ζ (subset_adjoin _ _ ⟨N, h7, h9Impl⟩), sub_sub_sub_cancel_right] at h11Impl
  · exact valuationLtOne_19 ((iso _).trans_lt h5) h5

end AlgebraicNumberSetting.PadicAlgClNormedFieldTheory
