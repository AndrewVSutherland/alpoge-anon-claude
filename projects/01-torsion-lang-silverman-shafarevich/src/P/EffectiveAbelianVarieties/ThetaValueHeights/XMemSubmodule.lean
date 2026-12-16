import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities
import P.EffectiveAbelianVarieties.ThetaValueHeights.HomComp

namespace ExplicitAbelianVarieties.ThetaHeights.RealRangeCondition

open ThetaCharacteristics.K ChartsAndUniformization

variable {g g' G : ℕ}

theorem topIdentity_38 : Submodule.span ℝ (Set.range (existsEncArr : ZmultiplesCarrier (Fin g) → V (Fin g))) = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  have hvImpl : v = ∑ i, (v.1 i • existsEncArr ((Pi.single i 1, 0) : ZmultiplesCarrier (Fin g)) +
      v.2 i • existsEncArr ((0, Pi.single i 1) : ZmultiplesCarrier (Fin g))) := by
    ext j <;> simp [existsEncArr, Pi.single_apply, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply,
      apply_ite ((↑) : ℚ → ℝ)]
  rw [hvImpl]
  exact Submodule.sum_mem _ fun i _ => Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

private def mvPolynomialIdeal {n : ℕ} (π : ℝ →ₗ[ℚ] ℚ) : V (Fin n) →ₗ[ℚ] ZmultiplesCarrier (Fin n) where
  toFun v := (fun i => π (v.1 i), fun i => π (v.2 i))
  map_add' u v := by ext <;> simp
  map_smul' t v := by ext <;> simp

private theorem mulCommSmulDefEq_3 {n : ℕ} (π : ℝ →ₗ[ℚ] ℚ) (r : ℝ) (q : ZmultiplesCarrier (Fin n)) :
    mvPolynomialIdeal π (r • existsEncArr q) = π r • q := by
  ext i
  · change π (r * (q.1 i : ℝ)) = π r * q.1 i
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  · change π (r * (q.2 i : ℝ)) = π r * q.2 i
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

private theorem logBoundIdentity_10 {n m : ℕ} (π : ℝ →ₗ[ℚ] ℚ) (logBound_19 : ZmultiplesCarrier (Fin n) →ₗ[ℚ] ZmultiplesCarrier (Fin m))
    (FlipClosedCondition : V (Fin n) →ₗ[ℝ] V (Fin m)) (hT : ∀ a, FlipClosedCondition (existsEncArr a) = existsEncArr (logBound_19 a)) (v : V (Fin n)) :
    mvPolynomialIdeal π (FlipClosedCondition v) = logBound_19 (mvPolynomialIdeal π v) := by
  have key : ∀ u ∈ Submodule.span ℝ (Set.range (existsEncArr : ZmultiplesCarrier (Fin n) → V (Fin n))),
      ∀ r : ℝ, mvPolynomialIdeal π (FlipClosedCondition (r • u)) = logBound_19 (mvPolynomialIdeal π (r • u)) := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨q, rfl⟩ := hu
      intro r
      rw [FlipClosedCondition.map_smul, hT, mulCommSmulDefEq_3, mulCommSmulDefEq_3, map_smul]
    | zero => intro r; simp
    | add u w _ _ hu hw =>
      intro r
      simp only [smul_add, map_add]
      rw [hu r, hw r]
    | smul s u _ hu =>
      intro r
      rw [smul_smul]
      exact hu (r * s)
  simpa using key v (by rw [topIdentity_38]; exact Submodule.mem_top) 1

theorem subEqW (zmultiplesCarrier_2 : ZmultiplesCarrier (Fin g) →ₗ[ℚ] ZmultiplesCarrier (Fin G)) (finiteIndexInProof_55 : V (Fin g) →ₗ[ℝ] V (Fin G))
    (hψ : ∀ a, finiteIndexInProof_55 (existsEncArr a) = existsEncArr (zmultiplesCarrier_2 a)) (φQ : ZmultiplesCarrier (Fin g') →ₗ[ℚ] ZmultiplesCarrier (Fin G)) (finiteIndexInProof_29 : V (Fin g') →ₗ[ℝ] V (Fin G))
    (hφ : ∀ a, finiteIndexInProof_29 (existsEncArr a) = existsEncArr (φQ a)) (w : ZmultiplesCarrier (Fin G)) (x : V (Fin g)) (y : V (Fin g'))
    (h : finiteIndexInProof_55 x - finiteIndexInProof_29 y = existsEncArr w) : ∃ x₀ y₀, zmultiplesCarrier_2 x₀ - φQ y₀ = w := by
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℝ)
    (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  have h1 : π 1 = 1 := by simpa using LinearMap.congr_fun hπ 1
  refine ⟨mvPolynomialIdeal π x, mvPolynomialIdeal π y, ?_⟩
  rw [← logBoundIdentity_10 π zmultiplesCarrier_2 finiteIndexInProof_55 hψ, ← logBoundIdentity_10 π φQ finiteIndexInProof_29 hφ, ← map_sub, h, ← one_smul ℝ (existsEncArr w),
    mulCommSmulDefEq_3, h1, one_smul]

theorem xMemSubmodule_11 (zmultiplesCarrier_2 : ZmultiplesCarrier (Fin g) →ₗ[ℚ] ZmultiplesCarrier (Fin G)) (finiteIndexInProof_55 : V (Fin g) →ₗ[ℝ] V (Fin G))
    (hψ : ∀ a, finiteIndexInProof_55 (existsEncArr a) = existsEncArr (zmultiplesCarrier_2 a)) (φQ : ZmultiplesCarrier (Fin g') →ₗ[ℚ] ZmultiplesCarrier (Fin G)) (finiteIndexInProof_29 : V (Fin g') →ₗ[ℝ] V (Fin G))
    (hφ : ∀ a, finiteIndexInProof_29 (existsEncArr a) = existsEncArr (φQ a)) (x : V (Fin g)) (y : V (Fin g')) (h : finiteIndexInProof_55 x = finiteIndexInProof_29 y) :
    x ∈ Submodule.span ℝ (existsEncArr '' ((LinearMap.range φQ).comap zmultiplesCarrier_2 : Set (ZmultiplesCarrier (Fin g)))) := by
  classical
  let B := Module.Basis.ofVectorSpace ℚ ℝ
  have hU : ∀ b, mvPolynomialIdeal (B.coord b) x ∈ (LinearMap.range φQ).comap zmultiplesCarrier_2 := fun b =>
    Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨mvPolynomialIdeal (B.coord b) y, by
      rw [← logBoundIdentity_10 _ φQ finiteIndexInProof_29 hφ, ← h, logBoundIdentity_10 _ zmultiplesCarrier_2 finiteIndexInProof_55 hψ]⟩)
  let S := Finset.univ.biUnion fun j => (B.repr (x.1 j)).support ∪ (B.repr (x.2 j)).support
  have key : ∀ t : ℝ, (B.repr t).support ⊆ S → t = ∑ b ∈ S, B b * (B.repr t b : ℝ) := by
    intro t ht
    conv_lhs => rw [← B.linearCombination_repr t, Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset _ ht (fun i a => a • B i) (fun i _ => zero_smul ℚ (B i))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Rat.smul_def, mul_comm]
  have hx : x = ∑ b ∈ S, B b • existsEncArr (mvPolynomialIdeal (B.coord b) x) := by
    ext j
    · simpa [mvPolynomialIdeal, existsEncArr, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply] using key (x.1 j) fun b hb =>
        Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_union_left _ hb⟩
    · simpa [mvPolynomialIdeal, existsEncArr, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply] using key (x.2 j) fun b hb =>
        Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, Finset.mem_union_right _ hb⟩
  rw [hx]
  exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hU b, rfl⟩)

end ExplicitAbelianVarieties.ThetaHeights.RealRangeCondition
