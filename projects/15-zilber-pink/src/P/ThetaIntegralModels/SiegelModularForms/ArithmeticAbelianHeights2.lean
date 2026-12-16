module
public import Mathlib

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Filter Topology Metric

variable {ι X : Type*} [Fintype ι]

def arithmeticAbelianHeights_193 (w : X → ι → ℂ) (y : X → ℂ) (w₀ : ι → ℂ) : Set ℂ := {v | ∃ x, w x = w₀ ∧ y x = v}

omit [Fintype ι] in
theorem mvPolynomialEval_34 (P : Polynomial (MvPolynomial ι ℂ)) (w₀ : ι → ℂ) (v : ℂ)
    (hvImpl : (P.map (MvPolynomial.eval w₀)).derivative.eval v ≠ 0) :
    ∀ᶠ q : (ι → ℂ) × ℂ × ℂ in 𝓝 (w₀, v, v), (P.map (MvPolynomial.eval q.1)).eval q.2.1 = 0 →
      (P.map (MvPolynomial.eval q.1)).eval q.2.2 = 0 → q.2.1 = q.2.2 := by
  set n := P.natDegree + 1 with hn
  have hdegImpl : ∀ a : ι → ℂ, (P.map (MvPolynomial.eval a)).natDegree < n :=
    fun a => lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_self _)
  let R : (ι → ℂ) × ℂ × ℂ → ℂ := fun q => ∑ j ∈ Finset.range n,
    MvPolynomial.eval q.1 (P.coeff j) * ∑ k ∈ Finset.range j, q.2.1 ^ k * q.2.2 ^ (j - 1 - k)
  have hR : Continuous R :=
    continuous_finsetSum _ fun j _ => ((MvPolynomial.continuous_eval _).comp continuous_fst).mul
      (continuous_finsetSum _ fun k _ => by fun_prop)
  have logHeightLeFinrank : ∀ (a : ι → ℂ) (t : ℂ), (P.map (MvPolynomial.eval a)).eval t =
      ∑ j ∈ Finset.range n, MvPolynomial.eval a (P.coeff j) * t ^ j := by
    intro a t
    rw [Polynomial.eval_eq_sum_range' (hdegImpl a)]
    simp [Polynomial.coeff_map]
  have hR0Impl : R (w₀, v, v) ≠ 0 := by
    convert hvImpl using 1
    rw [Polynomial.derivative_eval, Polynomial.sum_over_range' _ (by simp) n (hdegImpl w₀)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.coeff_map, mul_assoc]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ => v ^ (j - 1)) fun k hk => by
      rw [← pow_add]
      congr 1
      have := Finset.mem_range.1 hk
      omega]
    simp
  have hsub : ∀ q : (ι → ℂ) × ℂ × ℂ, (P.map (MvPolynomial.eval q.1)).eval q.2.1 -
      (P.map (MvPolynomial.eval q.1)).eval q.2.2 = R q * (q.2.1 - q.2.2) := by
    intro q
    rw [logHeightLeFinrank, logHeightLeFinrank, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, geom_sum₂_mul, mul_sub]
  filter_upwards [hR.continuousAt.eventually_ne hR0Impl] with q hq h1 h2
  have h := hsub q
  rw [h1, h2, sub_self] at h
  exact sub_eq_zero.1 ((mul_eq_zero.1 h.symm).resolve_left hq)

theorem univLeCard_2 (s : Finset ℂ) (j : ℕ) {B : ℝ} (h : ∀ v ∈ s, ‖v‖ ≤ B) :
    ‖s.val.esymm j‖ ≤ s.card.choose j * B ^ j := by
  have he := Finset.esymm_map_val id s j
  rw [Multiset.map_id] at he
  rw [he]
  calc ‖∑ t ∈ s.powersetCard j, ∏ i ∈ t, id i‖ ≤ ∑ t ∈ s.powersetCard j, ‖∏ i ∈ t, id i‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ s.powersetCard j, B ^ j := Finset.sum_le_sum fun t ht => by
        have ht' := Finset.mem_powersetCard.1 ht
        rw [norm_prod, ← ht'.2, ← Finset.prod_const]
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i hi => h i (ht'.1 hi)
    _ = s.card.choose j * B ^ j := by rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]

private theorem differentiableAtIdentity_5 (w : X → ι → ℂ) (y : X → ℂ) (w₀ : ι → ℂ)
    (P : Polynomial (MvPolynomial ι ℂ)) (oneLeExpExp : ∀ x, (P.map (MvPolynomial.eval (w x))).eval (y x) = 0)
    (hfin : (arithmeticAbelianHeights_193 w y w₀).Finite)
    (hderImpl : ∀ x, w x = w₀ → (P.map (MvPolynomial.eval w₀)).derivative.eval (y x) ≠ 0)
    (hloc : ∀ x, w x = w₀ → ∃ r > 0, ∃ β : (ι → ℂ) → ℂ, DifferentiableOn ℂ β (ball w₀ r) ∧
      β w₀ = y x ∧ ∀ u ∈ ball w₀ r, ∃ x', w x' = u ∧ y x' = β u)
    (hprop : ∀ s : ℕ → X, Tendsto (fun k => w (s k)) atTop (𝓝 w₀) →
      ∃ x₀, w x₀ = w₀ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => y (s (φ k))) atTop (𝓝 (y x₀))) :
    ∃ (S : Finset ℂ) (β : ℂ → (ι → ℂ) → ℂ), (S : Set ℂ) = arithmeticAbelianHeights_193 w y w₀ ∧
      (∀ v ∈ S, DifferentiableAt ℂ (β v) w₀) ∧ ∀ᶠ w₁ in 𝓝 w₀,
        arithmeticAbelianHeights_193 w y w₁ = ↑(S.image fun v => β v w₁) ∧ Set.InjOn (fun v => β v w₁) S := by
  classical
  set S := hfin.toFinset with hS
  have hSV : (S : Set ℂ) = arithmeticAbelianHeights_193 w y w₀ := hfin.coe_toFinset
  have hbrImpl : ∀ v ∈ S, ∃ r : ℝ, ∃ β : (ι → ℂ) → ℂ, 0 < r ∧ DifferentiableOn ℂ β (ball w₀ r) ∧ β w₀ = v ∧
      (∀ u ∈ ball w₀ r, ∃ x', w x' = u ∧ y x' = β u) ∧
      (P.map (MvPolynomial.eval w₀)).derivative.eval v ≠ 0 := by
    intro v hvImpl
    rw [hfin.mem_toFinset] at hvImpl
    obtain ⟨x, hx, rfl⟩ := hvImpl
    obtain ⟨r, hr, β, hβ, hInrIdentity_9, hLatticeEqBy⟩ := hloc x hx
    exact ⟨r, β, hr, hβ, hInrIdentity_9, hLatticeEqBy, hderImpl x hx⟩
  choose! r β hr hSqrtBound_3 filterInProof_54 hLatticeEqBy hd using hbrImpl
  have hDifferentiableAtIdentity_18 : ∀ v ∈ S, DifferentiableAt ℂ (β v) w₀ := fun v hvImpl =>
    (hSqrtBound_3 v hvImpl).differentiableAt (ball_mem_nhds w₀ (hr v hvImpl))
  have huniq : ∀ v ∈ S, ∃ η > 0, ∀ (a : ι → ℂ) (t t' : ℂ), dist a w₀ < η → dist t v < η → dist t' v < η →
      (P.map (MvPolynomial.eval a)).eval t = 0 → (P.map (MvPolynomial.eval a)).eval t' = 0 → t = t' := by
    intro v hvImpl
    obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 (mvPolynomialEval_34 P w₀ v (hd v hvImpl))
    refine ⟨η, hη, fun a t t' ha ht ht' h1 h2 => h (y := (a, t, t')) ?_ h1 h2⟩
    simp only [Prod.dist_eq, max_lt_iff]
    exact ⟨ha, ht, ht'⟩
  choose! η hη hByIdentity_6 using huniq
  have hsep : ∀ v ∈ S, ∀ v' ∈ S, ∀ᶠ ε in 𝓝 (0 : ℝ), v ≠ v' → 2 * ε < dist v v' := by
    intro v _ v' _
    by_cases hvv : v = v'
    · exact Eventually.of_forall fun _ h => absurd hvv h
    · have ht : Tendsto (fun ε : ℝ => 2 * ε) (𝓝 0) (𝓝 0) :=
        (by fun_prop : Continuous fun ε : ℝ => 2 * ε).tendsto' 0 0 (by simp)
      exact (ht.eventually (gt_mem_nhds (dist_pos.2 hvv))).mono fun _ h _ => h
  obtain ⟨ε, hε, hAndInProof_3, hPowIdentity_72⟩ : ∃ ε : ℝ, 0 < ε ∧ (∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → 2 * ε < dist v v') ∧
      ∀ v ∈ S, ε < η v := by
    have hallImpl : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ (∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → 2 * ε < dist v v') ∧
        ∀ v ∈ S, ε < η v := by
      refine eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds ?_)
      exact ((eventually_all_finset S).2 fun v hvImpl => (eventually_all_finset S).2 fun v' hv' =>
        hsep v hvImpl v' hv').and ((eventually_all_finset S).2 fun v hvImpl => gt_mem_nhds (hη v hvImpl))
    exact hallImpl.exists
  have valuationAlgebraMap_5 : ∃ ρ > 0, ∀ x, dist (w x) w₀ < ρ → ∃ v ∈ S, dist (y x) v < ε := by
    by_contra! hcon
    choose s hs1 hs2Impl using fun k : ℕ => hcon (1 / ((k : ℝ) + 1)) Nat.one_div_pos_of_nat
    have ht : Tendsto (fun k => w (s k)) atTop (𝓝 w₀) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun k => (hs1 k).le) tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨x₀, hx₀, φ, -, hy⟩ := hprop s ht
    have hmem : y x₀ ∈ S := by
      rw [hfin.mem_toFinset]
      exact ⟨x₀, hx₀, rfl⟩
    obtain ⟨k, hk⟩ := (hy.eventually (ball_mem_nhds (y x₀) hε)).exists
    exact absurd (hs2Impl (φ k) (y x₀) hmem) (not_le.2 (mem_ball.1 hk))
  obtain ⟨ρ, hρ, aevalInProof_88⟩ := valuationAlgebraMap_5
  have hball : ∀ δ > 0, ∀ᶠ w₁ in 𝓝 w₀, dist w₁ w₀ < δ := fun δ hδ =>
    Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun _ h => h⟩
  have logHeightLeFinrank : ∀ᶠ w₁ in 𝓝 w₀, dist w₁ w₀ < ρ ∧
      ∀ v ∈ S, dist w₁ w₀ < r v ∧ dist w₁ w₀ < η v ∧ dist (β v w₁) v < ε := by
    refine (hball ρ hρ).and ((eventually_all_finset S).2 fun v hvImpl => ?_)
    refine (hball _ (hr v hvImpl)).and ((hball _ (hη v hvImpl)).and ?_)
    have hc := ((hDifferentiableAtIdentity_18 v hvImpl).continuousAt.eventually (ball_mem_nhds (β v w₀) hε))
    exact hc.mono fun w₁ h => by rwa [filterInProof_54 v hvImpl] at h
  refine ⟨S, β, hSV, hDifferentiableAtIdentity_18, logHeightLeFinrank.mono fun w₁ ⟨h1, h2⟩ => ?_⟩
  have hinj : Set.InjOn (fun v => β v w₁) S := by
    intro v hvImpl v' hv' heq
    by_contra hNeInProof
    have hs := hAndInProof_3 v hvImpl v' hv' hNeInProof
    have a1 := (h2 v hvImpl).2.2
    have a2 := (h2 v' hv').2.2
    have htriImpl : dist v v' ≤ dist (β v w₁) v + dist (β v' w₁) v' := by
      calc dist v v' ≤ dist v (β v w₁) + dist (β v w₁) v' := dist_triangle _ _ _
        _ = dist (β v w₁) v + dist (β v' w₁) v' := by
          simp only at heq
          rw [heq, dist_comm v]
    linarith
  refine ⟨Set.ext fun u => ⟨?_, ?_⟩, hinj⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨v, hvImpl, hRangeNotMem⟩ := aevalInProof_88 x (by rwa [hx])
    obtain ⟨x', hx', hy'⟩ := hLatticeEqBy v hvImpl w₁ (h2 v hvImpl).1
    have h1 : (P.map (MvPolynomial.eval w₁)).eval (y x) = 0 := by rw [← hx]; exact oneLeExpExp x
    have h2' : (P.map (MvPolynomial.eval w₁)).eval (β v w₁) = 0 := by rw [← hy', ← hx']; exact oneLeExpExp x'
    have := hByIdentity_6 v hvImpl w₁ (y x) (β v w₁) (h2 v hvImpl).2.1 (hRangeNotMem.trans (hPowIdentity_72 v hvImpl))
      ((h2 v hvImpl).2.2.trans (hPowIdentity_72 v hvImpl)) h1 h2'
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨v, hvImpl, this.symm⟩
  · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    rintro ⟨v, hvImpl, rfl⟩
    exact hLatticeEqBy v hvImpl w₁ (h2 v hvImpl).1

theorem existsToFinsetCard (w : X → ι → ℂ) (y : X → ℂ) {U : Set (ι → ℂ)} (hUo : IsOpen U)
    (hUc : IsPreconnected U) (hUn : U.Nonempty) (P : Polynomial (MvPolynomial ι ℂ))
    (oneLeExpExp : ∀ x, (P.map (MvPolynomial.eval (w x))).eval (y x) = 0)
    (hP : ∀ w₀ ∈ U, P.map (MvPolynomial.eval w₀) ≠ 0)
    (hderImpl : ∀ x, w x ∈ U → (P.map (MvPolynomial.eval (w x))).derivative.eval (y x) ≠ 0)
    (hloc : ∀ x, w x ∈ U → ∃ r > 0, ∃ β : (ι → ℂ) → ℂ, DifferentiableOn ℂ β (ball (w x) r) ∧
      β (w x) = y x ∧ ∀ u ∈ ball (w x) r, ∃ x', w x' = u ∧ y x' = β u)
    (hprop : ∀ w₀ ∈ U, ∀ s : ℕ → X, Tendsto (fun k => w (s k)) atTop (𝓝 w₀) →
      ∃ x₀, w x₀ = w₀ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k => y (s (φ k))) atTop (𝓝 (y x₀))) :
    ∃ K : ℕ, (∀ w₀ ∈ U, ∃ hf : (arithmeticAbelianHeights_193 w y w₀).Finite, hf.toFinset.card = K) ∧
      ∀ (j : ℕ) (F : (ι → ℂ) → ℂ), (∀ w₁ ∈ U, ∀ hf : (arithmeticAbelianHeights_193 w y w₁).Finite,
        F w₁ = hf.toFinset.val.esymm j) → DifferentiableOn ℂ F U := by
  classical
  have hfin : ∀ w₀ ∈ U, (arithmeticAbelianHeights_193 w y w₀).Finite := fun w₀ hw₀ =>
    (Polynomial.finite_setOfPred_isRoot (hP w₀ hw₀)).subset fun v ⟨x, hx, hvImpl⟩ => by
      subst hx hvImpl
      exact oneLeExpExp x
  have hl : ∀ w₀ ∈ U, ∃ (S : Finset ℂ) (β : ℂ → (ι → ℂ) → ℂ), (S : Set ℂ) = arithmeticAbelianHeights_193 w y w₀ ∧
      (∀ v ∈ S, DifferentiableAt ℂ (β v) w₀) ∧ ∀ᶠ w₁ in 𝓝 w₀,
        arithmeticAbelianHeights_193 w y w₁ = ↑(S.image fun v => β v w₁) ∧ Set.InjOn (fun v => β v w₁) S :=
    fun w₀ hw₀ => differentiableAtIdentity_5 w y w₀ P oneLeExpExp (hfin w₀ hw₀)
      (fun x hx => by subst hx; exact hderImpl x hw₀) (fun x hx => by subst hx; exact hloc x hw₀) (hprop w₀ hw₀)
  have hcard : ∀ w₀ ∈ U, ∀ᶠ w₁ in 𝓝 w₀, (arithmeticAbelianHeights_193 w y w₁).ncard = (arithmeticAbelianHeights_193 w y w₀).ncard := by
    intro w₀ hw₀
    obtain ⟨S, β, hS, -, logHeightLeFinrank⟩ := hl w₀ hw₀
    filter_upwards [logHeightLeFinrank] with w₁ h
    rw [h.1, ← hS, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_image_of_injOn h.2]
  obtain ⟨w', hw'⟩ := hUn
  refine ⟨(arithmeticAbelianHeights_193 w y w').ncard, fun w₀ hw₀ => ⟨hfin w₀ hw₀, ?_⟩, fun j F hF => ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ (hfin w₀ hw₀)]
    exact hUc.constant (f := fun a => (arithmeticAbelianHeights_193 w y a).ncard)
      (fun a ha => (continuousAt_const.congr ((hcard a ha).mono fun _ h => h.symm)).continuousWithinAt) hw₀ hw'
  · intro w₀ hw₀
    obtain ⟨S, β, -, hβ, logHeightLeFinrank⟩ := hl w₀ hw₀
    have hprodImpl : ∀ t : Finset ℂ, t ⊆ S → DifferentiableAt ℂ (fun w₁ => ∏ v ∈ t, β v w₁) w₀ := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; simp
      | insert a t ha ih =>
        intro hsub
        simp only [Finset.prod_insert ha]
        exact (hβ a (hsub (Finset.mem_insert_self a t))).mul (ih ((Finset.subset_insert a t).trans hsub))
    have hG : DifferentiableAt ℂ (fun w₁ => ∑ t ∈ S.powersetCard j, ∏ v ∈ t, β v w₁) w₀ :=
      DifferentiableAt.fun_sum fun t ht => hprodImpl t (Finset.mem_powersetCard.1 ht).1
    refine (hG.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [logHeightLeFinrank, hUo.mem_nhds hw₀] with w₁ h hw₁
    rw [hF w₁ hw₁ (hfin w₁ hw₁)]
    have ht : (hfin w₁ hw₁).toFinset = S.image fun v => β v w₁ := by
      ext u
      rw [Set.Finite.mem_toFinset, h.1, Finset.mem_coe]
    rw [ht, Finset.image_val_of_injOn h.2, Finset.esymm_map_val]

end Arithmetic.AbelianHeights
