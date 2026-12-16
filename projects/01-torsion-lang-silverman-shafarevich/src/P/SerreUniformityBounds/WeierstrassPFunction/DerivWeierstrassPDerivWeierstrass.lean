module
public import P.SzpiroConjecture.MinimalDiscriminants.TwoCubic

@[expose] public section

namespace Corollaries

open Filter Topology

variable (L : PeriodPair)

private lemma latticeCountable : (L.lattice : Set ℂ).Countable :=
  Set.countable_coe_iff.mp L.latticeEquivProd.injective.countable

private lemma isPreconnectedInProof_5 {s : Set ℂ} (hs : s.Countable) :
    IsPreconnected sᶜ :=
  (hs.isConnected_compl_of_one_lt_rank (by
    rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)).isPreconnected

private lemma addMemLattice (z : ℂ) :
    {u : ℂ | z + u ∈ L.lattice}.Countable :=
  ((latticeCountable L).preimage_of_injOn (add_right_injective z).injOn :)

private lemma isOpenLattice_2 : IsOpen ((L.lattice : Set ℂ)ᶜ) :=
  L.isClosed_lattice.isOpen_compl

private lemma hasDerivAtWeierstrassP {v : ℂ} (hvImpl : v ∉ L.lattice) :
    HasDerivAt L.weierstrassP (L.derivWeierstrassP v) v := by
  have := ((L.differentiableOn_weierstrassP v hvImpl).differentiableAt
    ((isOpenLattice_2 L).mem_nhds hvImpl)).hasDerivAt
  rwa [PeriodPair.deriv_weierstrassP] at this

private lemma differentiableAtDerivWeierstrassP {v : ℂ} (hvImpl : v ∉ L.lattice) :
    DifferentiableAt ℂ L.derivWeierstrassP v :=
  (L.differentiableOn_derivWeierstrassP v hvImpl).differentiableAt
    ((isOpenLattice_2 L).mem_nhds hvImpl)

private lemma derivWeierstrassPEqZero_2 {v : ℂ} (hvImpl : v ∉ L.lattice) :
    L.derivWeierstrassP v * (deriv L.derivWeierstrassP v - (6 * L.weierstrassP v ^ 2 - L.g₂ / 2))
      = 0 := by
  have h1 : HasDerivAt (fun u => L.derivWeierstrassP u ^ 2)
      (((2 : ℕ) : ℂ) * L.derivWeierstrassP v ^ (2 - 1) * deriv L.derivWeierstrassP v) v :=
    ((differentiableAtDerivWeierstrassP L) hvImpl).hasDerivAt.pow 2
  have hP := (hasDerivAtWeierstrassP L) hvImpl
  have h2 : HasDerivAt (fun u => 4 * L.weierstrassP u ^ 3 - L.g₂ * L.weierstrassP u - L.g₃)
      (4 * (((3 : ℕ) : ℂ) * L.weierstrassP v ^ (3 - 1) * L.derivWeierstrassP v)
        - L.g₂ * L.derivWeierstrassP v) v :=
    (((hP.pow 3).const_mul 4).sub (hP.const_mul L.g₂)).sub_const L.g₃
  have heq : (fun u => L.derivWeierstrassP u ^ 2) =ᶠ[𝓝 v]
      (fun u => 4 * L.weierstrassP u ^ 3 - L.g₂ * L.weierstrassP u - L.g₃) := by
    filter_upwards [(isOpenLattice_2 L).mem_nhds hvImpl] with u hu
    exact L.derivWeierstrassP_sq u hu
  have := h1.unique (h2.congr_of_eventuallyEq heq)
  push_cast at this
  linear_combination (1 / 2 : ℂ) * this

private lemma latticeEqA (a : ℂ) :
    ¬ ∀ x ∉ L.lattice, L.weierstrassP x = a := by
  intro h
  have hcongrImpl : L.weierstrassP =ᶠ[𝓝[≠] 0] fun _ => a := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0)] with u hu hu'
    exact h u (fun hl => hu' ⟨hl, hu⟩)
  have h2 := L.order_weierstrassP 0 (zero_mem _)
  rw [meromorphicOrderAt_congr hcongrImpl] at h2
  have h3 := (analyticAt_const (v := a) (x := (0 : ℂ))).meromorphicOrderAt_nonneg
  rw [h2] at h3
  exact absurd h3 (by decide)

private lemma derivWeierstrassPIdentity_3 {v : ℂ} (hvImpl : v ∉ L.lattice) :
    ¬ L.derivWeierstrassP =ᶠ[𝓝 v] 0 := by
  intro h
  have hz := L.analyticOnNhd_derivWeierstrassP.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnectedInProof_5 (latticeCountable L)) hvImpl h
  obtain ⟨a, ha⟩ := (isOpenLattice_2 L).exists_is_const_of_deriv_eq_zero
    (isPreconnectedInProof_5 (latticeCountable L)) L.differentiableOn_weierstrassP
    (by rw [PeriodPair.deriv_weierstrassP]; exact hz)
  exact (latticeEqA L) a ha

private lemma derivEqWeierstrassP {v : ℂ} (hvImpl : v ∉ L.lattice) :
    deriv L.derivWeierstrassP v = 6 * L.weierstrassP v ^ 2 - L.g₂ / 2 := by
  set E : ℂ → ℂ := fun u => deriv L.derivWeierstrassP u - (6 * L.weierstrassP u ^ 2 - L.g₂ / 2)
  have hE : AnalyticAt ℂ E v := by
    have h1 : AnalyticAt ℂ (deriv L.derivWeierstrassP) v :=
      (L.analyticOnNhd_derivWeierstrassP v hvImpl).deriv
    have h2 := L.analyticOnNhd_weierstrassP v hvImpl
    fun_prop
  have hD := L.analyticOnNhd_derivWeierstrassP v hvImpl
  have htop : analyticOrderAt (L.derivWeierstrassP * E) v = ⊤ := by
    rw [analyticOrderAt_eq_top]
    filter_upwards [(isOpenLattice_2 L).mem_nhds hvImpl] with u hu
    exact (derivWeierstrassPEqZero_2 L) hu
  rw [analyticOrderAt_mul hD hE, ENat.add_eq_top] at htop
  rcases htop with h | h
  · exact absurd (analyticOrderAt_eq_top.mp h) ((derivWeierstrassPIdentity_3 L) hvImpl)
  · exact sub_eq_zero.mp (analyticOrderAt_eq_top.mp h).self_of_nhds

private lemma analyticAtGtWeierstrassP {z u : ℂ} (hu : z + u ∉ L.lattice) :
    AnalyticAt ℂ (fun v => L.weierstrassP (z + v)) u :=
  (L.analyticOnNhd_weierstrassP (z + u) hu).comp (by fun_prop : AnalyticAt ℂ (fun v => z + v) u)

private lemma analyticAtGtDerivWeierstrassP {z u : ℂ} (hu : z + u ∉ L.lattice) :
    AnalyticAt ℂ (fun v => L.derivWeierstrassP (z + v)) u :=
  (L.analyticOnNhd_derivWeierstrassP (z + u) hu).comp
    (by fun_prop : AnalyticAt ℂ (fun v => z + v) u)

private lemma derivEqDerivWeierstrassP {z w u : ℂ} (hz : z + u ∉ L.lattice)
    (hw : w + u ∉ L.lattice) :
    deriv (fun v => L.weierstrassP (z + v) - L.weierstrassP (w + v)) u =
      L.derivWeierstrassP (z + u) - L.derivWeierstrassP (w + u) := by
  rw [deriv_fun_sub (analyticAtGtWeierstrassP L hz).differentiableAt
    (analyticAtGtWeierstrassP L hw).differentiableAt, deriv_comp_const_add,
    deriv_comp_const_add, PeriodPair.deriv_weierstrassP]

private lemma weierstrassPIdentity_7 {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hP : L.weierstrassP z = L.weierstrassP w)
    (hD : L.derivWeierstrassP z = L.derivWeierstrassP w) :
    (fun v => L.weierstrassP (z + v) - L.weierstrassP (w + v)) =ᶠ[𝓝 0] 0 := by
  set d : ℂ → ℂ := fun v => L.weierstrassP (z + v) - L.weierstrassP (w + v) with hd
  set s : ℂ → ℂ := fun v => 6 * (L.weierstrassP (z + v) + L.weierstrassP (w + v))
  have hU : ∀ᶠ u in 𝓝 (0 : ℂ), z + u ∉ L.lattice ∧ w + u ∉ L.lattice := by
    have h1 : ∀ᶠ u in 𝓝 (0 : ℂ), z + u ∉ L.lattice :=
      ((isOpenLattice_2 L).preimage (by fun_prop : Continuous fun u : ℂ => z + u)).mem_nhds
        (by simpa using hz)
    have h2 : ∀ᶠ u in 𝓝 (0 : ℂ), w + u ∉ L.lattice :=
      ((isOpenLattice_2 L).preimage (by fun_prop : Continuous fun u : ℂ => w + u)).mem_nhds
        (by simpa using hw)
    exact h1.and h2
  have hz0Impl : z + 0 ∉ L.lattice := by simpa using hz
  have hw0 : w + 0 ∉ L.lattice := by simpa using hw
  have hdA : AnalyticAt ℂ d 0 :=
    (analyticAtGtWeierstrassP L hz0Impl).sub (analyticAtGtWeierstrassP L hw0)
  have hsA : AnalyticAt ℂ s 0 := by
    have := analyticAtGtWeierstrassP L hz0Impl
    have := analyticAtGtWeierstrassP L hw0
    fun_prop
  have ratFunc_86 : deriv (deriv d) =ᶠ[𝓝 0] s * d := by
    filter_upwards [hU.eventually_nhds] with u hu
    obtain ⟨hzu, hwu⟩ := hu.self_of_nhds
    have hloc : deriv d =ᶠ[𝓝 u]
        fun v => L.derivWeierstrassP (z + v) - L.derivWeierstrassP (w + v) := by
      filter_upwards [hu] with v hvImpl
      exact derivEqDerivWeierstrassP L hvImpl.1 hvImpl.2
    rw [hloc.deriv_eq, deriv_fun_sub (analyticAtGtDerivWeierstrassP L hzu).differentiableAt
      (analyticAtGtDerivWeierstrassP L hwu).differentiableAt, deriv_comp_const_add,
      deriv_comp_const_add, derivEqWeierstrassP L hzu, derivEqWeierstrassP L hwu]
    simp only [Pi.mul_apply, s, hd]
    ring
  have hallImpl : ∀ n : ℕ, iteratedDeriv n d 0 = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n, ih with
      | 0, _ => simp [hd, hP]
      | 1, _ =>
        rw [iteratedDeriv_one, hd, derivEqDerivWeierstrassP L hz0Impl hw0]
        simp [hD]
      | m + 2, ih =>
        rw [iteratedDeriv_succ', iteratedDeriv_succ', ratFunc_86.iteratedDeriv_eq]
        have hle : ((m + 2 : ℕ) : ℕ∞) ≤ analyticOrderAt d 0 :=
          (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hdA).mpr ih
        have hle' : ((m + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (s * d) 0 := by
          rw [analyticOrderAt_mul hsA hdA]
          exact le_trans (by exact_mod_cast (by omega : m + 1 ≤ m + 2)) (hle.trans le_add_self)
        exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hsA.mul hdA)).mp hle' m
          (by omega)
  have htop : analyticOrderAt d 0 = ⊤ := by
    rw [ENat.eq_top_iff_forall_ge]
    intro m
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hdA).mpr fun i _ => hallImpl i
  exact analyticOrderAt_eq_top.mp htop

private lemma subMemLattice_2 {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hP : L.weierstrassP z = L.weierstrassP w)
    (hD : L.derivWeierstrassP z = L.derivWeierstrassP w) : z - w ∈ L.lattice := by
  by_contra hzw
  set d : ℂ → ℂ := fun v => L.weierstrassP (z + v) - L.weierstrassP (w + v) with hd
  set U : Set ℂ := ({u : ℂ | z + u ∈ L.lattice} ∪ {u : ℂ | w + u ∈ L.lattice})ᶜ with hUdef
  have hUc : IsPreconnected U :=
    isPreconnectedInProof_5 ((addMemLattice L z).union (addMemLattice L w))
  have hMetricIdentity_5 : (0 : ℂ) ∈ U := by simp [hUdef, hz, hw]
  have hdA : AnalyticOnNhd ℂ d U := by
    intro u hu
    simp only [hUdef, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or] at hu
    exact (analyticAtGtWeierstrassP L hu.1).sub (analyticAtGtWeierstrassP L hu.2)
  have hEqImpl := hdA.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc hMetricIdentity_5
    (weierstrassPIdentity_7 L hz hw hP hD)
  have hwz : w - z + 0 ∉ L.lattice := by
    rw [add_zero]
    intro h
    exact hzw (by simpa using neg_mem h)
  have hcongrImpl : L.weierstrassP =ᶠ[𝓝[≠] 0] fun v => L.weierstrassP (w - z + v) := by
    have valuationAlgebraMap_5 : ∀ᶠ v in 𝓝 (0 : ℂ), w - z + v ∉ L.lattice :=
      ((isOpenLattice_2 L).preimage
        (by fun_prop : Continuous fun v : ℂ => w - z + v)).mem_nhds hwz
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
      mem_nhdsWithin_of_mem_nhds valuationAlgebraMap_5] with v hvImpl hv' hv''
    have algebraMapInProof_161 : v ∉ L.lattice := fun hl => hv' ⟨hl, hvImpl⟩
    have hmem : v - z ∈ U := by
      simp only [hUdef, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or]
      refine ⟨by simpa using algebraMapInProof_161, ?_⟩
      have : w + (v - z) = w - z + v := by ring
      rw [this]; exact hv''
    have := hEqImpl hmem
    simp only [hd, Pi.zero_apply, sub_eq_zero] at this
    have e1 : z + (v - z) = v := by ring
    have e2 : w + (v - z) = w - z + v := by ring
    rwa [e1, e2] at this
  have h2 := L.order_weierstrassP 0 (zero_mem _)
  rw [meromorphicOrderAt_congr hcongrImpl] at h2
  have h3 := (analyticAtGtWeierstrassP L hwz).meromorphicOrderAt_nonneg
  rw [h2] at h3
  exact absurd h3 (by decide)

private lemma weierstrassPEqX (x : ℂ) : ∃ z ∉ L.lattice, L.weierstrassP z = x := by
  by_contra hNeInProof
  push Not at hNeInProof
  set g : ℂ → ℂ := (L.weierstrassP + fun _ => -x)⁻¹ with hg
  set F : ℂ → ℂ := ((L.lattice : Set ℂ)ᶜ).indicator g with hF
  have hgvImpl : ∀ v, g v = (L.weierstrassP v - x)⁻¹ := fun v => by
    simp [hg, sub_eq_add_neg]
  have hA : ∀ u, AnalyticAt ℂ F u := by
    intro u
    by_cases hu : u ∈ L.lattice
    · refine AnalyticAt.of_meromorphicOrderAt_pos ?_ (by simp [hF, hu])
      have hcongrImpl : F =ᶠ[𝓝[≠] u] g := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds u)] with v hvImpl hv'
        exact Set.indicator_of_mem
          (show v ∈ (L.lattice : Set ℂ)ᶜ from fun hl => hv' ⟨hl, hvImpl⟩) g
      rw [meromorphicOrderAt_congr hcongrImpl, hg, meromorphicOrderAt_inv,
        meromorphicOrderAt_add_eq_left_of_lt (by fun_prop), L.order_weierstrassP u hu]
      · decide
      · rw [L.order_weierstrassP u hu]
        classical
        rw [meromorphicOrderAt_const]
        split_ifs <;> decide
    · have hne' : L.weierstrassP u - x ≠ 0 := sub_ne_zero.mpr (hNeInProof u hu)
      have hFactorialBound : AnalyticAt ℂ g u := by
        have h1 := (L.analyticOnNhd_weierstrassP u hu).sub (analyticAt_const (v := x))
        exact (h1.inv hne').congr (Eventually.of_forall fun v => (hgvImpl v).symm)
      refine hFactorialBound.congr ?_
      filter_upwards [(isOpenLattice_2 L).mem_nhds hu] with v hvImpl
      exact (Set.indicator_of_mem hvImpl g).symm
  have hdiff : Differentiable ℂ F := fun u => (hA u).differentiableAt
  have hper : ∀ z w, w ∈ L.lattice → F (z + w) = F z := by
    intro z w hw
    have hiff : z + w ∈ L.lattice ↔ z ∈ L.lattice :=
      L.lattice.toAddSubgroup.add_mem_cancel_right hw
    by_cases hz : z ∈ L.lattice
    · simp [hF, hz, hiff.mpr hz]
    · have hzw : z + w ∉ L.lattice := fun h => hz (hiff.mp h)
      rw [hF, Set.indicator_of_mem hzw, Set.indicator_of_mem hz, hgvImpl, hgvImpl,
        show z + w = z + ((⟨w, hw⟩ : L.lattice) : ℂ) from rfl, L.weierstrassP_add_coe]
  have hbdd := (IsZLattice.isCompact_range_of_periodic L.lattice F hdiff.continuous hper).isBounded
  have hconst := hdiff.apply_eq_apply_of_bounded hbdd (L.ω₁ / 2) 0
  have h0 : F 0 = 0 := by simp [hF, zero_mem]
  have hExpBound_9 := L.ω₁_div_two_notMem_lattice
  rw [h0, hF, Set.indicator_of_mem hExpBound_9, hgvImpl] at hconst
  exact inv_ne_zero (sub_ne_zero.mpr (hNeInProof _ hExpBound_9)) hconst

theorem derivWeierstrassPDerivWeierstrass : PeriodPairLatticeCondition := by
  intro L
  refine ⟨weierstrassPEqX L, fun z hz w hw hP => ?_⟩
  have hsq : L.derivWeierstrassP z ^ 2 = L.derivWeierstrassP w ^ 2 := by
    rw [L.derivWeierstrassP_sq z hz, L.derivWeierstrassP_sq w hw, hP]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hD | hD
  · exact Or.inl (subMemLattice_2 L hz hw hP hD)
  · right
    have hw' : -w ∉ L.lattice := fun h => hw (by simpa using neg_mem h)
    have := subMemLattice_2 L hz hw' (by rw [hP, PeriodPair.weierstrassP_neg])
      (by rw [hD, PeriodPair.derivWeierstrassP_neg])
    simpa using this

end Corollaries
