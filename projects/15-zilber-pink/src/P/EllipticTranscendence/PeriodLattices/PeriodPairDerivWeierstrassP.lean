import Mathlib
import P.EllipticTranscendence.PeriodLattices.PeriodPairLattice

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.TidLePureIffTheory

open Filter Topology

noncomputable section


theorem latticeCountable_4 (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  refine (Set.countable_range (fun p : ℤ × ℤ => (p.1 : ℂ) * L.ω₁ + p.2 * L.ω₂)).mono ?_
  intro x hx
  obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.mp hx
  exact ⟨(m, n), h⟩

theorem isPreconnectedInProof_6 {S : Set ℂ} (hS : S.Countable) : IsPreconnected Sᶜ :=
  (hS.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected

theorem valueNeZero_395 {O : Set ℂ} (hc : IsPreconnected O) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F O) {p : ℂ} (hp : p ∈ O) (hFNotMemP : F p ≠ 0) {x : ℂ} (hx : x ∈ O) :
    ∀ᶠ z in 𝓝[≠] x, F z ≠ 0 := by
  rcases (hF x hx).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact absurd (hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hx h hp) hFNotMemP
  · exact h

theorem countableIdentity_4 {O : Set ℂ} (hc : IsPreconnected O) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F O) {p : ℂ} (hp : p ∈ O) (hFNotMemP : F p ≠ 0) :
    {z | z ∈ O ∧ F z = 0}.Countable := by
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  refine IsDiscrete.of_nhdsWithin fun x hx => ?_
  have h := valueNeZero_395 hc hF hp hFNotMemP hx.1
  rw [le_pure_iff, mem_nhdsWithin_iff_eventually]
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with z hz hzZ
  by_contra hNeInProof
  exact hz hNeInProof hzZ.2

theorem applyEqApplyOfBoundedIsZLatticeEq (L : PeriodPair) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hp : ∀ z, ∀ l ∈ L.lattice, g (z + l) = g z) (z w : ℂ) : g z = g w :=
  hg.apply_eq_apply_of_bounded (IsZLattice.isCompact_range_of_periodic L.lattice _
    hg.continuous fun z l hl => hp z l hl).isBounded z w

theorem periodPairEqWeierstrassPExcept_2 (L : PeriodPair) {l₀ : ℂ} (h : l₀ ∈ L.lattice) (z : ℂ) :
    PeriodPair.weierstrassP L z = L.weierstrassPExcept l₀ z + (1 / (z - l₀) ^ 2 - 1 / l₀ ^ 2) :=
  (L.weierstrassPExcept_add ⟨l₀, h⟩ z).symm

theorem periodPairIdentity_11 (L : PeriodPair) (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    PeriodPair.weierstrassP L (z + l) = PeriodPair.weierstrassP L z :=
  L.weierstrassP_add_coe z ⟨l, hl⟩

theorem periodPairIdentity_13 (L : PeriodPair) (z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    PeriodPair.derivWeierstrassP L (z + l) = PeriodPair.derivWeierstrassP L z :=
  L.derivWeierstrassP_add_coe z ⟨l, hl⟩

theorem latticeEqX0 (L : PeriodPair) (x0 : ℂ) :
    ∃ z : ℂ, z ∉ L.lattice ∧ PeriodPair.weierstrassP L z = x0 := by
  classical
  by_contra hcon
  push Not at hcon
  set g : ℂ → ℂ := fun z => if z ∈ L.lattice then 0 else (PeriodPair.weierstrassP L z - x0)⁻¹
    with hgdef
  have hdiff : Differentiable ℂ g := by
    intro z
    by_cases hz : z ∈ L.lattice
    · have hQ : AnalyticAt ℂ (L.weierstrassPExcept z) z := L.analyticAt_weierstrassPExcept z
      have hA : AnalyticAt ℂ (fun u => (u - z) ^ 2 /
          (1 + (u - z) ^ 2 * (L.weierstrassPExcept z u - 1 / z ^ 2 - x0))) z := by
        apply AnalyticAt.div (by fun_prop) (by fun_prop)
        simp
      refine (hA.congr ?_).differentiableAt
      filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds z] with u hu
      by_cases hDistLeO : u = z
      · subst hDistLeO; simp [hgdef, hz]
      · have hIntegrableIdentity : u ∉ L.lattice := fun h => hu ⟨h, hDistLeO⟩
        have hsub : u - z ≠ 0 := sub_ne_zero.mpr hDistLeO
        have hrel : PeriodPair.weierstrassP L u - x0 =
            (1 + (u - z) ^ 2 * (L.weierstrassPExcept z u - 1 / z ^ 2 - x0)) / (u - z) ^ 2 := by
          rw [periodPairEqWeierstrassPExcept_2 L hz u]
          field_simp
          ring
        simp only [hgdef, hIntegrableIdentity, if_false]
        rw [hrel, inv_div]
    · have hA : AnalyticAt ℂ (fun u => (PeriodPair.weierstrassP L u - x0)⁻¹) z :=
        ((L.analyticOnNhd_weierstrassP z hz).sub analyticAt_const).inv
          (sub_ne_zero.mpr (hcon z hz))
      refine (hA.congr ?_).differentiableAt
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with u hu
      have hu' : u ∉ L.lattice := hu
      simp [hgdef, hu']
  have hper : ∀ z, ∀ l ∈ L.lattice, g (z + l) = g z := by
    intro z l hl
    have hmem : z + l ∈ L.lattice ↔ z ∈ L.lattice := L.lattice.add_mem_iff_left hl
    simp only [hgdef, hmem, periodPairIdentity_11 L z hl]
  have h1 := applyEqApplyOfBoundedIsZLatticeEq L hdiff hper (L.ω₁ / 2) 0
  have hn : L.ω₁ / 2 ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  simp only [hgdef, hn, if_false, Submodule.zero_mem, if_true] at h1
  exact inv_ne_zero (sub_ne_zero.mpr (hcon _ hn)) h1


theorem periodPairIdentity_8 (L : PeriodPair) {G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) :
    ¬ (PeriodPair.weierstrassP L =ᶠ[𝓝[≠] 0] G) := by
  intro h
  have h1 := L.order_weierstrassP 0 (Submodule.zero_mem _)
  rw [meromorphicOrderAt_congr h] at h1
  have h2 := hG.meromorphicOrderAt_nonneg
  rw [h1] at h2
  have h3 : ((0 : ℤ) : WithTop ℤ) ≤ ((-2 : ℤ) : WithTop ℤ) := by simpa using h2
  exact absurd (WithTop.coe_le_coe.mp h3) (by norm_num)

theorem zNotMemLattice_3 (L : PeriodPair) : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∉ L.lattice := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0)] with z hz hz'
  exact fun h => hz' ⟨h, hz⟩

theorem latticeNeA (L : PeriodPair) (a : ℂ) :
    ∃ p, p ∉ L.lattice ∧ PeriodPair.weierstrassP L p ≠ a := by
  by_contra h
  push Not at h
  apply periodPairIdentity_8 L (analyticAt_const (v := a))
  filter_upwards [zNotMemLattice_3 L] with z hz
  exact h z hz

theorem latticeNeZero (L : PeriodPair) :
    ∃ p, p ∉ L.lattice ∧ PeriodPair.derivWeierstrassP L p ≠ 0 := by
  by_contra h
  push Not at h
  have hO : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hc : IsPreconnected (L.lattice : Set ℂ)ᶜ := isPreconnectedInProof_6 (latticeCountable_4 L)
  have hd : DifferentiableOn ℂ (PeriodPair.weierstrassP L) (L.lattice : Set ℂ)ᶜ :=
    L.differentiableOn_weierstrassP
  have hd' : Set.EqOn (deriv (PeriodPair.weierstrassP L)) 0 (L.lattice : Set ℂ)ᶜ := by
    intro z hz
    rw [PeriodPair.deriv_weierstrassP]
    exact h z hz
  obtain ⟨p, hp, hNeInProof⟩ := latticeNeA L (PeriodPair.weierstrassP L (L.ω₁ / 2))
  exact hNeInProof (hO.is_const_of_deriv_eq_zero hc hd hd' hp L.ω₁_div_two_notMem_lattice)

theorem hasDerivAtPeriodPair (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (PeriodPair.weierstrassP L) (PeriodPair.derivWeierstrassP L z) z := by
  have := (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt
  rwa [PeriodPair.deriv_weierstrassP] at this

theorem periodPairIdentity_19 (L : PeriodPair) {v : ℂ} (hvImpl : v ∉ L.lattice) :
    (fun z => PeriodPair.derivWeierstrassP L z ^ 2) =ᶠ[𝓝 v]
      (fun z => 4 * PeriodPair.weierstrassP L z ^ 3 - L.g₂ * PeriodPair.weierstrassP L z - L.g₃) := by
  filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hvImpl] with z hz
  exact L.derivWeierstrassP_sq z hz

theorem hasDerivAtPeriodPair_2 (L : PeriodPair) {u : ℂ} (hu : u ∉ L.lattice) :
    HasDerivAt (PeriodPair.derivWeierstrassP L)
      (6 * PeriodPair.weierstrassP L u ^ 2 - L.g₂ / 2) u := by
  have hA : AnalyticAt ℂ (PeriodPair.derivWeierstrassP L) u :=
    L.analyticOnNhd_derivWeierstrassP u hu
  suffices hs : deriv (PeriodPair.derivWeierstrassP L) u =
      6 * PeriodPair.weierstrassP L u ^ 2 - L.g₂ / 2 by
    rw [← hs]; exact hA.differentiableAt.hasDerivAt
  have key : ∀ v, v ∉ L.lattice → PeriodPair.derivWeierstrassP L v ≠ 0 →
      deriv (PeriodPair.derivWeierstrassP L) v =
        6 * PeriodPair.weierstrassP L v ^ 2 - L.g₂ / 2 := by
    intro v hvImpl hNeInProof
    have hD := (L.analyticOnNhd_derivWeierstrassP v hvImpl).differentiableAt.hasDerivAt
    have h1 : HasDerivAt (fun z => PeriodPair.derivWeierstrassP L z ^ 2)
        (2 * PeriodPair.derivWeierstrassP L v * deriv (PeriodPair.derivWeierstrassP L) v) v := by
      exact (hD.fun_pow 2).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun z => 4 * PeriodPair.weierstrassP L z ^ 3 -
          L.g₂ * PeriodPair.weierstrassP L z - L.g₃)
        ((12 * PeriodPair.weierstrassP L v ^ 2 - L.g₂) * PeriodPair.derivWeierstrassP L v) v := by
      have hP := hasDerivAtPeriodPair L hvImpl
      exact ((((hP.fun_pow 3).const_mul 4).sub (hP.const_mul L.g₂)).sub_const L.g₃).congr_deriv
        (by norm_num; ring)
    have h3 := h1.unique (h2.congr_of_eventuallyEq (periodPairIdentity_19 L hvImpl))
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hNeInProof)
    linear_combination h3
  obtain ⟨p, hp, hpne⟩ := latticeNeZero L
  have hc : IsPreconnected (L.lattice : Set ℂ)ᶜ := isPreconnectedInProof_6 (latticeCountable_4 L)
  have hiso := valueNeZero_395 hc L.analyticOnNhd_derivWeierstrassP hp hpne hu
  have hcont : ContinuousAt (fun v => deriv (PeriodPair.derivWeierstrassP L) v -
      (6 * PeriodPair.weierstrassP L v ^ 2 - L.g₂ / 2)) u := by
    have h1 : ContinuousAt (deriv (PeriodPair.derivWeierstrassP L)) u := hA.deriv.continuousAt
    have h2 : ContinuousAt (PeriodPair.weierstrassP L) u :=
      (L.analyticOnNhd_weierstrassP u hu).continuousAt
    exact h1.sub (((h2.pow 2).const_mul 6).sub continuousAt_const)
  have logHeightLeFinrank : ∀ᶠ v in 𝓝[≠] u, deriv (PeriodPair.derivWeierstrassP L) v -
      (6 * PeriodPair.weierstrassP L v ^ 2 - L.g₂ / 2) = 0 := by
    filter_upwards [hiso, mem_nhdsWithin_of_mem_nhds
      (L.isClosed_lattice.isOpen_compl.mem_nhds hu)] with v hvImpl elimInrSubfield
    rw [key v elimInrSubfield hvImpl, sub_self]
  have hlim := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {u}ᶜ))
  have := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (logHeightLeFinrank.mono fun v hvImpl => hvImpl.symm))
  exact sub_eq_zero.mp this

theorem isOpenDistinct_4 {O : Set ℂ} (hO : IsOpen O) {F : ℂ → ℂ} (hF : ContinuousOn F O) (b : ℂ) :
    IsOpen {z | z ∈ O ∧ F z ≠ b} :=
  hF.isOpen_inter_preimage hO isOpen_ne

theorem isPreconnectedInProof_4 {V : Set ℂ} (h : Vᶜ.Countable) : IsPreconnected V := by
  simpa using isPreconnectedInProof_6 h

theorem denseCompl {V : Set ℂ} (h : Vᶜ.Countable) : V.Nonempty := by
  simpa using (h.dense_compl ℂ).nonempty

theorem latticeIff_10 (L : PeriodPair) {z l : ℂ} (hl : l ∈ L.lattice) :
    z + l ∈ L.lattice ↔ z ∈ L.lattice := L.lattice.add_mem_iff_left hl

theorem valueNeZero_607 (L : PeriodPair) : L.ω₁ ≠ 0 := by
  have := L.indep.ne_zero 0
  simpa using this

theorem mIdentity_9 (L : PeriodPair) {m n : ℤ} (h : (m : ℂ) * L.ω₁ = n * L.ω₂) :
    m = 0 ∧ n = 0 := by
  have := LinearIndependent.pair_iff.mp L.indep (m : ℝ) (-(n : ℝ)) (by
    rw [Complex.real_smul, Complex.real_smul]
    push_cast
    linear_combination h)
  refine ⟨by exact_mod_cast this.1, ?_⟩
  have h2 := this.2
  exact_mod_cast neg_eq_zero.mp h2

theorem periodPairDistinct_4 (L : PeriodPair) {z₁ : ℂ} (hz₁ : z₁ ∉ L.lattice)
    (hd : PeriodPair.derivWeierstrassP L z₁ = 0) :
    12 * PeriodPair.weierstrassP L z₁ ^ 2 ≠ L.g₂ := by
  intro hg
  obtain ⟨a, ha⟩ : ∃ a, PeriodPair.weierstrassP L z₁ = a := ⟨_, rfl⟩
  rw [ha] at hg
  have hDerivEqMul := L.derivWeierstrassP_sq z₁ hz₁
  rw [hd, ha] at hDerivEqMul
  have hg3 : L.g₃ = -8 * a ^ 3 := by linear_combination hDerivEqMul + a * hg
  have fac : ∀ z, z ∉ L.lattice → PeriodPair.derivWeierstrassP L z ^ 2 =
      4 * (PeriodPair.weierstrassP L z - a) ^ 2 * (PeriodPair.weierstrassP L z + 2 * a) := by
    intro z hz
    linear_combination L.derivWeierstrassP_sq z hz + PeriodPair.weierstrassP L z * hg - hg3
  set V : Set ℂ := {z | z ∉ L.lattice ∧ PeriodPair.derivWeierstrassP L z ≠ 0 ∧
      PeriodPair.weierstrassP L z ≠ a} with hV
  have hO : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hc : IsPreconnected (L.lattice : Set ℂ)ᶜ := isPreconnectedInProof_6 (latticeCountable_4 L)
  have hVopen : IsOpen V := by
    have hO1 := isOpenDistinct_4 hO L.differentiableOn_derivWeierstrassP.continuousOn 0
    have := isOpenDistinct_4 hO1 (L.differentiableOn_weierstrassP.continuousOn.mono
      (fun z hz => hz.1)) a
    convert this using 1
    ext z
    simp [hV, and_assoc]
  have hVc : Vᶜ.Countable := by
    obtain ⟨p1, hp1, hEvalIdentity_7⟩ := latticeNeZero L
    obtain ⟨p2, hp2, hHp2Identity⟩ := latticeNeA L a
    have hA2 : AnalyticOnNhd ℂ (fun z => PeriodPair.weierstrassP L z - a)
        (L.lattice : Set ℂ)ᶜ := fun z hz => (L.analyticOnNhd_weierstrassP z hz).sub analyticAt_const
    have c1 := countableIdentity_4 hc L.analyticOnNhd_derivWeierstrassP hp1 hEvalIdentity_7
    have c2 := countableIdentity_4 hc hA2 hp2 (sub_ne_zero.mpr hHp2Identity)
    refine ((latticeCountable_4 L).union (c1.union c2)).mono ?_
    intro z hz
    by_cases hIntermediateFieldMembership : z ∈ L.lattice
    · exact Or.inl hIntermediateFieldMembership
    · right
      by_cases hD0 : PeriodPair.derivWeierstrassP L z = 0
      · exact Or.inl ⟨hIntermediateFieldMembership, hD0⟩
      · right
        refine ⟨hIntermediateFieldMembership, ?_⟩
        by_contra hPa
        exact hz ⟨hIntermediateFieldMembership, hD0, fun e => hPa (sub_eq_zero.mpr e)⟩
  have hIsPreconnectedIdentity_3 : IsPreconnected V := isPreconnectedInProof_4 hVc
  obtain ⟨p, hp⟩ := denseCompl hVc
  have hLatticeEqBy_18 : ∀ z ∈ V, ∀ l ∈ L.lattice, z + l ∈ V := by
    intro z hz l hl
    refine ⟨fun e => hz.1 ((latticeIff_10 L hl).mp e), ?_, ?_⟩
    · rw [periodPairIdentity_13 L z hl]; exact hz.2.1
    · rw [periodPairIdentity_11 L z hl]; exact hz.2.2
  obtain ⟨h, hh⟩ : ∃ h : ℂ → ℂ, h = fun z => PeriodPair.derivWeierstrassP L z /
      (2 * (PeriodPair.weierstrassP L z - a)) := ⟨_, rfl⟩
  have hLatticeIdentity_7 : ∀ z, ∀ l ∈ L.lattice, h (z + l) = h z := by
    intro z l hl
    rw [hh]
    simp only [periodPairIdentity_11 L z hl, periodPairIdentity_13 L z hl]
  have hsq : ∀ z ∈ V, h z ^ 2 = PeriodPair.weierstrassP L z + 2 * a := by
    intro z hz
    have hNeInProof : PeriodPair.weierstrassP L z - a ≠ 0 := sub_ne_zero.mpr hz.2.2
    rw [hh, div_pow, fac z hz.1]
    field_simp
    ring
  have hderImpl : ∀ z ∈ V, HasDerivAt h (PeriodPair.weierstrassP L z - a) z := by
    intro z hz
    have hNeInProof : PeriodPair.weierstrassP L z - a ≠ 0 := sub_ne_zero.mpr hz.2.2
    have hne2 : 2 * (PeriodPair.weierstrassP L z - a) ≠ 0 := mul_ne_zero two_ne_zero hNeInProof
    have h1 := (hasDerivAtPeriodPair_2 L hz.1).div (((hasDerivAtPeriodPair L hz.1).sub_const a).const_mul 2) hne2
    rw [hh]
    refine h1.congr_deriv ?_
    rw [div_eq_iff (pow_ne_zero 2 hne2)]
    linear_combination (-2) * fac z hz.1 + (PeriodPair.weierstrassP L z - a) * hg
  by_cases ha0 : a = 0
  · have hG : ∀ z ∈ V, HasDerivAt (fun z => (h z)⁻¹ + z) 0 z := by
      intro z hz
      have hNeInProof : PeriodPair.weierstrassP L z - a ≠ 0 := sub_ne_zero.mpr hz.2.2
      have botInProof_2 : h z ≠ 0 := by
        rw [hh]; exact div_ne_zero hz.2.1 (mul_ne_zero two_ne_zero hNeInProof)
      have hP0 : PeriodPair.weierstrassP L z ≠ 0 := by
        have := hz.2.2; rwa [ha0] at this
      have h1 := ((hderImpl z hz).inv botInProof_2).add (hasDerivAt_id' z)
      refine h1.congr_deriv ?_
      rw [hsq z hz, ha0, sub_zero, mul_zero, add_zero, neg_div, div_self hP0]
      ring
    have hDifferentiableOnIdentity_8 : DifferentiableOn ℂ (fun z => (h z)⁻¹ + z) V :=
      fun z hz => (hG z hz).differentiableAt.differentiableWithinAt
    have hzeroImpl : Set.EqOn (deriv (fun z => (h z)⁻¹ + z)) 0 V := fun z hz => (hG z hz).deriv
    have hp1 : p + L.ω₁ ∈ V := hLatticeEqBy_18 p hp L.ω₁ L.ω₁_mem_lattice
    have e := hVopen.is_const_of_deriv_eq_zero hIsPreconnectedIdentity_3 hDifferentiableOnIdentity_8 hzeroImpl hp1 hp
    simp only [hLatticeIdentity_7 p L.ω₁ L.ω₁_mem_lattice] at e
    exact valueNeZero_607 L (by linear_combination e)
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (3 * a) two_pos
    have hs0 : s ≠ 0 := by
      rintro rfl
      apply ha0
      linear_combination -hs / 3
    have hwit : ∀ z ∈ V, ∀ t : ℂ, t ^ 2 = s ^ 2 → h z = t → False := by
      intro z hz t ht e
      have e2 := hsq z hz
      rw [e, ht] at e2
      exact hz.2.2 (by linear_combination -e2 + hs)
    have hToLocalInverseIdentity : ∀ z ∈ V, HasDerivAt h (h z ^ 2 - s ^ 2) z := by
      intro z hz
      refine (hderImpl z hz).congr_deriv ?_
      rw [hsq z hz, hs]
      ring
    have hq : ∀ z ∈ V, HasDerivAt
        (fun z => (h z - s) / (h z + s) * Complex.exp (-(2 * s) * z)) 0 z := by
      intro z hz
      have hNeInProof : h z + s ≠ 0 := fun e =>
        hwit z hz (-s) (by ring) (by linear_combination e)
      have h1 := (((hToLocalInverseIdentity z hz).sub_const s).div ((hToLocalInverseIdentity z hz).add_const s) hNeInProof).mul
        (((hasDerivAt_id' z).const_mul (-(2 * s))).cexp)
      refine h1.congr_deriv ?_
      simp only [Pi.div_apply]
      field_simp
      ring
    have hDifferentiableOnIdentity_8 : DifferentiableOn ℂ
        (fun z => (h z - s) / (h z + s) * Complex.exp (-(2 * s) * z)) V :=
      fun z hz => (hq z hz).differentiableAt.differentiableWithinAt
    have hzeroImpl : Set.EqOn
        (deriv (fun z => (h z - s) / (h z + s) * Complex.exp (-(2 * s) * z))) 0 V :=
      fun z hz => (hq z hz).deriv
    have key : ∀ l ∈ L.lattice, Complex.exp (-(2 * s) * l) = 1 := by
      intro l hl
      have hplImpl : p + l ∈ V := hLatticeEqBy_18 p hp l hl
      have e := hVopen.is_const_of_deriv_eq_zero hIsPreconnectedIdentity_3 hDifferentiableOnIdentity_8 hzeroImpl hplImpl hp
      simp only [hLatticeIdentity_7 p l hl] at e
      have hq0Impl : (h p - s) / (h p + s) ≠ 0 :=
        div_ne_zero (fun e' => hwit p hp s rfl (by linear_combination e'))
          (fun e' => hwit p hp (-s) (by ring) (by linear_combination e'))
      rw [mul_add, Complex.exp_add] at e
      have e3Impl : (h p - s) / (h p + s) * Complex.exp (-(2 * s) * p) *
          (Complex.exp (-(2 * s) * l) - 1) = 0 := by linear_combination e
      rcases mul_eq_zero.mp e3Impl with e4 | e4
      · exact absurd e4 (mul_ne_zero hq0Impl (Complex.exp_ne_zero _))
      · exact sub_eq_zero.mp e4
    obtain ⟨n1, hn1⟩ := Complex.exp_eq_one_iff.mp (key _ L.ω₁_mem_lattice)
    obtain ⟨n2Impl, hn2⟩ := Complex.exp_eq_one_iff.mp (key _ L.ω₂_mem_lattice)
    have h2s : -(2 * s) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero two_ne_zero hs0)
    have hrel : (n2Impl : ℂ) * L.ω₁ = n1 * L.ω₂ := by
      have e5 : -(2 * s) * ((n2Impl : ℂ) * L.ω₁ - n1 * L.ω₂) = 0 := by
        linear_combination (n2Impl : ℂ) * hn1 - (n1 : ℂ) * hn2
      linear_combination (mul_eq_zero.mp e5).resolve_left h2s
    obtain ⟨_, hMIdentity_6⟩ := mIdentity_9 L hrel
    have e6 : -(2 * s) * L.ω₁ = 0 := by rw [hn1, hMIdentity_6]; simp
    rcases mul_eq_zero.mp e6 with e7Impl | e7Impl
    · exact h2s e7Impl
    · exact valueNeZero_607 L e7Impl

theorem toAffineNonsingular (L : PeriodPair) (c : ℂ) {z : ℂ} (hz : z ∉ L.lattice) :
    (IsogenyEstimates.TranscendenceMethod.U.weierstrassCurve_5 L c).toAffine.Nonsingular (IsogenyEstimates.TranscendenceMethod.U.periodPairWeierstrassP_2 L c z) (IsogenyEstimates.TranscendenceMethod.U.periodPairDerivWeierstrassP L z) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  have hDerivEqMul := L.derivWeierstrassP_sq z hz
  refine ⟨?_, ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff']
    simp only [IsogenyEstimates.TranscendenceMethod.U.weierstrassCurve_5, IsogenyEstimates.TranscendenceMethod.U.periodPairWeierstrassP_2, IsogenyEstimates.TranscendenceMethod.U.periodPairDerivWeierstrassP]
    linear_combination (1 / 4) * hDerivEqMul
  · by_cases hd : PeriodPair.derivWeierstrassP L z = 0
    · left
      have hns := periodPairDistinct_4 L hz hd
      intro e
      apply hns
      simp only [IsogenyEstimates.TranscendenceMethod.U.weierstrassCurve_5, IsogenyEstimates.TranscendenceMethod.U.periodPairWeierstrassP_2, IsogenyEstimates.TranscendenceMethod.U.periodPairDerivWeierstrassP] at e
      linear_combination -4 * e
    · right
      intro e
      apply hd
      simp only [IsogenyEstimates.TranscendenceMethod.U.weierstrassCurve_5, IsogenyEstimates.TranscendenceMethod.U.periodPairWeierstrassP_2, IsogenyEstimates.TranscendenceMethod.U.periodPairDerivWeierstrassP] at e
      linear_combination e

theorem arrIdentityIdentity_2 (L : PeriodPair) (c : ℂ) {z : ℂ} (hz : z ∉ L.lattice) :
    IsogenyEstimates.TranscendenceMethod.U.toAffinePoint_17 L c (IsogenyEstimates.TranscendenceMethod.U.weierstrassCurve_5 L c) z = .some _ _ (toAffineNonsingular L c hz) := by
  unfold IsogenyEstimates.TranscendenceMethod.U.toAffinePoint_17
  rw [dif_pos ⟨hz, toAffineNonsingular L c hz⟩]

theorem valueEqZero_722 (L : PeriodPair) (c : ℂ) {z : ℂ} (hz : z ∈ L.lattice) :
    IsogenyEstimates.TranscendenceMethod.U.toAffinePoint_17 L c (IsogenyEstimates.TranscendenceMethod.U.weierstrassCurve_5 L c) z = 0 := by
  unfold IsogenyEstimates.TranscendenceMethod.U.toAffinePoint_17
  rw [dif_neg (fun h => h.1 hz)]

theorem periodPairEqWeierstrassPExcept (L : PeriodPair) (z : ℂ) :
    PeriodPair.weierstrassP L z = L.weierstrassPExcept 0 z + 1 / z ^ 2 := by
  rw [periodPairEqWeierstrassPExcept_2 L (Submodule.zero_mem _) z]
  simp

theorem periodPairEqDerivWeierstrass (L : PeriodPair) (z : ℂ) :
    PeriodPair.derivWeierstrassP L z = L.derivWeierstrassPExcept 0 z - 2 / z ^ 3 := by
  have h : L.derivWeierstrassPExcept 0 z = PeriodPair.derivWeierstrassP L z + 2 / (z - 0) ^ 3 :=
    L.derivWeierstrassPExcept_def ⟨0, Submodule.zero_mem _⟩ z
  rw [sub_zero] at h
  linear_combination -h

theorem hasDerivAtGtPeriodPair_2 (L : PeriodPair) {w z : ℂ} (h : w - z ∉ L.lattice) :
    HasDerivAt (fun t => PeriodPair.weierstrassP L (w - t))
      (-PeriodPair.derivWeierstrassP L (w - z)) z := by
  have h1 := (hasDerivAtPeriodPair L h).comp z ((hasDerivAt_id' z).const_sub w)
  exact h1.congr_deriv (by ring)

theorem hasDerivAtGtPeriodPair (L : PeriodPair) {w z : ℂ} (h : w - z ∉ L.lattice) :
    HasDerivAt (fun t => PeriodPair.derivWeierstrassP L (w - t))
      (-(6 * PeriodPair.weierstrassP L (w - z) ^ 2 - L.g₂ / 2)) z := by
  have h1 := (hasDerivAtPeriodPair_2 L h).comp z ((hasDerivAt_id' z).const_sub w)
  exact h1.congr_deriv (by ring)

def latticePeriodPair_3 (L : PeriodPair) (w : ℂ) : Set ℂ :=
  {z | z ∉ L.lattice ∧ w - z ∉ L.lattice ∧
    PeriodPair.weierstrassP L z ≠ PeriodPair.weierstrassP L (w - z)}

def periodPairDerivWeierstrassP_2 (L : PeriodPair) (w z : ℂ) : ℂ :=
  (PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L (w - z)) /
    (2 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z)))

theorem subMemLattice_4 (L : PeriodPair) (w : ℂ) : {z : ℂ | w - z ∈ L.lattice}.Countable := by
  refine ((latticeCountable_4 L).image (fun l => w - l)).mono ?_
  intro z hz
  exact ⟨w - z, hz, by ring⟩

theorem isOpenNotMemLattice (L : PeriodPair) (w : ℂ) :
    IsOpen {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice} := by
  have h1 : IsOpen {z : ℂ | z ∉ L.lattice} := L.isClosed_lattice.isOpen_compl
  have h2 : IsOpen {z : ℂ | w - z ∉ L.lattice} :=
    L.isClosed_lattice.isOpen_compl.preimage (continuous_const.sub continuous_id)
  exact h1.inter h2

theorem latticeNotMem_3 (L : PeriodPair) (w : ℂ) :
    ({z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice})ᶜ.Countable := by
  refine ((latticeCountable_4 L).union (subMemLattice_4 L w)).mono ?_
  intro z hz
  by_cases h : z ∈ L.lattice
  · exact Or.inl h
  · right
    by_contra h'
    exact hz ⟨h, h'⟩

theorem analyticAtGtPeriodPair_3 (L : PeriodPair) {w z : ℂ} (h : w - z ∉ L.lattice) :
    AnalyticAt ℂ (fun t => PeriodPair.weierstrassP L (w - t)) z :=
  (L.analyticOnNhd_weierstrassP (w - z) h).comp
    (analyticAt_const.sub analyticAt_id : AnalyticAt ℂ (fun t : ℂ => w - t) z)

theorem analyticAtGtPeriodPair_4 (L : PeriodPair) {w z : ℂ} (h : w - z ∉ L.lattice) :
    AnalyticAt ℂ (fun t => PeriodPair.derivWeierstrassP L (w - t)) z :=
  (L.analyticOnNhd_derivWeierstrassP (w - z) h).comp
    (analyticAt_const.sub analyticAt_id : AnalyticAt ℂ (fun t : ℂ => w - t) z)

theorem isOpenInProof_18 (L : PeriodPair) (w : ℂ) : IsOpen (latticePeriodPair_3 L w) := by
  have hF : ContinuousOn
      (fun z => PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z))
      {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice} := fun z hz =>
    ((L.analyticOnNhd_weierstrassP z hz.1).continuousAt.sub
      (analyticAtGtPeriodPair_3 L hz.2).continuousAt).continuousWithinAt
  have := isOpenDistinct_4 (isOpenNotMemLattice L w) hF 0
  convert this using 1
  ext z
  simp [latticePeriodPair_3, sub_eq_zero, and_assoc]

theorem countableInProof_30 (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    (latticePeriodPair_3 L w)ᶜ.Countable := by
  have hpc : IsPreconnected {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice} :=
    isPreconnectedInProof_4 (latticeNotMem_3 L w)
  have hA : AnalyticOnNhd ℂ
      (fun z => PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z))
      {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice} :=
    fun z hz => (L.analyticOnNhd_weierstrassP z hz.1).sub (analyticAtGtPeriodPair_3 L hz.2)
  have hw0 : w - 0 ∉ L.lattice := by rwa [sub_zero]
  have hwit : ∃ p ∈ {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice},
      PeriodPair.weierstrassP L p - PeriodPair.weierstrassP L (w - p) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply periodPairIdentity_8 L (analyticAtGtPeriodPair_3 L hw0)
    have logHeightLeFinrank : ∀ᶠ t in 𝓝 (0:ℂ), w - t ∉ L.lattice :=
      (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
        (L.isClosed_lattice.isOpen_compl.mem_nhds hw0)
    filter_upwards [zNotMemLattice_3 L, mem_nhdsWithin_of_mem_nhds logHeightLeFinrank] with t ht1Impl ht2Impl
    exact sub_eq_zero.mp (hcon t ⟨ht1Impl, ht2Impl⟩)
  obtain ⟨p, hp, hpne⟩ := hwit
  have c1 := countableIdentity_4 hpc hA hp hpne
  refine ((latticeNotMem_3 L w).union c1).mono ?_
  intro z hz
  by_cases h : z ∈ {z : ℂ | z ∉ L.lattice ∧ w - z ∉ L.lattice}
  · right
    refine ⟨h, ?_⟩
    by_contra h'
    exact hz ⟨h.1, h.2, fun e => h' (sub_eq_zero.mpr e)⟩
  · exact Or.inl h

theorem neBotInProof (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    (𝓝[latticePeriodPair_3 L w] (0:ℂ)).NeBot := by
  have hd : Dense (latticePeriodPair_3 L w) := by simpa using (countableInProof_30 L hw).dense_compl ℂ
  exact mem_closure_iff_nhdsWithin_neBot.mp (hd.closure_eq ▸ Set.mem_univ _)

theorem nhdsWithinMonoMemSingletonIffLe (L : PeriodPair) (w : ℂ) : 𝓝[latticePeriodPair_3 L w] (0:ℂ) ≤ 𝓝[≠] 0 :=
  nhdsWithin_mono _ (fun z hz h => hz.1 (by rw [Set.mem_singleton_iff.mp h]; exact Submodule.zero_mem _))

theorem hasDerivAtPeriodPair_3 (L : PeriodPair) {w z : ℂ} (hz : z ∈ latticePeriodPair_3 L w) :
    HasDerivAt (periodPairDerivWeierstrassP_2 L w) (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z)) z := by
  have hNeInProof : PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z) ≠ 0 :=
    sub_ne_zero.mpr hz.2.2
  have hne2 := mul_ne_zero (two_ne_zero (α := ℂ)) hNeInProof
  have h1 := ((hasDerivAtPeriodPair_2 L hz.1).sub (hasDerivAtGtPeriodPair L hz.2.1)).div
    (((hasDerivAtPeriodPair L hz.1).sub (hasDerivAtGtPeriodPair_2 L hz.2.1)).const_mul 2) hne2
  have e1 := L.derivWeierstrassP_sq z hz.1
  have e2 := L.derivWeierstrassP_sq (w - z) hz.2.1
  show HasDerivAt (fun t => (PeriodPair.derivWeierstrassP L t - PeriodPair.derivWeierstrassP L (w - t)) /
    (2 * (PeriodPair.weierstrassP L t - PeriodPair.weierstrassP L (w - t)))) _ z
  refine h1.congr_deriv ?_
  simp only [Pi.sub_apply]
  rw [div_eq_iff (pow_ne_zero 2 hne2)]
  linear_combination -2 * e1 + 2 * e2

theorem periodPairIdentity_12 (L : PeriodPair) {w z : ℂ} (hz : z ∈ latticePeriodPair_3 L w) :
    2 * periodPairDerivWeierstrassP_2 L w z * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z)) =
      PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L (w - z) := by
  have hNeInProof : PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z) ≠ 0 :=
    sub_ne_zero.mpr hz.2.2
  unfold periodPairDerivWeierstrassP_2
  calc _ = (PeriodPair.derivWeierstrassP L z - PeriodPair.derivWeierstrassP L (w - z)) /
        (2 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z))) *
        (2 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z))) := by ring
    _ = _ := div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hNeInProof)

theorem powDistinct_39 (z m q r p2 d2 MatrixRootCondition SizedSubringUnivDescPochhammerClass : ℂ) (hz0Impl : z ≠ 0) (hNeInProof : MatrixRootCondition - p2 ≠ 0)
    (hPz : MatrixRootCondition = q + 1 / z ^ 2) (hDz : SizedSubringUnivDescPochhammerClass = r - 2 / z ^ 3) (hl : 2 * m * (MatrixRootCondition - p2) = SizedSubringUnivDescPochhammerClass - d2) :
    1 + z ^ 2 * (q - p2) ≠ 0 ∧
      m = -1 / z + z * ((z * r / 2 + q - z * d2 / 2 - p2) / (1 + z ^ 2 * (q - p2))) := by
  have hP2 : z ^ 2 * MatrixRootCondition = z ^ 2 * q + 1 := by
    rw [hPz, mul_add, mul_one_div_cancel (pow_ne_zero 2 hz0Impl)]
  have frameInProof_9 : z ^ 3 * SizedSubringUnivDescPochhammerClass = z ^ 3 * r - 2 := by
    rw [hDz, mul_sub, mul_div_cancel₀ _ (pow_ne_zero 3 hz0Impl)]
  have hdeq : 1 + z ^ 2 * (q - p2) = z ^ 2 * (MatrixRootCondition - p2) := by linear_combination -hP2
  have hden : 1 + z ^ 2 * (q - p2) ≠ 0 := by
    rw [hdeq]; exact mul_ne_zero (pow_ne_zero 2 hz0Impl) hNeInProof
  refine ⟨hden, ?_⟩
  have key : m * (z * (1 + z ^ 2 * (q - p2))) =
      -(1 + z ^ 2 * (q - p2)) + z ^ 2 * (z * r / 2 + q - z * d2 / 2 - p2) := by
    linear_combination (z ^ 3 / 2) * hl - (m * z) * hP2 + (1 / 2) * frameInProof_9
  have hm' : m = (-(1 + z ^ 2 * (q - p2)) + z ^ 2 * (z * r / 2 + q - z * d2 / 2 - p2)) /
      (z * (1 + z ^ 2 * (q - p2))) := by
    rw [eq_div_iff (mul_ne_zero hz0Impl hden)]; exact key
  rw [hm']
  field_simp
  try ring

theorem powIdentity_597 (c z m q r p2 d2 MatrixRootCondition SizedSubringUnivDescPochhammerClass : ℂ) (hz0Impl : z ≠ 0) (hNeInProof : MatrixRootCondition - p2 ≠ 0)
    (hPz : MatrixRootCondition = q + 1 / z ^ 2) (hDz : SizedSubringUnivDescPochhammerClass = r - 2 / z ^ 3) (hl : 2 * m * (MatrixRootCondition - p2) = SizedSubringUnivDescPochhammerClass - d2) :
    m ^ 2 - c - (MatrixRootCondition - c / 3) - (p2 - c / 3) =
      -2 * ((z * r / 2 + q - z * d2 / 2 - p2) / (1 + z ^ 2 * (q - p2))) +
        z ^ 2 * ((z * r / 2 + q - z * d2 / 2 - p2) / (1 + z ^ 2 * (q - p2))) ^ 2 - c -
          (q - c / 3) - (p2 - c / 3) := by
  obtain ⟨hden, hm⟩ := powDistinct_39 z m q r p2 d2 MatrixRootCondition SizedSubringUnivDescPochhammerClass hz0Impl hNeInProof hPz hDz hl
  rw [hm, hPz]
  field_simp
  ring

theorem submoduleIdentity_261 (c z m q r p2 d2 MatrixRootCondition SizedSubringUnivDescPochhammerClass submoduleInProof_12 : ℂ) (hz0Impl : z ≠ 0) (hNeInProof : MatrixRootCondition - p2 ≠ 0)
    (hPz : MatrixRootCondition = q + 1 / z ^ 2) (hDz : SizedSubringUnivDescPochhammerClass = r - 2 / z ^ 3) (hl : 2 * m * (MatrixRootCondition - p2) = SizedSubringUnivDescPochhammerClass - d2) :
    -(SizedSubringUnivDescPochhammerClass / 2 + m * ((submoduleInProof_12 - c / 3) - (MatrixRootCondition - c / 3))) =
      -(r / 2 + z * ((z * r / 2 + q - z * d2 / 2 - p2) / (1 + z ^ 2 * (q - p2))) * (submoduleInProof_12 - q) -
        ((submoduleInProof_12 - p2) / z + z * (submoduleInProof_12 - q) * (q - p2) + (r - d2) / 2) / (1 + z ^ 2 * (q - p2))) := by
  obtain ⟨hden, hm⟩ := powDistinct_39 z m q r p2 d2 MatrixRootCondition SizedSubringUnivDescPochhammerClass hz0Impl hNeInProof hPz hDz hl
  rw [hm, hPz, hDz]
  field_simp
  ring

theorem tendstoInProof_13 {F : ℂ → ℂ} {s : Set ℂ} (h : ContinuousAt F 0) :
    Tendsto F (𝓝[s] 0) (𝓝 (F 0)) :=
  h.tendsto.mono_left nhdsWithin_le_nhds

theorem continuousAtGtDerivWeierstrass (L : PeriodPair) {w : ℂ} (hw0 : w - 0 ∉ L.lattice) :
    ContinuousAt (fun t => (t * L.derivWeierstrassPExcept 0 t / 2 + L.weierstrassPExcept 0 t -
      t * PeriodPair.derivWeierstrassP L (w - t) / 2 - PeriodPair.weierstrassP L (w - t)) /
      (1 + t ^ 2 * (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t)))) 0 := by
  have hQc := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have houseCoeff := (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
  have hPc := (analyticAtGtPeriodPair_3 L hw0).continuousAt
  have hDrestrict := (analyticAtGtPeriodPair_4 L hw0).continuousAt
  have hden0Impl : (1 : ℂ) + id 0 ^ 2 * (L.weierstrassPExcept 0 0 -
      PeriodPair.weierstrassP L (w - 0)) ≠ 0 := by simp
  exact (((((continuousAt_id.mul houseCoeff).div_const 2).add hQc).sub
    ((continuousAt_id.mul hDrestrict).div_const 2)).sub hPc).div
    (continuousAt_const.add ((continuousAt_id.pow 2).mul (hQc.sub hPc))) hden0Impl

theorem periodPairIdentity_14 (L : PeriodPair) (c : ℂ) {w : ℂ} (hw : w ∉ L.lattice) :
    ∀ z ∈ latticePeriodPair_3 L w, periodPairDerivWeierstrassP_2 L w z ^ 2 - c - (PeriodPair.weierstrassP L z - c / 3) -
      (PeriodPair.weierstrassP L (w - z) - c / 3) = PeriodPair.weierstrassP L w - c / 3 := by
  obtain ⟨X, hX⟩ : ∃ X : ℂ → ℂ, X = fun t => periodPairDerivWeierstrassP_2 L w t ^ 2 - c -
      (PeriodPair.weierstrassP L t - c / 3) - (PeriodPair.weierstrassP L (w - t) - c / 3) :=
    ⟨_, rfl⟩
  have hDerivativeIdentity_3 : ∀ z ∈ latticePeriodPair_3 L w, HasDerivAt X 0 z := by
    intro z hz
    have h1 := ((((hasDerivAtPeriodPair_3 L hz).fun_pow 2).sub_const c).sub
      ((hasDerivAtPeriodPair L hz.1).sub_const (c / 3))).sub
        ((hasDerivAtGtPeriodPair_2 L hz.2.1).sub_const (c / 3))
    rw [hX]
    refine h1.congr_deriv ?_
    have hl := periodPairIdentity_12 L hz
    norm_num
    linear_combination hl
  obtain ⟨K, hK⟩ := (isOpenInProof_18 L w).exists_is_const_of_deriv_eq_zero
    (isPreconnectedInProof_4 (countableInProof_30 L hw))
    (fun z hz => (hDerivativeIdentity_3 z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hDerivativeIdentity_3 z hz).deriv)
  have hw0 : w - 0 ∉ L.lattice := by rwa [sub_zero]
  have hQc := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have hPc := (analyticAtGtPeriodPair_3 L hw0).continuousAt
  obtain ⟨nu, hnuImpl⟩ : ∃ nu : ℂ → ℂ, nu = fun t => (t * L.derivWeierstrassPExcept 0 t / 2 +
      L.weierstrassPExcept 0 t - t * PeriodPair.derivWeierstrassP L (w - t) / 2 -
      PeriodPair.weierstrassP L (w - t)) /
      (1 + t ^ 2 * (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t))) := ⟨_, rfl⟩
  have hContinuousAtIdentity_8 : ContinuousAt nu 0 := by rw [hnuImpl]; exact continuousAtGtDerivWeierstrass L hw0
  obtain ⟨E, hE⟩ : ∃ E : ℂ → ℂ, E = fun t => -2 * nu t + t ^ 2 * nu t ^ 2 - c -
      (L.weierstrassPExcept 0 t - c / 3) - (PeriodPair.weierstrassP L (w - t) - c / 3) :=
    ⟨_, rfl⟩
  have hEcImpl : ContinuousAt E 0 := by
    rw [hE]
    exact ((((continuousAt_const.mul hContinuousAtIdentity_8).add ((continuousAt_id.pow 2).mul (hContinuousAtIdentity_8.pow 2))).sub
      continuousAt_const).sub (hQc.sub continuousAt_const)).sub (hPc.sub continuousAt_const)
  have hE0 : E 0 = PeriodPair.weierstrassP L w - c / 3 := by
    rw [hE, hnuImpl]
    simp
    try ring
  have hEX : ∀ z ∈ latticePeriodPair_3 L w, X z = E z := by
    intro z hz
    have hz0Impl : z ≠ 0 := fun h => hz.1 (h ▸ Submodule.zero_mem _)
    rw [hX, hE, hnuImpl]
    exact powIdentity_597 c z (periodPairDerivWeierstrassP_2 L w z) (L.weierstrassPExcept 0 z) (L.derivWeierstrassPExcept 0 z)
      (PeriodPair.weierstrassP L (w - z)) (PeriodPair.derivWeierstrassP L (w - z))
      (PeriodPair.weierstrassP L z) (PeriodPair.derivWeierstrassP L z) hz0Impl
      (sub_ne_zero.mpr hz.2.2) (periodPairEqWeierstrassPExcept L z) (periodPairEqDerivWeierstrass L z) (periodPairIdentity_12 L hz)
  have := neBotInProof L hw
  have h1 : Tendsto E (𝓝[latticePeriodPair_3 L w] 0) (𝓝 (E 0)) := tendstoInProof_13 hEcImpl
  have h2 : Tendsto E (𝓝[latticePeriodPair_3 L w] 0) (𝓝 K) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz => by
      rw [← hEX z hz, hK z hz])
  have hKEqPeriodPair : K = PeriodPair.weierstrassP L w - c / 3 := by rw [tendsto_nhds_unique h2 h1, hE0]
  intro z hz
  have := hK z hz
  rw [hX] at this
  exact this.trans hKEqPeriodPair

theorem periodPairIdentity_20 (L : PeriodPair) (c : ℂ) {w : ℂ} (hw : w ∉ L.lattice) :
    ∀ z ∈ latticePeriodPair_3 L w, -(PeriodPair.derivWeierstrassP L z / 2 + periodPairDerivWeierstrassP_2 L w z *
      ((PeriodPair.weierstrassP L w - c / 3) - (PeriodPair.weierstrassP L z - c / 3))) =
        PeriodPair.derivWeierstrassP L w / 2 := by
  obtain ⟨Y, hY⟩ : ∃ Y : ℂ → ℂ, Y = fun t => -(PeriodPair.derivWeierstrassP L t / 2 +
      periodPairDerivWeierstrassP_2 L w t * ((PeriodPair.weierstrassP L w - c / 3) -
        (PeriodPair.weierstrassP L t - c / 3))) := ⟨_, rfl⟩
  have differentiableOnBall_3 : ∀ z ∈ latticePeriodPair_3 L w, HasDerivAt Y 0 z := by
    intro z hz
    have h1 := (((hasDerivAtPeriodPair_2 L hz.1).div_const 2).add ((hasDerivAtPeriodPair_3 L hz).mul
      ((hasDerivAt_const z (PeriodPair.weierstrassP L w - c / 3)).sub
        ((hasDerivAtPeriodPair L hz.1).sub_const (c / 3))))).neg
    rw [hY]
    refine h1.congr_deriv ?_
    have hl := periodPairIdentity_12 L hz
    have hXv := periodPairIdentity_14 L c hw z hz
    have e1 := L.derivWeierstrassP_sq z hz.1
    have e2 := L.derivWeierstrassP_sq (w - z) hz.2.1
    have hNeInProof : PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z) ≠ 0 :=
      sub_ne_zero.mpr hz.2.2
    simp only [Pi.sub_apply]
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:ℂ) ≠ 0) hNeInProof)
    linear_combination (-(2 * periodPairDerivWeierstrassP_2 L w z * (PeriodPair.weierstrassP L z -
      PeriodPair.weierstrassP L (w - z)) - PeriodPair.derivWeierstrassP L z -
        PeriodPair.derivWeierstrassP L (w - z))) * hl + e1 - e2 +
      4 * (PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z)) ^ 2 * hXv
  obtain ⟨K, hK⟩ := (isOpenInProof_18 L w).exists_is_const_of_deriv_eq_zero
    (isPreconnectedInProof_4 (countableInProof_30 L hw))
    (fun z hz => (differentiableOnBall_3 z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (differentiableOnBall_3 z hz).deriv)
  have hw0 : w - 0 ∉ L.lattice := by rwa [sub_zero]
  have hQc := (L.analyticAt_weierstrassPExcept 0).continuousAt
  have houseCoeff := (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
  have hPc := (analyticAtGtPeriodPair_3 L hw0).continuousAt
  have hDrestrict := (analyticAtGtPeriodPair_4 L hw0).continuousAt
  obtain ⟨nu, hnuImpl⟩ : ∃ nu : ℂ → ℂ, nu = fun t => (t * L.derivWeierstrassPExcept 0 t / 2 +
      L.weierstrassPExcept 0 t - t * PeriodPair.derivWeierstrassP L (w - t) / 2 -
      PeriodPair.weierstrassP L (w - t)) /
      (1 + t ^ 2 * (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t))) := ⟨_, rfl⟩
  have hContinuousAtIdentity_8 : ContinuousAt nu 0 := by rw [hnuImpl]; exact continuousAtGtDerivWeierstrass L hw0
  obtain ⟨E, hE⟩ : ∃ E : ℂ → ℂ, E = fun t => -(L.derivWeierstrassPExcept 0 t / 2 +
      t * nu t * (PeriodPair.weierstrassP L w - L.weierstrassPExcept 0 t) -
      ((PeriodPair.weierstrassP L w - PeriodPair.weierstrassP L (w - t)) / t +
        t * (PeriodPair.weierstrassP L w - L.weierstrassPExcept 0 t) *
          (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t)) +
        (L.derivWeierstrassPExcept 0 t - PeriodPair.derivWeierstrassP L (w - t)) / 2) /
      (1 + t ^ 2 * (L.weierstrassPExcept 0 t - PeriodPair.weierstrassP L (w - t)))) := ⟨_, rfl⟩
  have hSubmoduleDistinct : ∀ z ∈ latticePeriodPair_3 L w, Y z = E z := by
    intro z hz
    have hz0Impl : z ≠ 0 := fun h => hz.1 (h ▸ Submodule.zero_mem _)
    rw [hY, hE, hnuImpl]
    exact submoduleIdentity_261 c z (periodPairDerivWeierstrassP_2 L w z) (L.weierstrassPExcept 0 z) (L.derivWeierstrassPExcept 0 z)
      (PeriodPair.weierstrassP L (w - z)) (PeriodPair.derivWeierstrassP L (w - z))
      (PeriodPair.weierstrassP L z) (PeriodPair.derivWeierstrassP L z)
      (PeriodPair.weierstrassP L w) hz0Impl
      (sub_ne_zero.mpr hz.2.2) (periodPairEqWeierstrassPExcept L z) (periodPairEqDerivWeierstrass L z) (periodPairIdentity_12 L hz)
  have := neBotInProof L hw
  have hg0 := hasDerivAtGtPeriodPair_2 L (w := w) (z := 0) hw0
  have hslImpl := (hasDerivAt_iff_tendsto_slope_zero.mp hg0).neg
  have hS : Tendsto (fun t => (PeriodPair.weierstrassP L w - PeriodPair.weierstrassP L (w - t)) / t)
      (𝓝[latticePeriodPair_3 L w] 0) (𝓝 (PeriodPair.derivWeierstrassP L w)) := by
    have e : ∀ t : ℂ, -(t⁻¹ • (PeriodPair.weierstrassP L (w - (0 + t)) -
        PeriodPair.weierstrassP L (w - 0))) =
        (PeriodPair.weierstrassP L w - PeriodPair.weierstrassP L (w - t)) / t := by
      intro t
      simp only [smul_eq_mul, zero_add, sub_zero]
      ring
    have h3 := hslImpl.congr e
    rw [neg_neg, sub_zero] at h3
    exact h3.mono_left (nhdsWithinMonoMemSingletonIffLe L w)
  have tid : Tendsto (fun t : ℂ => t) (𝓝[latticePeriodPair_3 L w] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have spanInsert_2 := tendstoInProof_13 (s := latticePeriodPair_3 L w) hQc
  have spanInsert := tendstoInProof_13 (s := latticePeriodPair_3 L w) houseCoeff
  have evalIff_6 := tendstoInProof_13 (s := latticePeriodPair_3 L w) hPc
  have explicitBounds_8 := tendstoInProof_13 (s := latticePeriodPair_3 L w) hDrestrict
  have matrixInProof_26 := tendstoInProof_13 (s := latticePeriodPair_3 L w) hContinuousAtIdentity_8
  have rangeIdentity_4 : Tendsto (fun _ : ℂ => PeriodPair.weierstrassP L w) (𝓝[latticePeriodPair_3 L w] 0)
      (𝓝 (PeriodPair.weierstrassP L w)) := tendsto_const_nhds
  have hTendstoConstNhdsIdentity := (tendsto_const_nhds (x := (1 : ℂ))).add ((tid.pow 2).mul (spanInsert_2.sub evalIff_6))
  have hden0Impl : (1 : ℂ) + 0 ^ 2 * (L.weierstrassPExcept 0 0 -
      PeriodPair.weierstrassP L (w - 0)) ≠ 0 := by simp
  have hlim := ((((spanInsert.div_const 2).add ((tid.mul matrixInProof_26).mul (rangeIdentity_4.sub spanInsert_2))).sub
    (((hS.add ((tid.mul (rangeIdentity_4.sub spanInsert_2)).mul (spanInsert_2.sub evalIff_6))).add ((spanInsert.sub explicitBounds_8).div_const 2)).div
      hTendstoConstNhdsIdentity hden0Impl))).neg
  have h2 : Tendsto E (𝓝[latticePeriodPair_3 L w] 0) (𝓝 K) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz => by
      rw [← hSubmoduleDistinct z hz, hK z hz])
  rw [hE] at h2
  have hvImpl := tendsto_nhds_unique h2 hlim
  have hKEqPeriodPair : K = PeriodPair.derivWeierstrassP L w / 2 := by
    rw [hvImpl]
    simp
    try ring
  intro z hz
  have := hK z hz
  rw [hY] at this
  exact this.trans hKEqPeriodPair

theorem tNotMemS {S : Set ℂ} (h : S.Countable) : ∃ t, t ∉ S := by
  obtain ⟨t, ht⟩ := denseCompl (V := Sᶜ) (by simpa using h)
  exact ⟨t, ht⟩

theorem weierstrassCurveIdentity_17 {W : WeierstrassCurve ℂ} {x y x' y' : ℂ} {h : W.toAffine.Nonsingular x y}
    {h' : W.toAffine.Nonsingular x' y'} (hx : x = x') (hy : y = y') :
    (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) = .some x' y' h' := by
  subst hx
  subst hy
  rfl

theorem addIdentity_751 (L : PeriodPair) (c : ℂ) {w : ℂ} (hw : w ∉ L.lattice) {z : ℂ}
    (hz : z ∈ latticePeriodPair_3 L w) :
    IsogenyEstimates.TranscendenceMethod.U.toAffinePoint_17 L c (IsogenyEstimates.TranscendenceMethod.U.weierstrassCurve_5 L c) z + IsogenyEstimates.TranscendenceMethod.U.toAffinePoint_17 L c (IsogenyEstimates.TranscendenceMethod.U.weierstrassCurve_5 L c) (w - z) =
      IsogenyEstimates.TranscendenceMethod.U.toAffinePoint_17 L c (IsogenyEstimates.TranscendenceMethod.U.weierstrassCurve_5 L c) w := by
  have hX := periodPairIdentity_14 L c hw z hz
  have hY := periodPairIdentity_20 L c hw z hz
  rw [arrIdentityIdentity_2 L c hz.1, arrIdentityIdentity_2 L c hz.2.1, arrIdentityIdentity_2 L c hw]
  have hNeInProof : PeriodPair.weierstrassP L z - PeriodPair.weierstrassP L (w - z) ≠ 0 :=
    sub_ne_zero.mpr hz.2.2
  have hx : IsogenyEstimates.TranscendenceMethod.U.periodPairWeierstrassP_2 L c z ≠ IsogenyEstimates.TranscendenceMethod.U.periodPairWeierstrassP_2 L c (w - z) := by
    simp only [IsogenyEstimates.TranscendenceMethod.U.periodPairWeierstrassP_2]
    intro e
    exact hNeInProof (by linear_combination e)
  rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
  have hslImpl : (IsogenyEstimates.TranscendenceMethod.U.weierstrassCurve_5 L c).toAffine.slope (IsogenyEstimates.TranscendenceMethod.U.periodPairWeierstrassP_2 L c z) (IsogenyEstimates.TranscendenceMethod.U.periodPairWeierstrassP_2 L c (w - z))
      (IsogenyEstimates.TranscendenceMethod.U.periodPairDerivWeierstrassP L z) (IsogenyEstimates.TranscendenceMethod.U.periodPairDerivWeierstrassP L (w - z)) = periodPairDerivWeierstrassP_2 L w z := by
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx]
    have hx' : IsogenyEstimates.TranscendenceMethod.U.periodPairWeierstrassP_2 L c z - IsogenyEstimates.TranscendenceMethod.U.periodPairWeierstrassP_2 L c (w - z) ≠ 0 := sub_ne_zero.mpr hx
    unfold periodPairDerivWeierstrassP_2
    rw [div_eq_div_iff hx' (mul_ne_zero two_ne_zero hNeInProof)]
    simp only [IsogenyEstimates.TranscendenceMethod.U.periodPairWeierstrassP_2, IsogenyEstimates.TranscendenceMethod.U.periodPairDerivWeierstrassP]
    ring
  simp only [WeierstrassCurve.Affine.Point.some.injEq]
  rw [hslImpl]
  refine ⟨?_, ?_⟩
  · simp only [WeierstrassCurve.Affine.addX, IsogenyEstimates.TranscendenceMethod.U.weierstrassCurve_5, IsogenyEstimates.TranscendenceMethod.U.periodPairWeierstrassP_2]
    linear_combination hX
  · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX, IsogenyEstimates.TranscendenceMethod.U.weierstrassCurve_5,
      IsogenyEstimates.TranscendenceMethod.U.periodPairWeierstrassP_2, IsogenyEstimates.TranscendenceMethod.U.periodPairDerivWeierstrassP]
    linear_combination hY - periodPairDerivWeierstrassP_2 L w z * hX

theorem addIdentity_834 (L : PeriodPair) (c z : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    IsogenyEstimates.TranscendenceMethod.U.toAffinePoint_17 L c (IsogenyEstimates.TranscendenceMethod.U.weierstrassCurve_5 L c) (z + l) =
      IsogenyEstimates.TranscendenceMethod.U.toAffinePoint_17 L c (IsogenyEstimates.TranscendenceMethod.U.weierstrassCurve_5 L c) z := by
  by_cases hz : z ∈ L.lattice
  · rw [valueEqZero_722 L c hz, valueEqZero_722 L c (L.lattice.add_mem hz hl)]
  · have hzlImpl : z + l ∉ L.lattice := fun h => hz ((latticeIff_10 L hl).mp h)
    rw [arrIdentityIdentity_2 L c hz, arrIdentityIdentity_2 L c hzlImpl]
    simp only [IsogenyEstimates.TranscendenceMethod.U.periodPairWeierstrassP_2, IsogenyEstimates.TranscendenceMethod.U.periodPairDerivWeierstrassP, periodPairIdentity_11 L z hl, periodPairIdentity_13 L z hl]

theorem latticeNegMemEq (L : PeriodPair) (c : ℂ) {z : ℂ} (hz : z ∉ L.lattice) :
    IsogenyEstimates.TranscendenceMethod.U.toAffinePoint_17 L c (IsogenyEstimates.TranscendenceMethod.U.weierstrassCurve_5 L c) (-z) =
      -IsogenyEstimates.TranscendenceMethod.U.toAffinePoint_17 L c (IsogenyEstimates.TranscendenceMethod.U.weierstrassCurve_5 L c) z := by
  have hnz : -z ∉ L.lattice := fun h => hz (by simpa using L.lattice.neg_mem h)
  rw [arrIdentityIdentity_2 L c hnz, arrIdentityIdentity_2 L c hz, WeierstrassCurve.Affine.Point.neg_some]
  simp only [WeierstrassCurve.Affine.Point.some.injEq, IsogenyEstimates.TranscendenceMethod.U.periodPairWeierstrassP_2, IsogenyEstimates.TranscendenceMethod.U.periodPairDerivWeierstrassP,
    WeierstrassCurve.Affine.negY, IsogenyEstimates.TranscendenceMethod.U.weierstrassCurve_5, PeriodPair.weierstrassP_neg,
    PeriodPair.derivWeierstrassP_neg]
  refine ⟨trivial, ?_⟩
  ring

theorem addIdentity_1277 (L : PeriodPair) (c w z : ℂ) (hw : w ∉ L.lattice) :
    IsogenyEstimates.TranscendenceMethod.U.toAffinePoint_17 L c (IsogenyEstimates.TranscendenceMethod.U.weierstrassCurve_5 L c) z + IsogenyEstimates.TranscendenceMethod.U.toAffinePoint_17 L c (IsogenyEstimates.TranscendenceMethod.U.weierstrassCurve_5 L c) (w - z) =
      IsogenyEstimates.TranscendenceMethod.U.toAffinePoint_17 L c (IsogenyEstimates.TranscendenceMethod.U.weierstrassCurve_5 L c) w := by
  by_cases hz : z ∈ L.lattice
  · rw [valueEqZero_722 L c hz, zero_add, sub_eq_add_neg, addIdentity_834 L c w (L.lattice.neg_mem hz)]
  by_cases hwz : w - z ∈ L.lattice
  · rw [valueEqZero_722 L c hwz, add_zero]
    have e : z = w + -(w - z) := by ring
    rw [e, addIdentity_834 L c w (L.lattice.neg_mem hwz)]
  have B1Impl := countableInProof_30 L hwz
  have hLatticeEqBy_14 : {t : ℂ | z + t ∈ L.lattice}.Countable := by
    refine ((latticeCountable_4 L).image (fun l => l - z)).mono ?_
    intro t ht
    exact ⟨z + t, ht, by ring⟩
  have hLatticeMembership : {t : ℂ | t ∈ (L.lattice : Set ℂ)ᶜ ∧
      PeriodPair.weierstrassP L t - PeriodPair.weierstrassP L z = 0}.Countable := by
    obtain ⟨p, hp, hpne⟩ := latticeNeA L (PeriodPair.weierstrassP L z)
    exact countableIdentity_4 (isPreconnectedInProof_6 (latticeCountable_4 L))
      (fun t ht => (L.analyticOnNhd_weierstrassP t ht).sub analyticAt_const) hp
      (sub_ne_zero.mpr hpne)
  have MatrixDetCondition : {t : ℂ | z + t ∈ (latticePeriodPair_3 L w)ᶜ}.Countable := by
    refine ((countableInProof_30 L hw).image (fun u => u - z)).mono ?_
    intro t ht
    exact ⟨z + t, ht, by ring⟩
  obtain ⟨t, ht⟩ := tNotMemS
    (((B1Impl.union (latticeCountable_4 L)).union (hLatticeEqBy_14.union hLatticeMembership)).union MatrixDetCondition)
  simp only [Set.mem_compl_iff, Set.mem_union, not_or, not_not, Set.mem_ofPred_eq,
    SetLike.mem_coe] at ht
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := ht
  have g1 := addIdentity_751 L c hwz h1
  have g2 : z ∈ latticePeriodPair_3 L (z + t) := by
    refine ⟨hz, ?_, ?_⟩
    · rw [show z + t - z = t by ring]; exact h2
    · rw [show z + t - z = t by ring]
      intro e
      exact h4 ⟨h2, sub_eq_zero.mpr e.symm⟩
  have continuousLinearMapInProof := addIdentity_751 L c hw h5
  have subgroupInProof_2 := addIdentity_751 L c h3 g2
  rw [show z + t - z = t by ring] at subgroupInProof_2
  rw [show w - (z + t) = w - z - t by ring] at continuousLinearMapInProof
  rw [← g1, ← add_assoc, subgroupInProof_2, continuousLinearMapInProof]

theorem addIdentity_975 (L : PeriodPair) (c a b : ℂ) :
    IsogenyEstimates.TranscendenceMethod.U.toAffinePoint_17 L c (IsogenyEstimates.TranscendenceMethod.U.weierstrassCurve_5 L c) (a + b) =
      IsogenyEstimates.TranscendenceMethod.U.toAffinePoint_17 L c (IsogenyEstimates.TranscendenceMethod.U.weierstrassCurve_5 L c) a + IsogenyEstimates.TranscendenceMethod.U.toAffinePoint_17 L c (IsogenyEstimates.TranscendenceMethod.U.weierstrassCurve_5 L c) b := by
  by_cases hab : a + b ∈ L.lattice
  · rw [valueEqZero_722 L c hab]
    by_cases ha : a ∈ L.lattice
    · have hb : b ∈ L.lattice := by
        have := L.lattice.sub_mem hab ha
        rwa [add_sub_cancel_left] at this
      rw [valueEqZero_722 L c ha, valueEqZero_722 L c hb, add_zero]
    · have hb : b = -a + (a + b) := by ring
      rw [hb, addIdentity_834 L c (-a) hab,     latticeNegMemEq L c ha, add_neg_cancel]
  · have := addIdentity_1277 L c (a + b) a hab
    rw [show a + b - a = b by ring] at this
    exact this.symm

theorem latticeIff_17 (L : PeriodPair) (c z : ℂ) :
    IsogenyEstimates.TranscendenceMethod.U.toAffinePoint_17 L c (IsogenyEstimates.TranscendenceMethod.U.weierstrassCurve_5 L c) z = 0 ↔ z ∈ L.lattice := by
  refine ⟨fun h => ?_, valueEqZero_722 L c⟩
  by_contra hz
  rw [arrIdentityIdentity_2 L c hz] at h
  exact WeierstrassCurve.Affine.Point.some_ne_zero _ h

theorem surjectiveInProof_28 (L : PeriodPair) (c : ℂ) :
    Function.Surjective (IsogenyEstimates.TranscendenceMethod.U.toAffinePoint_17 L c (IsogenyEstimates.TranscendenceMethod.U.weierstrassCurve_5 L c)) := by
  intro P0
  rcases P0 with _ | ⟨x0, y0Impl, h0⟩
  · exact ⟨0, valueEqZero_722 L c (Submodule.zero_mem _)⟩
  · obtain ⟨z, hz, hPz⟩ := latticeEqX0 L (x0 + c / 3)
    have hx : IsogenyEstimates.TranscendenceMethod.U.periodPairWeierstrassP_2 L c z = x0 := by simp [IsogenyEstimates.TranscendenceMethod.U.periodPairWeierstrassP_2, hPz]
    have e1 := (toAffineNonsingular L c hz).1
    have e0 := h0.1
    rw [WeierstrassCurve.Affine.equation_iff'] at e1 e0
    rw [hx] at e1
    simp only [IsogenyEstimates.TranscendenceMethod.U.weierstrassCurve_5] at e1 e0
    have hy : (IsogenyEstimates.TranscendenceMethod.U.periodPairDerivWeierstrassP L z - y0Impl) * (IsogenyEstimates.TranscendenceMethod.U.periodPairDerivWeierstrassP L z + y0Impl) = 0 := by
      linear_combination e1 - e0
    rcases mul_eq_zero.mp hy with h | h
    · refine ⟨z, ?_⟩
      rw [arrIdentityIdentity_2 L c hz]
      exact weierstrassCurveIdentity_17 hx (sub_eq_zero.mp h)
    · refine ⟨-z, ?_⟩
      rw [latticeNegMemEq L c hz, arrIdentityIdentity_2 L c hz, WeierstrassCurve.Affine.Point.neg_some]
      refine weierstrassCurveIdentity_17 hx ?_
      simp only [WeierstrassCurve.Affine.negY, IsogenyEstimates.TranscendenceMethod.U.weierstrassCurve_5]
      linear_combination -h

theorem subMemLattice_6 (L : PeriodPair) (a b : ℂ) (ha : a ∉ L.lattice) (hb : b ∉ L.lattice)
    (hP : PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L b)
    (hD : PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L b) :
    a - b ∈ L.lattice := by
  have heq : IsogenyEstimates.TranscendenceMethod.U.toAffinePoint_17 L 0 (IsogenyEstimates.TranscendenceMethod.U.weierstrassCurve_5 L 0) a =
      IsogenyEstimates.TranscendenceMethod.U.toAffinePoint_17 L 0 (IsogenyEstimates.TranscendenceMethod.U.weierstrassCurve_5 L 0) b := by
    rw [arrIdentityIdentity_2 L 0 ha, arrIdentityIdentity_2 L 0 hb]
    simp only [IsogenyEstimates.TranscendenceMethod.U.periodPairWeierstrassP_2, IsogenyEstimates.TranscendenceMethod.U.periodPairDerivWeierstrassP, hP, hD]
  have h1 := addIdentity_975 L 0 a (-b)
  rw [latticeNegMemEq L 0 hb, ← heq, add_neg_cancel, ← sub_eq_add_neg] at h1
  exact (latticeIff_17 L 0 (a - b)).mp h1

end

end IsogenyEstimates.TranscendenceMethod.TidLePureIffTheory

namespace IsogenyEstimates.TranscendenceMethod

theorem weierstrassPInProof_6 : IsogenyEstimates.TranscendenceMethod.U.PeriodPairLatticeCondition_13 := fun L a b ha hb hP hD =>
  TidLePureIffTheory.subMemLattice_6 L a b ha hb hP hD

theorem addIdentity_1007 : IsogenyEstimates.TranscendenceMethod.U.PeriodPairLatticeCondition_22 := fun L c w z hw => TidLePureIffTheory.addIdentity_1277 L c w z hw

theorem addIdentity_1196 : IsogenyEstimates.TranscendenceMethod.U.PeriodPairWeierstrassCurveCondition := fun L c a b => TidLePureIffTheory.addIdentity_975 L c a b

theorem weierstrassPInProof_2 : IsogenyEstimates.TranscendenceMethod.U.PeriodPairLatticeCondition_11 := fun L x0 => TidLePureIffTheory.latticeEqX0 L x0

theorem analyticAtMemSingleton : IsogenyEstimates.TranscendenceMethod.U.U2Impl := fun L c =>
  ⟨TidLePureIffTheory.addIdentity_975 L c, TidLePureIffTheory.latticeIff_17 L c, TidLePureIffTheory.surjectiveInProof_28 L c⟩

end IsogenyEstimates.TranscendenceMethod
