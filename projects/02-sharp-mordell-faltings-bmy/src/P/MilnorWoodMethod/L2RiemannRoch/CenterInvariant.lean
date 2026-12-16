import P.MilnorWoodMethod.L2RiemannRoch.SaturationPointCount

noncomputable section

namespace Arithmetic.MilnorWood.CountImpl

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic (Space detIdentity)

namespace hderivLiftKey

theorem differentiableAtGtDet_4 {κ : Type} [Fintype κ] [DecidableEq κ] {M : ℂ → Matrix κ κ ℂ} {t : ℂ}
    (h : ∀ a b, DifferentiableAt ℂ (fun u => M u a b) t) :
    DifferentiableAt ℂ (fun u => (M u).det) t := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  refine DifferentiableAt.const_mul ?_ _
  exact DifferentiableAt.fun_finsetProd fun i _ => h _ _

theorem tendstoGtPow_6 {n : ℤ} (hn : 0 < n) :
    Tendsto (fun u : ℂ => u ^ n) (𝓝[≠] 0) (𝓝 0) := by
  lift n to ℕ using hn.le
  have hn' : n ≠ 0 := by exact_mod_cast hn.ne'
  simp only [zpow_natCast]
  have h := (continuous_pow n : Continuous fun u : ℂ => u ^ n).tendsto 0
  rw [zero_pow hn'] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem tendstoGtLam_29 {f : ℂ → ℂ} {z c : ℂ} {N : ℤ}
    (h : Tendsto (fun u => f (z + u) / u ^ N) (𝓝[≠] 0) (𝓝 c)) :
    Tendsto (fun t => f t / (t - z) ^ N) (𝓝[≠] z) (𝓝 c) := by
  have h1 : Tendsto (fun t : ℂ => t - z) (𝓝[≠] z) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    ·       exact ((continuous_sub_right z).tendsto' z 0 (sub_self z)).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun t ht => sub_ne_zero.2 ht
  refine (h.comp h1).congr fun t => ?_
  simp only [Function.comp_apply, add_sub_cancel]

theorem sumEqProd_4 {ι : Type} {Z : Finset ι} (N : ι → ℤ) {u : ℂ} (hu : u ≠ 0) :
    ∏ z ∈ Z, u ^ N z = u ^ ∑ z ∈ Z, N z := by
  classical
  induction Z using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hu]

theorem wEqSum (D : ℂ → ℂ) (Z : Finset ℂ) (N : ℂ → ℤ) (W M : ℤ)
    (hD : ∀ t ∉ Z, DifferentiableAt ℂ D t ∧ D t ≠ 0)
    (hz : ∀ z ∈ Z, ∃ c ≠ 0, Tendsto (fun u => D (z + u) / u ^ N z) (𝓝[≠] 0) (𝓝 c))
    (hinf : ∃ c ≠ 0, Tendsto (fun u : ℂ => u ^ W * D u⁻¹ / u ^ M) (𝓝[≠] 0) (𝓝 c)) :
    W = M + ∑ z ∈ Z, N z := by
  classical
  choose! c hc0 hct using hz
  obtain ⟨subInProof_56, hCocompact_5, hCocompact_4⟩ := hinf
  set P : ℂ → ℂ := fun t => ∏ z ∈ Z, (t - z) ^ N z with hPdef
  set Q : ℂ → ℂ → ℂ := fun z t => ∏ z' ∈ Z.erase z, (t - z') ^ N z' with hQEqAdd
  set G : ℂ → ℂ := fun t => if t ∈ Z then c t / Q t t else D t / P t with hGdef
  have hPQ : ∀ z ∈ Z, ∀ t, P t = (t - z) ^ N z * Q z t := fun z hz t =>
    (Finset.mul_prod_erase Z (fun z' => (t - z') ^ N z') hz).symm
  have hP0 : ∀ t ∉ Z, P t ≠ 0 := fun t ht =>
    Finset.prod_ne_zero_iff.2 fun z hz => zpow_ne_zero _ (sub_ne_zero.2 fun h => ht (h ▸ hz))
  have hAevalGtElim : ∀ z, Q z z ≠ 0 := fun z =>
    Finset.prod_ne_zero_iff.2 fun z' hz' =>
      zpow_ne_zero _ (sub_ne_zero.2 fun h => Finset.ne_of_mem_erase hz' h.symm)
  have hNatDegreeLeN : ∀ t ∉ Z, DifferentiableAt ℂ P t := fun t ht =>
    DifferentiableAt.fun_finsetProd fun z hz =>
      (differentiableAt_id.sub_const z).zpow
        (Or.inl (by simp only [id, sub_ne_zero]; rintro rfl; exact ht hz))
  have hQc : ∀ z, ContinuousAt (Q z) z := fun z =>
    (DifferentiableAt.fun_finsetProd fun z' hz' => (differentiableAt_id.sub_const z').zpow
      (Or.inl (by
        simp only [id, sub_ne_zero]; rintro rfl
        exact Finset.ne_of_mem_erase hz' rfl))).continuousAt
  have hGIdentity_4 : ∀ t ∉ Z, G =ᶠ[𝓝 t] fun t => D t / P t := fun t ht => by
    filter_upwards [Z.finite_toSet.isClosed.isOpen_compl.mem_nhds ht] with t' ht'
    have ht'' : t' ∉ Z := ht'
    simp only [hGdef, ht'', ↓reduceIte]
  have hDifferentiableAtIdentity_24 : ∀ t ∉ Z, DifferentiableAt ℂ G t := fun t ht =>
    ((hD t ht).1.div (hNatDegreeLeN t ht) (hP0 t ht)).congr_of_eventuallyEq (hGIdentity_4 t ht)
  have differentiableAtInProof_33 : Differentiable ℂ G := by
    intro z
    by_cases hz : z ∈ Z
    swap
    · exact hDifferentiableAtIdentity_24 z hz
    set s : Set ℂ := (↑(Z.erase z) : Set ℂ)ᶜ
    have hs : s ∈ 𝓝 z :=
      (Z.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    have hsZ : ∀ t ∈ s, t ≠ z → t ∉ Z := fun t htsImpl htzImpl hTMembership_3 =>
      htsImpl (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨htzImpl, hTMembership_3⟩))
    have h1 : DifferentiableOn ℂ G (s \ {z}) := fun t ht =>
      (hDifferentiableAtIdentity_24 t (hsZ t ht.1 ht.2)).differentiableWithinAt
    have h2 : ContinuousAt G z := by
      rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
      have mvPolynomialEval_42 : G z = c z / Q z z := by simp only [hGdef, hz, ↓reduceIte]
      rw [mvPolynomialEval_42]
      have hlim := (tendstoGtLam_29 (hct z hz)).div
        ((hQc z).tendsto.mono_left nhdsWithin_le_nhds) (hAevalGtElim z)
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hs] with t ht htsImpl
      have hTMembership_3 : t ∉ Z := hsZ t htsImpl ht
      simp only [Pi.div_apply, hGdef, hTMembership_3, ↓reduceIte, hPQ z hz t, div_div]
    exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hs).1
      ⟨h1, h2⟩).differentiableAt hs
  have hG0Impl : ∀ t, G t ≠ 0 := by
    intro t
    by_cases ht : t ∈ Z
    · simp only [hGdef, ht, ↓reduceIte]; exact div_ne_zero (hc0 t ht) (hAevalGtElim t)
    · simp only [hGdef, ht, ↓reduceIte]; exact div_ne_zero (hD t ht).2 (hP0 t ht)
  set S : ℤ := ∑ z ∈ Z, N z
  set K : ℤ := M + S - W
  set R : ℂ → ℂ := fun u => ∏ z ∈ Z, (1 - z * u) ^ N z with hSubmoduleConditionEqMaxSubmodule
  have houseCoeff : Tendsto R (𝓝[≠] 0) (𝓝 1) := by
    have : ContinuousAt R 0 := (DifferentiableAt.fun_finsetProd fun z _ =>
      ((differentiableAt_const _).sub (differentiableAt_id.const_mul z)).zpow
        (Or.inl (by simp))).continuousAt
    have h := this.tendsto
    simp only [hSubmoduleConditionEqMaxSubmodule, mul_zero, sub_zero, one_zpow, Finset.prod_const_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  have insertOnePoint : (↑Z : Set ℂ)ᶜ ∈ Bornology.cobounded ℂ :=
    Bornology.isBounded_def.1 (Set.Finite.isBounded Z.finite_toSet)
  have logHeightLeFinrank : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ∈ ({0}ᶜ : Set ℂ) ∧ u⁻¹ ∈ (↑Z : Set ℂ)ᶜ :=
    eventually_mem_nhdsWithin.and (Filter.tendsto_inv₀_nhdsNE_zero.eventually insertOnePoint)
  have hInfinitePlace_10 : Tendsto (fun u => G u⁻¹ / u ^ K) (𝓝[≠] 0) (𝓝 subInProof_56) := by
    have h := hCocompact_4.div houseCoeff one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [logHeightLeFinrank] with u hu
    have hu0 : u ≠ 0 := hu.1
    have hCocompact : u⁻¹ ∉ Z := hu.2
    simp only [Pi.div_apply]
    have hAsIdealIff : P u⁻¹ = (u ^ S)⁻¹ * R u := by
      simp only [hPdef, hSubmoduleConditionEqMaxSubmodule, S]
      rw [← sumEqProd_4 N hu0, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun z _ => ?_
      rw [← inv_zpow, ← mul_zpow]
      congr 1
      field_simp
    simp only [hGdef, hCocompact, ↓reduceIte, hAsIdealIff, K]
    rw [zpow_sub₀ hu0, zpow_add₀ hu0]
    rcases eq_or_ne (R u) 0 with hR | hR
    · simp [hR]
    · have h1 := zpow_ne_zero W hu0
      have h2 := zpow_ne_zero M hu0
      have h3 := zpow_ne_zero S hu0
      field_simp
  have hTendstoEqBy_16 : Tendsto (fun t : ℂ => t⁻¹) (Filter.cocompact ℂ) (𝓝[≠] 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact Filter.tendsto_inv₀_cobounded'
  have hK : K = 0 := by
    rcases lt_trichotomy K 0 with hK | hK | hK
    · exfalso
      have h1 : Tendsto (fun u => (G u⁻¹)⁻¹) (𝓝[≠] 0) (𝓝 0) := by
        have h := (hInfinitePlace_10.inv₀ hCocompact_5).mul (tendstoGtPow_6 (neg_pos.2 hK))
        rw [mul_zero] at h
        refine h.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hu0 : u ≠ 0 := hu
        rw [inv_div, zpow_neg]
        have := zpow_ne_zero K hu0
        field_simp
      have h2 : Tendsto (fun t => (G t)⁻¹) (Filter.cocompact ℂ) (𝓝 0) := by
        refine (h1.comp hTendstoEqBy_16).congr fun t => ?_
        simp only [Function.comp_apply, inv_inv]
      exact inv_ne_zero (hG0Impl 0) ((differentiableAtInProof_33.inv hG0Impl).apply_eq_of_tendsto_cocompact 0 h2)
    · exact hK
    · exfalso
      have h1 : Tendsto (fun u => G u⁻¹) (𝓝[≠] 0) (𝓝 0) := by
        have h := hInfinitePlace_10.mul (tendstoGtPow_6 hK)
        rw [mul_zero] at h
        refine h.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hu0 : u ≠ 0 := hu
        have := zpow_ne_zero K hu0
        field_simp
      have h2 : Tendsto G (Filter.cocompact ℂ) (𝓝 0) := by
        refine (h1.comp hTendstoEqBy_16).congr fun t => ?_
        simp only [Function.comp_apply, inv_inv]
      exact hG0Impl 0 (differentiableAtInProof_33.apply_eq_of_tendsto_cocompact 0 h2)
  simp only [K] at hK
  omega

end hderivLiftKey

namespace hderivLiftKey

theorem pairIff {X : Type} {C : SpaceMvPolynomialIsCoveringMapOnData X 1} {t : ℂ} {x : X} :
    x ∈ C.detLogIff (fun _ => t) ↔ x ∈ C.Ω ∧ C.p x 0 = t := by
  simp only [SpaceMvPolynomialIsCoveringMapOnData.detLogIff, mem_inter_iff, mem_preimage, mem_singleton_iff]
  refine and_congr_right fun _ => ⟨fun h => by rw [h], fun h => funext fun i => ?_⟩
  rw [Subsingleton.elim i 0, h]

theorem sMembership_41 {e : ℕ} {r : ℝ} {s u : ℂ} (he : 0 < e) (hu : u ≠ 0) (valueNeZero_14 : ‖u‖ < r)
    (hs : s ^ e = u) : s ∈ arithmeticInProof_5 e r := by
  refine ⟨fun h => hu (by rw [← hs, h, zero_pow he.ne']), ?_⟩
  rw [← norm_pow, hs]
  exact valueNeZero_14

theorem indicatorIdentity_12 {X : Type} {C : SpaceMvPolynomialIsCoveringMapOnData X 1} {k : ℕ} {e : Fin k → ℕ} {σ : Fin k → ℂ → X}
    (PrImpl : Fin k → Prop) [DecidablePred PrImpl] (t u : ℂ) (hfin : (C.detLogIff (fun _ => t)).Finite)
    (hA : ∀ i, PrImpl i → ∀ s, s ^ e i = u → σ i s ∈ C.detLogIff (fun _ => t))
    (hB : ∀ x ∈ C.detLogIff (fun _ => t), ∃ i s, PrImpl i ∧ s ^ e i = u ∧ σ i s = x)
    (hC : ∀ i j s s', PrImpl i → PrImpl j → s ^ e i = u → s' ^ e j = u → σ i s = σ j s' →
      i = j ∧ s = s')
    (g : X → ℂ) :
    ∑ᶠ x ∈ C.detLogIff (fun _ => t), g x =
      ∑ i : {i // PrImpl i}, ∑ᶠ s ∈ {s : ℂ | s ^ e i.1 = u}, g (σ i.1 s) := by
  have hT : C.detLogIff (fun _ => t) = ⋃ i : {i // PrImpl i}, σ i.1 '' {s | s ^ e i.1 = u} := by
    ext x
    simp only [mem_iUnion, mem_image]
    constructor
    · intro hx
      obtain ⟨i, s, hi, hs, rfl⟩ := hB x hx
      exact ⟨⟨i, hi⟩, s, hs, rfl⟩
    · rintro ⟨i, s, hs, rfl⟩
      exact hA _ i.2 _ hs
  rw [hT, finsum_mem_iUnion, finsum_eq_sum_of_fintype]
  · refine Finset.sum_congr rfl fun i _ => finsum_mem_image fun s hs s' hs' h => ?_
    exact (hC _ _ _ _ i.2 i.2 hs hs' h).2
  · intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro x ⟨s, hs, rfl⟩ ⟨s', hs', h⟩
    exact hij (Subtype.ext (hC _ _ _ _ i.2 j.2 hs hs' h.symm).1)
  · intro i
    refine hfin.subset ?_
    rintro x ⟨s, hs, rfl⟩
    exact hA _ i.2 _ hs

theorem hrootsHuniqMem {X : Type} [TopologicalSpace X] {C : SpaceMvPolynomialIsCoveringMapOnData X 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ}
    {σ : Fin k → ℂ → X} {r : ℝ} (hE : C.MvPolynomialEvalCondition_7 β e σ r) {z u : ℂ}
    (hz : MvPolynomial.eval (fun _ => z) C.Δ = 0) (hu : u ≠ 0) (valueNeZero_14 : ‖u‖ < r) :
    (∀ i, β i = some z → ∀ s, s ^ e i = u → σ i s ∈ C.detLogIff (fun _ => z + u)) ∧
    (∀ x ∈ C.detLogIff (fun _ => z + u), ∃ i s, β i = some z ∧ s ^ e i = u ∧ σ i s = x) ∧
    (∀ i j s s', β i = some z → β j = some z → s ^ e i = u → s' ^ e j = u → σ i s = σ j s' →
      i = j ∧ s = s') := by
  obtain ⟨hr, hroots, shrinkInProof, huniq⟩ := hE
  have hA : ∀ i, β i = some z → ∀ s, s ^ e i = u → σ i s ∈ C.detLogIff (fun _ => z + u) := by
    intro i hi s hs
    have hsdImpl := sMembership_41 (shrinkInProof i).1 hu valueNeZero_14 hs
    refine pairIff.2 ⟨((shrinkInProof i).2.2.2 s hsdImpl).1, ?_⟩
    rw [((shrinkInProof i).2.2.2 s hsdImpl).2, hi]
    simp only [elimInProof_11, Option.elim, hs]
  have valuationAlgebraMap_5 : ∀ x, C.p x 0 = z + u →
      ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p x 0 - b‖ < r :=
    fun x hxp => ⟨z, hz, by rw [hxp, add_sub_cancel_left]; exact valueNeZero_14⟩
  refine ⟨hA, ?_, ?_⟩
  · intro x hx
    obtain ⟨icc_27, hxp⟩ := pairIff.1 hx
    obtain ⟨⟨i, s⟩, ⟨hs, hσ⟩, -⟩ := huniq x icc_27 (Or.inr (valuationAlgebraMap_5 x hxp))
    have hp := ((shrinkInProof i).2.2.2 s hs).2
    rw [hσ, hxp] at hp
    have constantZeroNumberField : ‖s ^ e i‖ < r := by rw [norm_pow]; exact hs.2
    have hs0 : s ^ e i ≠ 0 := pow_ne_zero _ hs.1
    rcases hb : β i with _ | b
    · exfalso
      simp only [hb, elimInProof_11, Option.elim] at hp
      have h1 : r⁻¹ < ‖z + u‖ := by
        rw [hp, norm_inv]
        exact (inv_lt_inv₀ hr (norm_pos_iff.2 hs0)).2 constantZeroNumberField
      have h2 : ‖z + u‖ < r⁻¹ :=
        lt_of_le_of_lt (norm_add_le _ _) (by linarith [(hroots z hz).1])
      linarith
    · simp only [hb, elimInProof_11, Option.elim] at hp
      have hbrImpl := (shrinkInProof i).2.1 b hb
      by_cases hbz : b = z
      · subst hbz
        exact ⟨i, s, hb, add_left_cancel hp.symm, hσ⟩
      · exfalso
        have h1 := (hroots z hz).2 b hbrImpl hbz
        have h2 : ‖b - z‖ < 2 * r := by
          have : b - z = u - s ^ e i := by linear_combination -hp
          rw [this]
          linarith [norm_sub_le u (s ^ e i)]
        linarith
  · intro i j s s' hi hj hs hs' h
    obtain ⟨icc_27, hxp⟩ := pairIff.1 (hA i hi s hs)
    obtain ⟨p, -, huqImpl⟩ := huniq _ icc_27 (Or.inr (valuationAlgebraMap_5 _ hxp))
    have h1 := huqImpl (i, s) ⟨sMembership_41 (shrinkInProof i).1 hu valueNeZero_14 hs, rfl⟩
    have h2 := huqImpl (j, s') ⟨sMembership_41 (shrinkInProof j).1 hu valueNeZero_14 hs', h.symm⟩
    have := h1.trans h2.symm
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem hrootsHuniqMem_2 {X : Type} [TopologicalSpace X] {C : SpaceMvPolynomialIsCoveringMapOnData X 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ}
    {σ : Fin k → ℂ → X} {r : ℝ} (hE : C.MvPolynomialEvalCondition_7 β e σ r) {u : ℂ} (hu : u ≠ 0) (valueNeZero_14 : ‖u‖ < r) :
    (∀ i, β i = none → ∀ s, s ^ e i = u → σ i s ∈ C.detLogIff (fun _ => u⁻¹)) ∧
    (∀ x ∈ C.detLogIff (fun _ => u⁻¹), ∃ i s, β i = none ∧ s ^ e i = u ∧ σ i s = x) ∧
    (∀ i j s s', β i = none → β j = none → s ^ e i = u → s' ^ e j = u → σ i s = σ j s' →
      i = j ∧ s = s') := by
  obtain ⟨hr, hroots, shrinkInProof, huniq⟩ := hE
  have hA : ∀ i, β i = none → ∀ s, s ^ e i = u → σ i s ∈ C.detLogIff (fun _ => u⁻¹) := by
    intro i hi s hs
    have hsdImpl := sMembership_41 (shrinkInProof i).1 hu valueNeZero_14 hs
    refine pairIff.2 ⟨((shrinkInProof i).2.2.2 s hsdImpl).1, ?_⟩
    rw [((shrinkInProof i).2.2.2 s hsdImpl).2, hi]
    simp only [elimInProof_11, Option.elim, hs]
  have hbig : r⁻¹ < ‖u⁻¹‖ := by
    rw [norm_inv]
    exact (inv_lt_inv₀ hr (norm_pos_iff.2 hu)).2 valueNeZero_14
  refine ⟨hA, ?_, ?_⟩
  · intro x hx
    obtain ⟨icc_27, hxp⟩ := pairIff.1 hx
    obtain ⟨⟨i, s⟩, ⟨hs, hσ⟩, -⟩ := huniq x icc_27 (Or.inl (by rw [hxp]; exact hbig))
    have hp := ((shrinkInProof i).2.2.2 s hs).2
    rw [hσ, hxp] at hp
    have constantZeroNumberField : ‖s ^ e i‖ < r := by rw [norm_pow]; exact hs.2
    rcases hb : β i with _ | b
    · simp only [hb, elimInProof_11, Option.elim] at hp
      exact ⟨i, s, hb, (inv_inj.1 hp).symm, hσ⟩
    · exfalso
      simp only [hb, elimInProof_11, Option.elim] at hp
      have hbrImpl := (shrinkInProof i).2.1 b hb
      have h2 : ‖u⁻¹‖ < r⁻¹ := by
        rw [hp]
        exact lt_of_le_of_lt (norm_add_le _ _) (by linarith [(hroots b hbrImpl).1])
      linarith
  · intro i j s s' hi hj hs hs' h
    obtain ⟨icc_27, hxp⟩ := pairIff.1 (hA i hi s hs)
    obtain ⟨p, -, huqImpl⟩ := huniq _ icc_27 (Or.inl (by rw [hxp]; exact hbig))
    have h1 := huqImpl (i, s) ⟨sMembership_41 (shrinkInProof i).1 hu valueNeZero_14 hs, rfl⟩
    have h2 := huqImpl (j, s') ⟨sMembership_41 (shrinkInProof j).1 hu valueNeZero_14 hs', h.symm⟩
    have := h1.trans h2.symm
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem differentiableAtNeZero {X : Type} [TopologicalSpace X] {C : SpaceMvPolynomialIsCoveringMapOnData X 1} (hs : C.MvPolynomialEvalCondition)
    (hL : FderivMvPolynomialCondition) (b : Fin C.asIdealEqP → X → ℂ)
    (hb : ∀ a, C.OpensDifferentiableAtToMulData (b a))
    (hind : ∀ c : Fin C.asIdealEqP → ℂ, ∀ ξ, MvPolynomial.eval ξ C.Δ ≠ 0 →
      (∀ x ∈ C.detLogIff ξ, ∑ a, c a * b a x = 0) → c = 0)
    {t : ℂ} (ht : MvPolynomial.eval (fun _ => t) C.Δ ≠ 0) :
    DifferentiableAt ℂ
      (fun t => (Matrix.of fun a a' => ∑ᶠ x ∈ C.detLogIff (fun _ => t), b a x * b a' x).det) t ∧
    (Matrix.of fun a a' => ∑ᶠ x ∈ C.detLogIff (fun _ => t), b a x * b a' x).det ≠ 0 := by
  obtain ⟨-, -, circleMapInProof_4, -, -, -, -, -⟩ := hL 1 X C hs
  have hopen : IsOpen {ξ : Space 1 | MvPolynomial.eval ξ C.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval C.Δ) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (fun _ => t) ht
  obtain ⟨σ, hσ, hbij⟩ := circleMapInProof_4 (ball (fun _ => t) ε) isOpen_ball (convex_ball _ _) hball
  have hsum : ∀ ξ ∈ ball (fun _ : Fin 1 => t) ε, ∀ g : X → ℂ,
      ∑ᶠ x ∈ C.detLogIff ξ, g x = ∑ j, g (σ j ξ) := by
    intro ξ hξ g
    rw [← finsum_mem_eq_of_bijOn (fun j => σ j ξ) (hbij ξ hξ) (fun j _ => rfl), finsum_mem_univ,
      finsum_eq_sum_of_fintype]
  have hinImpl : ∀ u : ℂ, u ∈ ball t ε → (fun _ : Fin 1 => u) ∈ ball (fun _ : Fin 1 => t) ε := by
    intro u hu
    rw [mem_ball, dist_pi_const]
    exact hu
  have logHeightLeFinrank : ∀ᶠ u in 𝓝 t,
      (Matrix.of fun a a' => ∑ᶠ x ∈ C.detLogIff (fun _ => u), b a x * b a' x).det =
      (Matrix.of fun a a' => ∑ j, b a (σ j (fun _ => u)) * b a' (σ j (fun _ => u))).det := by
    filter_upwards [Metric.ball_mem_nhds t hε] with u hu
    congr 1
    ext a a'
    simp only [Matrix.of_apply]
    exact hsum _ (hinImpl u hu) _
  have hptImpl : DifferentiableAt ℂ (fun u : ℂ => (fun _ : Fin 1 => u)) t :=
    differentiableAt_pi.2 fun _ => differentiableAt_id
  have hcomp : ∀ a j, DifferentiableAt ℂ (fun u : ℂ => b a (σ j (fun _ => u))) t := by
    intro a j
    have h1 : DifferentiableAt ℂ (b a ∘ σ j) (fun _ => t) :=
      ((hb a) _ _ (hσ j)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hε))
    exact h1.comp (f := fun u : ℂ => (fun _ : Fin 1 => u)) t hptImpl
  refine ⟨?_, ?_⟩
  · refine DifferentiableAt.congr_of_eventuallyEq ?_ logHeightLeFinrank
    refine differentiableAtGtDet_4 fun a a' => ?_
    simp only [Matrix.of_apply]
    exact DifferentiableAt.fun_sum fun j _ => (hcomp a j).fun_mul (hcomp a' j)
  · rw [logHeightLeFinrank.self_of_nhds]
    set B : Matrix (Fin C.asIdealEqP) (Fin C.asIdealEqP) ℂ := Matrix.of fun a j => b a (σ j (fun _ => t))
    have hM : (Matrix.of fun a a' => ∑ j, b a (σ j (fun _ => t)) * b a' (σ j (fun _ => t))) =
        B * B.transpose := by
      ext a a'
      simp [B, Matrix.mul_apply]
    rw [hM, Matrix.det_mul, Matrix.det_transpose]
    refine mul_self_ne_zero.2 fun hB => ?_
    obtain ⟨v, hv0Impl, hvImpl⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hB
    refine hv0Impl (hind v _ ht fun x hx => ?_)
    obtain ⟨j, -, rfl⟩ := (hbij _ (mem_ball_self hε)).surjOn hx
    have := congrFun hvImpl j
    simpa [Matrix.vecMul, dotProduct, B] using this

end hderivLiftKey

namespace hderivLiftKey

theorem isOpenInProof_16 (e : ℕ) (r : ℝ) : IsOpen (arithmeticInProof_5 e r) :=
  isOpen_ne.inter (isOpen_lt (continuous_norm.pow e) continuous_const)

theorem sMembership_58 {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ arithmeticInProof_5 e r := by
  have h1 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e < r :=
    (continuous_norm.pow e).continuousAt.eventually_lt continuousAt_const
      (by simp [zero_pow he.ne', hr])
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with s hs hs'
  exact ⟨hs, hs'⟩

theorem powGt_92 {f : ℂ → ℂ} {n ν : ℤ} (h : ArithmeticCountCondition f (ν - n)) :
    ArithmeticCountCondition (fun s => s ^ n * f s) ν := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  filter_upwards [hc, self_mem_nhdsWithin] with s hs hs0
  have hn0Impl : ‖s‖ ≠ 0 := norm_ne_zero_iff.2 hs0
  have hpos : 0 < ‖s‖ ^ n := zpow_pos (norm_pos_iff.2 hs0) n
  rw [norm_mul, norm_zpow]
  calc ‖s‖ ^ n * ‖f s‖ ≤ ‖s‖ ^ n * (c * ‖s‖ ^ (ν - n)) := mul_le_mul_of_nonneg_left hs hpos.le
    _ = c * ‖s‖ ^ ν := by
      rw [zpow_sub₀ hn0Impl]
      field_simp

theorem sumIdentity_743 {α : Type} {s : Set α} (hs : s.Finite) (c : ℂ) (f : α → ℂ) :
    ∑ᶠ x ∈ s, c * f x = c * ∑ᶠ x ∈ s, f x := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, finsum_mem_eq_finite_toFinset_sum _ hs,
    Finset.mul_sum]

theorem mulEqSupport_2 {k : ℕ} (β : Fin k → Option ℂ) (f : Fin k → ℤ) :
    ∑ i, f i = ∑ i : {i // β i = none}, f i.1 +
      ∑ z ∈ Finset.univ.biUnion (fun i => (β i).toFinset), ∑ i : {i // β i = some z}, f i.1 := by
  have h1 : ∑ i : {i // β i = none}, f i.1 = ∑ i, if β i = none then f i else 0 :=
    (Finset.sum_subtype (Finset.univ.filter fun i => β i = none) (by simp) f).symm.trans
      (Finset.sum_filter _ _)
  have h2 : ∀ z, ∑ i : {i // β i = some z}, f i.1 = ∑ i, if β i = some z then f i else 0 :=
    fun z => (Finset.sum_subtype (Finset.univ.filter fun i => β i = some z) (by simp) f).symm.trans
      (Finset.sum_filter _ _)
  rw [h1, Finset.sum_congr rfl (fun z _ => h2 z), Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hb : β i with _ | z0
  · simp
  · have : z0 ∈ Finset.univ.biUnion (fun i => (β i).toFinset) :=
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simp [hb]⟩
    simp [this]

theorem centerInvariant {X : Type} [TopologicalSpace X] {C : SpaceMvPolynomialIsCoveringMapOnData X 1} {k : ℕ} {β : Fin k → Option ℂ}
    {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ} {ν : Fin k → ℤ} (hL : ModelCondition)
    (hderivLift : CardDifferentiableAtCondition) (hs : C.MvPolynomialEvalCondition) (hE : C.MvPolynomialEvalCondition_7 β e σ r)
    (b : Fin C.asIdealEqP → X → ℂ) (w : Fin C.asIdealEqP → ℤ)
    (hElimMembership : ∀ a, b a ∈ elimInProof_72 C β e σ ν (w a))
    (hind : ∀ c : Fin C.asIdealEqP → ℂ,
      (∀ ξ, MvPolynomial.eval ξ C.Δ ≠ 0 → (∀ x ∈ C.detLogIff ξ, ∑ a, c a * b a x = 0) → c = 0) ∧
      (∀ z : ℂ, MvPolynomial.eval (fun _ => z) C.Δ = 0 →
        (∀ i, β i = some z → ArithmeticCountCondition (∑ a, c a • (b a ∘ σ i)) (ν i + e i)) → c = 0) ∧
      ((∀ i, β i = none → ArithmeticCountCondition (∑ a, c a • fun s => s ^ (w a * e i) * b a (σ i s))
        (ν i + e i)) → c = 0)) :
    2 * ∑ a, w a = ∑ i, (2 * ν i + e i - 1) := by
  classical
  have hEImpl := hE
  obtain ⟨hr, hroots, shrinkInProof, huniq⟩ := hEImpl
  have circleMapInProof_4 := hL.fderivIdentity_2 1 X C hs
  have hSliceIdentity_2 := hL.sliceInProof_2 X C k β e σ r hs hE
  have hCocompact_3 : ∀ a, C.OpensDifferentiableAtToMulData (b a) := fun a => (hElimMembership a).1
  have hCocompact_2 := hSliceIdentity_2.2.2.2.2.2.1
  rcases Nat.eq_zero_or_pos C.asIdealEqP with h0 | hpos
  · have hk : ∀ i : Fin k, False := by
      intro i
      have hm : 0 < min r 1 := lt_min hr one_pos
      set s : ℂ := ((min r 1 / 2 : ℝ) : ℂ) with hsdef
      have hsn : ‖s‖ = min r 1 / 2 := by
        rw [hsdef, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      have hsdImpl : s ∈ arithmeticInProof_5 (e i) r := by
        refine ⟨fun h => by rw [h, norm_zero] at hsn; linarith, ?_⟩
        have h1 : ‖s‖ ^ e i ≤ ‖s‖ := pow_le_of_le_one (norm_nonneg _)
          (by rw [hsn]; linarith [min_le_right r 1]) (shrinkInProof i).1.ne'
        linarith [min_le_left r 1]
      have hx := (shrinkInProof i).2.2.2 s hsdImpl
      have hcard := circleMapInProof_4.2.1 _ (hs.2.1 _ hx.1)
      have hmem : σ i s ∈ C.detLogIff (C.p (σ i s)) := ⟨hx.1, rfl⟩
      have := (Set.ncard_pos (hs.2.2.2 _)).2 ⟨_, hmem⟩
      omega
    have : IsEmpty (Fin k) := ⟨fun i => hk i⟩
    have : IsEmpty (Fin C.asIdealEqP) := by rw [h0]; infer_instance
    simp
  set Z : Finset ℂ := Finset.univ.biUnion (fun i => (β i).toFinset) with spaceInProof_38
  have hZImpl : ∀ z, z ∈ Z ↔ ∃ i, β i = some z := by simp [spaceInProof_38]
  have hByIdentity_740 : ∀ t : ℂ, MvPolynomial.eval (fun _ => t) C.Δ = 0 → t ∈ Z := by
    intro t ht
    have h := hCocompact_2 (some t) (fun c hc => by cases hc; exact ht)
    obtain ⟨i, hi, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne hpos.ne')
    exact (hZImpl t).2 ⟨i, (Finset.mem_filter.1 hi).2⟩
  set D : ℂ → ℂ := fun t =>
    (Matrix.of fun a a' => ∑ᶠ x ∈ C.detLogIff (fun _ => t), b a x * b a' x).det with denInProof_12
  set N : ℂ → ℤ := fun z => ∑ i : {i // β i = some z}, (2 * ν i.1 + e i.1 - 1) with hXIdentity_2
  set M : ℤ := ∑ i : {i // β i = none}, (2 * ν i.1 + e i.1 - 1) with hMdefImpl
  have hD : ∀ t ∉ Z, DifferentiableAt ℂ D t ∧ D t ≠ 0 := fun t ht =>
    differentiableAtNeZero hs hL.fderivIdentity_2 b hCocompact_3 (fun c ξ => (hind c).1 ξ) (fun h => ht (hByIdentity_740 t h))
  have finsuppSingle_53 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ∈ ({0}ᶜ : Set ℂ) ∧ u ∈ ball (0 : ℂ) r :=
    eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (ball_mem_nhds 0 hr))
  have hz : ∀ z ∈ Z, ∃ c ≠ 0, Tendsto (fun u => D (z + u) / u ^ N z) (𝓝[≠] 0) (𝓝 c) := by
    intro z hzZ
    obtain ⟨i0, hi0Impl⟩ := (hZImpl z).1 hzZ
    have hz0Impl : MvPolynomial.eval (fun _ => z) C.Δ = 0 := (shrinkInProof i0).2.1 z hi0Impl
    have hcard : Fintype.card (Fin C.asIdealEqP) = ∑ i : {i // β i = some z}, e i.1 := by
      rw [Fintype.card_fin, ← hCocompact_2 (some z) (fun c hc => by cases hc; exact hz0Impl)]
      exact Finset.sum_subtype _ (by simp) e
    have hF : ∀ (a : Fin C.asIdealEqP) (i : {i // β i = some z}), ArithmeticCountCondition (b a ∘ σ i.1) (ν i.1) ∧
        ∀ᶠ s in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (b a ∘ σ i.1) s := by
      intro a i
      refine ⟨?_, ?_⟩
      · have h := (hElimMembership a).2.2 i.1
        simpa [i.2, Option.elim] using h
      · filter_upwards [sMembership_58 (shrinkInProof i.1).1 hr] with s hs'
        exact (hSliceIdentity_2.1 (b a) i.1 (hCocompact_3 a)).differentiableAt ((isOpenInProof_16 _ _).mem_nhds hs')
    obtain ⟨c, hc0, hc⟩ := hderivLift {i // β i = some z} (Fin C.asIdealEqP) (fun i => e i.1) (fun i => ν i.1)
      (fun a i => b a ∘ σ i.1) (fun i => (shrinkInProof i.1).1) hcard hF
      (fun c hc => (hind c).2.1 z hz0Impl fun i hi => hc ⟨i, hi⟩)
    refine ⟨c, hc0, hc.congr' ?_⟩
    filter_upwards [finsuppSingle_53] with u hu
    have hu0 : u ≠ 0 := hu.1
    have valueNeZero_14 : ‖u‖ < r := by simpa using hu.2
    obtain ⟨hA, hB, hC⟩ := hrootsHuniqMem hE hz0Impl hu0 valueNeZero_14
    simp only [denInProof_12, hXIdentity_2]
    congr 2
    ext a a'
    simp only [Matrix.of_apply]
    rw [indicatorIdentity_12 (fun i => β i = some z) (z + u) u (hs.2.2.2 _) hA hB hC]
    rfl
  have hinf : ∃ c ≠ 0, Tendsto (fun u : ℂ => u ^ (2 * ∑ a, w a) * D u⁻¹ / u ^ M) (𝓝[≠] 0)
      (𝓝 c) := by
    have hcard : Fintype.card (Fin C.asIdealEqP) = ∑ i : {i // β i = none}, e i.1 := by
      rw [Fintype.card_fin, ← hCocompact_2 none (fun c hc => by cases hc)]
      exact Finset.sum_subtype _ (by simp) e
    have hF : ∀ (a : Fin C.asIdealEqP) (i : {i // β i = none}),
        ArithmeticCountCondition (fun s => s ^ (w a * e i.1) * b a (σ i.1 s)) (ν i.1) ∧
        ∀ᶠ s in 𝓝[≠] (0 : ℂ),
          DifferentiableAt ℂ (fun s => s ^ (w a * e i.1) * b a (σ i.1 s)) s := by
      intro a i
      refine ⟨?_, ?_⟩
      · have h := (hElimMembership a).2.2 i.1
        simp only [i.2, Option.elim] at h
        exact powGt_92 (f := b a ∘ σ i.1) h
      · filter_upwards [sMembership_58 (shrinkInProof i.1).1 hr] with s hs'
        have h1 := (hSliceIdentity_2.1 (b a) i.1 (hCocompact_3 a)).differentiableAt ((isOpenInProof_16 _ _).mem_nhds hs')
        exact (differentiableAt_id.zpow (Or.inl hs'.1)).fun_mul h1
    obtain ⟨c, hc0, hc⟩ := hderivLift {i // β i = none} (Fin C.asIdealEqP) (fun i => e i.1) (fun i => ν i.1)
      (fun a i s => s ^ (w a * e i.1) * b a (σ i.1 s)) (fun i => (shrinkInProof i.1).1) hcard hF
      (fun c hc => (hind c).2.2 fun i hi => hc ⟨i, hi⟩)
    refine ⟨c, hc0, hc.congr' ?_⟩
    filter_upwards [finsuppSingle_53] with u hu
    have hu0 : u ≠ 0 := hu.1
    have valueNeZero_14 : ‖u‖ < r := by simpa using hu.2
    obtain ⟨hA, hB, hC⟩ := hrootsHuniqMem_2 hE hu0 valueNeZero_14
    have hNormLeX : ∀ a a', (∑ i : {i // β i = none}, ∑ᶠ s ∈ {s : ℂ | s ^ e i.1 = u},
        s ^ (w a * e i.1) * b a (σ i.1 s) * (s ^ (w a' * e i.1) * b a' (σ i.1 s))) =
        u ^ w a * (u ^ w a' * ∑ᶠ x ∈ C.detLogIff (fun _ => u⁻¹), b a x * b a' x) := by
      intro a a'
      rw [← sumIdentity_743 (hs.2.2.2 _), ← sumIdentity_743 (hs.2.2.2 _),
        indicatorIdentity_12 (fun i => β i = none) u⁻¹ u
        (hs.2.2.2 _) hA hB hC]
      refine Finset.sum_congr rfl fun i _ => finsum_mem_congr rfl fun s hs' => ?_
      have hs'' : s ^ e i.1 = u := hs'
      have hpowImpl : ∀ n : ℤ, s ^ (n * (e i.1 : ℤ)) = u ^ n := fun n => by
        rw [mul_comm, zpow_mul, zpow_natCast, hs'']
      rw [hpowImpl, hpowImpl]
      ring
    have hmat : (Matrix.of fun a a' => ∑ i : {i // β i = none}, ∑ᶠ s ∈ {s : ℂ | s ^ e i.1 = u},
        s ^ (w a * e i.1) * b a (σ i.1 s) * (s ^ (w a' * e i.1) * b a' (σ i.1 s))) =
        Matrix.diagonal (fun a => u ^ w a) *
          (Matrix.of fun a a' => ∑ᶠ x ∈ C.detLogIff (fun _ => u⁻¹), b a x * b a' x) *
          Matrix.diagonal (fun a => u ^ w a) := by
      ext a a'
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, Matrix.of_apply, hNormLeX]
      ring
    simp only [Set.mem_ofPred_eq] at hmat
    rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, sumEqProd_4 _ hu0, two_mul,
      zpow_add₀ hu0]
    simp only [denInProof_12]
    ring
  have hmainImpl := wEqSum D Z N (2 * ∑ a, w a) M hD hz hinf
  rw [mulEqSupport_2 β, hmainImpl]

end hderivLiftKey


theorem hderivLiftKey : ModelConditionCondition_69 := by
  intro hL hderivLift hCB X _ C k β e σ r ν hs hE
  obtain ⟨b, w, hElimMembership, hdim, hind⟩ := hCB X C k β e σ r ν hs hE
  have key := hderivLiftKey.centerInvariant hL hderivLift hs hE b w hElimMembership hind
  filter_upwards [hdim] with m hm
  rw [hm, ← key]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  linarith

end Arithmetic.MilnorWood.CountImpl
