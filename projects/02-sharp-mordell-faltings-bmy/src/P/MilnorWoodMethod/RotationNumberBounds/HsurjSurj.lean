import P.MilnorWoodMethod.RotationNumberBounds.LevelBoundValuationIdentityOrderData

noncomputable section

open Set Filter Topology

namespace Arithmetic.MilnorWood.CoeffCondition
open Hyperbolic (Space)

variable {n : ℕ}

private lemma isOpenMemConvex {O : Set (Space n)} (hO : IsOpen O) (hc : Convex ℝ O)
    (a v : Space n) : IsOpen {l : ℂ | a + l • v ∈ O} ∧ Convex ℝ {l : ℂ | a + l • v ∈ O} := by
  refine ⟨hO.preimage (by fun_prop), ?_⟩
  have hlinImpl : IsLinearMap ℝ fun l : ℂ => l • v :=
    ⟨fun l m => add_smul l m v, fun c l => smul_assoc c l v⟩
  exact (hc.translate_preimage_right a).is_linear_preimage hlinImpl

private lemma addNeZero_31 {O : Set (Space n)} {h : Space n → ℂ} (hO : IsOpen O)
    (hc : Convex ℝ O) (hh : DifferentiableOn ℂ h O) {a v : Space n} (ha : a ∈ O) (ha0 : h a ≠ 0)
    {l : ℂ} (hl : a + l • v ∈ O) : ∀ᶠ w in 𝓝[≠] l, h (a + w • v) ≠ 0 := by
  obtain ⟨hIcoMembership_2, hLc⟩ := isOpenMemConvex hO hc a v
  set L := {l : ℂ | a + l • v ∈ O}
  have hd : DifferentiableOn ℂ (fun l : ℂ => h (a + l • v)) L :=
    hh.comp (by fun_prop) (fun l hl => hl)
  have han := hd.analyticOnNhd hIcoMembership_2
  rcases (han l hl).eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hLc.isPreconnected hl h0
      (show (0 : ℂ) ∈ L by simpa [L] using ha)
    exact absurd (by simpa using this) ha0
  · exact h0

private lemma tendstoGtAdd_4 (l : ℂ) : Tendsto (fun s : ℂ => l + s) (𝓝[≠] 0) (𝓝[≠] l) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun s hs => ?_⟩
  · exact ((continuous_const.add continuous_id).tendsto' 0 l (add_zero l)).mono_left
      nhdsWithin_le_nhds
  · simpa using hs

private lemma isPreconnectedContinuousOn (hPL : TopologicalSpaceMulActionCondition_4) {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z]
    [Group G] [MulAction G Z] {π : Z → X} {x : Space n → X} {O : Set (Space n)} {h : Space n → ℂ}
    (hπ : Order.MatrixSquareAlternatingBlockData G π univ) (hO : IsOpen O) (hc : Convex ℝ O) (hh : DifferentiableOn ℂ h O)
    (hx : ContinuousOn x {ζ ∈ O | h ζ ≠ 0})
    (encardEuclideanGeometry : ∀ ζ ∈ O, ∀ v, (∀ᶠ s in 𝓝[≠] (0 : ℂ), h (ζ + s • v) ≠ 0) →
      ContinuousOnIccCondition G π (fun s => x (ζ + s • v)) (· = 1))
    {a : Space n} (ha : a ∈ {ζ ∈ O | h ζ ≠ 0}) (b : Space n) {z : Z} (hz : π z = x a) :
    IsPreconnected {l : ℂ | a + l • (b - a) ∈ {ζ ∈ O | h ζ ≠ 0}} ∧
      ∃ τ : ℂ → Z, ContinuousOn τ {l : ℂ | a + l • (b - a) ∈ {ζ ∈ O | h ζ ≠ 0}} ∧ τ 0 = z ∧
        (∀ s, π (τ s) = x (a + s • (b - a))) ∧ (b = a → τ 1 = z) := by
  obtain ⟨hIcoMembership_2, hLc⟩ := isOpenMemConvex hO hc a (b - a)
  have key := hPL X Z G π (fun l => x (a + l • (b - a))) {l : ℂ | a + l • (b - a) ∈ O}
    {l : ℂ | a + l • (b - a) ∈ {ζ ∈ O | h ζ ≠ 0}} hπ hIcoMembership_2 hLc (fun l hl => hl.1)
    (fun l hl => by
      filter_upwards [addNeZero_31 hO hc hh ha.1 ha.2 hl,
        eventually_nhdsWithin_of_eventually_nhds (hIcoMembership_2.mem_nhds hl)] with w hw hwO
      exact ⟨hwO, hw⟩)
    (hx.comp (by fun_prop) (fun l hl => hl))
    (fun l hl => by
      have logHeightLeFinrank := (tendstoGtAdd_4 l).eventually
        (addNeZero_31 hO hc hh ha.1 ha.2 (v := b - a) hl.1)
      have heq : ∀ s : ℂ, a + (l + s) • (b - a) = (a + l • (b - a)) + s • (b - a) := fun s => by
        rw [add_smul, add_assoc]
      simp only [heq] at logHeightLeFinrank ⊢
      exact encardEuclideanGeometry _ hl.1 _ logHeightLeFinrank)
  refine ⟨key.1, ?_⟩
  by_cases hba : b = a
  · subst hba
    exact ⟨fun _ => z, continuousOn_const, rfl, fun s => by simpa using hz, fun _ => rfl⟩
  · obtain ⟨τ, hCardLeG, inlInProof_57, hKey⟩ := key.2 0 z (by simpa using hz)
    exact ⟨τ, hCardLeG, inlInProof_57, hKey, fun h' => absurd h' hba⟩

private lemma subschemeEqX (hPL : TopologicalSpaceMulActionCondition_4) (hSubmoduleLeM : TopologicalSpaceIsCoveringMap) {X Z G : Type} [TopologicalSpace X]
    [TopologicalSpace Z] [Group G] [MulAction G Z] {π : Z → X} {x : Space n → X}
    {O : Set (Space n)} {h : Space n → ℂ} (hπ : Order.MatrixSquareAlternatingBlockData G π univ) (hO : IsOpen O)
    (hc : Convex ℝ O) (hh : DifferentiableOn ℂ h O) (hx : ContinuousOn x {ζ ∈ O | h ζ ≠ 0})
    (encardEuclideanGeometry : ∀ ζ ∈ O, ∀ v, (∀ᶠ s in 𝓝[≠] (0 : ℂ), h (ζ + s • v) ≠ 0) →
      ContinuousOnIccCondition G π (fun s => x (ζ + s • v)) (· = 1))
    {a : Space n} (ha : a ∈ {ζ ∈ O | h ζ ≠ 0}) {z : Z} (hz : π z = x a) :
    ∃ τ : Space n → Z, ContinuousOn τ {ζ ∈ O | h ζ ≠ 0} ∧ τ a = z ∧ ∀ ξ, π (τ ξ) = x ξ := by
  classical
  set S := {ζ ∈ O | h ζ ≠ 0}
  have hSo : IsOpen S := hh.continuousOn.isOpen_inter_preimage hO isOpen_compl_singleton
  choose mvPolynomialInProof_1027 hCardLeG inlInProof_57 hKey valuationInProof_89 using fun p : S => (isPreconnectedContinuousOn hPL hπ hO hc hh hx encardEuclideanGeometry ha p hz).2
  have hcov : IsCoveringMap π := isCoveringMap_iff_isCoveringMapOn_univ.2 hπ.covering
  have hLogBound_36 : Continuous fun q : S × ℂ => a + q.2 • ((q.1 : Space n) - a) := by fun_prop
  have hcont : Continuous fun p : S => mvPolynomialInProof_1027 p 1 := by
    refine hSubmoduleLeM S X Z π {q : S × ℂ | a + q.2 • ((q.1 : Space n) - a) ∈ S} (fun q => mvPolynomialInProof_1027 q.1 q.2) hcov
      (hSo.preimage hLogBound_36) ?_ (fun p => ⟨by simpa using ha, by simp,
        (isPreconnectedContinuousOn hPL hπ hO hc hh hx encardEuclideanGeometry ha p hz).1, hCardLeG p⟩)
      (continuous_const.congr fun p => (inlInProof_57 p).symm)
    exact (hx.comp hLogBound_36.continuousOn fun q hq => hq).congr fun q _ => hKey q.1 q.2
  have hsurj : ∀ ξ, ∃ z', π z' = x ξ := fun ξ => hπ.surj _ (mem_univ _)
  refine ⟨fun ξ => if hξ : ξ ∈ S then mvPolynomialInProof_1027 ⟨ξ, hξ⟩ 1 else (hsurj ξ).choose, ?_, ?_, fun ξ => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine hcont.congr fun p => ?_
    simp [p.2]
  · simp [ha, valuationInProof_89 ⟨a, ha⟩ rfl]
  · by_cases hξ : ξ ∈ S
    · simpa [hξ] using hKey ⟨ξ, hξ⟩ 1
    · simpa [hξ] using (hsurj ξ).choose_spec

theorem hsurjSurj : ArithmeticCoeffConditionCondition := by
  intro hPL hSubmoduleLeM n X Z G _ _ _ _ π x O h hπ hO hc hh hx encardEuclideanGeometry
  set S := {ζ ∈ O | h ζ ≠ 0}
  have hsurj : ∀ ξ, ∃ z', π z' = x ξ := fun ξ => hπ.surj _ (mem_univ _)
  refine ⟨?_, fun ζ z hz => ?_⟩
  · rcases S.eq_empty_or_nonempty with hS | ⟨a, ha⟩
    · rw [hS]
      exact isPreconnected_empty
    · refine isPreconnected_of_forall a fun p hp => ⟨(fun l : ℂ => a + l • (p - a)) ''
        {l : ℂ | a + l • (p - a) ∈ S}, ?_, ⟨0, by simpa using ha, by simp⟩,
        ⟨1, by simpa using hp, by simp⟩, ?_⟩
      · rintro _ ⟨l, hl, rfl⟩
        exact hl
      · exact (isPreconnectedContinuousOn hPL hπ hO hc hh hx encardEuclideanGeometry ha p (hsurj a).choose_spec).1.image _
          (by fun_prop)
  by_cases hζ : ζ ∈ S
  · exact subschemeEqX hPL hSubmoduleLeM hπ hO hc hh hx encardEuclideanGeometry hζ hz
  have isSymmInProof_32 : ∃ τ₀ : Space n → Z, ContinuousOn τ₀ S ∧ ∀ ξ, π (τ₀ ξ) = x ξ := by
    rcases S.eq_empty_or_nonempty with hS | ⟨a, ha⟩
    · exact ⟨fun ξ => (hsurj ξ).choose, by rw [hS]; exact continuousOn_empty _,
        fun ξ => (hsurj ξ).choose_spec⟩
    · obtain ⟨τ, hCardLeG, -, hKey⟩ := subschemeEqX hPL hSubmoduleLeM hπ hO hc hh hx encardEuclideanGeometry ha (hsurj a).choose_spec
      exact ⟨τ, hCardLeG, hKey⟩
  obtain ⟨τ₀, hCardLeG, hKey⟩ := isSymmInProof_32
  refine ⟨Function.update τ₀ ζ z, hCardLeG.congr fun ξ hξ => ?_, by simp, fun ξ => ?_⟩
  · rw [Function.update_of_ne (by rintro rfl; exact hζ hξ)]
  · by_cases hξ : ξ = ζ
    · subst hξ
      simpa using hz
    · rw [Function.update_of_ne hξ]
      exact hKey ξ

end Arithmetic.MilnorWood.CoeffCondition
