import P.MilnorWoodMethod.BoundedCocycles.BirationalData

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace Arithmetic.MilnorWood.Order
open Hyperbolic (Space detIdentity)

variable {n : ℕ} {X : Type} [TopologicalSpace X]

private lemma hfMulApply {U : SpaceMvPolynomialIsCoveringMapOnData X n} {f g : X → ℂ} (hf : U.OpensDifferentiableAtToMulData f) (hg : U.OpensDifferentiableAtToMulData g) : U.OpensDifferentiableAtToMulData (f * g) :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

private lemma arithmeticOrder_3 {U : SpaceMvPolynomialIsCoveringMapOnData X n} {f g : X → ℂ} (hf : U.OpensDifferentiableAtToMulData f) (h : EqOn f g U.Ω) : U.OpensDifferentiableAtToMulData g :=
  fun O σ hσ => (hf O σ hσ).congr fun ξ hξ => (h (hσ.2.2 ξ hξ).1).symm

private lemma mvPolynomialDistinct_20 (bGt : ModelCondition) {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition) {g : X → ℂ}
    (hg : U.OpensDifferentiableAtToMulData g) {x₀ : X} (hx₀ : x₀ ∈ U.Ω) (hValueNeZero_49 : g x₀ ≠ 0) {Q : MvPolynomial (Fin n) ℂ} (hQ : Q ≠ 0) :
    ∃ x ∈ U.Ω, g x ≠ 0 ∧ MvPolynomial.eval (U.p x) Q ≠ 0 := by
  obtain ⟨O, σ, hσ, hxO, hOneLeAlgebraMap, hdiff⟩ := ((bGt.fderivIdentity_2 n X U hU).2.2.2.2.1 g).1 hg x₀ hx₀
  have hW : IsOpen (O ∩ (g ∘ σ) ⁻¹' {0}ᶜ) := hdiff.continuousOn.isOpen_inter_preimage hσ.1 isOpen_compl_singleton
  obtain ⟨r, hr, hLeTransIdentity_8⟩ := Metric.isOpen_iff.1 hW (U.p x₀) ⟨hxO, by simpa [hOneLeAlgebraMap] using hValueNeZero_49⟩
  by_contra hNeInProof
  push Not at hNeInProof
  apply hQ
  refine MvPolynomial.funext_set (fun i => ball (U.p x₀ i) r)
    (fun i => infinite_of_mem_nhds _ (ball_mem_nhds _ hr)) fun ξ hξ => ?_
  rw [← ball_pi _ hr] at hξ
  obtain ⟨hValuationIdentity_10, hHfhol_9⟩ := hLeTransIdentity_8 hξ
  have aevalInProof_87 := hσ.2.2 ξ hValuationIdentity_10
  simpa [aevalInProof_87.2] using hNeInProof (σ ξ) aevalInProof_87.1 hHfhol_9

private lemma sumBound_200 {X' : Type} [TopologicalSpace X'] {Ω S : Set X} {π : X' → X}
    (hπ : IsCoveringMapOn π Ω) {F : X' → ℝ} {G : X → ℝ} (hF : ContinuousOn F (π ⁻¹' Ω)) (hG : ContinuousOn G Ω)
    (hS : S ⊆ Ω) (hd : Ω ⊆ closure S)
    (h : ∀ x ∈ S, ∀ A : Finset X', (∀ z ∈ A, π z = x) → ∑ z ∈ A, F z ≤ G x) :
    ∀ x ∈ Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) → ∑ z ∈ A, F z ≤ G x := by
  classical
  intro x hx A hA
  obtain ⟨-, W, hxW, hW, -, H, hH⟩ := hπ x hx
  let T : X → X' → X' := fun y z =>
    if hy : y ∈ W then if hz : π z ∈ W then (H.symm (⟨y, hy⟩, (H ⟨z, hz⟩).2)).1 else z else z
  have hInrIdentity_16 : ∀ y ∈ W, ∀ z, π z ∈ W → π (T y z) = y := by
    intro y hy z hz
    simp only [T, hy, hz, ↓reduceDIte]
    rw [← hH]
    simp
  have hEvalGtInl : ∀ z, π z ∈ W → T (π z) z = z := by
    intro z hz
    simp only [T, hz, ↓reduceDIte]
    have : (⟨π z, hz⟩ : W) = (H ⟨z, hz⟩).1 := Subtype.ext (hH ⟨z, hz⟩).symm
    rw [this]
    simp
  have hInjectiveIdentity_2 : ∀ y ∈ W, ∀ z z', π z = x → π z' = x → T y z = T y z' → z = z' := by
    intro y hy z z' hz hz' he
    have hzWImpl : π z ∈ W := hz ▸ hxW
    have hHzIdentity_5 : π z' ∈ W := hz' ▸ hxW
    simp only [T, hy, hzWImpl, hHzIdentity_5, ↓reduceDIte] at he
    have h2 : (H ⟨z, hzWImpl⟩).2 = (H ⟨z', hHzIdentity_5⟩).2 := by
      have := congrArg (fun w => (H w).2) (Subtype.ext he :
        (H.symm (⟨y, hy⟩, (H ⟨z, hzWImpl⟩).2) : π ⁻¹' W) = H.symm (⟨y, hy⟩, (H ⟨z', hHzIdentity_5⟩).2))
      simpa using this
    have h1 : (H ⟨z, hzWImpl⟩).1 = (H ⟨z', hHzIdentity_5⟩).1 := Subtype.ext (by rw [hH, hH]; simp [hz, hz'])
    exact congrArg Subtype.val (H.injective (Prod.ext h1 h2))
  have hContinuousOnEqBy_9 : ∀ z, π z ∈ W → ContinuousOn (fun y => T y z) W := by
    intro z hz
    rw [continuousOn_iff_continuous_domRestrict]
    have : W.domRestrict (fun y => T y z) = fun y : W => (H.symm (y, (H ⟨z, hz⟩).2)).1 := by
      funext y
      simp [T, hz]
    rw [this]
    fun_prop
  have hψ : ContinuousOn (fun y => ∑ z ∈ A, F (T y z)) (W ∩ Ω) := by
    refine continuousOn_finsetSum A fun z hz => ?_
    have hzWImpl : π z ∈ W := (hA z hz) ▸ hxW
    refine hF.comp ((hContinuousOnEqBy_9 z hzWImpl).mono inter_subset_left) fun y hy => ?_
    show π (T y z) ∈ Ω
    rw [hInrIdentity_16 y hy.1 z hzWImpl]
    exact hy.2
  have hclImpl : x ∈ closure (W ∩ S) := hW.inter_closure ⟨hxW, hd hx⟩
  have key := ContinuousWithinAt.closure_le (f := fun y => ∑ z ∈ A, F (T y z)) (g := G) hclImpl
    ((hψ x ⟨hxW, hx⟩).mono fun y hy => ⟨hy.1, hS hy.2⟩) ((hG x hx).mono fun y hy => hS hy.2) (by
      intro y hy
      rw [← Finset.sum_image (f := F) (g := fun z => T y z)
        fun z hz z' hz' he => hInjectiveIdentity_2 y hy.1 z z' (hA z hz) (hA z' hz') he]
      refine h y hy.2 _ fun w hw => ?_
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
      exact hInrIdentity_16 y hy.1 z ((hA z hz) ▸ hxW))
  have hfix : ∀ z ∈ A, T x z = z := fun z hz => by
    have := hEvalGtInl z ((hA z hz) ▸ hxW)
    rwa [hA z hz] at this
  calc ∑ z ∈ A, F z = ∑ z ∈ A, F (T x z) := Finset.sum_congr rfl fun z hz => by rw [hfix z hz]
    _ ≤ G x := key

private lemma valueNonneg_9 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ detIdentity v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma normLeDetIdentity (ξ : Space n) : ‖ξ‖ ^ 2 ≤ detIdentity ξ := by
  have h : ‖ξ‖ ≤ √(detIdentity ξ) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
    rw [← abs_norm]
    exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => by positivity)
      (Finset.mem_univ i))
  calc ‖ξ‖ ^ 2 ≤ √(detIdentity ξ) ^ 2 := by gcongr
    _ = detIdentity ξ := Real.sq_sqrt (valueNonneg_9 ξ)

private lemma maxLeDetIdentity_2 (ξ mvPolynomialInProof_1018 : Space n) {r : ℝ} (hr : 0 < r) :
    max 1 (‖ξ - mvPolynomialInProof_1018‖ / r) ^ (2 * 1) ≤ (1 + 2 * (1 + detIdentity mvPolynomialInProof_1018) / r ^ 2) * (1 + detIdentity ξ) := by
  have h1 := normLeDetIdentity ξ
  have h2 := normLeDetIdentity mvPolynomialInProof_1018
  have hn := valueNonneg_9 ξ
  have hn₀ := valueNonneg_9 mvPolynomialInProof_1018
  have ht : ‖ξ - mvPolynomialInProof_1018‖ ^ 2 ≤ 2 * detIdentity ξ + 2 * detIdentity mvPolynomialInProof_1018 := by
    have := norm_sub_le ξ mvPolynomialInProof_1018
    nlinarith [mul_self_le_mul_self (norm_nonneg _) this, sq_nonneg (‖ξ‖ - ‖mvPolynomialInProof_1018‖)]
  have hm : max 1 (‖ξ - mvPolynomialInProof_1018‖ / r) ^ (2 * 1) ≤ 1 + ‖ξ - mvPolynomialInProof_1018‖ ^ 2 / r ^ 2 := by
    rcases le_total 1 (‖ξ - mvPolynomialInProof_1018‖ / r) with h | h
    · rw [max_eq_right h, show 2 * 1 = 2 from rfl, div_pow]
      linarith
    · rw [max_eq_left h]
      norm_num
      positivity
  have h3 : 2 * detIdentity ξ + 2 * detIdentity mvPolynomialInProof_1018 ≤ 2 * (1 + detIdentity mvPolynomialInProof_1018) * (1 + detIdentity ξ) := by nlinarith
  have h4 : (2 * detIdentity ξ + 2 * detIdentity mvPolynomialInProof_1018) / r ^ 2 ≤ 2 * (1 + detIdentity mvPolynomialInProof_1018) * (1 + detIdentity ξ) / r ^ 2 := by gcongr
  have h5 : ‖ξ - mvPolynomialInProof_1018‖ ^ 2 / r ^ 2 ≤ (2 * detIdentity ξ + 2 * detIdentity mvPolynomialInProof_1018) / r ^ 2 := by gcongr
  calc _ ≤ 1 + ‖ξ - mvPolynomialInProof_1018‖ ^ 2 / r ^ 2 := hm
    _ ≤ 1 + 2 * (1 + detIdentity mvPolynomialInProof_1018) * (1 + detIdentity ξ) / r ^ 2 := by linarith
    _ ≤ _ := by
      rw [add_mul, one_mul, div_mul_eq_mul_div]
      linarith

private lemma pullInProof_20 {U : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition) {X' : Type} [TopologicalSpace X'] {π : X' → X}
    {e : ℕ} (hπ : U.ChartMvPolynomialChartAtSourceData π e) (ξ : Space n) : ((U.pull π).detLogIff ξ).Finite :=
  (hU.2.2.2 ξ).preimage' fun y hy => Set.finite_of_encard_eq_coe (hπ.2 y hy.1)

private lemma sumLeDetIdentity (bGt : ModelCondition) {U V : SpaceMvPolynomialIsCoveringMapOnData X n} (hU : U.MvPolynomialEvalCondition) (hV : V.MvPolynomialEvalCondition)
    (hVneImpl : V.Ω.Nonempty) (hVU : V.Ω ⊆ U.Ω) {ι : Type} [Fintype ι] {k : ι → X → ℂ} (hk : ∀ i, V.OpensDifferentiableAtToMulData (k i)) :
    ∃ (K : Set (Space n)) (C : ℝ), IsCompactMvPolynomialCondition U.Δ K ∧ 0 ≤ C ∧ ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X)
      (e : ℕ) (b : ℝ), U.ChartMvPolynomialChartAtSourceData π e → V.ChartMvPolynomialChartAtSourceData π e → 0 ≤ b → ∀ f : X' → ℂ, (V.pull π).OpensDifferentiableAtToMulData f →
      (∃ c : ℝ, ∀ z, π z ∈ V.Ω → ‖f z‖ ^ 2 * sNeMass k (π z) ≤ c * (1 + detIdentity (V.p (π z)))) →
      (∀ ξ ∈ K, ∑ᶠ z ∈ (U.pull π).detLogIff ξ, ‖f z‖ ^ 2 ≤ b) → ∀ x ∈ V.Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) →
        (∑ z ∈ A, ‖f z‖ ^ 2) * sNeMass k x ≤ C * b * (1 + detIdentity (V.p x)) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hVneImpl
  set mvPolynomialInProof_1018 := V.p x₀
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ball mvPolynomialInProof_1018 ε ⊆ {ξ | MvPolynomial.eval ξ V.Δ ≠ 0} :=
    Metric.isOpen_iff.1 (isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const) mvPolynomialInProof_1018 (hV.2.1 x₀ hx₀)
  set r := ε / 2 with aevalCoeff_6
  have hr : 0 < r := by positivity
  have hrε : closedBall mvPolynomialInProof_1018 r ⊆ ball mvPolynomialInProof_1018 ε := closedBall_subset_ball (by rw [aevalCoeff_6]; linarith)
  obtain ⟨σ, hσ, hbij⟩ := (bGt.fderivIdentity_2 n X V hV).2.2.1 (ball mvPolynomialInProof_1018 ε) isOpen_ball (convex_ball _ _) hball
  have hUp : ContinuousOn U.p U.Ω := (bGt.fderivIdentity_2 n X U hU).1
  have hContinuousOnIdentity_5 : ∀ i, ContinuousOn (fun ξ => MilnorWood.sNeMass k (σ i ξ)) (ball mvPolynomialInProof_1018 ε) := fun i => by
    simp only [MilnorWood.sNeMass, detIdentity]
    exact continuousOn_finsetSum _ fun j _ => ((hk j _ _ (hσ i)).continuousOn.norm.pow 2)
  choose M hM using fun i => (isCompact_closedBall mvPolynomialInProof_1018 r).exists_bound_of_continuousOn ((hContinuousOnIdentity_5 i).mono hrε)
  set FlipCondition := ∑ i, |M i|
  have flipCondition_12 : ∀ i, ∀ ξ ∈ closedBall mvPolynomialInProof_1018 r, MilnorWood.sNeMass k (σ i ξ) ≤ FlipCondition := fun i ξ hξ =>
    calc _ ≤ ‖MilnorWood.sNeMass k (σ i ξ)‖ := Real.le_norm_self _
      _ ≤ M i := hM i ξ hξ
      _ ≤ |M i| := le_abs_self _
      _ ≤ FlipCondition := Finset.single_le_sum (f := fun j => |M j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have hSumNonnegIdentity_31 : 0 ≤ FlipCondition := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hmem : ∀ i, ∀ ξ ∈ closedBall mvPolynomialInProof_1018 r, σ i ξ ∈ V.Ω := fun i ξ hξ => ((hσ i).2.2 ξ (hrε hξ)).1
  set K := ⋃ i, (fun ξ => U.p (σ i ξ)) '' closedBall mvPolynomialInProof_1018 r
  set C₁ := 1 + 2 * (1 + detIdentity mvPolynomialInProof_1018) / r ^ 2
  have hC₁ : 0 ≤ C₁ := by have := valueNonneg_9 mvPolynomialInProof_1018; positivity
  refine ⟨K, V.asIdealEqP * FlipCondition * C₁, ⟨isCompact_iUnion fun i => (isCompact_closedBall _ _).image_of_continuousOn
    (hUp.comp ((hσ i).2.1.mono hrε) fun ξ hξ => hVU (hmem i ξ hξ)), ?_⟩, by positivity, ?_⟩
  · intro ξ hξ
    obtain ⟨i, η, hη, rfl⟩ := mem_iUnion.1 hξ
    exact hU.2.1 _ (hVU (hmem i η hη))
  intro X' _ π e b hcU hcVImpl hb f hf ⟨c, hc⟩ hK x hx A hA
  have hcov := bGt.cover n X X' V π e hV hcVImpl
  let g : ι → X' → ℂ := fun i z => if π z ∈ V.Ω then f z * k i (π z) else 0
  have hIsSquareEqBy : ∀ z, π z ∈ V.Ω → MilnorWood.sNeMass g z = ‖f z‖ ^ 2 * MilnorWood.sNeMass k (π z) := by
    intro z hz
    simp only [MilnorWood.sNeMass, detIdentity, g, hz, ite_true, norm_mul, mul_pow, Finset.mul_sum]
  have hValueNonnegIdentity_29 : ∀ z, 0 ≤ MilnorWood.sNeMass g z := fun z => valueNonneg_9 _
  have hg : ∀ i, g i ∈ (V.pull π).isBoundedAtImInftyGtModularForm (((1 : ℕ) : ℝ) • (V.pull π).α) := by
    intro i
    refine ⟨arithmeticOrder_3 (hfMulApply hf (hcov.2.2.1 _ (hk i))) fun z hz => ?_, fun z hz => by simp [g, show π z ∉ V.Ω from hz], |c|,
      fun z hz => ?_⟩
    · simp only [g, show π z ∈ V.Ω from hz, ite_true]
      rfl
    · have hz' : π z ∈ V.Ω := hz
      have h1 : ‖g i z‖ ^ 2 ≤ MilnorWood.sNeMass g z :=
        Finset.single_le_sum (f := fun j => ‖g j z‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
      have hexpImpl : Real.exp ((((1 : ℕ) : ℝ) • (V.pull π).α) z) = 1 + detIdentity (V.p (π z)) := by
        simp only [Nat.cast_one, one_smul, SpaceMvPolynomialIsCoveringMapOnData.α, SpaceMvPolynomialIsCoveringMapOnData.pull, Function.comp]
        exact Real.exp_log (by have := valueNonneg_9 (V.p (π z)); positivity)
      rw [hexpImpl]
      have := valueNonneg_9 (V.p (π z))
      calc ‖g i z‖ ^ 2 ≤ MilnorWood.sNeMass g z := h1
        _ = ‖f z‖ ^ 2 * MilnorWood.sNeMass k (π z) := hIsSquareEqBy z hz'
        _ ≤ c * (1 + detIdentity (V.p (π z))) := hc z hz'
        _ ≤ |c| * (1 + detIdentity (V.p (π z))) := by gcongr; exact le_abs_self c
  have hB := bGt.bernstein n X' (V.pull π) ι g 1 mvPolynomialInProof_1018 r (V.asIdealEqP * FlipCondition * b) hcov.1 hg hr (fun ξ hξ => by
    refine ⟨hball (hrε hξ), ?_⟩
    have hSLeUniv : (V.pull π).detLogIff ξ = ⋃ i, π ⁻¹' {σ i ξ} := by
      ext z
      simp only [SpaceMvPolynomialIsCoveringMapOnData.detLogIff, SpaceMvPolynomialIsCoveringMapOnData.pull, mem_inter_iff, mem_preimage, mem_iUnion, mem_singleton_iff,
        Function.comp]
      constructor
      · rintro ⟨hz, hXIdentity_8⟩
        obtain ⟨i, -, hi⟩ := (hbij ξ (hrε hξ)).surjOn (show π z ∈ V.detLogIff ξ from ⟨hz, hXIdentity_8⟩)
        exact ⟨i, hi.symm⟩
      · rintro ⟨i, hi⟩
        rw [hi]
        exact (hbij ξ (hrε hξ)).mapsTo (mem_univ i)
    have hfin : ∀ i, (π ⁻¹' {σ i ξ}).Finite := fun i => Set.finite_of_encard_eq_coe (hcVImpl.2 _ (hmem i ξ hξ))
    rw [hSLeUniv, finsum_mem_iUnion (fun i j hij => Disjoint.preimage π (disjoint_singleton.2 fun h =>
      hij ((hbij ξ (hrε hξ)).injOn (mem_univ _) (mem_univ _) h))) hfin, finsum_eq_sum_of_fintype]
    calc ∑ i, ∑ᶠ z ∈ π ⁻¹' {σ i ξ}, MilnorWood.sNeMass g z ≤ ∑ _i : Fin V.asIdealEqP, FlipCondition * b := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hy := hmem i ξ hξ
          have hF := pullInProof_20 hU hcU (U.p (σ i ξ))
          have hIndexEqSubgroup := hK (U.p (σ i ξ)) (mem_iUnion.2 ⟨i, mem_image_of_mem _ hξ⟩)
          rw [finsum_mem_eq_finite_toFinset_sum _ hF] at hIndexEqSubgroup
          rw [finsum_mem_eq_finite_toFinset_sum _ (hfin i)]
          have hsum : ∑ z ∈ (hfin i).toFinset, MilnorWood.sNeMass g z =
              (∑ z ∈ (hfin i).toFinset, ‖f z‖ ^ 2) * MilnorWood.sNeMass k (σ i ξ) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun z hz => ?_
            have hz' : π z = σ i ξ := (hfin i).mem_toFinset.1 hz
            rw [hIsSquareEqBy z (hz' ▸ hy), hz']
          have hle : ∑ z ∈ (hfin i).toFinset, ‖f z‖ ^ 2 ≤ b := by
            refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun _ _ _ => by positivity) hIndexEqSubgroup
            have hz' : π z = σ i ξ := (hfin i).mem_toFinset.1 hz
            exact hF.mem_toFinset.2 ⟨show π z ∈ U.Ω from hz' ▸ hVU hy, by show U.p (π z) = U.p (σ i ξ); rw [hz']⟩
          rw [hsum, mul_comm FlipCondition b]
          exact mul_le_mul hle (flipCondition_12 i ξ hξ) (valueNonneg_9 _) hb
      _ = V.asIdealEqP * FlipCondition * b := by simp [Finset.sum_const, mul_assoc])
  have hFiniteDimensionalEqBy := pullInProof_20 hV hcVImpl (V.p x)
  have hx' := hB (V.p x)
  rw [finsum_mem_eq_finite_toFinset_sum _ hFiniteDimensionalEqBy] at hx'
  have hA' : ∑ z ∈ A, MilnorWood.sNeMass g z ≤ ∑ z ∈ hFiniteDimensionalEqBy.toFinset, MilnorWood.sNeMass g z :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => hFiniteDimensionalEqBy.mem_toFinset.2
      ⟨show π z ∈ V.Ω from (hA z hz).symm ▸ hx, by simp [SpaceMvPolynomialIsCoveringMapOnData.pull, Function.comp, hA z hz]⟩)
      fun z _ _ => hValueNonnegIdentity_29 z
  have hMvPolynomialIdentity_6 : ∑ z ∈ A, MilnorWood.sNeMass g z = (∑ z ∈ A, ‖f z‖ ^ 2) * MilnorWood.sNeMass k x := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun z hz => by rw [hIsSquareEqBy z ((hA z hz).symm ▸ hx), hA z hz]
  have hMb : 0 ≤ (V.asIdealEqP : ℝ) * FlipCondition * b := by positivity
  calc (∑ z ∈ A, ‖f z‖ ^ 2) * MilnorWood.sNeMass k x = ∑ z ∈ A, MilnorWood.sNeMass g z := hMvPolynomialIdentity_6.symm
    _ ≤ V.asIdealEqP * FlipCondition * b * max 1 (‖V.p x - mvPolynomialInProof_1018‖ / r) ^ (2 * 1) := hA'.trans hx'
    _ ≤ V.asIdealEqP * FlipCondition * b * (C₁ * (1 + detIdentity (V.p x))) := by gcongr; exact maxLeDetIdentity_2 _ _ hr
    _ = V.asIdealEqP * FlipCondition * C₁ * b * (1 + detIdentity (V.p x)) := by ring

private def elimInProof_89 (ξ : Space n) (l : Option (Fin n)) : ℂ := l.elim 1 ξ

private lemma detIdentityIdentity_35 (ξ : Space n) : detIdentity (elimInProof_89 ξ) = 1 + detIdentity ξ := by
  simp [detIdentity, elimInProof_89, Fintype.sum_option]

private lemma detIdentityIdentity_26 {ι κ : Type} [Fintype ι] [Fintype κ] (u : ι → ℂ) (v : κ → ℂ) :
    detIdentity (fun q : ι × κ => u q.1 * v q.2) = detIdentity u * detIdentity v := by
  rw [detIdentity, detIdentity, detIdentity, Fintype.sum_prod_type, Finset.sum_mul_sum]
  simp [mul_pow]

private lemma detIdentityIdentity_22 {ι : Type} [Fintype ι] (u : ι → ℂ) (c : ℂ) :
    detIdentity (fun i => u i * c) = detIdentity u * ‖c‖ ^ 2 := by
  simp [detIdentity, mul_pow, Finset.sum_mul]

theorem bGtElim : ModelConditionCondition_34 := by
  intro bGt n X _ U L hU hL
  obtain ⟨B, B', ⟨submoduleValuationSubring, elimInProof_16, hAMembership, hA⟩, ⟨arithmeticConstantTuple, SupportMonomialDegCondition, supportCoeff_38, hB⟩, rfl⟩ := hL
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have hmodImpl := bGt.detIdentityZeroLeOne n X U hU.1
  have hBGtIdentity_6 := bGt.fderivIdentity_2 n X U hU.1
  obtain ⟨k₀, hk₀⟩ : ∃ k, elimInProof_16 k x₀ ≠ 0 := by
    by_contra! h0
    have := (hA x₀ hx₀).1
    simp [MilnorWood.sNeMass, detIdentity, h0] at this
  have aevalEqEvalEval : ∀ l : Option (Fin n), U.MvPolynomialEvalCondition_3 fun x => elimInProof_89 (U.p x) l := by
    intro l
    refine hmodImpl.2.2.1 _ _ (hmodImpl.1 (l.elim 1 MvPolynomial.X)) fun x _ => ?_
    cases l <;> simp [elimInProof_89]
  set W : Fin submoduleValuationSubring × Option (Fin n) → X → ℂ := fun q x => elimInProof_16 q.1 x * elimInProof_89 (U.p x) q.2 with hWdef
  have hInrIdentity_10 : ∀ q, U.MvPolynomialEvalCondition_3 (W q) := fun q => (hmodImpl.2.1 _ _ (hAMembership q.1) (aevalEqEvalEval q.2)).2
  have hSqrtIdentity_4 : ∀ x, MilnorWood.sNeMass W x = MilnorWood.sNeMass elimInProof_16 x * (1 + detIdentity (U.p x)) := fun x => by
    simp only [MilnorWood.sNeMass, W]
    rw [detIdentityIdentity_26 (fun k => elimInProof_16 k x) (elimInProof_89 (U.p x)), detIdentityIdentity_35]
  have hind : U.Indep (W ∘ fun i => (k₀, some i)) (W (k₀, none)) := by
    intro Q hQ
    obtain ⟨x, hx, hgx, hQx⟩ := mvPolynomialDistinct_20 bGt hU.1 (hAMembership k₀).1 hx₀ hk₀ hQ
    refine ⟨x, hx, by simpa [W, elimInProof_89] using hgx, ?_⟩
    convert hQx using 3
    funext i
    simp [W, elimInProof_89, hgx]
  obtain ⟨V, J, h, subringConditionYPairCondition, hV, hInrIdentity_8, hVh⟩ :=
    bGt.spanBound_3 n X U (Fin submoduleValuationSubring × Option (Fin n)) W (k₀, none) (fun i => (k₀, some i)) hU hInrIdentity_10 hind
  obtain ⟨hCoverIdentity, hVneImpl, ⟨h', hByIdentity_60, hVeqImpl, -⟩, hUV, -⟩ := id hV
  have hVU : V.Ω ⊆ U.Ω := by rw [hVeqImpl]; exact fun x hx => hx.1
  set k : Fin arithmeticConstantTuple × Option (Fin n) → X → ℂ := fun q x => SupportMonomialDegCondition q.1 x * elimInProof_89 (U.p x) q.2 * (h x)⁻¹ with hLogHeight_12
  have hk : ∀ q, V.OpensDifferentiableAtToMulData (k q) := fun q => by
    have hBGtIdentity_5 := bGt.detIdentityZeroLeOne n X V hCoverIdentity
    have hinv : V.MvPolynomialEvalCondition_3 h⁻¹ := hBGtIdentity_5.2.2.2.2.1 h (hUV h hInrIdentity_8) fun x hx => (hVh x hx).1
    exact ((hBGtIdentity_5.2.1 _ _ (hBGtIdentity_5.2.1 _ _ (hUV _ (supportCoeff_38 q.1)) (hUV _ (aevalEqEvalEval q.2))).2 hinv).2).1
  have hContinuousOnIdentity_5 : ∀ x, MilnorWood.sNeMass k x = MilnorWood.sNeMass SupportMonomialDegCondition x * (1 + detIdentity (U.p x)) * (‖h x‖ ^ 2)⁻¹ := fun x => by
    simp only [MilnorWood.sNeMass, k]
    rw [detIdentityIdentity_22 (fun q : Fin arithmeticConstantTuple × Option (Fin n) => SupportMonomialDegCondition q.1 x * elimInProof_89 (U.p x) q.2) (h x)⁻¹,
      detIdentityIdentity_26 (fun j => SupportMonomialDegCondition j x) (elimInProof_89 (U.p x)), detIdentityIdentity_35, norm_inv, inv_pow]
  have hexpImpl : ∀ x ∈ U.Ω, Real.exp ((B - B') x) = MilnorWood.sNeMass elimInProof_16 x / MilnorWood.sNeMass SupportMonomialDegCondition x := fun x hx => by
    rw [Pi.sub_apply, (hA x hx).2, (hB x hx).2, Real.exp_sub, Real.exp_log (hA x hx).1, Real.exp_log (hB x hx).1]
  obtain ⟨K, C, hK, hC0Impl, hbound⟩ := sumLeDetIdentity bGt hU.1 hCoverIdentity hVneImpl hVU hk
  refine ⟨K, C * max subringConditionYPairCondition 0, hK, ?_⟩
  intro X' _ π e b hcov hb f hf aevalPderiv_5
  obtain ⟨hfhol, -, c, hc⟩ := hf
  have hch := (bGt.change n X U V J hU hV).2.2.2 X' π e hcov
  have hbdd : ∃ c' : ℝ, ∀ z, π z ∈ V.Ω → ‖f z‖ ^ 2 * MilnorWood.sNeMass k (π z) ≤ c' * (1 + detIdentity (V.p (π z))) := by
    refine ⟨max c 0 * subringConditionYPairCondition, fun z hz => ?_⟩
    have hzUImpl := hVU hz
    obtain ⟨listHeightLog, hupImpl, -⟩ := hVh (π z) hz
    have hA0Impl := (hA _ hzUImpl).1
    have hB0 := (hB _ hzUImpl).1
    have hP : 0 < 1 + detIdentity (U.p (π z)) := by linarith [valueNonneg_9 (U.p (π z))]
    have hH : 0 < ‖h (π z)‖ ^ 2 := pow_pos (norm_pos_iff.2 listHeightLog) 2
    have hf2 : ‖f z‖ ^ 2 ≤ max c 0 * (MilnorWood.sNeMass elimInProof_16 (π z) / MilnorWood.sNeMass SupportMonomialDegCondition (π z)) := by
      have := hc z hzUImpl
      rw [Function.comp_apply, hexpImpl _ hzUImpl] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    rw [hContinuousOnIdentity_5, hSqrtIdentity_4] at *
    calc ‖f z‖ ^ 2 * (MilnorWood.sNeMass SupportMonomialDegCondition (π z) * (1 + detIdentity (U.p (π z))) * (‖h (π z)‖ ^ 2)⁻¹)
        ≤ max c 0 * (MilnorWood.sNeMass elimInProof_16 (π z) / MilnorWood.sNeMass SupportMonomialDegCondition (π z)) *
          (MilnorWood.sNeMass SupportMonomialDegCondition (π z) * (1 + detIdentity (U.p (π z))) * (‖h (π z)‖ ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_right hf2 (by positivity)
      _ = max c 0 * (MilnorWood.sNeMass elimInProof_16 (π z) * (1 + detIdentity (U.p (π z)))) / ‖h (π z)‖ ^ 2 := by
          field_simp
      _ ≤ max c 0 * (subringConditionYPairCondition * (‖h (π z)‖ ^ 2 * (1 + detIdentity (V.p (π z))))) / ‖h (π z)‖ ^ 2 := by
          gcongr
      _ = max c 0 * subringConditionYPairCondition * (1 + detIdentity (V.p (π z))) := by
          field_simp
  have hV' := hbound X' π e b hcov hch.1 hb f (hch.2.1 f hfhol) hbdd aevalPderiv_5
  have hpullImpl := (bGt.cover n X X' U π e hU.1 hcov).1
  have hHfhol : ∀ {r : ℕ} (Y : Fin r → X → ℂ), (∀ i, U.MvPolynomialEvalCondition_3 (Y i)) →
      ContinuousOn (MilnorWood.sNeMass Y) U.Ω := fun Y hY => by
    have : ContinuousOn (fun x => ∑ i, ‖Y i x‖ ^ 2) U.Ω :=
      continuousOn_finsetSum _ fun i _ => ((hBGtIdentity_6.2.2.2.2.2.1 (Y i) (hY i).1).norm).pow 2
    exact this
  have hContinuousOnIdentity_3 : ContinuousOn (B - B') U.Ω :=
    (((hHfhol elimInProof_16 hAMembership).log fun x hx => (hA x hx).1.ne').sub ((hHfhol SupportMonomialDegCondition supportCoeff_38).log fun x hx => (hB x hx).1.ne')).congr
      fun x hx => by simp [(hA x hx).2, (hB x hx).2]
  obtain ⟨y, hy⟩ := hVneImpl
  have hy' : y ∈ {x ∈ U.Ω | h' x ≠ 0} := hVeqImpl ▸ hy
  have hdenseImpl : U.Ω ⊆ closure V.Ω := by
    rw [hVeqImpl]; exact (hBGtIdentity_6.2.2.2.2.2.2.1 hU.2.isPreconnected h' hByIdentity_60.1 ⟨y, hy'.1, hy'.2⟩).1
  refine sumBound_200 hcov.1 (F := fun z => ‖f z‖ ^ 2)
    ((((bGt.fderivIdentity_2 n X' (U.pull π) hpullImpl).2.2.2.2.2.1 f hfhol).norm).pow 2)
    (continuousOn_const.mul (hContinuousOnIdentity_3.rexp)) hVU hdenseImpl fun x hx A hA' => ?_
  have hxU := hVU hx
  obtain ⟨listHeightLog, -, hlowImpl⟩ := hVh x hx
  have hs := hV' x hx A hA'
  have hA0Impl := (hA _ hxU).1
  have hB0 := (hB _ hxU).1
  have hP : 0 < 1 + detIdentity (U.p x) := by linarith [valueNonneg_9 (U.p x)]
  have hH : 0 < ‖h x‖ ^ 2 := pow_pos (norm_pos_iff.2 listHeightLog) 2
  rw [hContinuousOnIdentity_5] at hs
  rw [hSqrtIdentity_4] at hlowImpl
  rw [hexpImpl x hxU]
  set s := ∑ z ∈ A, ‖f z‖ ^ 2
  have sizesInProof_6 : 0 ≤ C * b := mul_nonneg hC0Impl hb
  have h1 : s * MilnorWood.sNeMass SupportMonomialDegCondition x * (1 + detIdentity (U.p x)) ≤ C * b * ((1 + detIdentity (V.p x)) * ‖h x‖ ^ 2) := by
    have := mul_le_mul_of_nonneg_right hs hH.le
    field_simp at this
    nlinarith [this]
  have h2 : s * MilnorWood.sNeMass SupportMonomialDegCondition x * (1 + detIdentity (U.p x)) ≤
      C * max subringConditionYPairCondition 0 * b * (MilnorWood.sNeMass elimInProof_16 x * (1 + detIdentity (U.p x))) := by
    refine h1.trans ?_
    have : (1 + detIdentity (V.p x)) * ‖h x‖ ^ 2 ≤ max subringConditionYPairCondition 0 * (MilnorWood.sNeMass elimInProof_16 x * (1 + detIdentity (U.p x))) := by
      rw [mul_comm]; exact hlowImpl.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    calc C * b * ((1 + detIdentity (V.p x)) * ‖h x‖ ^ 2) ≤ C * b * (max subringConditionYPairCondition 0 * (MilnorWood.sNeMass elimInProof_16 x * (1 + detIdentity (U.p x)))) :=
          mul_le_mul_of_nonneg_left this sizesInProof_6
      _ = _ := by ring
  rw [mul_div_assoc', le_div_iff₀ hB0]
  have h3 : s * MilnorWood.sNeMass SupportMonomialDegCondition x * (1 + detIdentity (U.p x)) ≤
      C * max subringConditionYPairCondition 0 * b * MilnorWood.sNeMass elimInProof_16 x * (1 + detIdentity (U.p x)) := h2.trans_eq (by ring)
  exact le_of_mul_le_mul_right h3 hP

end Arithmetic.MilnorWood.Order
