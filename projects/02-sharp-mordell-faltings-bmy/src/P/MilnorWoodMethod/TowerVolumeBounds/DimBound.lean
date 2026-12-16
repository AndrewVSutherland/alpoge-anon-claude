import P.MilnorWoodMethod.TowerVolumeBounds.OrderOneCentersIsolated

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.Core.NcardDefFiniteOfEncardEqCoeTheory
open Hyperbolic (Space detIdentity)

variable {X : Type} [TopologicalSpace X]

private lemma arithmeticOrder_3 {Y : Type} [TopologicalSpace Y] {m : ℕ} {W : SpaceMvPolynomialIsCoveringMapOnData Y m} {f g : Y → ℂ} (hf : W.OpensDifferentiableAtToMulData f)
    (h : ∀ y ∈ W.Ω, f y = g y) : W.OpensDifferentiableAtToMulData g := fun O σ hσ =>
  (hf O σ hσ).congr fun ξ hξ => (h _ (hσ.2.2 ξ hξ).1).symm

theorem dimBound_18 (hl : ModelCondition) (hT : TaylorExpansionImpl) {n r : ℕ} {X' : Type} [TopologicalSpace X']
    {U V : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)} {J : X → ℂ} (hU : U.IsConnectedCondition) (hUV : U.CoeffCondition_4 V J) (x : Fin r → X)
    (hxU : ∀ i, x i ∈ U.Ω) (π : X' → X) (d μ : ℕ) (hπ : U.ChartMvPolynomialChartAtSourceData π d) {L : X → ℝ} (hL : U.ContinuousOnClosedBallCondition L)
    {φ : X' → ℝ} (hφ : (V.pull π).ContinuousOnClosedBallCondition φ)
    (hB : ∀ f ∈ (U.pull π).isBoundedAtImInftyGtModularForm (L ∘ π), (∀ i z, π z = x i → (U.pull π).IsLocalRingMaximalIdealCondition f z μ) →
      ∃ C : ℝ, ∀ w ∈ π ⁻¹' V.Ω, ‖f w‖ ^ 2 ≤ C * Real.exp (φ w)) :
    dim ((U.pull π).isBoundedAtImInftyGtModularForm (L ∘ π)) ≤ dim ((V.pull π).isBoundedAtImInftyGtModularForm φ) + r * (d * (μ + n).choose (n + 1)) := by
  classical
  have hCoverIdentity_2 := hl.cover (n + 1) X X' U π d hU.1 hπ
  have hU' : (U.pull π).MvPolynomialEvalCondition := hCoverIdentity_2.1
  have tableInProof_19 : (U.pull π).ContinuousOnClosedBallCondition (L ∘ π) := hCoverIdentity_2.2.2.2.2.2.1 L hL
  have hLc : ContinuousOn (L ∘ π) (π ⁻¹' U.Ω) :=
    ((hl.detIdentityZeroLeOne (n + 1) X' (U.pull π) hU').2.2.2.2.2.2.2.2 _ tableInProof_19).1
  obtain ⟨hSubtypeMk, -, -, hSubmoduleIdentity_9⟩ := hl.change (n + 1) X U V J hU hUV
  obtain ⟨hLinearMapEqBy, reflInProof_11, -, -, hφc⟩ := hSubmoduleIdentity_9 X' π d hπ
  obtain ⟨-, fIdentity, -, hHWsubIdentity⟩ := hφc (L ∘ π) hLc
  have hV' : (V.pull π).MvPolynomialEvalCondition := (hl.cover (n + 1) X X' V π d hSubtypeMk.1 hLinearMapEqBy).1
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨_, _, ⟨h, _, mvPowerSeriesPderiv, _⟩, _⟩ := hUV
    rw [mvPowerSeriesPderiv]; exact fun w hw => hw.1
  set A := Submodule.span ℂ ((U.pull π).isBoundedAtImInftyGtModularForm (L ∘ π)) with hAEqAdd
  set B := Submodule.span ℂ ((V.pull π).isBoundedAtImInftyGtModularForm φ) with hBdefImpl
  have hPullIdentity_12 : (A : Set (X' → ℂ)) = (U.pull π).isBoundedAtImInftyGtModularForm (L ∘ π) :=
    (hl.mass (n + 1) X' (U.pull π) hU').2.2.1 _
  have hSupportEqSubset : Module.Finite ℂ A := ((hl.sliceInProof (n + 1) X' (U.pull π) hU').2 _ tableInProof_19).2.1
  have hPullIdentity_6 : Module.Finite ℂ B := ((hl.sliceInProof (n + 1) X' (V.pull π) hV').2 _ hφ).2.1
  have hAevalEqBy : ∀ f : A, (f : X' → ℂ) ∈ (U.pull π).isBoundedAtImInftyGtModularForm (L ∘ π) := fun f => by
    rw [← hPullIdentity_12]; exact f.2
  let R : (X' → ℂ) →ₗ[ℂ] (X' → ℂ) :=
    { toFun := fun f => (π ⁻¹' V.Ω).indicator f
      map_add' := fun f g => by
        ext w; simp only [Set.indicator_apply, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c f => by
        ext w; simp only [Set.indicator_apply, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
  have hR : ∀ f w, R f w = (π ⁻¹' V.Ω).indicator f w := fun _ _ => rfl
  have hPullIdentity_14 : ∀ f, (U.pull π).OpensDifferentiableAtToMulData f → (V.pull π).OpensDifferentiableAtToMulData (R f) := fun f hf =>
    arithmeticOrder_3 (reflInProof_11 f hf) fun y hy => (Set.indicator_of_mem (s := π ⁻¹' V.Ω) hy f).symm
  have hAevalIdentity_74 : ∀ f, ∀ w ∉ (V.pull π).Ω, R f w = 0 := fun f w hw => by
    exact Set.indicator_of_notMem (s := π ⁻¹' V.Ω) hw f
  let StarCastGtCondition := R ∘ₗ A.subtype
  have hrange : LinearMap.range StarCastGtCondition = Submodule.span ℂ ((V.pull π).isBoundedAtImInftyGtModularForm (L ∘ π)) := by
    apply le_antisymm
    · rintro _ ⟨f, rfl⟩
      apply Submodule.subset_span
      obtain ⟨hfh, -, C, hC⟩ := hAevalEqBy f
      refine ⟨hPullIdentity_14 _ hfh, hAevalIdentity_74 _, C, fun w hw => ?_⟩
      simp only [StarCastGtCondition, LinearMap.comp_apply, Submodule.subtype_apply, hR]
      rw [Set.indicator_of_mem (s := π ⁻¹' V.Ω) hw]
      exact hC w (hVU hw)
    · rw [Submodule.span_le]
      intro g hg
      obtain ⟨f, hf, hfg⟩ := fIdentity g hg
      refine ⟨⟨f, by rw [← SetLike.mem_coe, hPullIdentity_12]; exact hf⟩, ?_⟩
      ext w
      simp only [StarCastGtCondition, LinearMap.comp_apply, Submodule.subtype_apply, hR, Set.indicator_apply]
      split_ifs with hw
      · exact hfg hw
      · exact (hg.2.1 w hw).symm
  have hinj : Function.Injective StarCastGtCondition := by
    have h1 := LinearMap.finrank_range_add_finrank_ker StarCastGtCondition
    rw [hrange] at h1
    have h2 : Module.finrank ℂ (Submodule.span ℂ ((V.pull π).isBoundedAtImInftyGtModularForm (L ∘ π))) = Module.finrank ℂ A := hHWsubIdentity
    rw [h2] at h1
    have h3 : Module.finrank ℂ (LinearMap.ker StarCastGtCondition) = 0 := by omega
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.finrank_eq_zero.mp h3
  have hfin : ∀ i, (π ⁻¹' {x i}).Finite := fun i => Set.finite_of_encard_eq_coe (hπ.2 (x i) (hxU i))
  have hcard : ∀ i, Nat.card (π ⁻¹' {x i}) = d := fun i => by
    rw [Nat.card_coe_set_eq, Set.ncard_def, hπ.2 (x i) (hxU i)]; rfl
  have : ∀ i, Finite (π ⁻¹' {x i}) := fun i => (hfin i).to_subtype
  let I := Σ i : Fin r, (π ⁻¹' {x i})
  have : Fintype I := Fintype.ofFinite I
  have hPullIdentity_11 : ∀ f ∈ A, (U.pull π).OpensDifferentiableAtToMulData f := fun f hf => by
    rw [← SetLike.mem_coe, hPullIdentity_12] at hf; exact hf.1
  have matrixInProof_954 : ∀ p : I, ∃ l : A →ₗ[ℂ] (Fin ((μ + (n + 1) - 1).choose (n + 1)) → ℂ),
      ∀ f, l f = 0 → (U.pull π).IsLocalRingMaximalIdealCondition f.1 p.2.1 μ := by
    rintro ⟨i, z, hz⟩
    have hPullEqBy : z ∈ (U.pull π).Ω := by
      show π z ∈ U.Ω
      rw [show π z = x i from hz]; exact hxU i
    exact (hT (n + 1) μ X' (U.pull π) hU' z hPullEqBy).2.2 A hPullIdentity_11
  choose l hlv using matrixInProof_954
  let Φ : A →ₗ[ℂ] (I → Fin ((μ + (n + 1) - 1).choose (n + 1)) → ℂ) := LinearMap.pi l
  let K := LinearMap.ker Φ
  let T := StarCastGtCondition ∘ₗ K.subtype
  have hInjectiveIdentity_2 : Function.Injective T := hinj.comp Subtype.val_injective
  have hTB : LinearMap.range T ≤ B := by
    rintro _ ⟨f, rfl⟩
    apply Submodule.subset_span
    have rEqZero : ∀ p, l p f.1 = 0 := fun p => by
      have := congrFun (LinearMap.mem_ker.mp f.2) p
      simpa [Φ] using this
    have hvan : ∀ i z, π z = x i → (U.pull π).IsLocalRingMaximalIdealCondition (f.1 : X' → ℂ) z μ := fun i z hz =>
      hlv ⟨i, z, hz⟩ f.1 (rEqZero _)
    obtain ⟨C, hC⟩ := hB _ (hAevalEqBy f.1) hvan
    refine ⟨hPullIdentity_14 _ (hAevalEqBy f.1).1, hAevalIdentity_74 _, C, fun w hw => ?_⟩
    simp only [T, StarCastGtCondition, LinearMap.comp_apply, Submodule.subtype_apply, hR]
    rw [Set.indicator_of_mem (s := π ⁻¹' V.Ω) hw]
    exact hC w hw
  have hK : Module.finrank ℂ K ≤ Module.finrank ℂ B := by
    rw [← LinearMap.finrank_range_of_inj hInjectiveIdentity_2]
    exact Submodule.finrank_mono hTB
  have hΦ : Module.finrank ℂ (LinearMap.range Φ) ≤ r * (d * (μ + n).choose (n + 1)) := by
    refine (Submodule.finrank_le _).trans (le_of_eq ?_)
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [Fintype.card_eq_nat_card, Nat.card_sigma]
    simp only [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [show μ + (n + 1) - 1 = μ + n by omega]; ring
  have hrn : Module.finrank ℂ (LinearMap.range Φ) + Module.finrank ℂ K = Module.finrank ℂ A :=
    LinearMap.finrank_range_add_finrank_ker Φ
  show Module.finrank ℂ A ≤ Module.finrank ℂ B + _
  omega

end Arithmetic.MilnorWood.Core.NcardDefFiniteOfEncardEqCoeTheory
