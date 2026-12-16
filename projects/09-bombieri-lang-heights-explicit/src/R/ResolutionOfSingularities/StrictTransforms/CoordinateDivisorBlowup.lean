import Mathlib
import R.ResolutionOfSingularities.StrictTransforms.Saturation
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.ResolutionOfSingularities.StrictTransforms.BlowupChart
import R.ResolutionOfSingularities.StrictTransforms.BlowupChartComputations
import R.ResolutionOfSingularities.StrictTransforms.AwayCoordGenEquivMvPolynomial
import R.ResolutionOfSingularities.EtaleCoordinates.CoordinateDivisorSmoothness
import R.ResolutionOfSingularities.EtaleCoordinates.ChartRing
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace FunctorialResolution

private theorem etaleChart_restrictOpens_map_comp_affineSpaceFinToSpec {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : EtaleChart p U m)
    (V : U.toScheme.Opens) :
    (V.ι ≫ c.map) ≫ affineSpaceFinToSpec k m = V.ι ≫ (U.ι ≫ p) := by
  rw [Category.assoc, c.comp_struct]

private theorem etaleChart_restrictOpens_map_etale {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : EtaleChart p U m)
    (V : U.toScheme.Opens) :
    AlgebraicGeometry.Etale (V.ι ≫ c.map) := by
  have : AlgebraicGeometry.Etale c.map := c.isEtale
  infer_instance

def EtaleChart.restrictOpens {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : EtaleChart p U m)
    (V : U.toScheme.Opens) : EtaleChart (U.ι ≫ p) V m where
  map := V.ι ≫ c.map
  comp_struct := etaleChart_restrictOpens_map_comp_affineSpaceFinToSpec c V
  isEtale := etaleChart_restrictOpens_map_etale c V

@[simp]
theorem EtaleChart.restrictOpens_map {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : EtaleChart p U m)
    (V : U.toScheme.Opens) :
    (c.restrictOpens V).map = V.ι ≫ c.map := rfl

theorem EtaleChart.restrictIdeal_coordIdeal {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : EtaleChart p U m)
    (V : U.toScheme.Opens) (T : Finset (Fin m)) :
    restrictIdeal (c.coordIdeal T) V = (c.restrictOpens V).coordIdeal T := by
  simp only [restrictIdealEqComap, EtaleChart.coordIdeal_eq_comap_coordSubspaceIdeal, EtaleChart.restrictOpens_map,
    Scheme.IdealSheafData.comap_comp]

theorem EtaleChart.coordIdeal_ideal_eq_span {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : EtaleChart p U m)
    {V : U.toScheme.Opens} (hV : IsAffineOpen V) (T : Finset (Fin m)) :
    (c.coordIdeal T).ideal ⟨V, hV⟩ = Ideal.span ((c.restrictOpens V).coordImpl '' ↑T) := by
  exact EtaleChart.ideal_eq_span_coord (c.restrictOpens V) hV (c.coordIdeal T) T
    (c.restrictIdeal_coordIdeal V T)

theorem EtaleChart.coordIdeal_singleton_ideal_eq_span {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : EtaleChart p U m)
    {V : U.toScheme.Opens} (hV : IsAffineOpen V) (i : Fin m) :
    (c.coordIdeal {i}).ideal ⟨V, hV⟩ = Ideal.span {(c.restrictOpens V).coordImpl i} := by
  rw [c.coordIdeal_ideal_eq_span hV {i}, Finset.coe_singleton, Set.image_singleton]

theorem EtaleChart.saturation_mul_coordIdeal {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : EtaleChart p U m)
    (j s : Fin m) (hjs : j ≠ s)
    [QuasiCompact (saturationOpensToScheme (c.coordIdeal {s})
      (c.coordIdeal {j} * c.coordIdeal {s}))] :
    saturationImpl (c.coordIdeal {s}) (c.coordIdeal {j} * c.coordIdeal {s}) = c.coordIdeal {j} := by
  have key : ∀ V : U.toScheme.affineOpens,
      (saturationImpl (c.coordIdeal {s}) (c.coordIdeal {j} * c.coordIdeal {s})).ideal V =
        (c.coordIdeal {j}).ideal V := by
    intro V
    have ht : (c.coordIdeal {s}).ideal V = Ideal.span {(c.restrictOpens V.1).coordImpl s} :=
      c.coordIdeal_singleton_ideal_eq_span V.2 s
    have hu : (c.coordIdeal {j}).ideal V = Ideal.span {(c.restrictOpens V.1).coordImpl j} :=
      c.coordIdeal_singleton_ideal_eq_span V.2 j
    have hIdealIdentity : (c.coordIdeal {j} * c.coordIdeal {s}).ideal V =
        Ideal.span {(c.restrictOpens V.1).coordImpl s} * (c.coordIdeal {j}).ideal V := by
      rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, ht]
      exact mul_comm _ _
    have hJImpl : ∀ g : Γ(U.toScheme, V.1),
        (c.restrictOpens V.1).coordImpl s * g ∈ (c.coordIdeal {j}).ideal V →
          g ∈ (c.coordIdeal {j}).ideal V := by
      intro g hg
      rw [hu] at hg ⊢
      exact mem_span_coord_of_coord_mul_mem V.2 (c.restrictOpens V.1) hjs g hg
    exact saturation_ideal_eq_of_eq_mul _ _ V _ ht _ hIdealIdentity hJImpl
  exact Scheme.IdealSheafData.ext (funext key)

theorem EtaleChart.saturation_coordIdeal_self {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : EtaleChart p U m) (s : Fin m)
    [QuasiCompact (saturationOpensToScheme (c.coordIdeal {s}) (c.coordIdeal {s}))] :
    saturationImpl (c.coordIdeal {s}) (c.coordIdeal {s}) = ⊤ := by
  have key : ∀ V : U.toScheme.affineOpens,
      (saturationImpl (c.coordIdeal {s}) (c.coordIdeal {s})).ideal V = ⊤ := by
    intro V
    have ht : (c.coordIdeal {s}).ideal V = Ideal.span {(c.restrictOpens V.1).coordImpl s} :=
      c.coordIdeal_singleton_ideal_eq_span V.2 s
    exact saturation_ideal_eq_top_of_span_pow_le (c.coordIdeal {s}) (c.coordIdeal {s}) V
      ((c.restrictOpens V.1).coordImpl s) ht 1 (by simp [ht])
  ext V
  simp [key V, Scheme.IdealSheafData.ideal_top, Pi.top_apply]

private theorem mem_span_coord_of_coord_pow_mul_mem {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (hU : IsAffineOpen U) (c : EtaleChart p U m) {j s : Fin m} (hjs : j ≠ s) :
    ∀ (n : ℕ) (x : ↑(X.presheaf.obj (op U))),
      c.coordImpl s ^ n * x ∈ Ideal.span {c.coordImpl j} → x ∈ Ideal.span {c.coordImpl j} := by
  intro n
  induction n with
  | zero =>
      intro x hx
      simpa using hx
  | succ n ih =>
      intro x hx
      refine mem_span_coord_of_coord_mul_mem hU c hjs x (ih (c.coordImpl s * x) ?_)
      have h : c.coordImpl s ^ n * (c.coordImpl s * x) = c.coordImpl s ^ (n + 1) * x := by ring
      rw [h]
      exact hx

theorem EtaleChart.saturation_coordIdeal_of_ne {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : EtaleChart p U m)
    (j s : Fin m) (hjs : j ≠ s)
    [QuasiCompact (saturationOpensToScheme (c.coordIdeal {s}) (c.coordIdeal {j}))] :
    saturationImpl (c.coordIdeal {s}) (c.coordIdeal {j}) = c.coordIdeal {j} := by
  ext V f
  have hVs : (c.coordIdeal {s}).ideal V = Ideal.span {(c.restrictOpens V.1).coordImpl s} :=
    c.coordIdeal_singleton_ideal_eq_span V.2 s
  have hVjImpl : (c.coordIdeal {j}).ideal V = Ideal.span {(c.restrictOpens V.1).coordImpl j} :=
    c.coordIdeal_singleton_ideal_eq_span V.2 j
  rw [mem_saturation_ideal_iff (c.coordIdeal {s}) (c.coordIdeal {j}) V
      ((c.restrictOpens V.1).coordImpl s) hVs f, hVjImpl]
  constructor
  · rintro ⟨n, hn⟩
    exact mem_span_coord_of_coord_pow_mul_mem V.2 (c.restrictOpens V.1) hjs n f hn
  · intro hf
    exact ⟨0, by simpa using hf⟩

namespace BlowupChart

variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
  {c : EtaleChart p U m} {S : Finset (Fin m)} {s : Fin m}

theorem restrictIdeal_strictTransform_of_mem_of_ne (B : BlowupChart π c S s)
    (Z D : X.IdealSheafData) [QuasiCompact (strictTransformOpensToScheme π Z D)]
    (hs : s ∈ S) (hZImpl : restrictIdeal Z U = c.coordIdeal S)
    (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s)
    (hD : restrictIdeal D U = c.coordIdeal {j}) :
    restrictIdeal (strictTransform π Z D) B.domain = B.chartImpl.coordIdeal {j} := by
  have hqcImpl : QuasiCompact (saturationOpensToScheme (Z.comap π) (D.comap π)) :=
    inferInstanceAs (QuasiCompact (strictTransformOpensToScheme π Z D))
  have hE : restrictIdeal (Z.comap π) B.domain = B.chartImpl.coordIdeal {s} := by
    have h := B.restrictIdeal_exceptionalIdeal Z hs hZImpl
    rwa [comapIdentity_3] at h
  have hDrestrict : restrictIdeal (D.comap π) B.domain =
      B.chartImpl.coordIdeal {j} * B.chartImpl.coordIdeal {s} :=
    B.restrictIdeal_comap_coordIdeal_of_mem D j hj hjs hD
  have hq := quasiCompactRestrictIdeal (Z.comap π) (D.comap π) B.domain
  rw [hE, hDrestrict] at hq
  have := hq
  rw [strictTransform_eq_saturation, restrictIdeal_saturation (Z.comap π) (D.comap π) B.domain,
    hE, hDrestrict]
  exact B.chartImpl.saturation_mul_coordIdeal j s hjs

theorem restrictIdeal_strictTransform_coordIdeal_self (B : BlowupChart π c S s)
    (Z D : X.IdealSheafData) [QuasiCompact (strictTransformOpensToScheme π Z D)]
    (hs : s ∈ S) (hZImpl : restrictIdeal Z U = c.coordIdeal S)
    (hD : restrictIdeal D U = c.coordIdeal {s}) :
    restrictIdeal (strictTransform π Z D) B.domain = ⊤ := by
  have hqcImpl : QuasiCompact (saturationOpensToScheme (Z.comap π) (D.comap π)) :=
    inferInstanceAs (QuasiCompact (strictTransformOpensToScheme π Z D))
  have hE : restrictIdeal (Z.comap π) B.domain = B.chartImpl.coordIdeal {s} := by
    have h := B.restrictIdeal_exceptionalIdeal Z hs hZImpl
    rwa [comapIdentity_3] at h
  have hDrestrict : restrictIdeal (D.comap π) B.domain = B.chartImpl.coordIdeal {s} :=
    B.restrictIdeal_comap_coordIdeal_self D hD
  have hq := quasiCompactRestrictIdeal (Z.comap π) (D.comap π) B.domain
  rw [hE, hDrestrict] at hq
  have := hq
  rw [strictTransform_eq_saturation, restrictIdeal_saturation (Z.comap π) (D.comap π) B.domain,
    hE, hDrestrict]
  exact B.chartImpl.saturation_coordIdeal_self s

theorem restrictIdeal_strictTransform_coordIdeal_of_notMem (B : BlowupChart π c S s)
    (Z D : X.IdealSheafData) [QuasiCompact (strictTransformOpensToScheme π Z D)]
    (hs : s ∈ S) (hZImpl : restrictIdeal Z U = c.coordIdeal S)
    (j : Fin m) (hj : j ∉ S)
    (hD : restrictIdeal D U = c.coordIdeal {j}) :
    restrictIdeal (strictTransform π Z D) B.domain = B.chartImpl.coordIdeal {j} := by
  have hqcImpl : QuasiCompact (saturationOpensToScheme (Z.comap π) (D.comap π)) :=
    inferInstanceAs (QuasiCompact (strictTransformOpensToScheme π Z D))
  have hjs : j ≠ s := by
    rintro rfl
    exact hj hs
  have hE : restrictIdeal (Z.comap π) B.domain = B.chartImpl.coordIdeal {s} := by
    have h := B.restrictIdeal_exceptionalIdeal Z hs hZImpl
    rwa [comapIdentity_3] at h
  have hDrestrict : restrictIdeal (D.comap π) B.domain = B.chartImpl.coordIdeal {j} :=
    B.restrictIdeal_comap_coordIdeal_of_not_mem D j hj hD
  have hq := quasiCompactRestrictIdeal (Z.comap π) (D.comap π) B.domain
  rw [hE, hDrestrict] at hq
  have := hq
  rw [strictTransform_eq_saturation, restrictIdeal_saturation (Z.comap π) (D.comap π) B.domain,
    hE, hDrestrict]
  exact B.chartImpl.saturation_coordIdeal_of_ne j s hjs

theorem restrictIdeal_strictTransform_coordIdeal (B : BlowupChart π c S s)
    (Z D : X.IdealSheafData) [QuasiCompact (strictTransformOpensToScheme π Z D)]
    (hs : s ∈ S) (hZImpl : restrictIdeal Z U = c.coordIdeal S)
    (j : Fin m) (hD : restrictIdeal D U = c.coordIdeal {j}) :
    restrictIdeal (strictTransform π Z D) B.domain =
      if j = s then ⊤ else B.chartImpl.coordIdeal {j} := by
  by_cases hj : j = s
  · rw [if_pos hj]
    have hD' : restrictIdeal D U = c.coordIdeal {s} := by rw [hD, hj]
    exact B.restrictIdeal_strictTransform_coordIdeal_self Z D hs hZImpl hD'
  · rw [if_neg hj]
    by_cases hjSImpl : j ∈ S
    · exact B.restrictIdeal_strictTransform_of_mem_of_ne Z D hs hZImpl j hjSImpl hj hD
    · exact B.restrictIdeal_strictTransform_coordIdeal_of_notMem Z D hs hZImpl j hjSImpl hD

theorem restrictIdeal_strictTransform_of_eq_top (B : BlowupChart π c S s)
    (Z D : X.IdealSheafData) (hD : restrictIdeal D U = ⊤) :
    restrictIdeal (strictTransform π Z D) B.domain = ⊤ := by
  have h1 : restrictIdeal (D.comap π) B.domain = ⊤ := B.restrictIdeal_comap_top D hD
  have h2 : D.comap π ≤ strictTransform π Z D := comap_le_strictTransform π Z D
  have h3 : restrictIdeal (D.comap π) B.domain ≤
      restrictIdeal (strictTransform π Z D) B.domain := by
    rw [restrictIdealEqComap, restrictIdealEqComap]
    exact Scheme.IdealSheafData.comap_mono (Scheme.Opens.ι B.domain) h2
  rw [h1] at h3
  exact le_antisymm le_top h3

end BlowupChart

end FunctorialResolution

end
