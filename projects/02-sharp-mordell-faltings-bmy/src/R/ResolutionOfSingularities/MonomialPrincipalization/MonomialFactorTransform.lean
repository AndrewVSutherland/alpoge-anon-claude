import Mathlib
import R.ResolutionOfSingularities.MonomialPrincipalization.NoetherianBlowup
import R.BlowupsOfSchemes.BlowupSequences.BlowupSequenceBasic
import R.ResolutionOfSingularities.StrictTransforms.StrictTransform2
import R.ResolutionOfSingularities.StrictTransforms.ControlledTransform
import R.ResolutionOfSingularities.EtaleCoordinates.StrictNormalCrossings
import R.ResolutionOfSingularities.StrictTransforms.PowerContainmentAndOrderLocus
import R.ResolutionOfSingularities.DerivativeIdeals.IdealSheafOrder
import R.ResolutionOfSingularities.DerivativeIdeals.OrderAtMultiplicativity
import R.ResolutionOfSingularities.StrictTransforms.IdealSheafData
import R.ResolutionOfSingularities.MarkedBlowupSequences.OrderReductionProperties
import R.ResolutionOfSingularities.MonomialPrincipalization.PrincipalizationCertificateClosed
import R.ResolutionOfSingularities.MonomialPrincipalization.GeometryHypotheses
import R.ResolutionOfSingularities.MonomialPrincipalization.ImageOrderAtLeastLocusComapSubset
import R.ResolutionOfSingularities.MonomialPrincipalization.NonMonomialPartComapOfSameNontrivialBoundary
import R.ResolutionOfSingularities.MonomialPrincipalization.OrderReductionAlgorithm
import R.ResolutionOfSingularities.MonomialPrincipalization.SequencePrefix
import R.ResolutionOfSingularities.MonomialPrincipalization.CoordinateSubspaceIdeal
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialGeometryHypotheses
import R.ResolutionOfSingularities.MonomialPrincipalization.CenterInvariant
import R.ResolutionOfSingularities.MonomialPrincipalization.MonomialSplitting
import R.ResolutionOfSingularities.OrderReduction.BlowupSequenceData
import R.ResolutionOfSingularities.MonomialPrincipalization.IrreducibleComponentsAlongSequence
import R.ResolutionOfSingularities.MarkedBlowupSequences.ControlledTransform
import R.ResolutionOfSingularities.MarkedBlowupSequences.Boundary
import R.ResolutionOfSingularities.MarkedBlowupSequences.MarkedSequenceOfBlowups
import R.ResolutionOfSingularities.MarkedBlowupSequences.OfSingleBlowup
import R.ResolutionOfSingularities.MonomialPrincipalization.IsNoetherian
import R.ResolutionOfSingularities.MonomialPrincipalization.MarkedSequenceTransforms
import R.BlowupsOfSchemes.EmbeddedResolution.SmoothComponentsDisjoint
import R.BlowupsOfSchemes.BlowupSequences.SequenceOfBlowups

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace FunctorialResolution

section ConeClosedBallCondition

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {N : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}

def MarkedSequenceOfBlowups.monomialFactor (s : MarkedSequenceOfBlowups p N μ E) (M : X.IdealSheafData) (m : ℕ) :
    ∀ i : ℕ, (s.schemeAt i).IdealSheafData
  | 0 => M.comap s.isoZero.hom
  | i + 1 =>
      (MarkedSequenceOfBlowups.monomialFactor s M m i).comap (s.transitionMapSucc i) * s.exceptionalDivisor i ^ (μ - m)

@[simp]
theorem MarkedSequenceOfBlowups.monomialFactor_zero (s : MarkedSequenceOfBlowups p N μ E) (M : X.IdealSheafData)
    (m : ℕ) : MarkedSequenceOfBlowups.monomialFactor s M m 0 = M.comap s.isoZero.hom :=
  rfl

@[simp]
theorem MarkedSequenceOfBlowups.monomialFactor_succ (s : MarkedSequenceOfBlowups p N μ E) (M : X.IdealSheafData)
    (m i : ℕ) :
    MarkedSequenceOfBlowups.monomialFactor s M m (i + 1) =
      (MarkedSequenceOfBlowups.monomialFactor s M m i).comap (s.transitionMapSucc i) * s.exceptionalDivisor i ^ (μ - m) :=
  rfl

def MarkedSequenceOfBlowups.controlledTransform_3 (s : MarkedSequenceOfBlowups p N μ E) (I : X.IdealSheafData) (m : ℕ) :
    ∀ i : ℕ, (s.schemeAt i).IdealSheafData
  | 0 => I.comap s.isoZero.hom
  | i + 1 =>
      residualByPow ((MarkedSequenceOfBlowups.controlledTransform_3 s I m i).comap (s.transitionMapSucc i)) (s.exceptionalDivisor i) m

@[simp]
theorem MarkedSequenceOfBlowups.controlledTransform_zero_2 (s : MarkedSequenceOfBlowups p N μ E) (I : X.IdealSheafData)
    (m : ℕ) : MarkedSequenceOfBlowups.controlledTransform_3 s I m 0 = I.comap s.isoZero.hom :=
  rfl

@[simp]
theorem MarkedSequenceOfBlowups.controlledTransform_succ_2 (s : MarkedSequenceOfBlowups p N μ E) (I : X.IdealSheafData)
    (m i : ℕ) :
    MarkedSequenceOfBlowups.controlledTransform_3 s I m (i + 1) =
      residualByPow ((MarkedSequenceOfBlowups.controlledTransform_3 s I m i).comap (s.transitionMapSucc i)) (s.exceptionalDivisor i) m :=
  rfl

end ConeClosedBallCondition

section Transport

variable {A B : Scheme.{u}}

private theorem support_comap_coe {A' B' : Scheme.{u}} (f : A' ⟶ B') (I : B'.IdealSheafData) :
    (↑(I.comap f).support : Set ↥A') = ⇑f.base ⁻¹' (↑I.support : Set ↥B') := by
  rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
  rfl

private theorem comap_one {A' B' : Scheme.{u}} (f : A' ⟶ B') :
    (1 : B'.IdealSheafData).comap f = 1 := by
  simp

private theorem support_mul_subsetImpl {Y : Scheme.{u}} (P Q : Y.IdealSheafData) :
    (↑(P * Q).support : Set ↥Y) ⊆ (↑P.support : Set ↥Y) ∪ (↑Q.support : Set ↥Y) := by
  rw [Scheme.IdealSheafData.support_mul]
  exact Set.Subset.rfl

private theorem support_pow_subset {Y : Scheme.{u}} (P : Y.IdealSheafData) (n : ℕ) :
    (↑(P ^ n).support : Set ↥Y) ⊆ (↑P.support : Set ↥Y) := by
  rcases eq_or_ne n 0 with rfl | hn
  · intro x hx
    have h1 : stalkIdeal (P ^ 0) x = ⊤ := by
      rw [stalkIdeal_pow, pow_zero, ← Ideal.one_eq_top]
    exact absurd h1 ((mem_support_iff_stalkIdeal_ne_top (P ^ 0) x).1 hx)
  · rw [Scheme.IdealSheafData.support_pow]
    exact hn

private theorem support_subset_support_mul_right {Y : Scheme.{u}} (P Q : Y.IdealSheafData) :
    (↑Q.support : Set ↥Y) ⊆ (↑(P * Q).support : Set ↥Y) := by
  rw [Scheme.IdealSheafData.support_mul]
  exact Set.subset_union_right

private theorem isIrreducibleComponentOf_of_maximal {Y : Scheme.{u}} {C S : Set ↥Y} (h1 : IsIrreducible C)
    (h2 : C ⊆ S) (h3 : ∀ C', IsIrreducible C' → C' ⊆ S → C ⊆ C' → C' ⊆ C) :
    IsIrreducibleComponentOf C S := by
  unfold IsIrreducibleComponentOf
  exact ⟨h1, h2, fun C' hC' hCle hCInProof_11 => Set.Subset.antisymm (h3 C' hC' hCInProof_11 hCle) hCle⟩

private theorem isIrreducible_subset_maximal_of_isIrreducibleComponentOf {Y : Scheme.{u}} {C S : Set ↥Y} (h : IsIrreducibleComponentOf C S) :
    IsIrreducible C ∧ C ⊆ S ∧ ∀ C', IsIrreducible C' → C' ⊆ S → C ⊆ C' → C' ⊆ C := by
  unfold IsIrreducibleComponentOf at h
  exact ⟨h.1, h.2.1, fun C' hC' hCInProof_11 hCle => (h.2.2 C' hC' hCle hCInProof_11).subset⟩

private theorem comap_homOfLE {Y : Scheme.{u}} {U V : Y.Opens} (h : U ≤ V)
    (D : Y.IdealSheafData) : (D.comap V.ι).comap (Y.homOfLE h) = D.comap U.ι := by
  rw [← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]

private theorem comap_homOfLE_mem_closure_comap {Y : Scheme.{u}} {E : List Y.IdealSheafData}
    {U V : Y.Opens} (h : U ≤ V) :
    ∀ y ∈ Submonoid.closure ((fun D : Y.IdealSheafData => D.comap V.ι) '' {D | D ∈ E}),
      y.comap (Y.homOfLE h) ∈
        Submonoid.closure ((fun D : Y.IdealSheafData => D.comap U.ι) '' {D | D ∈ E}) := by
  intro y hy
  induction hy using Submonoid.closure_induction with
  | mem D hD =>
      obtain ⟨D₀, hFactorialIdentity, rfl⟩ := hD
      rw [comap_homOfLE]
      exact Submonoid.subset_closure ⟨D₀, hFactorialIdentity, rfl⟩
  | one =>
      rw [comap_one]
      exact one_mem _
  | mul a b _ _ iha ihb =>
      rw [Scheme.IdealSheafData.comap_mul]
      exact mul_mem iha ihb

private theorem isMonomialIn_of_mem {Y : Scheme.{u}} {E : List Y.IdealSheafData}
    {D : Y.IdealSheafData} (hD : D ∈ E) : IsMonomialIn E D := by
  rw [isMonomialIn_iff_forall_exists_mem_closure]
  intro x
  refine ⟨⊤, trivial, ?_⟩
  exact Submonoid.subset_closure ⟨D, hD, rfl⟩

private theorem isMonomialIn_mul {Y : Scheme.{u}} (E : List Y.IdealSheafData)
    {P Q : Y.IdealSheafData} (hP : IsMonomialIn E P) (hQ : IsMonomialIn E Q) :
    IsMonomialIn E (P * Q) := by
  rw [isMonomialIn_iff_forall_exists_mem_closure] at hP hQ ⊢
  intro x
  obtain ⟨U1Impl, hx1, h1⟩ := hP x
  obtain ⟨U2Impl, hx2, h2⟩ := hQ x
  refine ⟨U1Impl ⊓ U2Impl, ⟨hx1, hx2⟩, ?_⟩
  have k1Impl := comap_homOfLE_mem_closure_comap (E := E) (inf_le_left : U1Impl ⊓ U2Impl ≤ U1Impl) _ h1
  have k2Impl := comap_homOfLE_mem_closure_comap (E := E) (inf_le_right : U1Impl ⊓ U2Impl ≤ U2Impl) _ h2
  rw [comap_homOfLE] at k1Impl k2Impl
  rw [Scheme.IdealSheafData.comap_mul]
  exact mul_mem k1Impl k2Impl

private theorem isMonomialIn_pow {Y : Scheme.{u}} (E : List Y.IdealSheafData)
    {P : Y.IdealSheafData} (hP : IsMonomialIn E P) (n : ℕ) : IsMonomialIn E (P ^ n) := by
  rw [isMonomialIn_iff_forall_exists_mem_closure] at hP ⊢
  intro x
  obtain ⟨U, hxU, h⟩ := hP x
  refine ⟨U, hxU, ?_⟩
  rw [Scheme.IdealSheafData.comap_pow]
  exact pow_mem h n

private theorem exists_opens_forall_comap_mem_closure {Y : Scheme.{u}} (L2 : List Y.IdealSheafData) :
    ∀ (L : List Y.IdealSheafData), (∀ D ∈ L, IsMonomialIn L2 D) → ∀ x : ↥Y,
      ∃ V : Y.Opens, x ∈ V ∧ ∀ D ∈ L, D.comap V.ι ∈
        Submonoid.closure ((fun D' : Y.IdealSheafData => D'.comap V.ι) '' {D' | D' ∈ L2}) := by
  intro L
  induction L with
  | nil =>
      intro _ x
      refine ⟨⊤, trivial, ?_⟩
      intro D hD
      exact absurd hD (by simp)
  | cons D0Impl L ih =>
      intro hallImpl x
      obtain ⟨Vleft, hxVleft, hV1⟩ := ih (fun D hD => hallImpl D (by simp [hD])) x
      obtain ⟨Vright, hxVright, hV2⟩ :=
        (isMonomialIn_iff_forall_exists_mem_closure L2 D0Impl).1 (hallImpl D0Impl (by simp)) x
      refine ⟨Vleft ⊓ Vright, ⟨hxVleft, hxVright⟩, ?_⟩
      intro D hD
      rcases List.mem_cons.1 hD with rfl | hD'
      · have hk := comap_homOfLE_mem_closure_comap (E := L2) (inf_le_right : Vleft ⊓ Vright ≤ Vright) _ hV2
        rwa [comap_homOfLE] at hk
      · have hk := comap_homOfLE_mem_closure_comap (E := L2) (inf_le_left : Vleft ⊓ Vright ≤ Vleft) _ (hV1 D hD')
        rwa [comap_homOfLE] at hk

private theorem isMonomialIn_of_forall_mem {Y : Scheme.{u}} {L1 L2 : List Y.IdealSheafData}
    (h : ∀ D ∈ L1, IsMonomialIn L2 D) {P : Y.IdealSheafData} (hP : IsMonomialIn L1 P) :
    IsMonomialIn L2 P := by
  rw [isMonomialIn_iff_forall_exists_mem_closure] at hP ⊢
  intro x
  obtain ⟨U, hxU, hU⟩ := hP x
  obtain ⟨valueEqZero_27, hxWImpl, hV0⟩ := exists_opens_forall_comap_mem_closure L2 L1 h x
  refine ⟨U ⊓ valueEqZero_27, ⟨hxU, hxWImpl⟩, ?_⟩
  have h1 := comap_homOfLE_mem_closure_comap (E := L1) (inf_le_left : U ⊓ valueEqZero_27 ≤ U) _ hU
  rw [comap_homOfLE] at h1
  refine Submonoid.closure_le.2 ?_ h1
  rintro y ⟨D, hD, rfl⟩
  have h2 := comap_homOfLE_mem_closure_comap (E := L2) (inf_le_right : U ⊓ valueEqZero_27 ≤ valueEqZero_27) _ (hV0 D hD)
  rwa [comap_homOfLE] at h2

private theorem support_subset_union_of_locally_eq_mul_pow {Y : Scheme.{u}} (D' A' B' : Y.IdealSheafData)
    (h : ∀ x : ↥Y, ∃ (U : Y.Opens) (ε : ℕ), x ∈ U ∧
      D'.comap U.ι = A'.comap U.ι * B'.comap U.ι ^ ε) :
    (↑D'.support : Set ↥Y) ⊆ (↑A'.support : Set ↥Y) ∪ (↑B'.support : Set ↥Y) := by
  intro x hx
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  obtain ⟨hA, hB⟩ := hcon
  obtain ⟨U, ε, hxU, heq⟩ := h x
  have hA0Impl : orderAt A' x = 0 := (orderAt_eq_zero_iff_not_mem_support A' x).2 hA
  have hB0 : orderAt B' x = 0 := (orderAt_eq_zero_iff_not_mem_support B' x).2 hB
  have hAy : orderAt (A'.comap U.ι) (⟨x, hxU⟩ : ↥U) = 0 := by
    rw [orderAt_comap_of_isOpenImmersion U.ι A' (⟨x, hxU⟩ : ↥U)]
    exact hA0Impl
  have hBy : orderAt (B'.comap U.ι) (⟨x, hxU⟩ : ↥U) = 0 := by
    rw [orderAt_comap_of_isOpenImmersion U.ι B' (⟨x, hxU⟩ : ↥U)]
    exact hB0
  have hnA := (orderAt_eq_zero_iff_not_mem_support (A'.comap U.ι) (⟨x, hxU⟩ : ↥U)).1 hAy
  have hnB := (orderAt_eq_zero_iff_not_mem_support (B'.comap U.ι) (⟨x, hxU⟩ : ↥U)).1 hBy
  have hDy : orderAt (D'.comap U.ι) (⟨x, hxU⟩ : ↥U) = 0 := by
    refine (orderAt_eq_zero_iff_not_mem_support (D'.comap U.ι) (⟨x, hxU⟩ : ↥U)).2 ?_
    rw [heq]
    intro hmem
    rcases support_mul_subsetImpl (A'.comap U.ι) (B'.comap U.ι ^ ε) hmem with h1 | h2
    · exact hnA h1
    · exact hnB (support_pow_subset (B'.comap U.ι) ε h2)
  rw [orderAt_comap_of_isOpenImmersion U.ι D' (⟨x, hxU⟩ : ↥U)] at hDy
  exact (orderAt_eq_zero_iff_not_mem_support D' x).1 hDy hx

private theorem isMonomialIn_of_locally_eq_mul_pow {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (D' A' B' : Y.IdealSheafData) (hA : A' ∈ L) (hB : B' ∈ L)
    (h : ∀ x : ↥Y, ∃ (U : Y.Opens) (ε : ℕ), x ∈ U ∧
      D'.comap U.ι = A'.comap U.ι * B'.comap U.ι ^ ε) :
    IsMonomialIn L D' := by
  rw [isMonomialIn_iff_forall_exists_mem_closure]
  intro x
  obtain ⟨U, ε, hxU, heq⟩ := h x
  refine ⟨U, hxU, ?_⟩
  have hA2 : A'.comap U.ι ∈
      Submonoid.closure ((fun D0Impl : Y.IdealSheafData => D0Impl.comap U.ι) '' {D0Impl | D0Impl ∈ L}) :=
    Submonoid.subset_closure ⟨A', hA, rfl⟩
  have hB2 : B'.comap U.ι ∈
      Submonoid.closure ((fun D0Impl : Y.IdealSheafData => D0Impl.comap U.ι) '' {D0Impl | D0Impl ∈ L}) :=
    Submonoid.subset_closure ⟨B', hB, rfl⟩
  rw [heq]
  exact mul_mem hA2 (pow_mem hB2 ε)

theorem IsMonomialIn.comapImpl (f : A ⟶ B) {E : List B.IdealSheafData} {M : B.IdealSheafData}
    (h : IsMonomialIn E M) :
    IsMonomialIn (List.map (fun D : B.IdealSheafData => D.comap f) E) (M.comap f) := by
  rw [isMonomialIn_iff_forall_exists_mem_closure] at h ⊢
  intro x
  obtain ⟨U, hxU, hmem⟩ := h (f.base x)
  refine ⟨f ⁻¹ᵁ U, hxU, ?_⟩
  have hcomp : f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ U.ι = (f ⁻¹ᵁ U).ι ≫ f :=
    Scheme.Hom.resLE_comp_ι f le_rfl
  have key : ∀ J : B.IdealSheafData,
      (J.comap f).comap (f ⁻¹ᵁ U).ι = (J.comap U.ι).comap (f.resLE U (f ⁻¹ᵁ U) le_rfl) := by
    intro J
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hcomp]
  have main : ∀ y ∈ Submonoid.closure ((fun D : B.IdealSheafData => D.comap U.ι) '' {D | D ∈ E}),
      y.comap (f.resLE U (f ⁻¹ᵁ U) le_rfl) ∈
        Submonoid.closure ((fun D : A.IdealSheafData => D.comap (f ⁻¹ᵁ U).ι) ''
          {D | D ∈ List.map (fun D : B.IdealSheafData => D.comap f) E}) := by
    intro y hy
    induction hy using Submonoid.closure_induction with
    | mem D hD =>
        obtain ⟨D₀, hFactorialIdentity, rfl⟩ := hD
        rw [← key D₀]
        exact Submonoid.subset_closure ⟨D₀.comap f, List.mem_map.2 ⟨D₀, hFactorialIdentity, rfl⟩, rfl⟩
    | one =>
        rw [comap_one]
        exact one_mem _
    | mul a b _ _ iha ihb =>
        rw [Scheme.IdealSheafData.comap_mul]
        exact mul_mem iha ihb
  rw [key M]
  exact main _ hmem

theorem IsMonomialSplitting.comap_iso_2 (e : A ≅ B) {E : List B.IdealSheafData}
    {I M N : B.IdealSheafData} (h : IsMonomialSplitting E I M N) :
    IsMonomialSplitting (List.map (fun D : B.IdealSheafData => D.comap e.hom) E) (I.comap e.hom)
      (M.comap e.hom) (N.comap e.hom) := by
  have hAB : ∀ x : ↥A, (e.inv).base ((e.hom).base x) = x := by
    intro x
    simp
  have hBA : ∀ y : ↥B, (e.hom).base ((e.inv).base y) = y := by
    intro y
    simp
  have hcont : Continuous (⇑e.hom.base) := (Scheme.homeoOfIso e).continuous
  have hcont' : Continuous (⇑e.inv.base) := (Scheme.homeoOfIso e).symm.continuous
  refine ⟨?_, ?_, h.monomial.comapImpl e.hom, ?_⟩
  · rw [h.eq_mul, Scheme.IdealSheafData.comap_mul]
  · intro x hx
    rw [support_comap_coe] at hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.1 (h.monomial_support hx)
    refine Set.mem_iUnion₂.2 ⟨D.comap e.hom, List.mem_map.2 ⟨D, hD, rfl⟩, ?_⟩
    rw [support_comap_coe]
    exact hxD
  · rintro D hD C hCirr hCD hCmax hCNImpl
    obtain ⟨D₀, hFactorialIdentity, rfl⟩ := List.mem_map.1 hD
    rw [support_comap_coe] at hCD
    rw [support_comap_coe] at hCNImpl
    refine h.transversalImpl D₀ hFactorialIdentity (⇑e.hom.base '' C) (hCirr.image _ hcont.continuousOn)
      (Set.image_subset_iff.2 hCD) ?_ (Set.image_subset_iff.2 hCNImpl)
    intro C' isIrreducibleInProof_4 monInProof_8 hCle
    have hsub : ⇑e.inv.base '' C' ⊆ (↑((D₀.comap e.hom)).support : Set ↥A) := by
      rw [support_comap_coe]
      rintro x ⟨y, hy, rfl⟩
      simp only [Set.mem_preimage, hBA]
      exact monInProof_8 hy
    have hCsub : C ⊆ ⇑e.inv.base '' C' := by
      intro x hx
      exact ⟨(e.hom).base x, hCle ⟨x, hx, rfl⟩, hAB x⟩
    have hfin := hCmax (⇑e.inv.base '' C') (isIrreducibleInProof_4.image _ hcont'.continuousOn) hsub hCsub
    intro y hy
    exact ⟨(e.inv).base y, hfin ⟨y, hy, rfl⟩, hBA y⟩

end Transport

section monInProof_11

def MarkedIdealWithBoundary.withIdealAndMult (T : MarkedIdealWithBoundary.{u}) (N : T.scheme.IdealSheafData) (μ : ℕ) :
    MarkedIdealWithBoundary.{u} :=
  { base := T.base
    instField := T.instField
    scheme := T.scheme
    objSpec := T.objSpec
    ideal := N
    mult := μ
    boundary := T.boundary }

@[simp]
theorem MarkedIdealWithBoundary.withIdealAndMult_baseField (T : MarkedIdealWithBoundary.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.withIdealAndMult N μ).base = T.base :=
  rfl

@[simp]
theorem MarkedIdealWithBoundary.withIdealAndMult_scheme (T : MarkedIdealWithBoundary.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.withIdealAndMult N μ).scheme = T.scheme :=
  rfl

@[simp]
theorem MarkedIdealWithBoundary.withIdealAndMult_structureMorphism (T : MarkedIdealWithBoundary.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.withIdealAndMult N μ).objSpec = T.objSpec :=
  rfl

@[simp]
theorem MarkedIdealWithBoundary.withIdealAndMult_ideal (T : MarkedIdealWithBoundary.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.withIdealAndMult N μ).ideal = N :=
  rfl

@[simp]
theorem MarkedIdealWithBoundary.withIdealAndMult_mult (T : MarkedIdealWithBoundary.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.withIdealAndMult N μ).mult = μ :=
  rfl

@[simp]
theorem MarkedIdealWithBoundary.withIdealAndMult_boundary (T : MarkedIdealWithBoundary.{u}) (N : T.scheme.IdealSheafData)
    (μ : ℕ) : (T.withIdealAndMult N μ).boundary = T.boundary :=
  rfl

theorem MarkedIdealWithBoundary.IsAdmissibleImpl.withIdealAndMult {T : MarkedIdealWithBoundary.{u}} (hT : T.IsAdmissibleImpl)
    {M N : T.scheme.IdealSheafData} (hsplit : IsMonomialSplitting T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) :
    (T.withIdealAndMult N μ).IsAdmissibleImpl :=
  { charZero := hT.charZero
    locallyOfFiniteType := hT.locallyOfFiniteType
    nonzeroOnComponents := hsplit.nonzeroOnComponents_nonMonomial hT.nonzeroOnComponents
    one_le_mult := le_trans hT.one_le_mult hμ
    quasiCompactImpl := hT.quasiCompactImpl
    smooth := hT.smooth
    sncImpl := hT.sncImpl }

end monInProof_11

section Helpers

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {N : X.IdealSheafData} {μ : ℕ} {E : List X.IdealSheafData}

private theorem exceptionalDivisor_eq_exceptionalIdeal (s : MarkedSequenceOfBlowups p N μ E) (i : ℕ) :
    s.exceptionalDivisor i = idealSheafData (s.transitionMapSucc i) (s.center i) := by
  rw [MarkedSequenceOfBlowups.exceptionalIdeal_eq, comapIdentity_3]

private theorem isLocallyGeneratedByNonZeroDivisor_exceptionalDivisor (s : MarkedSequenceOfBlowups p N μ E) (i : ℕ)
    (hi : i < s.length) : IsLocallyGeneratedByNonZeroDivisor (s.exceptionalDivisor i) := by
  rw [exceptionalDivisor_eq_exceptionalIdeal]
  exact isLocallyGeneratedByNonZeroDivisor_exceptionalIdeal (s.isBlowupAlongIdealSheaf_blowupMorphism i hi)

private theorem subset_orderAtLeastLocus_of_eq_mul {Y : Scheme.{u}} (Mi Ni Ci : Y.IdealSheafData)
    (h : Ci = Mi * Ni) (m : ℕ) (S : Set ↥Y) (hS : S ⊆ orderAtLeastLocus Ni m) :
    S ⊆ orderAtLeastLocus Ci m := by
  intro x hx
  have h1 : (m : ℕ∞) ≤ orderAt Ni x := (mem_orderAtLeastLocus_iff _ _ _).1 (hS hx)
  have h2 := add_orderAt_le_orderAt_mul Mi Ni x
  rw [← h] at h2
  exact (mem_orderAtLeastLocus_iff _ _ _).2 (le_trans h1 (le_trans le_add_self h2))

private theorem exceptionalDivisorEqComap (s : MarkedSequenceOfBlowups p N μ E) (m : ℕ) (hm : m ≤ μ)
    (i : ℕ) (hi : i < s.length) (Ci Mi : (s.schemeAt i).IdealSheafData)
    (h : Ci = Mi * s.ideal i) :
    s.exceptionalDivisor i ^ m *
        (Mi.comap (s.transitionMapSucc i) * s.exceptionalDivisor i ^ (μ - m) * s.ideal (i + 1))
      = Ci.comap (s.transitionMapSucc i) := by
  have hidImpl : s.exceptionalDivisor i ^ μ * s.ideal (i + 1) = (s.ideal i).comap (s.transitionMapSucc i) := by
    rw [exceptionalDivisor_eq_exceptionalIdeal]
    exact s.ideal_succ i hi
  have hF : s.exceptionalDivisor i ^ m * s.exceptionalDivisor i ^ (μ - m) = s.exceptionalDivisor i ^ μ := by
    rw [← pow_add, Nat.add_sub_cancel' hm]
  calc s.exceptionalDivisor i ^ m *
          (Mi.comap (s.transitionMapSucc i) * s.exceptionalDivisor i ^ (μ - m) * s.ideal (i + 1))
      = Mi.comap (s.transitionMapSucc i) *
          ((s.exceptionalDivisor i ^ m * s.exceptionalDivisor i ^ (μ - m)) * s.ideal (i + 1)) := by
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = Mi.comap (s.transitionMapSucc i) * ((s.ideal i).comap (s.transitionMapSucc i)) := by rw [hF, hidImpl]
    _ = Ci.comap (s.transitionMapSucc i) := by rw [h, Scheme.IdealSheafData.comap_mul]

private theorem controlledTransform_eq_sequenceData (s : MarkedSequenceOfBlowups p N μ E)
    (I : X.IdealSheafData) (m i : ℕ) :
    MarkedSequenceOfBlowups.controlledTransform_3 s I m i
      = ((MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData).controlledTransform I m i := by
  induction i with
  | zero =>
      exact (BlowupSequenceData.controlledTransform_zero ((MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData) I m).symm
  | succ n ih =>
      have h2 := BlowupSequenceData.controlledTransform_succ ((MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData) I m n
      refine Eq.trans ?_ h2.symm
      exact congrArg
        (fun J : (s.schemeAt n).IdealSheafData =>
          residualByPow (J.comap (s.transitionMapSucc n)) (s.exceptionalDivisor n) m) ih

private theorem markedSequenceOfBlowupsEqMarked (s : MarkedSequenceOfBlowups p N μ E)
    (I : X.IdealSheafData) (m i : ℕ) :
    (MarkedSequenceOfBlowups.controlledTransform_3 s I m i).comap (s.transitionMapSucc i)
      = (((MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData).controlledTransform I m i).comap
          (((MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData).map i) :=
  congrArg (fun J : (s.schemeAt i).IdealSheafData => J.comap (s.transitionMapSucc i))
    (controlledTransform_eq_sequenceData s I m i)

private theorem exceptionalDivisor_pow_mul_controlledTransform_succ (s : MarkedSequenceOfBlowups p N μ E)
    (I : X.IdealSheafData) (m i : ℕ)
    (h : ∃ Bd, s.exceptionalDivisor i ^ m * Bd
        = (MarkedSequenceOfBlowups.controlledTransform_3 s I m i).comap (s.transitionMapSucc i)) :
    s.exceptionalDivisor i ^ m * MarkedSequenceOfBlowups.controlledTransform_3 s I m (i + 1)
      = (MarkedSequenceOfBlowups.controlledTransform_3 s I m i).comap (s.transitionMapSucc i) := by
  obtain ⟨Bd, hBd⟩ := h
  have hd := BlowupSequenceData.pow_exceptionalIdeal_mul_controlledTransform_succ ((MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData)
    I m i ⟨Bd, hBd.trans (markedSequenceOfBlowupsEqMarked s I m i)⟩
  exact (congrArg (fun J : (s.schemeAt (i + 1)).IdealSheafData => s.exceptionalDivisor i ^ m * J)
      (controlledTransform_eq_sequenceData s I m (i + 1))).trans
    (hd.trans (markedSequenceOfBlowupsEqMarked s I m i).symm)

private theorem markedBlowupSequenceDataEqBoundary (s : MarkedSequenceOfBlowups p N μ E) (i : ℕ) (hi : i ≤ s.length) :
    ((MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData).boundaryFrom E i = s.boundary i :=
  (MarkedBlowupSequenceData.boundaryFromEqBoundary (MarkedBlowupSequenceData.ofMarkedSequence s) i hi).trans
    (MarkedBlowupSequenceData.ofMarkedSequence_boundary_apply s i)

private theorem orderAt_eq_of_mem_center_support (s : MarkedSequenceOfBlowups p N μ E)
    (hordImpl : ∀ i ≤ s.length, ∀ x : ↥(s.schemeAt i), orderAt (s.ideal i) x ≤ (μ : ℕ∞))
    (i : ℕ) (hi : i < s.length) (x : ↥(s.schemeAt i)) (hx : x ∈ (s.center i).support) :
    orderAt (s.ideal i) x = (μ : ℕ∞) :=
  le_antisymm (hordImpl i (le_of_lt hi) x) ((mem_orderAtLeastLocus_iff _ _ _).1 (s.center_order i hi hx))

end Helpers

section monInProof_10

theorem isMonomialSplitting_controlledTransform_monomialFactor (hG : PrincipalizationGeometryHypotheses.{u}) {T : MarkedIdealWithBoundary.{u}} (hT : T.IsAdmissibleImpl)
    {M N : T.scheme.IdealSheafData} (hsplit : IsMonomialSplitting T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) (s : MarkedSequenceOfBlowups T.objSpec N μ T.boundary)
    (hordImpl : ∀ i ≤ s.length, ∀ x : ↥(s.schemeAt i), orderAt (s.ideal i) x ≤ (μ : ℕ∞))
    (i : ℕ) (hi : i ≤ s.length) :
    IsMonomialSplitting (s.boundary i) (MarkedSequenceOfBlowups.controlledTransform_3 s T.ideal T.mult i)
        (MarkedSequenceOfBlowups.monomialFactor s M T.mult i) (s.ideal i) ∧
      (i < s.length →
        (∀ x ∈ (s.center i).support, orderAt (s.ideal i) x = (μ : ℕ∞)) ∧
        (↑(s.center i).support : Set ↥(s.schemeAt i)) ⊆
          orderAtLeastLocus (MarkedSequenceOfBlowups.controlledTransform_3 s T.ideal T.mult i) T.mult ∧
        ∃ Bd : (s.schemeAt (i + 1)).IdealSheafData,
          s.exceptionalDivisor i ^ T.mult * Bd =
            (MarkedSequenceOfBlowups.controlledTransform_3 s T.ideal T.mult i).comap (s.transitionMapSucc i)) := by
  have hECNC : EffectiveCartierSupportContainsNoComponent.{u} := effectiveCartierSupportContainsNoComponent
  have hadmImpl : (T.withIdealAndMult N μ).IsAdmissibleImpl := hT.withIdealAndMult hsplit hμ
  have hsplit_all : ∀ j, j ≤ s.length →
      IsMonomialSplitting (s.boundary j) (MarkedSequenceOfBlowups.controlledTransform_3 s T.ideal T.mult j)
        (MarkedSequenceOfBlowups.monomialFactor s M T.mult j) (s.ideal j) := by
    intro j
    induction j with
    | zero =>
        intro _
        rw [s.boundary_zero, s.ideal_zero]
        exact hsplit.comap_iso_2 s.isoZero
    | succ n ih =>
        intro hn
        have hn' : n < s.length := hn
        have hspImpl := ih (le_of_lt hn')
        have hdivImpl : s.exceptionalDivisor n ^ T.mult *
            ((MarkedSequenceOfBlowups.monomialFactor s M T.mult n).comap (s.transitionMapSucc n)
              * s.exceptionalDivisor n ^ (μ - T.mult) * s.ideal (n + 1))
            = (MarkedSequenceOfBlowups.controlledTransform_3 s T.ideal T.mult n).comap (s.transitionMapSucc n) :=
          exceptionalDivisorEqComap s T.mult hμ n hn' _ _ hspImpl.eq_mul
        have htwImpl := exceptionalDivisor_pow_mul_controlledTransform_succ s T.ideal T.mult n ⟨_, hdivImpl⟩
        have heq : MarkedSequenceOfBlowups.controlledTransform_3 s T.ideal T.mult (n + 1)
            = MarkedSequenceOfBlowups.monomialFactor s M T.mult (n + 1) * s.ideal (n + 1) := by
          refine eq_of_isLocallyGeneratedByNonZeroDivisor_pow_mul_eq_mul (isLocallyGeneratedByNonZeroDivisor_exceptionalDivisor s n hn')
            T.mult ?_
          rw [htwImpl, ← hdivImpl]
          simp only [MarkedSequenceOfBlowups.monomialFactor_succ, mul_comm, mul_left_comm]
        have hTn := MarkedIdealWithBoundary.IsAdmissibleImpl.existsLogCard hECNC hadmImpl s n (le_of_lt hn')
        have hsmImpl : AlgebraicGeometry.Smooth ((s.center n).subschemeι ≫ s.projectionToSpec n) := by
          rw [MarkedSequenceOfBlowups.projectionToSpec_eq]
          exact s.center_smooth n hn'
        have hsnc : HasStrictNormalCrossingsWith (s.projectionToSpec n) (s.center n) (s.boundary n) := by
          rw [MarkedSequenceOfBlowups.projectionToSpec_eq]
          exact s.center_snc n hn'
        have hbl : IsBlowupAlongIdealSheaf (s.transitionMapSucc n) (s.center n) := s.isBlowupAlongIdealSheaf_blowupMorphism n hn'
        have hbnd : s.boundary (n + 1) =
            List.map (strictTransform (s.transitionMapSucc n) (s.center n)) (s.boundary n) ++
              [idealSheafData (s.transitionMapSucc n) (s.center n)] := s.boundary_succ n hn'
        have hExcMem : idealSheafData (s.transitionMapSucc n) (s.center n) ∈ s.boundary (n + 1) := by
          rw [hbnd]
          simp
        have hExcMem' : s.exceptionalDivisor n ∈ s.boundary (n + 1) := by
          rw [exceptionalDivisor_eq_exceptionalIdeal]
          exact hExcMem
        have hSTmem : ∀ D₀ ∈ s.boundary n,
            strictTransform (s.transitionMapSucc n) (s.center n) D₀ ∈ s.boundary (n + 1) := by
          intro D₀ hFactorialIdentity
          rw [hbnd]
          exact List.mem_append_left _ (List.mem_map.2 ⟨D₀, hFactorialIdentity, rfl⟩)
        have hfac : ∀ D₀ ∈ s.boundary n, ∀ x' : ↥(s.schemeAt (n + 1)),
            ∃ (U : (s.schemeAt (n + 1)).Opens) (ε : ℕ), x' ∈ U ∧
              (D₀.comap (s.transitionMapSucc n)).comap U.ι =
                (strictTransform (s.transitionMapSucc n) (s.center n) D₀).comap U.ι *
                  (idealSheafData (s.transitionMapSucc n) (s.center n)).comap U.ι ^ ε := by
          intro D₀ hFactorialIdentity x'
          obtain ⟨U, ε, hxU, _, _, hEqImpl⟩ :=
            hG.monomialInputs.blowup_total_transform _ hTn (s.center n) hsmImpl hsnc _
              (s.transitionMapSucc n) hbl D₀ hFactorialIdentity x'
          exact ⟨U, ε, hxU, hEqImpl⟩
        have hmonD : ∀ D₀ ∈ s.boundary n,
            IsMonomialIn (s.boundary (n + 1)) (D₀.comap (s.transitionMapSucc n)) := by
          intro D₀ hFactorialIdentity
          exact isMonomialIn_of_locally_eq_mul_pow _ _ _ _ (hSTmem D₀ hFactorialIdentity) hExcMem (hfac D₀ hFactorialIdentity)
        have hmonM : IsMonomialIn (s.boundary (n + 1))
            ((MarkedSequenceOfBlowups.monomialFactor s M T.mult n).comap (s.transitionMapSucc n)) := by
          refine isMonomialIn_of_forall_mem ?_ (hspImpl.monomial.comapImpl (s.transitionMapSucc n))
          intro D hD
          obtain ⟨D₀, hFactorialIdentity, rfl⟩ := List.mem_map.1 hD
          exact hmonD D₀ hFactorialIdentity
        refine ⟨heq, ?_, ?_, ?_⟩
        · intro x hx
          rw [MarkedSequenceOfBlowups.monomialFactor_succ] at hx
          rcases support_mul_subsetImpl _ _ hx with hx1 | hx2
          · rw [support_comap_coe] at hx1
            obtain ⟨D₀, hFactorialIdentity, hxD⟩ := Set.mem_iUnion₂.1 (hspImpl.monomial_support hx1)
            have hx' : x ∈ (↑((D₀.comap (s.transitionMapSucc n))).support : Set ↥(s.schemeAt (n + 1))) := by
              rw [support_comap_coe]
              exact hxD
            rcases support_subset_union_of_locally_eq_mul_pow _ _ _ (hfac D₀ hFactorialIdentity) hx' with h1 | h2
            · exact Set.mem_iUnion₂.2 ⟨_, hSTmem D₀ hFactorialIdentity, h1⟩
            · exact Set.mem_iUnion₂.2 ⟨_, hExcMem, h2⟩
          · exact Set.mem_iUnion₂.2 ⟨_, hExcMem', support_pow_subset _ _ hx2⟩
        · rw [MarkedSequenceOfBlowups.monomialFactor_succ]
          exact isMonomialIn_mul _ hmonM (isMonomialIn_pow _ (isMonomialIn_of_mem hExcMem') _)
        · intro D hD C hCirr hCD hCmax hCsub
          rw [hbnd] at hD
          rcases List.mem_append.1 hD with hD' | hD'
          · obtain ⟨D₀, hFactorialIdentity, rfl⟩ := List.mem_map.1 hD'
            obtain ⟨η', C0, hCeq, _, hC0comp, _, hC0eq⟩ :=
              hG.strictTransform_components _ hTn (s.center n) hsmImpl hsnc _ (s.transitionMapSucc n) hbl
                D₀ hFactorialIdentity C (isIrreducibleComponentOf_of_maximal hCirr hCD hCmax)
            obtain ⟨hc1, hc2Impl, hc3⟩ := isIrreducible_subset_maximal_of_isIrreducibleComponentOf hC0comp
            have hIsIrreducibleEqGenericPointMem : η' ∈ C := by
              rw [hCeq]
              exact subset_closure (Set.mem_singleton η')
            have h2 : η' ∈
                (↑((s.ideal n).comap (s.transitionMapSucc n)).support : Set ↥(s.schemeAt (n + 1))) := by
              rw [← s.ideal_succ n hn']
              exact support_subset_support_mul_right _ _ (hCsub hIsIrreducibleEqGenericPointMem)
            rw [support_comap_coe] at h2
            have hsub0 : C0 ⊆ (↑(s.ideal n).support : Set ↥(s.schemeAt n)) := by
              rw [hC0eq]
              exact closure_minimal (Set.singleton_subset_iff.2 h2) (s.ideal n).support.2
            exact hspImpl.transversalImpl D₀ hFactorialIdentity C0 hc1 hc2Impl hc3 hsub0
          · rw [List.mem_singleton] at hD'
            subst hD'
            exact hG.exceptional_components_not_subset _ hTn (s.center n) hsmImpl hsnc _
              (s.transitionMapSucc n) hbl (s.ideal n) μ (orderAt_eq_of_mem_center_support s hordImpl n hn')
              (s.ideal (n + 1)) (s.ideal_succ n hn') C (isIrreducibleComponentOf_of_maximal hCirr hCD hCmax) hCsub
  refine ⟨hsplit_all i hi, ?_⟩
  intro hilt
  refine ⟨fun x hx => orderAt_eq_of_mem_center_support s hordImpl i hilt x hx, ?_, ?_⟩
  · refine subset_orderAtLeastLocus_of_eq_mul _ _ _ (hsplit_all i hi).eq_mul T.mult _ ?_
    intro x hx
    exact orderAtLeastLocus_subset_of_le (s.ideal i) hμ (s.center_order i hilt hx)
  · exact ⟨_, exceptionalDivisorEqComap s T.mult hμ i hilt _ _ (hsplit_all i hi).eq_mul⟩

theorem isMarked_sequenceData_of_orderAt_le (hG : PrincipalizationGeometryHypotheses.{u}) {T : MarkedIdealWithBoundary.{u}}
    (hT : T.IsAdmissibleImpl) {M N : T.scheme.IdealSheafData}
    (hsplit : IsMonomialSplitting T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) (s : MarkedSequenceOfBlowups T.objSpec N μ T.boundary)
    (hordImpl : ∀ i ≤ s.length, ∀ x : ↥(s.schemeAt i), orderAt (s.ideal i) x ≤ (μ : ℕ∞)) :
    (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.IsMarked T.objSpec T.ideal T.mult
      T.boundary := by
  have hself := (MarkedBlowupSequenceData.ofMarkedSequence s).isMarked_toBlowupSequenceData
  refine ⟨?_, ?_, hself.center_smooth, hself.center_snc⟩
  · intro i hi
    have hi' : i < s.length := hi
    obtain ⟨Bd, hBd⟩ := ((isMonomialSplitting_controlledTransform_monomialFactor hG hT hsplit hμ s hordImpl i (le_of_lt hi')).2 hi').2.2
    exact ⟨Bd, hBd.trans (markedSequenceOfBlowupsEqMarked s T.ideal T.mult i)⟩
  · intro i hi
    have hi' : i < s.length := hi
    have hsub := ((isMonomialSplitting_controlledTransform_monomialFactor hG hT hsplit hμ s hordImpl i (le_of_lt hi')).2 hi').2.1
    intro x hx
    have h1 : (T.mult : ℕ∞) ≤ orderAt (MarkedSequenceOfBlowups.controlledTransform_3 s T.ideal T.mult i) x :=
      (mem_orderAtLeastLocus_iff _ _ _).1 (hsub hx)
    have he : orderAt (MarkedSequenceOfBlowups.controlledTransform_3 s T.ideal T.mult i) x
        = orderAt (((MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData).controlledTransform T.ideal T.mult i) x :=
      congrArg (fun J : (s.schemeAt i).IdealSheafData => orderAt J x)
        (controlledTransform_eq_sequenceData s T.ideal T.mult i)
    exact (mem_orderAtLeastLocus_iff _ _ _).2 (he ▸ h1)

theorem principalizationCertificate_controlledTransform (hG : PrincipalizationGeometryHypotheses.{u}) {T : MarkedIdealWithBoundary.{u}} (hT : T.IsAdmissibleImpl)
    {M N : T.scheme.IdealSheafData} (hsplit : IsMonomialSplitting T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) (s : MarkedSequenceOfBlowups T.objSpec N μ T.boundary)
    (hordImpl : ∀ i ≤ s.length, ∀ x : ↥(s.schemeAt i), orderAt (s.ideal i) x ≤ (μ : ℕ∞))
    (hcert : ∀ i < s.length,
      OrderCertificate (s.schemeAt i) (s.projectionToSpec i) (s.ideal i) μ (s.boundaryLocus i) (s.center i))
    (i : ℕ) (hi : i < s.length) :
    PrincipalizationCertificate (s.schemeAt i) (s.projectionToSpec i) (MarkedSequenceOfBlowups.controlledTransform_3 s T.ideal T.mult i) T.mult
      (s.boundaryLocus i) (s.center i) := by
  have hspImpl := (isMonomialSplitting_controlledTransform_monomialFactor hG hT hsplit hμ s hordImpl i (le_of_lt hi)).1
  have hMsub : (↑(MarkedSequenceOfBlowups.monomialFactor s M T.mult i).support : Set ↥(s.schemeAt i)) ⊆
      s.boundaryLocus i := by
    intro x hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.1 (hspImpl.monomial_support hx)
    exact (MarkedSequenceOfBlowups.mem_boundaryLocus_iff s i x).2 ⟨D, hD, hxD⟩
  exact PrincipalizationCertificate.toOrder (MarkedSequenceOfBlowups.monomialFactor s M T.mult i) (s.ideal i) μ hspImpl.eq_mul
    hMsub hμ (s.center_order i hi) (hcert i hi)

theorem nonMonomialPartEqIdeal (hG : PrincipalizationGeometryHypotheses.{u})
    {T : MarkedIdealWithBoundary.{u}} (hT : T.IsAdmissibleImpl) {M N : T.scheme.IdealSheafData}
    (hsplit : IsMonomialSplitting T.boundary T.ideal M N)
    {μ : ℕ} (hμ : T.mult ≤ μ) (s : MarkedSequenceOfBlowups T.objSpec N μ T.boundary)
    (hordImpl : ∀ i ≤ s.length, ∀ x : ↥(s.schemeAt i), orderAt (s.ideal i) x ≤ (μ : ℕ∞))
    (hTop : (T.subst (s.schemeAt s.length) (s.projectionToSpec s.length)
      (MarkedSequenceOfBlowups.controlledTransform_3 s T.ideal T.mult s.length) (s.boundary s.length)).IsAdmissibleImpl) :
    nonMonomialPart (s.boundary s.length)
        (MarkedSequenceOfBlowups.controlledTransform_3 s T.ideal T.mult s.length) = s.ideal s.length ∧
      monomialPart (s.boundary s.length)
        (MarkedSequenceOfBlowups.controlledTransform_3 s T.ideal T.mult s.length) =
          MarkedSequenceOfBlowups.monomialFactor s M T.mult s.length := by
  have splitsMinpoly := (isMonomialSplitting_controlledTransform_monomialFactor hG hT hsplit hμ s hordImpl s.length le_rfl).1
  exact ⟨hG.nonMonomialPartEqN _ hTop _ _ splitsMinpoly, hG.monomialPartEqM _ hTop _ _ splitsMinpoly⟩

theorem maxOrder_ideal_length_lt_of_orderAtLeastLocus_eq_empty {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {N : X.IdealSheafData} {μ : ℕ}
    {E : List X.IdealSheafData} (s : MarkedSequenceOfBlowups p N μ E)
    (hordImpl : ∀ i ≤ s.length, ∀ x : ↥(s.schemeAt i), orderAt (s.ideal i) x ≤ (μ : ℕ∞))
    (hempty : orderAtLeastLocus (s.ideal s.length) μ = ∅) (hμ : 1 ≤ μ) :
    maxOrder (s.ideal s.length) < μ :=
  maxOrder_lt_of_orderAtLeastLocus_eq_empty (s.ideal s.length) (hordImpl s.length le_rfl) hμ hempty

end monInProof_10

section monInProof_9

private theorem cast_sub_le_of_cast_le_add {a : ℕ∞} {m s : ℕ}
    (h : (m : ℕ∞) ≤ a + (s : ℕ∞)) : ((m - s : ℕ) : ℕ∞) ≤ a := by
  rcases eq_or_ne a ⊤ with rfl | hNeInProof
  · exact le_top
  · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hNeInProof
    have h' : m ≤ n + s := by exact_mod_cast h
    have h'' : m - s ≤ n := by omega
    exact_mod_cast h''

theorem exists_exceptionalIdeal_pow_mul_eq_comap_mul_pow (principalizationGeometryHypotheses_2 : PrincipalizationGeometryHypotheses.{u}) (T : MarkedIdealWithBoundary.{u})
    (hT : T.IsAdmissibleImpl) (Z : T.scheme.IdealSheafData)
    (algebraicGeometrySmooth_24 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.objSpec))
    (hsnc : HasStrictNormalCrossingsWith T.objSpec Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : IsBlowupAlongIdealSheaf π Z)
    (Bd Mon AdImpl : T.scheme.IdealSheafData) (m sdegImpl : ℕ)
    (hsplit : IsMonomialSplitting T.boundary Bd Mon AdImpl)
    (disjointSupport : (↑Z.support : Set ↥T.scheme) ⊆ orderAtLeastLocus Bd m)
    (hordA : ∀ x ∈ Z.support, orderAt AdImpl x = (sdegImpl : ℕ∞))
    (B' : X'.IdealSheafData) (hPowEqComap : idealSheafData π Z ^ m * B' = Bd.comap π)
    (A' : X'.IdealSheafData) (hSdegEqComap : idealSheafData π Z ^ sdegImpl * A' = AdImpl.comap π) :
    ∃ C : X'.IdealSheafData,
      idealSheafData π Z ^ m * C = Mon.comap π * idealSheafData π Z ^ sdegImpl := by
  rcases Nat.lt_or_ge sdegImpl m with hms | hms
  · have := hT.charZero
    have := hT.smooth
    have : AlgebraicGeometry.IsNoetherian T.scheme := hT.isNoetherianImpl
    have : AlgebraicGeometry.IsNoetherian X' := isNoetherian_of_isBlowupAlongIdealSheaf hbl
    have hsub : (↑Z.support : Set ↥T.scheme) ⊆ orderAtLeastLocus Mon (m - sdegImpl) := by
      intro x hx
      refine (mem_orderAtLeastLocus_iff Mon (m - sdegImpl) x).2 ?_
      have h1 : (m : ℕ∞) ≤ orderAt Bd x := (mem_orderAtLeastLocus_iff Bd m x).1 (disjointSupport hx)
      rw [hsplit.orderAt_eq_add T.objSpec x, hordA x hx] at h1
      exact cast_sub_le_of_cast_le_add h1
    have hle : Mon ≤ Z ^ (m - sdegImpl) :=
      le_pow_of_hasStrictNormalCrossingsWith T.objSpec Z Mon T.boundary hsnc (m - sdegImpl) hsub
    obtain ⟨C, hC, -⟩ := existsUnique_pow_mul_eq_comap_of_isBlowupAlongIdealSheaf π Z Mon (m - sdegImpl) hbl hle
    refine ⟨C, ?_⟩
    have hmsImpl : m - sdegImpl + sdegImpl = m := Nat.sub_add_cancel hms.le
    calc idealSheafData π Z ^ m * C
        = idealSheafData π Z ^ (m - sdegImpl) * idealSheafData π Z ^ sdegImpl * C := by
          rw [← pow_add, hmsImpl]
      _ = idealSheafData π Z ^ (m - sdegImpl) * C * idealSheafData π Z ^ sdegImpl := by
          simp only [mul_comm, mul_left_comm]
      _ = Mon.comap π * idealSheafData π Z ^ sdegImpl := by rw [hC]
  · refine ⟨Mon.comap π * idealSheafData π Z ^ (sdegImpl - m), ?_⟩
    have hpowImpl : idealSheafData π Z ^ m * idealSheafData π Z ^ (sdegImpl - m)
        = idealSheafData π Z ^ sdegImpl := by
      rw [← pow_add, Nat.add_sub_cancel' hms]
    calc idealSheafData π Z ^ m * (Mon.comap π * idealSheafData π Z ^ (sdegImpl - m))
        = Mon.comap π * (idealSheafData π Z ^ m * idealSheafData π Z ^ (sdegImpl - m)) := by
          simp only [mul_assoc, mul_comm]
      _ = Mon.comap π * idealSheafData π Z ^ sdegImpl := by rw [hpowImpl]

private theorem mem_closeds_compl_iff {Y : Scheme.{u}} (S : TopologicalSpace.Closeds ↥Y)
    (x : ↥Y) : x ∈ S.compl ↔ x ∉ S := Iff.rfl

private theorem comap_eq_one_of_forall_notMem_support {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (U : Y.Opens) (h : ∀ x : ↥Y, x ∈ U → x ∉ (↑I.support : Set ↥Y)) : I.comap U.ι = 1 := by
  rw [Scheme.IdealSheafData.one_eq_top]
  exact comap_eq_top_of_notMem_support U.ι I (fun y => h y.1 y.2)

private theorem orderAtIdentity_3 {Y : Scheme.{u}} (U : Y.Opens) (I : Y.IdealSheafData)
    (x : ↥Y) (hx : x ∈ U) : orderAt (I.comap U.ι) ⟨x, hx⟩ = orderAt I x := by
  have h := orderAt_comap_of_isOpenImmersion U.ι I ⟨x, hx⟩
  simpa using h

private theorem comap_list_prod {A B : Scheme.{u}} (f : A ⟶ B) :
    ∀ L : List B.IdealSheafData,
      (L.prod).comap f = (L.map (fun D : B.IdealSheafData => D.comap f)).prod := by
  intro L
  induction L with
  | nil =>
      rw [List.prod_nil, List.map_nil, List.prod_nil]
      exact comap_one f
  | cons D L ih =>
      rw [List.prod_cons, Scheme.IdealSheafData.comap_mul, ih, List.map_cons, List.prod_cons]

private theorem exists_list_prod_eq_of_mem_closure {A B : Scheme.{u}} (f : A ⟶ B)
    (E : List B.IdealSheafData) {y : A.IdealSheafData}
    (hy : y ∈ Submonoid.closure ((fun D : B.IdealSheafData => D.comap f) '' {D | D ∈ E})) :
    ∃ L : List B.IdealSheafData, (∀ D ∈ L, D ∈ E) ∧
      y = (L.map (fun D : B.IdealSheafData => D.comap f)).prod := by
  induction hy using Submonoid.closure_induction with
  | mem a ha =>
      obtain ⟨D, hD, rfl⟩ := ha
      refine ⟨[D], ?_, ?_⟩
      · intro D' hD'
        rw [List.mem_singleton.1 hD']
        exact hD
      · simp
  | one => exact ⟨[], by simp, by simp⟩
  | mul a b _ _ iha ihb =>
      obtain ⟨L1, h1, e1⟩ := iha
      obtain ⟨L2, h2, e2⟩ := ihb
      refine ⟨L1 ++ L2, ?_, ?_⟩
      · intro D hD
        rcases List.mem_append.1 hD with h | h
        · exact h1 D h
        · exact h2 D h
      · rw [e1, e2, List.map_append, List.prod_append]

private theorem isIrreducible_inter_isOpen {α : Type u} [TopologicalSpace α] {S O : Set α}
    (hS : IsIrreducible S) (hO : IsOpen O) (hNeInProof : (S ∩ O).Nonempty) :
    IsIrreducible (S ∩ O) := by
  refine ⟨hNeInProof, ?_⟩
  intro u v hu hvImpl hsuImpl hsvImpl
  obtain ⟨a, ha, hau⟩ := hsuImpl
  obtain ⟨b, hb, hbv⟩ := hsvImpl
  obtain ⟨c, hcSImpl, hc⟩ :=
    hS.2 (u ∩ O) (v ∩ O) (hu.inter hO) (hvImpl.inter hO) ⟨a, ha.1, hau, ha.2⟩ ⟨b, hb.1, hbv, hb.2⟩
  exact ⟨c, ⟨hcSImpl, hc.1.2⟩, hc.1.1, hc.2.1⟩

private theorem exists_closure_singleton_eq_closure (X : Scheme.{u}) {S : Set ↥X}
    (hS : IsIrreducible S) : ∃ η : ↥X, closure ({η} : Set ↥X) = closure S := by
  obtain ⟨η, hη⟩ := QuasiSober.sober hS.closure isClosed_closure
  exact ⟨η, hη⟩

private theorem mem_of_isOpen_of_closure_singleton_eq {α : Type u} [TopologicalSpace α] {S : Set α}
    {η : α} (hη : closure ({η} : Set α) = closure S) {O : Set α} (hO : IsOpen O)
    (hNeInProof : (S ∩ O).Nonempty) : η ∈ O := by
  by_contra hx
  have h1 : closure ({η} : Set α) ⊆ Oᶜ :=
    closure_minimal (Set.singleton_subset_iff.2 hx) hO.isClosed_compl
  rw [hη] at h1
  obtain ⟨a, haS, haO⟩ := hNeInProof
  exact (h1 (subset_closure haS)) haO

private theorem subset_of_closure_singleton_eq_closure {α : Type u} [TopologicalSpace α]
    {S : Set α} {η : α} (hη : closure ({η} : Set α) = closure S) {F : Set α} (hF : IsClosed F)
    (hmem : η ∈ F) : S ⊆ F := by
  have h1 : closure ({η} : Set α) ⊆ F := closure_minimal (Set.singleton_subset_iff.2 hmem) hF
  rw [hη] at h1
  exact fun a ha => h1 (subset_closure ha)

private theorem isNoetherian_spec_field (k : Type u) [Field k] :
    AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of k)) := by
  rw [AlgebraicGeometry.isNoetherian_Spec]
  infer_instance

private theorem isNoetherian_subscheme_of_smooth (T : MarkedIdealWithBoundary.{u}) (hT : T.IsAdmissibleImpl)
    (Z : T.scheme.IdealSheafData)
    (hsmImpl : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.objSpec)) :
    AlgebraicGeometry.IsNoetherian Z.subscheme := by
  have := hsmImpl
  have := hT.quasiCompactImpl
  have : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of T.base)) :=
    isNoetherian_spec_field T.base
  have : AlgebraicGeometry.LocallyOfFiniteType (Z.subschemeι ≫ T.objSpec) := inferInstance
  have : AlgebraicGeometry.QuasiCompact (Z.subschemeι ≫ T.objSpec) := inferInstance
  exact isNoetherian_of_locallyOfFiniteType (Z.subschemeι ≫ T.objSpec)

private theorem exists_opens_isIrreducible_support_inter (T : MarkedIdealWithBoundary.{u}) (hT : T.IsAdmissibleImpl)
    (Z : T.scheme.IdealSheafData)
    (hsmImpl : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.objSpec))
    (y : ↥T.scheme) (hy : y ∈ (↑Z.support : Set ↥T.scheme)) :
    ∃ V : T.scheme.Opens, y ∈ V ∧
      IsIrreducible ((↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme)) := by
  have := hT.charZero
  have := hT.smooth
  have : AlgebraicGeometry.IsNoetherian Z.subscheme := isNoetherian_subscheme_of_smooth T hT Z hsmImpl
  have : TopologicalSpace.NoetherianSpace ↥Z.subscheme := inferInstance
  have hembImpl : Topology.IsClosedEmbedding (⇑(Z.subschemeι).base) :=
    AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding Z.subschemeι
  have hrange : Set.range (⇑(Z.subschemeι).base) = (↑Z.support : Set ↥T.scheme) := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι]
  obtain ⟨y', hy'⟩ : ∃ y' : ↥Z.subscheme, (Z.subschemeι).base y' = y := by
    have h1 : y ∈ Set.range (⇑(Z.subschemeι).base) := by rw [hrange]; exact hy
    exact h1
  have hfin : (irreducibleComponents ↥Z.subscheme).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hC₁ : irreducibleComponent y' ∈ irreducibleComponents ↥Z.subscheme :=
    irreducibleComponent_mem_irreducibleComponents y'
  have hIrreducibleComponentEqMem : y' ∈ irreducibleComponent y' := mem_irreducibleComponent
  have hRclosed : IsClosed
      (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
        C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C) := by
    refine Set.Finite.isClosed_biUnion (hfin.subset (fun C hC => hC.1)) ?_
    intro C hC
    exact hembImpl.isClosedMap _ (isClosed_of_mem_irreducibleComponents C hC.1)
  have hyR : y ∉ (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
      C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C) := by
    intro hmem
    obtain ⟨C, hC, hyCImpl⟩ := Set.mem_iUnion₂.1 hmem
    obtain ⟨c, hcCImpl, hceq⟩ := hyCImpl
    have hcyImpl : c = y' := hembImpl.injective (by rw [hceq, hy'])
    have hdisj := irreducibleComponentsDisjointOfSmooth T.base Z.subscheme (Z.subschemeι ≫ T.objSpec) hsmImpl
      C hC.1 (irreducibleComponent y') hC₁ hC.2
    exact (Set.disjoint_left.mp hdisj (hcyImpl ▸ hcCImpl)) hIrreducibleComponentEqMem
  have hSV : (↑Z.support : Set ↥T.scheme) ∩
        (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
          C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C)ᶜ
      = ((⇑(Z.subschemeι).base) '' (irreducibleComponent y')) ∩
        (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
          C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C)ᶜ := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro a ⟨haS, haR⟩
      rw [← hrange] at haS
      obtain ⟨c, rfl⟩ := haS
      refine ⟨⟨c, ?_, rfl⟩, haR⟩
      by_contra hcc
      have hNeInProof : irreducibleComponent c ≠ irreducibleComponent y' := by
        intro hEqImpl
        exact hcc (hEqImpl ▸ mem_irreducibleComponent)
      exact haR (Set.mem_iUnion₂.2 ⟨irreducibleComponent c,
        ⟨irreducibleComponent_mem_irreducibleComponents c, hNeInProof⟩,
        ⟨c, mem_irreducibleComponent, rfl⟩⟩)
    · rintro a ⟨haimImpl, haR⟩
      refine ⟨?_, haR⟩
      rw [← hrange]
      exact Set.image_subset_range _ _ haimImpl
  have hfinalImpl : IsIrreducible ((↑Z.support : Set ↥T.scheme) ∩
      (⋃ C ∈ {C : Set ↥Z.subscheme | C ∈ irreducibleComponents ↥Z.subscheme ∧
        C ≠ irreducibleComponent y'}, (⇑(Z.subschemeι).base) '' C)ᶜ) := by
    rw [hSV]
    exact isIrreducible_inter_isOpen
      (isIrreducible_irreducibleComponent.image _ hembImpl.continuous.continuousOn)
      hRclosed.isOpen_compl ⟨y, ⟨y', hIrreducibleComponentEqMem, hy'⟩, hyR⟩
  exact ⟨⟨_, hRclosed.isOpen_compl⟩, hyR, hfinalImpl⟩

private theorem isMonomialIn_comap_blowup (hG : PrincipalizationGeometryHypotheses.{u}) (T : MarkedIdealWithBoundary.{u})
    (hT : T.IsAdmissibleImpl) (Z : T.scheme.IdealSheafData)
    (hsmImpl : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.objSpec))
    (hsnc : HasStrictNormalCrossingsWith T.objSpec Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : IsBlowupAlongIdealSheaf π Z)
    (Mon : T.scheme.IdealSheafData) (hMon : IsMonomialIn T.boundary Mon) :
    IsMonomialIn (List.map (strictTransform π Z) T.boundary ++ [idealSheafData π Z])
      (Mon.comap π) := by
  have hExcMem : idealSheafData π Z ∈
      List.map (strictTransform π Z) T.boundary ++ [idealSheafData π Z] := by simp
  have hSTmem : ∀ D₀ ∈ T.boundary, strictTransform π Z D₀ ∈
      List.map (strictTransform π Z) T.boundary ++ [idealSheafData π Z] := by
    intro D₀ hFactorialIdentity
    exact List.mem_append_left _ (List.mem_map.2 ⟨D₀, hFactorialIdentity, rfl⟩)
  have hfac : ∀ D₀ ∈ T.boundary, ∀ x' : ↥X',
      ∃ (U : X'.Opens) (ε : ℕ), x' ∈ U ∧
        (D₀.comap π).comap U.ι =
          (strictTransform π Z D₀).comap U.ι * (idealSheafData π Z).comap U.ι ^ ε := by
    intro D₀ hFactorialIdentity x'
    obtain ⟨U, ε, hxU, _, _, hEqImpl⟩ :=
      hG.monomialInputs.blowup_total_transform T hT Z hsmImpl hsnc X' π hbl D₀ hFactorialIdentity x'
    exact ⟨U, ε, hxU, hEqImpl⟩
  have hmonD : ∀ D₀ ∈ T.boundary,
      IsMonomialIn (List.map (strictTransform π Z) T.boundary ++ [idealSheafData π Z])
        (D₀.comap π) := fun D₀ hFactorialIdentity =>
    isMonomialIn_of_locally_eq_mul_pow _ _ _ _ (hSTmem D₀ hFactorialIdentity) hExcMem (hfac D₀ hFactorialIdentity)
  refine isMonomialIn_of_forall_mem ?_ (hMon.comapImpl π)
  intro D hD
  obtain ⟨D₀, hFactorialIdentity, rfl⟩ := List.mem_map.1 hD
  exact hmonD D₀ hFactorialIdentity

private theorem exists_opens_comap_list_prod_eq_mul_exceptionalIdeal_pow (hG : PrincipalizationGeometryHypotheses.{u}) (T : MarkedIdealWithBoundary.{u})
    (hT : T.IsAdmissibleImpl) (Z : T.scheme.IdealSheafData)
    (hsmImpl : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.objSpec))
    (hsnc : HasStrictNormalCrossingsWith T.objSpec Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : IsBlowupAlongIdealSheaf π Z)
    (x' : ↥X') (z : ↥T.scheme)
    (hz1Impl : ∀ D ∈ T.boundary,
      (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
        (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme)) →
      z ∈ D.support)
    (hz0Impl : ∀ D ∈ T.boundary,
      ¬ (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
        (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme)) →
      z ∉ D.support) :
    ∀ L : List T.scheme.IdealSheafData, (∀ D ∈ L, D ∈ T.boundary) →
      ∃ (U : X'.Opens) (m : U.toScheme.IdealSheafData) (s : ℕ), x' ∈ U ∧
        m ∈ Submonoid.closure ((fun D : X'.IdealSheafData => D.comap U.ι) ''
          {D | D ∈ List.map (strictTransform π Z) T.boundary}) ∧
        ((L.prod).comap π).comap U.ι = m * ((idealSheafData π Z).comap U.ι) ^ s ∧
        orderAt (L.prod) z = (s : ℕ∞) := by
  have := hT.charZero
  have := hT.smooth
  intro L
  induction L with
  | nil =>
      intro _
      refine ⟨⊤, 1, 0, trivial, one_mem _, ?_, ?_⟩
      · rw [List.prod_nil, comap_one, comap_one, pow_zero, mul_one]
      · rw [List.prod_nil, Scheme.IdealSheafData.one_eq_top, orderAt_top]
        simp
  | cons D L ih =>
      intro hallImpl
      have hD : D ∈ T.boundary := hallImpl D List.mem_cons_self
      obtain ⟨U₁, m₁, s₁, hx1, hm1, heq1, hord1⟩ :=
        ih (fun D' hD' => hallImpl D' (List.mem_cons_of_mem _ hD'))
      obtain ⟨U₂, ε, hx2, monInProof_5, hMon_5, heq2⟩ :=
        hG.monomialInputs.blowup_total_transform T hT Z hsmImpl hsnc X' π hbl D hD x'
      have hDeq : (D.comap π).comap (U₁ ⊓ U₂).ι
          = (strictTransform π Z D).comap (U₁ ⊓ U₂).ι
            * ((idealSheafData π Z).comap (U₁ ⊓ U₂).ι) ^ ε := by
        have h : ((D.comap π).comap U₂.ι).comap
              (X'.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂))
            = ((strictTransform π Z D).comap U₂.ι
              * ((idealSheafData π Z).comap U₂.ι) ^ ε).comap
                (X'.homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂)) := by
          rw [heq2]
        simp only [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow,
          comap_homOfLE] at h
        exact h
      have hLeq : ((L.prod).comap π).comap (U₁ ⊓ U₂).ι
          = (m₁.comap (X'.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)))
            * ((idealSheafData π Z).comap (U₁ ⊓ U₂).ι) ^ s₁ := by
        have h : (((L.prod).comap π).comap U₁.ι).comap
              (X'.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁))
            = (m₁ * ((idealSheafData π Z).comap U₁.ι) ^ s₁).comap
                (X'.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁)) := by
          rw [heq1]
        simp only [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow,
          comap_homOfLE] at h
        exact h
      have hordD : orderAt D z = (ε : ℕ∞) := by
        rcases monInProof_5 with h0 | h1
        · have hnotexImpl : ¬ (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
              (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme)
                ⊆ (↑D.support : Set ↥T.scheme)) := by
            intro hex
            have h1Impl : ε = 1 := hMon_5.2 hex
            rw [h0] at h1Impl
            simp at h1Impl
          have hznImpl := hz0Impl D hD hnotexImpl
          rw [h0, (orderAt_eq_zero_iff_not_mem_support D z).2 hznImpl]
          simp
        · have hzmImpl := hz1Impl D hD (hMon_5.1 h1)
          rw [h1, MonomialChart.orderAt_boundary_eq_one T hT D hD z hzmImpl]
          simp
      refine ⟨U₁ ⊓ U₂, (strictTransform π Z D).comap (U₁ ⊓ U₂).ι
        * (m₁.comap (X'.homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁))), ε + s₁, ⟨hx1, hx2⟩, ?_, ?_, ?_⟩
      · refine mul_mem (Submonoid.subset_closure ⟨strictTransform π Z D, ?_, rfl⟩) ?_
        · exact List.mem_map.2 ⟨D, hD, rfl⟩
        · exact comap_homOfLE_mem_closure_comap
            (E := List.map (strictTransform π Z) T.boundary) inf_le_left m₁ hm1
      · rw [List.prod_cons, Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_mul,
          hDeq, hLeq, pow_add, mul_mul_mul_comm]
      · rw [List.prod_cons, orderAt_mul T.base T.objSpec D L.prod z, hordD, hord1,
          Nat.cast_add]

theorem isMonomialIn_of_exceptionalIdeal_pow_mul_eq_comap (hG : PrincipalizationGeometryHypotheses.{u}) (T : MarkedIdealWithBoundary.{u})
    (hT : T.IsAdmissibleImpl) (Z : T.scheme.IdealSheafData)
    (hsmImpl : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.objSpec))
    (hsnc : HasStrictNormalCrossingsWith T.objSpec Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : IsBlowupAlongIdealSheaf π Z)
    (Mon : T.scheme.IdealSheafData) (hMon : IsMonomialIn T.boundary Mon)
    (d : ℕ) (hd : Mon ≤ Z ^ d)
    (C : X'.IdealSheafData) (hC : idealSheafData π Z ^ d * C = Mon.comap π) :
    IsMonomialIn (List.map (strictTransform π Z) T.boundary ++ [idealSheafData π Z]) C := by
  have := hT.charZero
  have := hT.smooth
  have hECImpl : IsLocallyGeneratedByNonZeroDivisor (idealSheafData π Z) := isLocallyGeneratedByNonZeroDivisor_exceptionalIdeal hbl
  have hExcMem : idealSheafData π Z ∈
      List.map (strictTransform π Z) T.boundary ++ [idealSheafData π Z] := by simp
  have hMonComap := isMonomialIn_comap_blowup hG T hT Z hsmImpl hsnc X' π hbl Mon hMon
  have hsubimg : ∀ U : X'.Opens,
      ((fun D : X'.IdealSheafData => D.comap U.ι) ''
          {D | D ∈ List.map (strictTransform π Z) T.boundary})
        ⊆ ((fun D : X'.IdealSheafData => D.comap U.ι) ''
          {D | D ∈ List.map (strictTransform π Z) T.boundary ++ [idealSheafData π Z]}) := by
    intro U
    exact Set.image_mono (fun D hD => List.mem_append_left _ hD)
  rw [isMonomialIn_iff_forall_exists_mem_closure]
  intro x'
  by_cases hSupportMembership_4 : x' ∈ (idealSheafData π Z).support
  · have hyZ : (π.base x') ∈ (↑Z.support : Set ↥T.scheme) := by
      have h0 : (↑(idealSheafData π Z).support : Set ↥X')
          = ⇑π.base ⁻¹' (↑Z.support : Set ↥T.scheme) := by
        rw [comapIdentity_3, support_comap_coe]
      have h1 : x' ∈ (↑(idealSheafData π Z).support : Set ↥X') := hSupportMembership_4
      rw [h0] at h1
      exact h1
    obtain ⟨V₀, hMorphismRestrict, hToRingHom⟩ :=
      exists_opens_isIrreducible_support_inter T hT Z hsmImpl (π.base x') hyZ
    obtain ⟨W, hyWImpl, hWmem⟩ :=
      (isMonomialIn_iff_forall_exists_mem_closure T.boundary Mon).1 hMon (π.base x')
    obtain ⟨L, hLsub, hLeq⟩ := exists_list_prod_eq_of_mem_closure W.ι T.boundary hWmem
    have hWeq : Mon.comap W.ι = (L.prod).comap W.ι := by
      rw [comap_list_prod W.ι L]
      exact hLeq
    have hBaseMemSupport : π.base x' ∈ ((↑Z.support : Set ↥T.scheme) ∩ (↑V₀ : Set ↥T.scheme))
        ∩ (↑W : Set ↥T.scheme) := ⟨⟨hyZ, hMorphismRestrict⟩, hyWImpl⟩
    have hirr : IsIrreducible (((↑Z.support : Set ↥T.scheme) ∩ (↑V₀ : Set ↥T.scheme))
        ∩ (↑W : Set ↥T.scheme)) := isIrreducible_inter_isOpen hToRingHom W.2 ⟨_, hBaseMemSupport⟩
    obtain ⟨η, hη⟩ := exists_closure_singleton_eq_closure T.scheme hirr
    have hSubringBound_2 : η ∈ (↑Z.support : Set ↥T.scheme) := by
      have h1 : closure (((↑Z.support : Set ↥T.scheme) ∩ (↑V₀ : Set ↥T.scheme))
          ∩ (↑W : Set ↥T.scheme)) ⊆ (↑Z.support : Set ↥T.scheme) :=
        closure_minimal (fun a ha => ha.1.1) (Z.support).2
      have h2 : η ∈ closure (((↑Z.support : Set ↥T.scheme) ∩ (↑V₀ : Set ↥T.scheme))
          ∩ (↑W : Set ↥T.scheme)) := by
        rw [← hη]
        exact subset_closure rfl
      exact h1 h2
    have hMemOfIsOpenOfClosureSingletonEq : η ∈ W := mem_of_isOpen_of_closure_singleton_eq hη W.2 ⟨_, hBaseMemSupport, hyWImpl⟩
    have hz1Impl : ∀ D ∈ T.boundary, (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
        (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme)) →
        η ∈ D.support := by
      rintro D hD ⟨V, hyV, hsub⟩
      have hLe_86 : η ∈ V := mem_of_isOpen_of_closure_singleton_eq hη V.2 ⟨_, hBaseMemSupport, hyV⟩
      exact hsub ⟨hSubringBound_2, hLe_86⟩
    have hz0Impl : ∀ D ∈ T.boundary, ¬ (∃ V : T.scheme.Opens, π.base x' ∈ V ∧
        (↑Z.support : Set ↥T.scheme) ∩ (↑V : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme)) →
        η ∉ D.support := by
      intro D _ hnot hmem
      refine hnot ⟨V₀ ⊓ W, ⟨hMorphismRestrict, hyWImpl⟩, ?_⟩
      have hsub := subset_of_closure_singleton_eq_closure hη (D.support).2 hmem
      intro a ha
      have ha1Impl : a ∈ (↑Z.support : Set ↥T.scheme) := ha.1
      have ha2Impl : a ∈ (↑(V₀ ⊓ W) : Set ↥T.scheme) := ha.2
      rw [TopologicalSpace.Opens.coe_inf] at ha2Impl
      exact hsub ⟨⟨ha1Impl, ha2Impl.1⟩, ha2Impl.2⟩
    obtain ⟨U₂, m, s, hx2, hmclo, hUeqImpl, hords⟩ :=
      exists_opens_comap_list_prod_eq_mul_exceptionalIdeal_pow hG T hT Z hsmImpl hsnc X' π hbl x' η hz1Impl hz0Impl L hLsub
    have hMonord : ((d : ℕ) : ℕ∞) ≤ orderAt Mon η := by
      have h1 : η ∈ orderAtLeastLocus Z 1 := (mem_orderAtLeastLocus_one_iff Z η).2 hSubringBound_2
      have h2 : η ∈ orderAtLeastLocus (Z ^ d) (d * 1) := orderAtLeastLocus_subset_orderAtLeastLocus_pow Z d 1 h1
      rw [mul_one] at h2
      have h3 : ((d : ℕ) : ℕ∞) ≤ orderAt (Z ^ d) η := (mem_orderAtLeastLocus_iff _ _ _).1 h2
      exact le_trans h3 (orderAt_le_of_le hd η)
    have hMonLprod : orderAt Mon η = orderAt (L.prod) η := by
      rw [← orderAtIdentity_3 W Mon η hMemOfIsOpenOfClosureSingletonEq, ← orderAtIdentity_3 W (L.prod) η hMemOfIsOpenOfClosureSingletonEq, hWeq]
    have hds : d ≤ s := by
      rw [hMonLprod, hords] at hMonord
      exact_mod_cast hMonord
    refine ⟨U₂ ⊓ π ⁻¹ᵁ W, ⟨hx2, hyWImpl⟩, ?_⟩
    have hkeyImpl : ∀ J : T.scheme.IdealSheafData,
        (J.comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
          = (J.comap W.ι).comap (π.resLE W (U₂ ⊓ π ⁻¹ᵁ W) inf_le_right) := by
      intro J
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        Scheme.Hom.resLE_comp_ι]
    have hMonL : (Mon.comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
        = ((L.prod).comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι := by
      rw [hkeyImpl Mon, hkeyImpl (L.prod), hWeq]
    have hfactImpl : ((L.prod).comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
        = (m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
          * ((idealSheafData π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ s := by
      have h : (((L.prod).comap π).comap U₂.ι).comap
            (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂))
          = (m * ((idealSheafData π Z).comap U₂.ι) ^ s).comap
              (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)) := by
        rw [hUeqImpl]
      simp only [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow,
        comap_homOfLE] at h
      exact h
    have hm' : (m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂))) ∈
        Submonoid.closure ((fun D : X'.IdealSheafData => D.comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ''
          {D | D ∈ List.map (strictTransform π Z) T.boundary}) :=
      comap_homOfLE_mem_closure_comap (E := List.map (strictTransform π Z) T.boundary)
        inf_le_left m hmclo
    have hexpImpl : d + (s - d) = s := Nat.add_sub_cancel' hds
    have hCmul : ((idealSheafData π Z) ^ d).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
          * (C.comap (U₂ ⊓ π ⁻¹ᵁ W).ι)
        = ((idealSheafData π Z) ^ d).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
          * ((m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
            * ((idealSheafData π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ (s - d)) := by
      calc ((idealSheafData π Z) ^ d).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
              * (C.comap (U₂ ⊓ π ⁻¹ᵁ W).ι)
          = (((idealSheafData π Z) ^ d) * C).comap (U₂ ⊓ π ⁻¹ᵁ W).ι := by
            rw [Scheme.IdealSheafData.comap_mul]
        _ = (Mon.comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι := by rw [hC]
        _ = ((L.prod).comap π).comap (U₂ ⊓ π ⁻¹ᵁ W).ι := hMonL
        _ = (m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
              * ((idealSheafData π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ s := hfactImpl
        _ = (m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
              * ((idealSheafData π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ (d + (s - d)) := by
            rw [hexpImpl]
        _ = ((idealSheafData π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ d
              * ((m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
                * ((idealSheafData π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ (s - d)) := by
            rw [pow_add]
            exact mul_left_comm _ _ _
        _ = ((idealSheafData π Z) ^ d).comap (U₂ ⊓ π ⁻¹ᵁ W).ι
              * ((m.comap (X'.homOfLE (inf_le_left : U₂ ⊓ π ⁻¹ᵁ W ≤ U₂)))
                * ((idealSheafData π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ^ (s - d)) := by
            rw [Scheme.IdealSheafData.comap_pow]
    have hCeq := (hECImpl.pow d).jIdentity_13 (U₂ ⊓ π ⁻¹ᵁ W) hCmul
    rw [hCeq]
    have hEmem : (idealSheafData π Z).comap (U₂ ⊓ π ⁻¹ᵁ W).ι ∈
        ((fun D : X'.IdealSheafData => D.comap (U₂ ⊓ π ⁻¹ᵁ W).ι) ''
          {D | D ∈ List.map (strictTransform π Z) T.boundary ++ [idealSheafData π Z]}) :=
      ⟨idealSheafData π Z, hExcMem, rfl⟩
    refine mul_mem (Submonoid.closure_mono (hsubimg (U₂ ⊓ π ⁻¹ᵁ W)) hm') ?_
    exact pow_mem (Submonoid.subset_closure hEmem) (s - d)
  · obtain ⟨U₀, hx0, hmem0⟩ :=
      (isMonomialIn_iff_forall_exists_mem_closure _ _).1 hMonComap x'
    have hSupportIdentity_20 : x' ∈ (idealSheafData π Z).support.compl :=
      (mem_closeds_compl_iff _ _).2 hSupportMembership_4
    refine ⟨U₀ ⊓ (idealSheafData π Z).support.compl, ⟨hx0, hSupportIdentity_20⟩, ?_⟩
    have hE1 : (idealSheafData π Z).comap (U₀ ⊓ (idealSheafData π Z).support.compl).ι = 1 := by
      refine comap_eq_one_of_forall_notMem_support _ _ ?_
      intro x hx
      exact (mem_closeds_compl_iff _ _).1 hx.2
    have hCUImpl : C.comap (U₀ ⊓ (idealSheafData π Z).support.compl).ι
        = (Mon.comap π).comap (U₀ ⊓ (idealSheafData π Z).support.compl).ι := by
      calc C.comap (U₀ ⊓ (idealSheafData π Z).support.compl).ι
          = (1 : (U₀ ⊓ (idealSheafData π Z).support.compl).toScheme.IdealSheafData) ^ d
              * C.comap (U₀ ⊓ (idealSheafData π Z).support.compl).ι := by
            rw [one_pow, one_mul]
        _ = ((idealSheafData π Z).comap (U₀ ⊓ (idealSheafData π Z).support.compl).ι) ^ d
              * C.comap (U₀ ⊓ (idealSheafData π Z).support.compl).ι := by rw [hE1]
        _ = (((idealSheafData π Z) ^ d) * C).comap
              (U₀ ⊓ (idealSheafData π Z).support.compl).ι := by
            rw [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow]
        _ = (Mon.comap π).comap (U₀ ⊓ (idealSheafData π Z).support.compl).ι := by rw [hC]
    rw [hCUImpl]
    have hfin := comap_homOfLE_mem_closure_comap
      (E := List.map (strictTransform π Z) T.boundary ++ [idealSheafData π Z])
      (inf_le_left : U₀ ⊓ (idealSheafData π Z).support.compl ≤ U₀) _ hmem0
    rwa [comap_homOfLE] at hfin

theorem isMonomialSplitting_of_isBlowupAlongIdealSheaf (hG : PrincipalizationGeometryHypotheses.{u}) (T : MarkedIdealWithBoundary.{u})
    (hT : T.IsAdmissibleImpl) (Z : T.scheme.IdealSheafData)
    (hsmImpl : AlgebraicGeometry.Smooth (Z.subschemeι ≫ T.objSpec))
    (hsnc : HasStrictNormalCrossingsWith T.objSpec Z T.boundary)
    (X' : Scheme.{u}) (π : X' ⟶ T.scheme) (hbl : IsBlowupAlongIdealSheaf π Z)
    (Bd Mon AdImpl : T.scheme.IdealSheafData) (m sdegImpl : ℕ)
    (hsplit : IsMonomialSplitting T.boundary Bd Mon AdImpl)
    (disjointSupport : (↑Z.support : Set ↥T.scheme) ⊆ orderAtLeastLocus Bd m)
    (hordA : ∀ x ∈ Z.support, orderAt AdImpl x = (sdegImpl : ℕ∞))
    (B' : X'.IdealSheafData) (hB' : idealSheafData π Z ^ m * B' = Bd.comap π)
    (A' : X'.IdealSheafData) (hA' : idealSheafData π Z ^ sdegImpl * A' = AdImpl.comap π)
    (C : X'.IdealSheafData)
    (hC : idealSheafData π Z ^ m * C = Mon.comap π * idealSheafData π Z ^ sdegImpl) :
    IsMonomialSplitting
      (List.map (strictTransform π Z) T.boundary ++ [idealSheafData π Z]) B' C A' := by
  have := hT.charZero
  have := hT.smooth
  have hECImpl : IsLocallyGeneratedByNonZeroDivisor (idealSheafData π Z) := isLocallyGeneratedByNonZeroDivisor_exceptionalIdeal hbl
  have hExcMem : idealSheafData π Z ∈
      List.map (strictTransform π Z) T.boundary ++ [idealSheafData π Z] := by
    simp
  have hSTmem : ∀ D₀ ∈ T.boundary, strictTransform π Z D₀ ∈
      List.map (strictTransform π Z) T.boundary ++ [idealSheafData π Z] := by
    intro D₀ hFactorialIdentity
    exact List.mem_append_left _ (List.mem_map.2 ⟨D₀, hFactorialIdentity, rfl⟩)
  have hfac : ∀ D₀ ∈ T.boundary, ∀ x' : ↥X',
      ∃ (U : X'.Opens) (ε : ℕ), x' ∈ U ∧
        (D₀.comap π).comap U.ι =
          (strictTransform π Z D₀).comap U.ι * (idealSheafData π Z).comap U.ι ^ ε := by
    intro D₀ hFactorialIdentity x'
    obtain ⟨U, ε, hxU, _, _, hEqImpl⟩ :=
      hG.monomialInputs.blowup_total_transform T hT Z hsmImpl hsnc X' π hbl D₀ hFactorialIdentity x'
    exact ⟨U, ε, hxU, hEqImpl⟩
  have hmonD : ∀ D₀ ∈ T.boundary,
      IsMonomialIn (List.map (strictTransform π Z) T.boundary ++ [idealSheafData π Z])
        (D₀.comap π) := by
    intro D₀ hFactorialIdentity
    exact isMonomialIn_of_locally_eq_mul_pow _ _ _ _ (hSTmem D₀ hFactorialIdentity) hExcMem (hfac D₀ hFactorialIdentity)
  have hmonMon : IsMonomialIn (List.map (strictTransform π Z) T.boundary ++ [idealSheafData π Z])
      (Mon.comap π) := by
    refine isMonomialIn_of_forall_mem ?_ (hsplit.monomial.comapImpl π)
    intro D hD
    obtain ⟨D₀, hFactorialIdentity, rfl⟩ := List.mem_map.1 hD
    exact hmonD D₀ hFactorialIdentity
  have key : idealSheafData π Z ^ m * B' = idealSheafData π Z ^ m * (C * A') := by
    rw [← mul_assoc (idealSheafData π Z ^ m) C A', hC, hB', hsplit.eq_mul,
      Scheme.IdealSheafData.comap_mul,
      mul_assoc (Mon.comap π) (idealSheafData π Z ^ sdegImpl) A', hA']
  refine ⟨(hECImpl.pow m).eq_of_mul_eq_mul key, ?_, ?_, ?_⟩
  · intro x hx
    have hx1 : x ∈ (↑(idealSheafData π Z ^ m * C).support : Set ↥X') :=
      support_subset_support_mul_right _ C hx
    rw [hC] at hx1
    rcases support_mul_subsetImpl _ _ hx1 with h1 | h2
    · rw [support_comap_coe] at h1
      obtain ⟨D₀, hFactorialIdentity, hxD⟩ := Set.mem_iUnion₂.1 (hsplit.monomial_support h1)
      have hx' : x ∈ (↑((D₀.comap π)).support : Set ↥X') := by
        rw [support_comap_coe]
        exact hxD
      rcases support_subset_union_of_locally_eq_mul_pow _ _ _ (hfac D₀ hFactorialIdentity) hx' with h3 | h4
      · exact Set.mem_iUnion₂.2 ⟨_, hSTmem D₀ hFactorialIdentity, h3⟩
      · exact Set.mem_iUnion₂.2 ⟨_, hExcMem, h4⟩
    · exact Set.mem_iUnion₂.2 ⟨_, hExcMem, support_pow_subset _ _ h2⟩
  · rcases Nat.lt_or_ge sdegImpl m with hms | hms
    · have hsub : (↑Z.support : Set ↥T.scheme) ⊆ orderAtLeastLocus Mon (m - sdegImpl) := by
        intro x hx
        refine (mem_orderAtLeastLocus_iff Mon (m - sdegImpl) x).2 ?_
        have h1 : (m : ℕ∞) ≤ orderAt Bd x := (mem_orderAtLeastLocus_iff Bd m x).1 (disjointSupport hx)
        rw [hsplit.orderAt_eq_add T.objSpec x, hordA x hx] at h1
        exact cast_sub_le_of_cast_le_add h1
      have hle : Mon ≤ Z ^ (m - sdegImpl) :=
        le_pow_of_hasStrictNormalCrossingsWith T.objSpec Z Mon T.boundary hsnc (m - sdegImpl) hsub
      have submoduleMatrix_8 : idealSheafData π Z ^ (m - sdegImpl) * C = Mon.comap π := by
        refine (hECImpl.pow sdegImpl).eq_of_mul_eq_mul ?_
        rw [← mul_assoc (idealSheafData π Z ^ sdegImpl) (idealSheafData π Z ^ (m - sdegImpl)) C,
          ← pow_add, Nat.add_sub_cancel' hms.le, hC,
          mul_comm (Mon.comap π) (idealSheafData π Z ^ sdegImpl)]
      exact isMonomialIn_of_exceptionalIdeal_pow_mul_eq_comap hG T hT Z hsmImpl hsnc X' π hbl Mon
        hsplit.monomial (m - sdegImpl) hle C submoduleMatrix_8
    · have hC3 : C = Mon.comap π * idealSheafData π Z ^ (sdegImpl - m) := by
        refine (hECImpl.pow m).eq_of_mul_eq_mul ?_
        rw [hC,
          ← mul_assoc (idealSheafData π Z ^ m) (Mon.comap π)
            (idealSheafData π Z ^ (sdegImpl - m)),
          mul_comm (idealSheafData π Z ^ m) (Mon.comap π),
          mul_assoc (Mon.comap π) (idealSheafData π Z ^ m)
            (idealSheafData π Z ^ (sdegImpl - m)),
          ← pow_add, Nat.add_sub_cancel' hms]
      rw [hC3]
      exact isMonomialIn_mul _ hmonMon (isMonomialIn_pow _ (isMonomialIn_of_mem hExcMem) _)
  · rintro D hD CsImpl hCirr hCD hCmax hCA
    rcases List.mem_append.1 hD with hD' | hD'
    · obtain ⟨D₀, hFactorialIdentity, rfl⟩ := List.mem_map.1 hD'
      obtain ⟨η', C0, hCeq, _, hC0comp, _, hC0eq⟩ :=
        hG.strictTransform_components T hT Z hsmImpl hsnc X' π hbl D₀ hFactorialIdentity CsImpl
          (isIrreducibleComponentOf_of_maximal hCirr hCD hCmax)
      obtain ⟨hc1, hc2Impl, hc3⟩ := isIrreducible_subset_maximal_of_isIrreducibleComponentOf hC0comp
      have hIsIrreducibleEqGenericPointMem : η' ∈ CsImpl := by
        rw [hCeq]
        exact subset_closure (Set.mem_singleton η')
      have h2 : η' ∈ (↑(AdImpl.comap π).support : Set ↥X') := by
        rw [← hA']
        exact support_subset_support_mul_right _ _ (hCA hIsIrreducibleEqGenericPointMem)
      rw [support_comap_coe] at h2
      have hsub0 : C0 ⊆ (↑AdImpl.support : Set ↥T.scheme) := by
        rw [hC0eq]
        exact closure_minimal (Set.singleton_subset_iff.2 h2) AdImpl.support.2
      exact hsplit.transversalImpl D₀ hFactorialIdentity C0 hc1 hc2Impl hc3 hsub0
    · rw [List.mem_singleton] at hD'
      subst hD'
      exact hG.exceptional_components_not_subset T hT Z hsmImpl hsnc X' π hbl AdImpl sdegImpl hordA A' hA'
        CsImpl (isIrreducibleComponentOf_of_maximal hCirr hCD hCmax) hCA

end monInProof_9

end FunctorialResolution

end
