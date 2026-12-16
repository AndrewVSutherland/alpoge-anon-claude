import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace SmoothCurveFieldCondition

open CategoryTheory AlgebraicGeometry Topology IntermediateField

variable {F : Type} [Field F] (C : SmoothCurve F)

lemma chartImpl (liminfInProof : AevalToRingHomCondition_2) (hCNImpl : IsDomainIsIntegrallyClosedCondition_3) (hECImpl : EtaleChart) (x : C.X) :
    ∃ (U : C.X.Opens) (B : Subalgebra F C.field) (z : C.field), x ∈ U ∧
      (B : Set C.field) = specialisesLeLogHeight U ∧ IsDedekindDomain B ∧ IsFractionRing B C.field ∧
      Transcendental F z ∧ FiniteDimensional F⟮z⟯ C.field := by
  obtain ⟨U, B, z, hx, -, hB, hc⟩ :=
    hECImpl F C.field C.X C.hom (RingEquiv.refl _) (fun _ => rfl) x
  have hFieldIdentity_5 := hCNImpl F C.field B z hc
  obtain ⟨hfr, hz, het⟩ := hc
  have hFrMembership : IsFractionRing B.val.range C.field := by rw [Subalgebra.range_val]; exact hfr
  obtain ⟨haff, hsep, hfin, -⟩ := liminfInProof F B C.field ⟨z, hz⟩ B.val het hFieldIdentity_5.2.2.2 hFrMembership
  have hopenInProof := haff.isDedekindDomainInProof
  rw [Subalgebra.range_val] at hopenInProof
  refine ⟨U, B, z, hx, ?_, hopenInProof, hfr, hsep.1, hfin⟩
  rw [hB]
  ext f
  simp

lemma localRingInclusion_3 {x y : C.X} (h : x ⤳ y) : localRing y ≤ localRing x := by
  rintro f ⟨a, rfl⟩
  refine ⟨(C.X.presheaf.stalkSpecializes h).hom a, ?_⟩
  simp only [RingHom.algebraMap_toAlgebra]
  rw [← CommRingCat.comp_apply, TopCat.Presheaf.stalkSpecializes_comp]

lemma localRingEqTop : localRing (genericPoint C.X) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  refine ⟨f, ?_⟩
  simp only [RingHom.algebraMap_toAlgebra, TopCat.Presheaf.stalkSpecializes_refl]
  rfl

lemma toSubringLocalRing (hO : SubringIsDedekindDomainCondition) (liminfInProof : AevalToRingHomCondition_2) (hCNImpl : IsDomainIsIntegrallyClosedCondition_3) (hS : PrimeSubfieldCondition_3)
    (hECImpl : EtaleChart) (x : C.X) (W : ValuationSubring C.field) (hW : DominatesImpl W (localRing x)) :
    W.toSubring = localRing x ∧ (W ≠ ⊤ → IsCoatom W) := by
  obtain ⟨U, B, z, hx, hB, hopenInProof, hfr, -, -⟩ := chartImpl C liminfInProof hCNImpl hECImpl x
  have hgen : genericPoint C.X ∈ U :=
    ((genericPoint_spec C.X).mem_open_set_iff U.isOpen).mpr ⟨x, trivial, hx⟩
  have hordle : ∀ f ∈ B, f ∈ localRing x := fun f hf =>
    ((hS F C.X C.hom U hgen).2.1 f).1 (hB ▸ hf) x hx
  have hIsDedekindDomainIdentity_2 : IsDedekindDomain B.toSubring := hopenInProof
  have hFrMembership : IsFractionRing B.toSubring C.field := hfr
  have hBMemW : ((B.toSubring : Subring C.field) : Set C.field) ⊆ W := fun f hf => hW.1 (hordle f hf)
  obtain ⟨hunit, hHunitField⟩ := (hO C.field B.toSubring hIsDedekindDomainIdentity_2 hFrMembership).2.2 W hBMemW
  refine ⟨?_, fun hNeInProof => (hHunitField hNeInProof).2⟩
  ext f
  constructor
  · intro hf
    obtain ⟨s, hs, hvImpl, hsfImpl⟩ := hunit f hf
    have hs0 : s ≠ 0 := by rintro rfl; simp at hvImpl
    have hinv : s⁻¹ ∈ localRing x := hW.2 s (hordle s hs) hvImpl
    have : f = s⁻¹ * (s * f) := by field_simp
    rw [this]
    exact (localRing x).mul_mem hinv (hordle _ hsfImpl)
  · intro hf
    exact hW.1 hf

lemma cardEqNull (hS : PrimeSubfieldCondition_3) (x : C.X) :
    ∃ W : ValuationSubring C.field, DominatesImpl W (localRing x) ∧ Over F W := by
  obtain ⟨W, hle, hloc⟩ :=
    (LocalSubring.range (algebraMap (C.X.presheaf.stalk x) C.field)).exists_le_valuationSubring
  have hdom : DominatesImpl W (localRing x) := by
    refine ⟨fun f hf => hle hf, fun f hf hvImpl => ?_⟩
    have hu : IsUnit (Subring.inclusion hle ⟨f, hf⟩) :=
      (ValuationSubring.valuation_eq_one_iff W _).mpr hvImpl
    obtain ⟨b, hb⟩ := (hloc.map_nonunit _ hu).exists_right_inv
    have hb' : f * (b : C.field) = 1 := congrArg Subtype.val hb
    rw [← eq_inv_of_mul_eq_one_right hb']
    exact b.2
  refine ⟨W, hdom, fun c => hdom.1 ?_⟩
  have h1 := (hS F C.X C.hom ⊤ trivial).1 c
  exact ((hS F C.X C.hom ⊤ trivial).2.1 _).1 h1 x trivial

end SmoothCurveFieldCondition

theorem chartGenericPoint : EtaleChartBirationalCondition_2 := by
  intro hO liminfInProof hCNImpl hCe hS hECImpl F _ C
  refine ⟨?_, ?_⟩
  · obtain ⟨-, -, z, -, -, -, -, hz, hfin⟩ :=
      SmoothCurveFieldCondition.chartImpl C liminfInProof hCNImpl hECImpl (genericPoint C.X)
    exact ⟨z, hz, hfin⟩
  choose hoverInProof_2 hWx hoverImpl using SmoothCurveFieldCondition.cardEqNull C hS
  have heq : ∀ x, (hoverInProof_2 x).toSubring = localRing x := fun x =>
    (SmoothCurveFieldCondition.toSubringLocalRing C hO liminfInProof hCNImpl hS hECImpl x (hoverInProof_2 x) (hWx x)).1
  let g : C.X → {W : ValuationSubring C.field // Over F W} := fun x => ⟨hoverInProof_2 x, hoverImpl x⟩
  have hinj : Function.Injective g := by
    intro x y hxy
    have hSubtypeIdentity_14 : hoverInProof_2 x = hoverInProof_2 y := congrArg Subtype.val hxy
    refine (hCe F C.X C.hom (hoverInProof_2 x) (hoverImpl x)).unique (hWx x) ?_
    rw [hSubtypeIdentity_14]
    exact hWx y
  have hsurj : Function.Surjective g := by
    rintro ⟨W, hW⟩
    obtain ⟨x, hx, -⟩ := hCe F C.X C.hom W hW
    refine ⟨x, Subtype.ext (ValuationSubring.toSubring_injective ?_)⟩
    rw [heq, (SmoothCurveFieldCondition.toSubringLocalRing C hO liminfInProof hCNImpl hS hECImpl x W hx).1]
  refine ⟨Equiv.ofBijective g ⟨hinj, hsurj⟩, fun x => ⟨heq x, fun hNeInProof => ?_⟩⟩
  change hoverInProof_2 x ≠ ⊤ at hNeInProof
  refine ⟨?_, ?_⟩
  · rw [← closure_subset_iff_isClosed]
    intro y hy
    rw [← specializes_iff_mem_closure] at hy
    have hle : hoverInProof_2 y ≤ hoverInProof_2 x := by
      intro f hf
      have hf' : f ∈ localRing y := by rw [← heq]; exact hf
      have := SmoothCurveFieldCondition.localRingInclusion_3 C hy hf'
      rw [← heq] at this
      exact this
    have hcyImpl : hoverInProof_2 y ≠ ⊤ := fun h => hNeInProof (top_le_iff.mp (h ▸ hle))
    have isCoatomInProof_2 := (SmoothCurveFieldCondition.toSubringLocalRing C hO liminfInProof hCNImpl hS hECImpl y (hoverInProof_2 y) (hWx y)).2 hcyImpl
    have : hoverInProof_2 y = hoverInProof_2 x := by
      rcases hle.lt_or_eq with hlt | h
      · exact absurd (isCoatomInProof_2.2 _ hlt) hNeInProof
      · exact h
    exact hinj (Subtype.ext this)
  · rintro rfl
    apply hNeInProof
    apply ValuationSubring.toSubring_injective
    rw [heq, SmoothCurveFieldCondition.localRingEqTop]
    rfl

end Arithmetic.SmoothCurve
