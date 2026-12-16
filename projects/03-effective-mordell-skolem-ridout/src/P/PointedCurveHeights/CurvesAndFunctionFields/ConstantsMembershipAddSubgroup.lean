import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace constantsMembershipAddSubgroup

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

variable {X : Scheme.{0}} [IsIntegral X]

lemma genericPointMemU {V : X.Opens} {x : X} (hx : x ∈ V) : genericPoint X ∈ V :=
  ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr ⟨x, trivial, hx⟩

lemma algebraMapEqPresheaf {V : X.Opens} {x : X} (hx : x ∈ V) (hη : genericPoint X ∈ V)
    (a : Γ(X, V)) : algebraMap (X.presheaf.stalk x) X.functionField (X.presheaf.germ V x hx a) =
      X.presheaf.germ V _ hη a := by
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  exact Scheme.algebraMap_germ_eq_germToFunctionField X hx a

lemma filterIff_9 {V : X.Opens} (hη : genericPoint X ∈ V) (y : PrimeSpectrum Γ(X, V))
    (s : Γ(X, V)) (hs : s ∉ y.asIdeal) : X.presheaf.germ V _ hη s ≠ 0 := by
  intro h0
  apply hs
  have : s = 0 := germ_injective_of_isIntegral X _ hη (by rw [h0, map_zero])
  rw [this]
  exact y.asIdeal.zero_mem

omit [IsIntegral X] in
lemma fromSpecMemU {V : X.Opens} (hV : IsAffineOpen V) (y : PrimeSpectrum Γ(X, V)) :
    hV.fromSpec y ∈ V := by
  show _ ∈ (V : Set X)
  rw [← hV.range_fromSpec]
  exact ⟨y, rfl⟩

lemma localRingIffAsIdeal {V : X.Opens} (hV : IsAffineOpen V) (hη : genericPoint X ∈ V)
    (y : PrimeSpectrum Γ(X, V)) (hy : hV.fromSpec y ∈ V) (g : X.functionField) :
    g ∈ localRing (hV.fromSpec y) ↔ ∃ a s : Γ(X, V), s ∉ y.asIdeal ∧
      g = X.presheaf.germ V _ hη a * (X.presheaf.germ V _ hη s)⁻¹ := by
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨hV.fromSpec y, hy⟩ : V)
  have : IsLocalization y.asIdeal.primeCompl (X.presheaf.stalk (hV.fromSpec y)) :=
    hV.isLocalization_stalk' y hy
  have key : ∀ a : Γ(X, V), algebraMap (X.presheaf.stalk (hV.fromSpec y)) X.functionField
      (algebraMap Γ(X, V) _ a) = X.presheaf.germ V _ hη a := fun a => algebraMapEqPresheaf hy hη a
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective y.asIdeal.primeCompl z
    refine ⟨a, s, s.2, ?_⟩
    rw [eq_mul_inv_iff_mul_eq₀ (filterIff_9 hη y s s.2), ← key, ← key, ← map_mul,
      IsLocalization.mk'_spec]
  · rintro ⟨a, s, hs, rfl⟩
    refine ⟨IsLocalization.mk' _ a (⟨s, hs⟩ : y.asIdeal.primeCompl), ?_⟩
    rw [eq_mul_inv_iff_mul_eq₀ (filterIff_9 hη y s hs), ← key, ← key, ← map_mul,
      IsLocalization.mk'_spec]

lemma presheafEqF {V : X.Opens} (hV : IsAffineOpen V) (hη : genericPoint X ∈ V)
    (f : X.functionField) (hf : ∀ x ∈ V, f ∈ localRing x) :
    ∃ a : Γ(X, V), X.presheaf.germ V _ hη a = f := by
  have : Nonempty V := ⟨⟨_, hη⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen X V hV
  have hbot := PrimeSpectrum.iInf_localization_eq_bot Γ(X, V) X.functionField
  have : f ∈ (⊥ : Subalgebra Γ(X, V) X.functionField) := by
    rw [← hbot, Algebra.mem_iInf]
    intro y
    obtain ⟨a, s, hs, rfl⟩ := (localRingIffAsIdeal hV hη y (fromSpecMemU hV y) f).1
      (hf _ (fromSpecMemU hV y))
    exact ⟨a, s, hs, rfl⟩
  obtain ⟨a, ha⟩ := Algebra.mem_bot.1 this
  exact ⟨a, ha⟩

lemma linearIndependentIdentity {U : X.Opens} (hη : genericPoint X ∈ U) (f : X.functionField)
    (hf : ∀ x ∈ U, f ∈ localRing x) : f ∈ specialisesLeLogHeight U := by
  have hV : ∀ x : U, ∃ V : X.Opens, IsAffineOpen V ∧ x.1 ∈ V ∧ V ≤ U := by
    intro x
    obtain ⟨_, ⟨A, hA, rfl⟩, hxA, hAU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open x.2 U.isOpen
    exact ⟨A, hA, hxA, hAU⟩
  choose V hVa hxV hVU using hV
  have hLe_86 : ∀ x, genericPoint X ∈ V x := fun x => genericPointMemU (hxV x)
  have ha : ∀ x, ∃ a : Γ(X, V x), X.presheaf.germ (V x) _ (hLe_86 x) a = f := fun x =>
    presheafEqF (hVa x) (hLe_86 x) f (fun z hz => hf z (hVU x hz))
  choose a ha using ha
  have hcover : U ≤ iSup V := fun y hy => Opens.mem_iSup.2 ⟨⟨y, hy⟩, hxV _⟩
  have compat : TopCat.Presheaf.IsCompatible X.sheaf.1 V a := by
    intro i j
    have hij : genericPoint X ∈ V i ⊓ V j := Opens.mem_inf.2 ⟨hLe_86 i, hLe_86 j⟩
    apply germ_injective_of_isIntegral X (genericPoint X) hij
    exact ((X.presheaf.germ_res_apply _ _ hij (a i)).trans (ha i)).trans
      ((X.presheaf.germ_res_apply _ _ hij (a j)).trans (ha j)).symm
  obtain ⟨s, hs, -⟩ := X.sheaf.existsUnique_gluing' V U (fun x => homOfLE (hVU x)) hcover a
    compat
  let x₀ : U := ⟨_, hη⟩
  refine ⟨hη, s, ?_⟩
  exact (X.presheaf.germ_res_apply (homOfLE (hVU x₀)) _ (hLe_86 x₀) s).symm.trans
    ((congrArg (fun z => X.presheaf.germ (V x₀) _ (hLe_86 x₀) z) (hs x₀)).trans (ha x₀))

lemma addSubgroupInProof_8 {U : X.Opens} (hU : IsAffineOpen U) (hη : genericPoint X ∈ U) (x : X)
    (hx : x ∈ U) (f : X.functionField) (hf : f ∈ localRing x) :
    ∃ s ∈ specialisesLeLogHeight U, s ≠ 0 ∧ s⁻¹ ∈ localRing x ∧ s * f ∈ specialisesLeLogHeight U := by
  have hp : hU.fromSpec (hU.primeIdealOf ⟨x, hx⟩) = x := hU.fromSpec_primeIdealOf ⟨x, hx⟩
  rw [← hp] at hf
  obtain ⟨a, s, hs, rfl⟩ := (localRingIffAsIdeal hU hη _ (fromSpecMemU hU _) f).1 hf
  have hs0 := filterIff_9 hη _ s hs
  refine ⟨X.presheaf.germ U _ hη s, ⟨hη, s, rfl⟩, hs0, ?_, ?_⟩
  · rw [← hp]
    exact (localRingIffAsIdeal hU hη _ (fromSpecMemU hU _) _).2 ⟨1, s, hs, by rw [map_one, one_mul]⟩
  · refine ⟨hη, a, ?_⟩
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ hs0, mul_one]

lemma existsDominatesLocalRing {U : X.Opens} (hU : IsAffineOpen U) (hη : genericPoint X ∈ U)
    (W : ValuationSubring X.functionField) (hW : specialisesLeLogHeight U ⊆ W) :
    ∃ x ∈ U, DominatesImpl W (localRing x : Set X.functionField) := by
  let φ : Γ(X, U) →+* W :=
    (X.presheaf.germ U _ hη).hom.codRestrict W (fun a => hW ⟨hη, a, rfl⟩)
  let y : PrimeSpectrum Γ(X, U) := ⟨(IsLocalRing.maximalIdeal W).comap φ, inferInstance⟩
  have hvImpl : ∀ a : Γ(X, U), a ∈ y.asIdeal ↔ W.valuation (X.presheaf.germ U _ hη a) < 1 :=
    fun a => W.valuation_lt_one_iff (φ a)
  have hle : ∀ a : Γ(X, U), W.valuation (X.presheaf.germ U _ hη a) ≤ 1 :=
    fun a => (W.valuation_le_one_iff _).2 (hW ⟨hη, a, rfl⟩)
  have hv1 : ∀ s : Γ(X, U), s ∉ y.asIdeal → W.valuation (X.presheaf.germ U _ hη s) = 1 :=
    fun s hs => le_antisymm (hle s) (not_lt.1 (fun h => hs ((hvImpl s).2 h)))
  refine ⟨hU.fromSpec y, fromSpecMemU hU y, ?_, ?_⟩
  · intro g hg
    obtain ⟨a, s, hs, rfl⟩ := (localRingIffAsIdeal hU hη y (fromSpecMemU hU y) g).1 hg
    show _ ∈ W
    rw [← W.valuation_le_one_iff, map_mul, map_inv₀, hv1 s hs, inv_one, mul_one]
    exact hle a
  · intro g hg h1
    obtain ⟨a, s, hs, rfl⟩ := (localRingIffAsIdeal hU hη y (fromSpecMemU hU y) g).1 hg
    rw [map_mul, map_inv₀, hv1 s hs, inv_one, mul_one] at h1
    refine (localRingIffAsIdeal hU hη y (fromSpecMemU hU y) _).2 ⟨s, a, fun ha => ?_, ?_⟩
    · exact absurd h1 ((hvImpl a).1 ha).ne
    · rw [mul_inv, inv_inv, mul_comm]

lemma constantsMembership {R : Type} [CommRing R] (t : X ⟶ Spec (.of R)) {U : X.Opens}
    (hη : genericPoint X ∈ U) (a : R) : constants t a ∈ specialisesLeLogHeight U :=
  ⟨hη, X.presheaf.map (homOfLE le_top : U ⟶ ⊤).op (t.appTop ((Scheme.ΓSpecIso (.of R)).inv a)),
    (X.presheaf.germ_res_apply (homOfLE le_top : U ⟶ ⊤) _ hη _).trans rfl⟩

end constantsMembershipAddSubgroup

theorem constantsMembershipAddSubgroup : PrimeSubfieldCondition_3 := by
  intro R _ X _ t U hη
  refine ⟨constantsMembershipAddSubgroup.constantsMembership t hη, fun f => ⟨?_, constantsMembershipAddSubgroup.linearIndependentIdentity hη f⟩,
    fun hU => ⟨fun x hx f hf => constantsMembershipAddSubgroup.addSubgroupInProof_8 hU hη x hx f hf,
      fun W hW => constantsMembershipAddSubgroup.existsDominatesLocalRing hU hη W hW⟩⟩
  rintro ⟨h, a, rfl⟩ x hx
  exact ⟨X.presheaf.germ U x hx a, constantsMembershipAddSubgroup.algebraMapEqPresheaf hx h a⟩

end Arithmetic.SmoothCurve
