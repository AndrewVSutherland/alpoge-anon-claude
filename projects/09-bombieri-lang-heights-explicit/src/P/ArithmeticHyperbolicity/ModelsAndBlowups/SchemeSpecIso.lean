import P.ArithmeticHyperbolicity.ModelsAndBlowups.HyperbolicFiniteCondition

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Arithmetic.Hyperbolic.IsOpenImmersionIdealSheafDataTheory

theorem nonZeroDivisorsEqIdeal {X : Scheme.{0}} {I : X.IdealSheafData}
    (hI : FunctorialResolution.IsLocallyGeneratedByNonZeroDivisor I) {x : X} {O : X.Opens} (hx : x ∈ O) :
    ∃ (W : X.affineOpens) (f : Γ(X, W)), x ∈ W.1 ∧ W.1 ≤ O ∧ f ∈ nonZeroDivisors Γ(X, W) ∧
      I.ideal W = Ideal.span {f} := by
  obtain ⟨U, f, hxU, hf, hIspan⟩ := hI x
  obtain ⟨r, hIsIntegralEqPolynomial, hxr⟩ := U.2.exists_basicOpen_le (V := O) ⟨x, hx⟩ hxU
  refine ⟨X.affineBasicOpen r, X.presheaf.map (homOfLE (X.basicOpen_le r)).op f, hxr, hIsIntegralEqPolynomial,
    ?_, ?_⟩
  · have := U.2.isLocalization_basicOpen r
    exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers r) Γ(X, X.basicOpen r) hf
  · rw [← I.map_ideal_basicOpen U r, hIspan, Ideal.map_span, Set.image_singleton]
    rfl

theorem isLocallyGeneratedByNonZeroDivisor_3 {T : Scheme.{0}} [IsAffine T] (I : T.IdealSheafData)
    (f : Γ(T, ⊤)) (hf : f ∈ nonZeroDivisors Γ(T, ⊤))
    (h : I.ideal ⟨⊤, isAffineOpen_top T⟩ = Ideal.span {f}) : FunctorialResolution.IsLocallyGeneratedByNonZeroDivisor I := by
  exact fun _ => ⟨⟨⊤, isAffineOpen_top T⟩, f, trivial, hf, h⟩

theorem uniqueEq {X X' W : Scheme.{0}} {π : X' ⟶ X} {J : X.IdealSheafData}
    (hπ : FunctorialResolution.IsBlowupAlongIdealSheaf π J) {g : W ⟶ X} (hg : FunctorialResolution.IsLocallyGeneratedByNonZeroDivisor (J.comap g))
    {h₁ h₂ : W ⟶ X'} (e₁ : h₁ ≫ π = g) (e₂ : h₂ ≫ π = g) : h₁ = h₂ :=
  (hπ.2 W g hg).unique e₁ e₂

def schemeSpecIso_3 {T : Scheme.{0}} {R : CommRingCat.{0}} (h : T ⟶ Spec R) : R ⟶ Γ(T, ⊤) :=
  (Scheme.ΓSpecIso R).inv ≫ h.appTop

theorem unfoldExtToSpecEq {T : Scheme.{0}} {R : CommRingCat.{0}} {h₁ h₂ : T ⟶ Spec R}
    (h : schemeSpecIso_3 h₁ = schemeSpecIso_3 h₂) : h₁ = h₂ := by
  unfold schemeSpecIso_3 at h
  exact ext_to_Spec h

theorem appTopIdentity {T T' : Scheme.{0}} {R : CommRingCat.{0}} (g : T' ⟶ T) (h : T ⟶ Spec R) :
    schemeSpecIso_3 (g ≫ h) = schemeSpecIso_3 h ≫ g.appTop := by
  simp [schemeSpecIso_3]

theorem specIdentity_14 {T : Scheme.{0}} {R S : CommRingCat.{0}} (h : T ⟶ Spec R)
    (φ : S ⟶ R) : schemeSpecIso_3 (h ≫ Spec.map φ) = φ ≫ schemeSpecIso_3 h := by
  simp [schemeSpecIso_3, Scheme.ΓSpecIso_inv_naturality_assoc]

theorem nonZeroDivisorsMembership_2 {A : Type} [CommRing A] [IsDomain A]
    (V : (Spec (CommRingCat.of A)).Opens) {a : A} (ha : a ≠ 0) :
    (schemeSpecIso_3 V.ι).hom a ∈ nonZeroDivisors Γ(V, ⊤) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty (V : Scheme.{0}) := hV
    rw [Subsingleton.elim ((schemeSpecIso_3 V.ι).hom a) 1]
    exact one_mem _
  · have : Nonempty (V : Scheme.{0}) := hV
    have : IsDomain Γ(V, ⊤) := inferInstance
    refine mem_nonZeroDivisors_of_ne_zero ?_
    have hNeInProof : Nonempty (V.ι ''ᵁ ⊤) := by
      obtain ⟨v⟩ := hV
      exact ⟨⟨V.ι.base v, v, trivial, rfl⟩⟩
    have hinj : Function.Injective (schemeSpecIso_3 V.ι).hom := by
      have h1 := map_injective_of_isIntegral (X := Spec (CommRingCat.of A))
        (homOfLE (x := V.ι ''ᵁ ⊤) le_top)
      have h2 : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom :=
        ((Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv.symm).injective
      intro x y hxy
      exact h2 (h1 hxy)
    intro h0
    exact ha (hinj (by rw [h0, map_zero]))

theorem hEqSpec {k K : Type} [Field k] [Field K] [Algebra k K] {X : Scheme.{0}}
    {A B : Subalgebra k K} (ι : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ι]
    (η : Spec (CommRingCat.of K) ⟶ X)
    (hι : Spec.map (CommRingCat.ofHom A.val.toRingHom) ≫ ι = η)
    (h : Spec (CommRingCat.of B) ⟶ X)
    (hh : Spec.map (CommRingCat.ofHom B.val.toRingHom) ≫ h = η)
    (hr : ∀ Q, ∃ q, ι.base q = h.base Q) :
    ∃ hAB : A ≤ B, h = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hAB).toRingHom) ≫ ι := by
  have hle : Set.range h ⊆ Set.range ι := by
    rintro _ ⟨Q, rfl⟩
    obtain ⟨q, hq⟩ := hr Q
    exact ⟨q, hq⟩
  have hfac : IsOpenImmersion.lift ι h hle ≫ ι = h := IsOpenImmersion.lift_fac ι h hle
  obtain ⟨ψ, hψ⟩ : ∃ ψ, Spec.map ψ = IsOpenImmersion.lift ι h hle := ⟨_, Spec.map_preimage _⟩
  have key : ψ ≫ CommRingCat.ofHom B.val.toRingHom = CommRingCat.ofHom A.val.toRingHom := by
    apply Spec.map_injective
    rw [← cancel_mono ι, Spec.map_comp, Category.assoc, hψ, hfac, hh, hι]
  have keyImpl : ∀ a : A, ((ψ.hom a : B) : K) = (a : K) := fun a => by
    have := congrArg (fun φ => φ.hom a) key
    simpa using this
  have hAB : A ≤ B := fun a ha => by
    have hmem := (ψ.hom ⟨a, ha⟩).2
    rw [keyImpl ⟨a, ha⟩] at hmem
    exact hmem
  refine ⟨hAB, ?_⟩
  have hψ' : ψ = CommRingCat.ofHom (Subalgebra.inclusion hAB).toRingHom := by
    ext a
    rw [keyImpl a]
    rfl
  rw [← hfac, ← hψ, hψ']

end Arithmetic.Hyperbolic.IsOpenImmersionIdealSheafDataTheory
