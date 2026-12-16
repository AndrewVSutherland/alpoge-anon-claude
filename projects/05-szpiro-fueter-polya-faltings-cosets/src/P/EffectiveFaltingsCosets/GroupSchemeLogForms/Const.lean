import P.EffectiveFaltingsCosets.GroupSchemeLogForms.SubgroupOfCondition

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MvPolynomial

noncomputable section

variable {R S : Type} [CommRing R] [CommRing S] {Y : Scheme} {U : Y.Opens} {P Q : Spec (.of R) ⟶ Y}

def polynomialMvPolynomial_19 (h : ⊤ ≤ P ⁻¹ᵁ U) : Γ(Y, U) →+* R :=
  (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

theorem valueIdentity_7 (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) : value P U s = polynomialMvPolynomial_19 h s :=
  dite_eq_left h

theorem specMapEqValue (h : ⊤ ≤ P ⁻¹ᵁ U) (f : R →+* S) :
    ⊤ ≤ (specMap f ≫ P) ⁻¹ᵁ U ∧ ∀ s, value (specMap f ≫ P) U s = f (value P U s) := by
  have h' : ⊤ ≤ (specMap f ≫ P) ⁻¹ᵁ U := fun x _ => h (Set.mem_univ (specMap f x))
  refine ⟨h', fun s => ?_⟩
  rw [value, value, dite_eq_left h, dite_eq_left h',
    ← Scheme.Hom.appLE_comp_appLE (specMap f) P U ⊤ ⊤ h le_rfl]
  exact congrArg (fun g => g.hom (P.appLE U ⊤ h s)) (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f))

theorem specMapEqP (hU : IsAffineOpen U) (h : ⊤ ≤ P ⁻¹ᵁ U) :
    specMap (polynomialMvPolynomial_19 h) ≫ hU.fromSpec = P := by
  have := IsAffineOpen.SpecMap_appLE_fromSpec P hU (isAffineOpen_top _) h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at this
  change Spec.map (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, this, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id,
    Spec.map_id, Category.id_comp]

theorem specMapIdentity_6 (hU : IsAffineOpen U) (φ : Γ(Y, U) →+* R) :
    ⊤ ≤ (specMap φ ≫ hU.fromSpec) ⁻¹ᵁ U ∧ ∀ s, value (specMap φ ≫ hU.fromSpec) U s = φ s := by
  have h : ⊤ ≤ (specMap φ ≫ hU.fromSpec) ⁻¹ᵁ U := by
    rw [Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self]
    exact le_rfl
  refine ⟨h, fun s => ?_⟩
  have := Spec.map_injective ((cancel_mono hU.fromSpec).1 (specMapEqP hU h))
  rw [valueIdentity_7 h]
  exact congrArg (fun f => f.hom s) this

theorem subalgebraMemMapEq_2 (hU : IsAffineOpen U) (hP : ⊤ ≤ P ⁻¹ᵁ U) (hQ : ⊤ ≤ Q ⁻¹ᵁ U)
    (e : ∀ s, value P U s = value Q U s) : P = Q := by
  rw [← specMapEqP hU hP, ← specMapEqP hU hQ,
    show polynomialMvPolynomial_19 hP = polynomialMvPolynomial_19 hQ from RingHom.ext fun s => by
    rw [← valueIdentity_7, ← valueIdentity_7, e]]

theorem basicOpenIffIsUnit (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) :
    ⊤ ≤ P ⁻¹ᵁ Y.basicOpen s ↔ IsUnit (value P U s) := by
  have := Scheme.basicOpen_appLE P ⊤ U h s
  rw [top_inf_eq, basicOpen_eq_of_affine'] at this
  rw [← this, value, dite_eq_left h]
  generalize (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) = r
  refine ⟨fun k => by_contra fun n => ?_,
    fun k p _ m => p.2.ne_top (Ideal.eq_top_of_isUnit_mem _ m k)⟩
  obtain ⟨I, hI, m⟩ := exists_max_ideal_of_mem_nonunits n
  exact k (Set.mem_univ (⟨I, hI.isPrime⟩ : PrimeSpectrum R)) m

namespace AbelianVariety

variable {K : Ground} {A : AbelianVariety K} {m : ℕ} (c : A.Charts m)

namespace Charts

def const (j : Fin m) : K →+* Γ(A.X.left, c.domain j) :=
  (Spec.preimage ((c.affine j).fromSpec ≫ A.X.hom)).hom

theorem specMapEqAffine (j : Fin m) : specMap (c.const j) = (c.affine j).fromSpec ≫ A.X.hom :=
  Spec.map_preimage _

def polynomialMvPolynomial_11 (j : Fin m) : MvPolynomial (Fin m) K →+* Γ(A.X.left, c.domain j) :=
  eval₂Hom (c.const j) (c.ratio j)

variable {c} {e : K →+* R} {j : Fin m}

theorem constEqE (P : A.Point e) (h : ⊤ ≤ P.left ⁻¹ᵁ c.domain j) :
    (polynomialMvPolynomial_19 h).comp (c.const j) = e := by
  have w : P.left ≫ A.X.hom = specMap e := Over.w P
  rw [← specMapEqP (c.affine j) h, Category.assoc, ← specMapEqAffine] at w
  simp only [specMap] at w
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] at w
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective w)

theorem valueEqEval_3 (P : A.Point e) (h : ⊤ ≤ P.left ⁻¹ᵁ c.domain j) (p : MvPolynomial (Fin m) K) :
    value P.left _ (c.polynomialMvPolynomial_11 j p) = p.eval₂ e fun i => value P.left _ (c.ratio j i) := by
  simp only [valueIdentity_7 h, polynomialMvPolynomial_11, coe_eval₂Hom, eval₂_comp_left, constEqE P h]
  rfl

theorem surjectiveInProof_13 (j : Fin m) : Function.Surjective (c.polynomialMvPolynomial_11 j) := by
  intro s
  obtain ⟨p, hp⟩ := c.generate j s
  let P : A.Point (c.const j) := Over.homMk (c.affine j).fromSpec (c.specMapEqAffine j).symm
  have key := specMapIdentity_6 (c.affine j) (RingHom.id _)
  simp only [specMap, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp] at key
  refine ⟨p, ?_⟩
  have := hp _ (c.const j) P key.1
  simp only [P, Over.homMk_left, key.2, RingHom.id_apply] at this
  rw [this]
  rfl

theorem valueEqOne_2 {P : Spec (.of R) ⟶ A.X.left} (h : ⊤ ≤ P ⁻¹ᵁ c.domain j) : value P _ (c.ratio j j) = 1 := by
  rw [c.ratio_self, valueIdentity_7 h, map_one]

theorem domainIffIsUnit {P : Spec (.of R) ⟶ A.X.left} (h : ⊤ ≤ P ⁻¹ᵁ c.domain j) (i : Fin m) :
    ⊤ ≤ P ⁻¹ᵁ c.domain i ↔ IsUnit (value P _ (c.ratio j i)) := by
  rw [← basicOpenIffIsUnit h, ← c.inf_eq]
  exact ⟨fun hi x hx => ⟨h hx, hi hx⟩, fun hu x hx => (hu hx).2⟩

theorem xEqY_14 {P Q : A.Point e} (hP : ⊤ ≤ P.left ⁻¹ᵁ c.domain j) (hQ : ⊤ ≤ Q.left ⁻¹ᵁ c.domain j)
    (hvImpl : ∀ i, value P.left _ (c.ratio j i) = value Q.left _ (c.ratio j i)) : P = Q := by
  refine Over.OverMorphism.ext (subalgebraMemMapEq_2 (c.affine j) hP hQ fun s => ?_)
  obtain ⟨p, rfl⟩ := c.surjectiveInProof_13 j s
  rw [valueEqEval_3 P hP, valueEqEval_3 Q hQ]
  exact congrArg (fun g => eval₂ e g p) (funext hvImpl)

theorem mvPolynomialIdentity_10 (φ : Γ(A.X.left, c.domain j) →+* R) (hφ : φ.comp (c.const j) = e) :
    ∃ P : A.Point e, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ ∀ s, value P.left _ s = φ s := by
  refine ⟨Over.homMk (specMap φ ≫ (c.affine j).fromSpec) ?_, specMapIdentity_6 (c.affine j) φ⟩
  change (specMap φ ≫ (c.affine j).fromSpec) ≫ A.X.hom = specMap e
  rw [Category.assoc, ← specMapEqAffine, ← hφ]
  simp [specMap, Spec.map_comp]

end Charts

end AbelianVariety

end

end AbelianSetting
