import P.EffectiveFaltingsCosets.GroupSchemeLogForms.Const
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.SpecMapIffTop
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.MvPolynomialNeAeval

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial Corollaries.LogCotangent

noncomputable section

namespace AbelianVariety

variable {K : Ground} (A : AbelianVariety K)

instance instIsCommMonObj : IsCommMonObj A.X :=
  haveI := A.proper
  haveI := A.integral
  isCommMonObj_of_isProper_of_geometricallyIntegral A.X

variable {A} {R S T : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]

def specOverImpl (f : R →ₐ[K] S) :
    Over.mk (specMap (algebraMap K S)) ⟶ Over.mk (specMap (algebraMap K R)) :=
  Over.homMk (specMap (f : R →+* S)) (by
    simp only [Over.mk_hom, specMap]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap])

theorem specOverIdentity_4 : specOverImpl (AlgHom.id K R) = 𝟙 _ := by
  ext1
  simp [specOverImpl, specMap]

theorem specOverIdentity_5 (f : R →ₐ[K] S) (f' : S →ₐ[K] T) :
    specOverImpl (f'.comp f) = specOverImpl f' ≫ specOverImpl f := by
  ext1
  simp [specOverImpl, specMap, ← Spec.map_comp]
  rfl

def toAffinePoint_16 (f : R →ₐ[K] S) : A.Point (algebraMap K R) →* A.Point (algebraMap K S) where
  toFun P := specOverImpl f ≫ P
  map_one' := MonObj.comp_one _
  map_mul' P Q := MonObj.comp_mul _ _ _

end AbelianVariety

open AbelianVariety

variable {K : Ground} {A : AbelianVariety K} {r : ℕ} (c : A.Charts (r + 1)) {n : ℕ}
  (ρ : Fin n → MvPolynomial (Fin (r + 1)) K)

def additivePoint (hvImpl : ∀ i k, c.polynomialMvPolynomial_11 k (ρ i) = 0)
    (hk : ∀ k q, c.polynomialMvPolynomial_11 k q = 0 → ∀ (R : Type) [CommRing R] [Algebra K R] (x : Fin (r + 1) → R), x k = 1 →
        (∀ i, aeval x (ρ i) = 0) → aeval x q = 0) : MvPolynomialGroupMapIdDualNumberData ρ where
  Pt R _ _ := Additive (A.Point (algebraMap K R))
  group R _ _ := inferInstance
  map f := (toAffinePoint_16 f).toAdditive
  map_id P := by
    change specOverImpl (AlgHom.id K _) ≫ Additive.toMul P = Additive.toMul P
    rw [specOverIdentity_4, Category.id_comp]
  map_map f f' P := by
    change specOverImpl f' ≫ specOverImpl f ≫ Additive.toMul P = specOverImpl (f'.comp f) ≫ Additive.toMul P
    rw [specOverIdentity_5, Category.assoc]
  RelativeInequalityAt P j x := ⊤ ≤ P.toMul.left ⁻¹ᵁ c.domain j ∧ ∀ i, x i = value P.toMul.left _ (c.ratio j i)
  CommGroupTopologicalSpaceOpenData _ := True
  rangeInProof _ := trivial
  relativeInequalityAtIff := by
    rintro R _ _ P j x ⟨hP, hx⟩
    have hx' : x = fun i => value P.toMul.left _ (c.ratio j i) := funext hx
    subst hx'
    refine ⟨c.valueEqOne_2 hP, fun i => ?_⟩
    rw [aeval_def, ← c.valueEqEval_3 _ hP, hvImpl, valueIdentity_7 hP, map_zero]
  existsRelativeInequalityAt := by
    intro R _ _ j x _ hxj hρ
    have surj := c.surjectiveInProof_13 j
    let φ := (c.polynomialMvPolynomial_11 j).liftOfRightInverse _ (Function.rightInverse_surjInv surj)
      ⟨(aeval x).toRingHom, fun q hq => hk j q hq R x hxj hρ⟩
    have hφ : ∀ q, φ (c.polynomialMvPolynomial_11 j q) = aeval x q := fun q =>
      RingHom.liftOfRightInverse_comp_apply _ _ _ _ q
    have hc : φ.comp (c.const j) = algebraMap K R := by
      ext a
      have := hφ (C a)
      simp only [AbelianVariety.Charts.polynomialMvPolynomial_11, coe_eval₂Hom, eval₂_C, aeval_C] at this
      exact this
    obtain ⟨P, hP, hvalImpl⟩ := c.mvPolynomialIdentity_10 φ hc
    refine ⟨Additive.ofMul P, hP, fun i => ?_⟩
    change x i = value P.left _ (c.ratio j i)
    rw [hvalImpl]
    have := hφ (X i)
    simp only [AbelianVariety.Charts.polynomialMvPolynomial_11, coe_eval₂Hom, eval₂_X, aeval_X] at this
    exact this.symm
  ext := by
    rintro R _ _ P Q j x ⟨hP, hx⟩ ⟨hQ, hy⟩
    exact c.xEqY_14 hP hQ fun i => (hx i).symm.trans (hy i)
  hXIdentity := by
    rintro R _ _ P i j x y ⟨hPj, hx⟩ ⟨hPi, hy⟩
    funext l
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hx l, hx i, hy l]
    exact c.ratio_mul R _ i j l hPi hPj
  smul := by
    rintro R _ _ P i j x u - ⟨hP, hx⟩ hu
    have hi : ⊤ ≤ P.toMul.left ⁻¹ᵁ c.domain i :=
      (c.domainIffIsUnit hP i).2 (hx i ▸ ⟨⟨x i, u, by rw [mul_comm]; exact hu, hu⟩, rfl⟩)
    refine ⟨hi, fun l => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hx l, c.ratio_mul R _ i j l hi hP, ← _root_.mul_assoc, ← hx i, hu, _root_.one_mul]
  relativeInequalityAtIff_2 := by
    rintro R S _ _ _ _ f P j x ⟨hP, hx⟩
    obtain ⟨h', hv'⟩ := specMapEqValue hP (f : R →+* S)
    refine ⟨h', fun l => ?_⟩
    change f (x l) = value (specMap (f : R →+* S) ≫ P.toMul.left) _ _
    rw [hx l]
    exact (hv' _).symm
  cover := by
    intro L _ _ P
    have : Subsingleton (Spec (.of L)) := inferInstanceAs (Subsingleton (PrimeSpectrum L))
    obtain ⟨x₀⟩ : Nonempty (Spec (.of L)) := inferInstanceAs (Nonempty (PrimeSpectrum L))
    have hy : P.toMul.left x₀ ∈ (⨆ j, c.domain j) := by rw [c.cover]; trivial
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 hy
    exact ⟨j, _, fun x _ => Subsingleton.elim x₀ x ▸ hj, fun _ => rfl⟩
  isOpen := by
    intro R _ _ P j
    obtain ⟨I, hI⟩ := specMapIffTop P.toMul.left (c.domain j)
    refine ⟨I, fun S _ _ f => ?_⟩
    exact Iff.trans ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, fun _ => rfl⟩⟩ (hI S (f : R →+* S))

theorem additivePointAddEquiv : GroundAbelianVarietyCondition := by
  intro K A r c
  obtain ⟨n, ρ, hh, hvImpl, hk⟩ := mvPolynomialNeAeval_3 c
  refine ⟨n, ρ, additivePoint c ρ hvImpl hk, AddEquiv.refl _, hh, fun _ => trivial, fun P y => ?_⟩
  constructor
  · rintro ⟨j, hj, hP, hy⟩
    refine ⟨j, hP, Ne.isUnit hj, fun i => ?_⟩
    have : (y j)⁻¹ * y i = value P.left _ (c.ratio j i) := hy i
    rw [← this, ← _root_.mul_assoc, mul_inv_cancel₀ hj, _root_.one_mul]
  · rintro ⟨j, hP, hu, hy⟩
    refine ⟨j, hu.ne_zero, hP, fun i => ?_⟩
    change (y j)⁻¹ * y i = value P.left _ (c.ratio j i)
    rw [hy i, ← _root_.mul_assoc, inv_mul_cancel₀ hu.ne_zero, _root_.one_mul]

end

end AbelianSetting
