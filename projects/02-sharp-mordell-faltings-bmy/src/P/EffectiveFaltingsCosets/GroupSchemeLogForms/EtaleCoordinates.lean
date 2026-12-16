import P.ExplicitAbelianVarieties.SearchProcedure.AbelianVariety
import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.LogForms

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module IsDedekindDomain Corollaries.LogCotangent

structure GrpOverSpecDomainData (K : Type) [Field K] extends Grp (Over (Spec (.of K))) where
  comm : IsCommMonObj X
  base : AbelianVariety K
  proj : toGrp ⟶ base.toGrp
  t : ℕ
  submoduleLeSum : ∀ {R : Type} [CommRing R] (i : K →+* R), (Fin t → Rˣ) →* (Over.mk (specMap i) ⟶ X)
  carrierInProof_12 : ∀ {R S : Type} [CommRing R] [CommRing S] (i : K →+* R) (f : R →+* S) (u : Fin t → Rˣ),
    (submoduleLeSum (f.comp i) fun j => Units.map (f : R →* S) (u j)).left = specMap f ≫ (submoduleLeSum i u).left
  hInjectiveIdentity : ∀ {R : Type} [CommRing R] (i : K →+* R), Function.Injective (submoduleLeSum i)
  exact : ∀ {R : Type} [CommRing R] (i : K →+* R) (P : Over.mk (specMap i) ⟶ X),
    P ≫ proj.hom.hom = 1 ↔ ∃ u, submoduleLeSum i u = P
  subschemeEqLimits : ∀ x : base.X.left, ∃ (U : base.X.left.Opens) (s : (U : Scheme) ⟶ X.left),
    x ∈ U ∧ s ≫ proj.hom.hom.left = U.ι

namespace GrpOverSpecDomainData

variable {K : Ground} (G : GrpOverSpecDomainData K) {m : ℕ}

abbrev PointImpl : Type := Over.mk (specMap (algebraMap K Algebraic)) ⟶ G.X

structure MatrixLinearIndependentCondition (m : ℕ) where
  CommGroupTopologicalSpaceOpenData : Fin m → Prop
  domain : {j // CommGroupTopologicalSpaceOpenData j} → G.X.left.Opens
  ratio : ∀ j, Fin m → Γ(G.X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  matrixIdentityEqOne : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = G.X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ G.X.left) i j l, ⊤ ≤ P ⁻¹ᵁ domain i →
    ⊤ ≤ P ⁻¹ᵁ domain j → value P _ (ratio j l) = value P _ (ratio j i) * value P _ (ratio i l)
  generate : ∀ j s, ∃ p : MvPolynomial (Fin m) K, ∀ (R : Type) [CommRing R] (e : K →+* R)
    (P : Over.mk (specMap e) ⟶ G.X), ⊤ ≤ P.left ⁻¹ᵁ domain j →
      value P.left (domain j) s = p.eval₂ e fun i => value P.left _ (ratio j i)

def MatrixLinearIndependentCondition.EtaleCoordinates_2 {G : GrpOverSpecDomainData K} (c : G.MatrixLinearIndependentCondition m) (P : G.PointImpl) (y : Fin m → Algebraic) : Prop :=
  ∃ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ y j ≠ 0 ∧ ∀ i, y i = y j * value P.left _ (c.ratio j i)

noncomputable def MatrixLinearIndependentCondition.finitePlaceLog {G : GrpOverSpecDomainData K} (c : G.MatrixLinearIndependentCondition m) {F : Type} [Field F] [NumberField F]
    (z : Fin m → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∀ o, c.CommGroupTopologicalSpaceOpenData o → ∃ j, v.valuation F (z o) < v.valuation F (z j)),
    Real.log (Ideal.absNorm v.asIdeal)

def GroundNumberFieldCondition_16 : Prop :=
  ∀ (K : Ground) [NumberField K] (G : GrpOverSpecDomainData K), ∃ (r n : ℕ) (c : G.MatrixLinearIndependentCondition (r + 1))
    (ρ : Fin n → MvPolynomial (Fin (r + 1)) K) (ω : LogForms ρ) (H : ω.GroupLaw)
    (e : Additive G.PointImpl ≃+ H.Point Algebraic), Homogeneous ρ ∧ ω.ValuationIdentityElimCondition ∧ ω.Closed ∧
      (∀ o, ω.Λ o = ∅ ↔ c.CommGroupTopologicalSpaceOpenData o) ∧ (∀ P y, (e (.ofMul P)).SrcCompatAevalIffTgtData y ↔ c.EtaleCoordinates_2 P y) ∧
      ∀ X : Set G.X.left, IsClosed X → ∃ (n' : ℕ) (σ : Fin n' → MvPolynomial (Fin (r + 1)) K), Homogeneous σ ∧
        ∀ P : G.PointImpl, Set.range P.left ⊆ X ↔ (e (.ofMul P)).subringInProof_3 σ

def GroundNumberFieldCondition_12 : Prop :=
  ∀ (K : Ground) [NumberField K] (G : GrpOverSpecDomainData K), ∃ (m : ℕ) (c : G.MatrixLinearIndependentCondition m),
    ∀ X : Set G.X.left, IsClosed X → ∃ (A : ℝ) (B : ℕ → ℝ), ∀ (F : Ground) [NumberField F], K ≤ F →
      ∀ (P : G.PointImpl) (z : Fin m → F), c.EtaleCoordinates_2 P (fun l => z l) → Set.range P.left ⊆ X →
        (∃ H : Subgroup G.PointImpl, Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
          logHeight z ≤ A * c.finitePlaceLog z + B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def GroundNumberFieldCondition_8 : Prop :=
  ∀ (K : Ground) [NumberField K] (G : GrpOverSpecDomainData K) (X : Set G.X.left), IsClosed X →
    ∀ Γ : Subgroup G.PointImpl, Γ.FG → ∃ s : Finset (G.PointImpl × Subgroup G.PointImpl),
      ∀ P, (P ∈ Γ ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

def GroundAbelianVarietyCondition_4 : Prop :=
  ∀ (K : Ground) (A : AbelianVariety K) (t : ℕ), ∃ G : GrpOverSpecDomainData K, G.base = A ∧ G.t = t

end GrpOverSpecDomainData
end AbelianSetting
