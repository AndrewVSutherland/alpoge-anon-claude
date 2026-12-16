import P.EffectiveAbelianVarieties.InterpolationDeterminants.AckAddSubgroup
import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.ToOverIsMonHom
import P.EffectiveAbelianVarieties.AbelianVarietyFoundations.ForAllData
import P.EffectiveAbelianVarieties.UniformTorsionBounds.GeometricPoint
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights
open CategoryTheory AlgebraicGeometry AlgebraicNumberSetting ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 ThetaConstants ThetaConstants.repEqZero Matrix Module
open Fintype (card)
open Arithmetic.AbelianHeights (AbelianVariety)
section
variable {g : ℕ} {I G : Type} [Fintype I] [AddCommGroup G] (e : Q →+* ℂ) (Λ : AddSubgroup (Fin g → ℂ))
  (u : AddSubgroup ((Fin g → ℂ) × G)) (H : Matrix (Fin g) (Fin g) ℂ)
structure BaseBaseInjAckData (ϑ : (Fin g → ℂ) → I → ℂ) (y : G → I → Q) : Prop where
  base : Base Λ u
  aevalMemSubmodule_2 : AddSubgroupMatrixWIdentityData Λ H ϑ
  ne : ∀ z, ϑ z ≠ 0
  val : ∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ y a)
  inj : ∀ z w (c : ℂ), ϑ z = c • ϑ w → z - w ∈ Λ
  all : ∀ z (c : ℂ) η, ϑ z = c • (e ∘ η) → ∃ a, (z, a) ∈ u
def mvPolynomialInProof_2 (Γ : Set G) : Prop := ∀ N : Matrix (Fin g) (Fin g) ℂ, (∀ l ∈ Λ, N *ᵥ l ∈ Λ) → ∀ z, ∀ a ∈ Γ, (z, a) ∈ u → ∃ a' ∈ Γ, (N *ᵥ z, a') ∈ u
structure submoduleInProof_39 (W : Matrix (Fin g) (Fin g) ℂ) (ρ : G →+ MvPolynomialTotalDegreeCondition_33 g) : Prop where
  sg : subringMvPolynomial W
  weierstrassPIdentity : ∀ a, mapsToIdentity W a ∈ Λ ↔ a ∈ addSubgroupInProof g
  grImpl : ∀ a t, (mapsToIdentity W a, t) ∈ u ↔ ρ t = a
  form : ∀ a b, (relIndexIdentity H (mapsToIdentity W a) (mapsToIdentity W b)).im = 16 * sym a b
def DifferentiableExpCondition_2 (ϑ : (Fin g → ℂ) → I → ℂ) : Prop := ∀ f : (Fin g → ℂ) → ℂ, Differentiable ℂ f →
  (∀ l ∈ Λ, ∀ z, f (z + l) = Complex.exp (Real.pi * (relIndexIdentity H z l + relIndexIdentity H l l / 2)) * f z) → ∃ c : I → ℂ, ∀ z, f z = c ⬝ᵥ ϑ z
end
def FrameElimCondition_2 (P : ∀ {g : ℕ} {I G : Type} [Fintype I] [AddCommGroup G], (Q →+* ℂ) → AddSubgroup (Fin g → ℂ) →
    AddSubgroup ((Fin g → ℂ) × G) → Matrix (Fin g) (Fin g) ℂ → ((Fin g → ℂ) → I → ℂ) → (G → I → Q) → Prop) : Prop :=
  ∀ (g : ℕ) (I G : Type) [Fintype I] [AddCommGroup G] e Λ (u : AddSubgroup ((Fin g → ℂ) × G)) H ϑ (y : G → I → Q),
    BaseBaseInjAckData e Λ u H ϑ y → P e Λ u H ϑ y

def SubmoduleEncardCondition : Prop := SubringSubmoduleCondition_2 fun e W _ _ => ∀ (T : Type) [AddCommGroup T] x τ ρ, MvPolynomialAevalCondition (T := T) e W x τ ρ →
  ∃ Λ u H ϑ, BaseBaseInjAckData e Λ u H ϑ x ∧ submoduleInProof_39 Λ u H W ρ ∧ DifferentiableExpCondition_2 Λ H ϑ
def MvPolynomialEvalCondition_4 : Prop := FrameElimCondition_2 fun {g _ G} _ _ _ _ _ _ _ y => (∀ R, 2 * g ≤ R → AddSubgroupEncardCondition y R) ∧ {a : G | 2 • a = 0}.encard = (4 ^ g : ℕ)
def IdealValuationSubringCondition : Prop := UniformBoundsCondition fun x _ _ => ∃ J : Matrix _ _ Q, (∀ a, IdealIndRenameBindData (x (-a)) (J *ᵥ x a)) ∧ ∀ a, 2 • a = 0 → J *ᵥ x a = x a
def NumberFieldSubalgebraCondition_5 : Prop := ∀ (k : intermediateFieldAlgebraicNumbers_2) [NumberField k] (ι G : Type) [Fintype ι] [AddCommGroup G] (x : G → ι → Q) L, MatrixAckData x L → (∀ i, subalgebraInProof k (L i)) →
  (∀ a b, IdealIndRenameBindData (x a) (x b) → a = b) → (∀ y ≠ 0, (∀ P, AevalNormCondition x P → P.eval y = 0) → ∃ a, IdealIndRenameBindData y (x a)) →
  (∀ P P', AevalNormCondition x (P * P') → AevalNormCondition x P ∨ AevalNormCondition x P') → (∀ (γ : Q ≃ₐ[k] Q) a, ∃ a', IdealIndRenameBindData (x a') (γ ∘ x a)) →
    ∃ (A : AbelianVariety k) (c : Embedding A (card ι)) (θ : MatrixMvPolynomialMatrixZeroLocus A ≃+ G) (σ : Fin (card ι) ≃ ι),
      (∀ y, DerivationIsTranscendenceBasisDual c y → ∀ P, IdealIndRenameBindData (y P) (x (θ P) ∘ σ)) ∧ (∀ a, subringMvPolynomial_3 k (x a) → ∃ P, θ (up A P) = a) ∧ ∀ S : Set (RationalPointInProof A),
        (∀ b, b ∈ isAlgClosedIsLocalRing x (θ '' (up A '' S))) → ∀ O : A.toOver.left.Opens, Nonempty O → ∃ P ∈ S, SubalgebraCondition P O
def NumberFieldValuationSubringCondition : Prop := IsTranscendenceBasisSubringCondition fun _ _ _ x _ => ∀ e, ∃ (g : ℕ) (Λ : AddSubgroup (Fin g → ℂ)) (u H ϑ : _), BaseBaseInjAckData e Λ u H ϑ x
def UpdateFielCondition : Prop := FrameElimCondition_2 fun {g _ G} _ _ e Λ u _ _ y => FrameElimCondition_2 fun {g' _ G'} _ _ e' Λ' u' _ _ y' => e' = e →
  ∃ (Λ₂ : AddSubgroup (Fin (g + g') → ℂ)) (lamSubmodule : AddSubgroup (_ × (G × G'))) (H₂ : _), Base Λ₂ lamSubmodule ∧
    (EvenAevalIdentityValuationData e Λ₂ lamSubmodule H₂ fun p => evalEqSum (y p.1) (y' p.2)) ∧ ∀ z z', (Fin.append z z' ∈ Λ₂ ↔ z ∈ Λ ∧ z' ∈ Λ') ∧
      ∀ p, (Fin.append z z', p) ∈ lamSubmodule ↔ (z, p.1) ∈ u ∧ (z', p.2) ∈ u'
def MatrixCondition_26 : Prop := (FrameElimCondition_2 fun {_ _ G} _ _ e Λ u _ _ _ => FrameElimCondition_2 fun {_ _ G'} _ _ e' Λ' u' H' _ y' => e' = e → ∀ N : Matrix _ _ ℂ,
    (∀ l ∈ Λ, N *ᵥ l ∈ Λ') → ∃ f : G →+ G', (∀ z a, (z, a) ∈ u → (N *ᵥ z, f a) ∈ u') ∧ EvenAevalIdentityValuationData e Λ u (Nᴴ * H' * N) (y' ∘ f)) ∧
  IsAlgClosedIsTranscendenceBasis fun {_ G} _ e Λ u => ∀ (I I' : Type) [Fintype I] [Fintype I'] H H' (y : G → I → Q) (y' : G → I' → Q), EvenAevalIdentityValuationData e Λ u H y →
    EvenAevalIdentityValuationData e Λ u H' y' → (EvenAevalIdentityValuationData e Λ u (H + H') fun a => evalEqSum (y a) (y' a)) ∧ (H = H' → subringMonomial (ht ∘ y) = subringMonomial (ht ∘ y')) ∧
      ∀ a, subringMonomial (ht ∘ fun a => evalEqSum (y a) (y' a)) a = subringMonomial (ht ∘ y) a + subringMonomial (ht ∘ y') a
def AddSubgroupMatrixCondition_2 : Prop := FrameElimCondition_2 fun {g _ G} _ _ e Λ u _ _ x => ∀ L (s : Q ≃+* Q) g' (Λ' : AddSubgroup (Fin g' → ℂ)) u' H' sumSubtypeAddSumSubtype (Γ : AddSubgroup G),
  MatrixAckData x L → (BaseBaseInjAckData e Λ' u' H' sumSubtypeAddSumSubtype fun a => s ∘ x a) → (∀ b, b ∈ isAlgClosedIsLocalRing x Γ) → MatrixLogIsOfFinAddOrderCondition x s Γ → ∃ N : Matrix (Fin g') (Fin g) ℂ,
    (∀ l ∈ Λ, N *ᵥ l ∈ Λ') ∧ ∀ z, ∀ a ∈ Γ, (z, a) ∈ u → (N *ᵥ z, a) ∈ u'
def AddSubgroupSubmoduleCondition_4 : Prop := FrameElimCondition_2 fun {_ _ G} _ _ e Λ u H _ x => ∀ W ρ (I' : Type) [Fintype I'] H' (z : G → I' → Q) (Γ : AddSubgroup G),
  submoduleInProof_39 Λ u H W ρ → EvenAevalIdentityValuationData e Λ u H' z → (∀ b, b ∈ isAlgClosedIsLocalRing x Γ) → mvPolynomialInProof_2 Λ u Γ → {a ∈ Γ | subringMonomial (ht ∘ x) a = 0}.Finite →
  (∀ a ∈ Γ, subringMonomial (ht ∘ z) a = subringMonomial (ht ∘ x) a) → H' = H
def AddSubgroupMatrixCondition_8 : Prop := IsTranscendenceBasisSubringCondition fun k _ _ x _ => {a | subringMvPolynomial_3 k (x a) ∧ subringMonomial (ht ∘ x) a = 0}.Finite
def ContainsSpecialLinearCardCondition_2 : Prop := IsTranscendenceBasisSubringCondition fun {ι T _} _ _ _ k _ _ x _ => ∀ e g (Λ : AddSubgroup (Fin g → ℂ)) u H ϑ W ρ (J : Matrix ι ι Q) (Γ : AddSubgroup T) s,
  BaseBaseInjAckData e Λ u H ϑ x → submoduleInProof_39 Λ u H W ρ → DifferentiableExpCondition_2 Λ H ϑ → (∀ a, IdealIndRenameBindData (x (-a)) (J *ᵥ x a)) → (∀ a, 2 • a = 0 → J *ᵥ x a = x a) →
  (∀ a ∈ Γ, subringMvPolynomial_3 k (x a)) → (∀ b, b ∈ isAlgClosedIsLocalRing x Γ) → mvPolynomialInProof_2 Λ u Γ → MatrixLogIsOfFinAddOrderCondition x s Γ → MatrixAddSubgroupCondition_6 x s Γ
def DimGeneratesCondition : Prop := DerivationSubringCondition fun {K _ A _ c} s => A.dim ≠ 0 → ∀ t : ℝ, GeneratesInProof {P | c.canonInProof P ≤ t} →
  1 ≤ (2 * finrank ℚ K) ^ ack 11 A.dim * t ∧ mvPolynomialWittVector_2 (subIffIdeal 4 s.ε s.θ) ((2 * finrank ℚ K) ^ ack 11 A.dim * t)

def AddSubmonoidProjCondition : Prop := SubringSubmoduleCondition_2 fun {h} _ W ε θ => ∀ k : intermediateFieldAlgebraicNumbers_2, FiniteDimensional ℚ k → (subringInProof k ε θ fun _ _ _ => True) →
  ∀ U : Submodule ℂ (Fin h → ℂ), (∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ mapsToIdentity W '' addSubgroupInProof h : Set _)) → ∃ (n C : ℕ) (y : matrixInProof_25 h h) (N : Matrix _ _ ℂ),
    0 < n ∧ n ≤ (2 * finrank ℚ k) ^ ack 7 h ∧ MatrixSymCondition W W C y ∧ (∀ l ∈ submoduleInProof_19 _, y l ∈ submoduleInProof_19 _) ∧ (∀ a, mapsToIdentity W (existsEncArr (y a)) = N *ᵥ mapsToIdentity W (existsEncArr a)) ∧
      (∀ z ∈ U, N *ᵥ z = 0) ∧ ∀ z, N *ᵥ z - n • z ∈ U
def TorsionPointsIsOfFinAddOrder : Prop := TorsionPoints.UniformGaloisIsogenyBounds → IsTranscendenceBasisSubringCondition fun k R _ x _ => AddSubgroupEncardCondition x R →
  {a | subringMvPolynomial_3 k (x a) ∧ IsOfFinAddOrder a}.encard ≤ ((2 * finrank ℚ k) ^ ack 7 R : ℕ)
def TorsionPointsDimCondition : Prop := TorsionPoints.UniformGaloisIsogenyBounds → UniformBoundsGeneralPosition_2 fun {K _ A _ _} s _ _ x _ ρ => A.dim ≠ 0 → ∀ ψ ∈ s.Hom, ∀ f C, AlgebraicIndependentIntermediate s ρ ψ f → MatrixSymCondition s.X.Ω s.W C ψ →
  ∀ P : RationalPointInProof A, ∃ n : ℕ, 0 < n ∧ n ≤ (2 * finrank ℚ K) ^ ack 10 A.dim ∧ ∀ p q, AevalNormCondition (fun m : ℤ => x (m • n • f (up A P))) (p * q) →
    AevalNormCondition (fun m : ℤ => x (m • n • f (up A P))) p ∨ AevalNormCondition (fun m : ℤ => x (m • n • f (up A P))) q
def TorsionPointsElimInrCondition : Prop := TorsionPoints.UniformGaloisIsogenyBounds → elimInr fun {K _ A _} c =>
  {P | ((2 * finrank ℚ K) ^ ack 13 A.dim : ℕ) * c.canonInProof P ≤ 1}.encard ≤ ((2 * finrank ℚ K) ^ ack 13 A.dim : ℕ)
def AckCondition_3 : Prop := ∀ g, (0 < g → 9 * (1 + mapDomainEqDegree 1 g) * (ack 8 (ack 5 g) + ack 7 (8 * g)) ≤ ack 10 g ∧
  9 * (1 + mapDomainEqDegree 1 g) * (ack 11 (8 * g) + ack 10 g) ≤ ack 13 g ∧ 9 * mapDomainEqDegree 9 g * ack 7 (mapDomainEqDegree 9 g) ≤ ack 8 g) ∧
    ∀ d, 0 < d → 4 * ((2 * d) ^ ack 13 g) ^ 3 + ack 31 g * (2 * d) ^ ack 13 g ≤ (2 * d) ^ ack 32 g

end CanonicalHeights
