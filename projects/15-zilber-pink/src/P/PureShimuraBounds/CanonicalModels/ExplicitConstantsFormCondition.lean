import P.PureShimuraBounds.CanonicalModels.ValSpan

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CanonicalModels
open PureShimura PureShimura.Dt Matrix MvPolynomial Filter Topology
open SiegelModularVarieties (IdealIndRenameBindData)
open W (IsStarProjectionCondition PrimeMatrixCondition existsFderivContDiff aevalIff_2 matrixInProof_6)
open InvariantKernel (mvPowerSeries_2 MatrixZModCondition Span)
open GaloisActionOnPoints (numberFieldHeight HasDerivAtCondition BsImpl SubsemiringDepSubringCondition SubmoduleSpanCondition_4 inrIdentitySubmodule idealMatrix AnalyticAtCondition_2)
variable (F : ℕ → ℕ)

def MvPolynomialSubmoduleSubgroupData (D : Dt) (b : ℕ) : Prop := ∃ g ≤ b, ∃ m ≤ b, ∃ c : SymplecticEmbeddingZilberPink.UniformlyEncardCondition D.L D.y₀ g m,
  (∀ i, subalgebraInProof_3 b (c.ρ i)) ∧ (∀ i, subalgebraInProof_3 b (c.z i)) ∧ ∀ i, IsAlgebraicSubringCondition b (c.t i)
def SubalgebraAddSubgroupCondition : Prop := ∀ D R, mvPowerSeries_3 D R → IsStarProjectionCondition D → MvPolynomialSubmoduleSubgroupData D (F R) ∨
  ∃ D' ι, mvPowerSeries_3 D' (F R) ∧ IsStarProjectionCondition D' ∧ subalgebraInProof_3 (F R) ι ∧ PrimeMatrixCondition D D' ι (F R) (F R) ∧ addSubgroupInProof_12 F D' (F R)
def ValCondition_5 : Prop := ∀ D R, mvPowerSeries_3 D R → IsStarProjectionCondition D → MvPolynomialSubmoduleSubgroupData D R → SubringSubMembershipCondition_2 F D R

def SubringAevalIffCondition_2 : Prop := ∀ D R e, mvPowerSeries_3 D R → SubmoduleSpanCondition_4 D e → ∀ i j, IsAlgebraicSubringCondition (F R) (e i j)
def SubringAevalIffCondition : Prop := ∀ (D : Dt) α u a, ∀ c ∈ D.X, subringInProof_13 D c α → AnalyticAtCondition_2 D u c → u c ≠ 0 → (∀ᶠ x in 𝓝[D.X] c, u (aevalIff_2 α x) = a * u x) →
  ∀ᶠ x in 𝓝[D.X] c, u x = u c
def RangeAlgebraMapCondition : Prop := ∀ (D : Dt) (K : HasDerivAtCondition D) M k r (θ : _ → Fin r → ℂ), 0 < M → 3 ∣ M → BsImpl M k θ → ∀ x ∈ D.X,
  Function.Injective (fderiv ℂ (fun p i => K.hat k (θ · i) p) (1, K.cd x)) ∧ (∃ O ∈ 𝓝[D.X] x, ∀ a ∈ O, ∀ b ∈ O, IdealIndRenameBindData (θ a) (θ b) → a = b) ∧
  ∀ x' ∈ D.X, ∀ θ' : _ → Fin r → ℂ, (∀ i, AnalyticAtCondition_2 D (θ' · i) x') → IdealIndRenameBindData (θ x) (θ' x') →
    (∀ j (P : MvPolynomial _ ℂ), P.IsHomogeneous j → (∀ y ∈ D.X, eval (θ y) P = 0) → ∀ᶠ y in 𝓝[D.X] x', eval (θ' y) P = 0) →
    ∃ (ψ : _ → MatrixMvPolynomialCondition D.n ℝ) (J : _ → ℂ), ψ x' = x ∧ AnalyticAtCondition_2 D J x' ∧ (∀ i, AnalyticAtCondition_2 D (fun y => K.cd (ψ y) i) x') ∧ ∀ᶠ y in 𝓝[D.X] x', ψ y ∈ D.X ∧ θ' y = J y ^ k • θ (ψ y)
def SubringCardCondition_4 : Prop := CharPPerfectFieldCondition F fun D R => ∀ B ≥ R, ∀ M w r (η : _ → Fin r → ℂ) j (κ : Type) [Fintype κ] (f : _ → κ → ℂ), subringInProof M B →
  w + r + j + Fintype.card κ ≤ B → BaseBaseInjAckData D M w η → Val F D B η → (∀ i, D.subringInProof_4 M (w * j) (f · i)) → TrdegOverCondition D (w * j) f → Val F D B f →
    TotalDegreeMatrixCondition D (IsAlgebraicSubringCondition (F^[9] B)) j η f
def SubringCoreConditionCondition : Prop := CharPPerfectFieldCondition F fun D R => ∀ B ≥ R, ∀ M w r (η : _ → Fin r → ℂ), subringInProof M B → w + r ≤ B → BaseBaseInjAckData D M w η → Val F D B η → ∀ γ ∈ D.subMembership 3,
  ∃ A : Matrix (Fin r) (Fin r) ℂ, (∀ i j, IsAlgebraicSubringCondition (F^[9] B) (A i j)) ∧ ∀ y ∈ D.X, ∀ i, AutomorphicForms.idealInProof D γ w (η · i) y = (A *ᵥ η y) i
def MvPolynomialCardCondition_2 (D : Dt) (M w : ℕ) {r : ℕ} (η : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) : Prop := BsImpl M w η ∧ ‖η D.y₀‖ = 1
def CasesZeroCondition_2 : Prop := CharPPerfectFieldCondition F fun D R => SrcCompatAevalIffTgtData F D (BaseBaseInjAckData D) R → SrcCompatAevalIffTgtData (casesZero (casesZero F)) D (MvPolynomialCardCondition_2 D) R

def TraceCondition : Prop := ∀ (H D : Dt) (φ : Matrix (Fin D.n) (Fin H.n) ℚ), IsStarProjectionCondition H → (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) →
  ∃ q : ℚ, φᵀ * isKillingDistinct D.L ℚ * φ = q • isKillingDistinct H.L ℚ
def MatrixSubringCondition_10 : Prop := ∀ (H D : Dt) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) z M R, mvPowerSeries_3 H R → mvPowerSeries_3 D R → IsStarProjectionCondition H → subringInProof M R → subalgebraInProof_3 R φ → MvPolynomialMatrixCondition ℝ R z →
  (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) → ad D.L ℝ z * matrixInProof_4 φ = 0 → matrixInProof_4 φ *ᵥ H.y₀ + z ∈ D.X → ∃ Γ, MatrixZModCondition H Γ (F R) ∧
    ∀ γ ∈ Γ, ∃ γ' ∈ D.subMembership M, algebraMapIffMul γ' * φ = φ * algebraMapIffMul γ ∧ ∀ t, ad D.L ℚ t * φ = 0 → algebraMapIffMul γ' *ᵥ t = t
def SubringMatrixCondition_14 : Prop := IsTranscendenceBasisSubringCondition fun D D' α z M' R => ∃ Γ q k, MatrixZModCondition D Γ (F R) ∧ 0 < q ∧ q + k ≤ F R ∧ ∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ G, D.OpensDifferentiableAtToMulData G ∧
  (∀ y ∈ Ξ, G y ≠ 0) ∧ ∀ w f, D'.subringInProof_4 M' (q * w) f → mvPowerSeries_2 D Γ 1 (k * w) fun y => G y ^ w * f (matrixInProof_4 α *ᵥ y + z)
def SubringValCondition : Prop := MatrixSubalgebraCondition_2 F → MatrixSubringCondition_10 F → (∀ D R, mvPowerSeries_3 D R → SrcCompatAevalIffTgtData F D (MvPolynomialCardCondition_2 D) R) → SubringMatrixCondition_14 (casesZero F)
def BasisAevalIdentityCondition : Prop := CharPPerfectFieldCondition F fun D R => ∀ B ≥ R, ∀ M w r (θ : _ → Fin r → ℂ), subringInProof M B → w + r ≤ B → BsImpl M w θ → Val F D B θ →
  ElimCardValuationSubringCondition (F^[9] B) fun p => ∃ y ∈ D.X, IdealIndRenameBindData (θ y) p
def SubringValCondition_2 : Prop := SubringMatrixCondition_14 F → BasisAevalIdentityCondition F → IsTranscendenceBasisSubringCondition fun D D' α z M' R => ∀ M w w' r r' (θ : _ → Fin r → ℂ) (θ' : _ → Fin r' → ℂ), SubgroupSubgroupOfCarrier F D R → subringInProof M R →
  w + r + w' + r' ≤ R → BsImpl M w θ → BsImpl M' w' θ' → Val F D R θ → Val F D' R θ' → ElimCardValuationSubringCondition (casesZero F R) (MatrixCardCondition D.X θ fun y => θ' (matrixInProof_4 α *ᵥ y + z))

def ExpArithmeticActionCondition : Prop := GaloisActionOnPoints.ProCondition fun {D} K k {_} θ => ∀ (σ : ℂ ≃+* ℂ) e α N a r (η : _ → Fin r → ℂ), ∀ c ∈ D.X, subringInProof_13 D c α → SubmoduleSpanCondition_4 D e → 0 < N →
  3 ∣ N → BsImpl N (k * a) η → σ Complex.I = Complex.I → (∀ i, σ (c i) = c i) → IdealIndRenameBindData (σ ∘ η c) (η c) → ProConditionSubmoduleCondition_2 σ η →
  TotalDegreeMatrixCondition D (fun z => σ z = z) 1 η (aevalIdentity_18 D a θ) → TotalDegreeMatrixCondition D (fun z => σ z = z) 1 η (aevalIdentity_18 D a (idealMatrix D α k θ)) →
    inrIdentitySubmodule σ fun d => K.idealInProof_4 d k θ θ ∧ ∃ t : ℂ, t ≠ 0 ∧ K.idealInProof_4 d (k * a) η (t • η)
def SubringSubmoduleCompletionCondition : Prop := CharPPerfectFieldCondition F fun D R => SrcCompatAevalIffTgtData F D (MvPolynomialCardCondition_2 D) R → ∀ K Y, subringInProof_5 F Y R → ∀ B ≥ R, ∀ N, subringInProof N B → ∀ σ, subgroupRingAut (casesZero (casesZero F) B) σ →
  inrIdentitySubmodule σ (TwoFamGenSymData (D := D) K Y N)
def ModelSpecCondition_3 : Prop := ∀ D R, mvPowerSeries_3 D R → SubgroupSubgroupOfCarrier F D R ∧ SrcCompatAevalIffTgtData F D (MvPolynomialCardCondition_2 D) R
def MatCondition : Prop := submoduleCompletion F → SubalgebraAddSubgroupCondition F → ValCondition_5 F → SubMembershipSubgroupEquivCondition F → FiniteDimensionalSubringCondition F → MatrixSubalgebraCondition_2 F → SubmoduleIsHomogeneousCondition F →
  (∀ G, submoduleCompletion G → (FiniteDimensionalSubringCondition G → ColIdentityCardCondition G) ∧ (SubmoduleIsHomogeneousCondition G → IsAlgClosedCondition_2 G) ∧ UpdateFielCondition G ∧ MatrixPullCondition G ∧ CasesZeroCondition_2 G) → ModelSpecCondition_3 (casesZero^[9] F)
def ExplicitConstantsFormCondition : Prop := submoduleCompletion F → GaloisActionOnPoints.RCondition → GaloisActionOnPoints.AnalyticAtIsLinearMapCondition → ModelSpecCondition_3 F → MatrixSubalgebraCondition_2 F → MatrixSubringCondition_10 F →
  (∀ G, submoduleCompletion G → SubringValCondition G ∧ BasisAevalIdentityCondition G ∧ SubringValCondition_2 G ∧ SubringSubmoduleCompletionCondition G ∧ HeightCanonCondition G) → GeneralTypeCardCondition (casesZero^[9] F)

end PureShimuraBounds.CanonicalModels
