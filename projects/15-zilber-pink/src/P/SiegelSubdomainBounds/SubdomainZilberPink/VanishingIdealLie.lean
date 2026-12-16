import P.SiegelModularVarieties.AnalyticDiscs.SubgroupPtsCondition
import P.SiegelSubdomainBounds.SubdomainZilberPink.ForAllData
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.ToRToBlocks
import P.SiegelModularVarieties.AnalyticZeroLoci.ZeroLocusAnalyticAt
import P.SiegelModularVarieties.UniformOptimalBounds.HImageDisjoint
import P.SiegelModularVarieties.ThetaSeriesAnalysis.ExtFderiv
import P.EllipticTranscendence.UnlikelyIntersections.PhiPiecewise
import P.SiegelModularVarieties.AnalyticDiscs.ContainsSpecialLinearCardCondition
import P.SiegelModularVarieties.AnalyticDiscs.ContainsSpecialLinearLieCondition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B
open Matrix PureShimura MvPolynomial
open SymplecticEmbeddingZilberPink (UniformlyEncardCondition)
open SiegelModularVarieties (Pt matrixSymplecticGroup Lie toLexInProof pNeEval spanBound adjoinLeSubmodule CoreCondition IdealIndRenameBindData MatrixIsSymmHermiteHermiteData MatrixZModCondition IntegralIdentityLogCondition univFilter_2)
open SiegelOptimalBounds (ContainsSpecialLinearImpl E SubfieldWittVectorCondition MvPolynomialEvalCondition_9)
open SiegelOptimalBounds.U (Sub NcardUnivCondition subringInProof NcardUnivCondition_3)
open InvariantKernel (submonoidEnd_2 intermediateFieldInProof ArithmeticActionDenCondition)

section
variable {D : Dt} {g m : ℕ} (c : UniformlyEncardCondition D.L D.y₀ g m) (τ : MatrixMvPolynomialCondition D.n ℝ → Pt g)
def CondSuccCondition (D : Dt) (R : ℕ) : Prop := ContainsSpecialLinearImpl R ∧ MatrixDerivationCondition D.L R ∧ ∃ y ∈ D.X, ∀ i, |y i| ≤ R
def KInProof : Prop := ∀ x ∈ D.X, c.subringMvPolynomial_3 (τ x) x
def LocPosCondition (q : ℕ) : Prop := ∀ y ∈ D.X, ∀ v ∈ D.pp y, (c.matrixZMod ℝ v ^ 2).trace = q * (v ⬝ᵥ isKillingDistinct D.L ℝ *ᵥ v)
def DimFinrankCondition (D : Dt) (y : MatrixMvPolynomialCondition D.n ℝ) (u : Fin D.n → MatrixMvPolynomialCondition D.n ℚ) : Prop := y ∈ D.X ∧ (∀ k l, ad D.L ℚ (u k) *ᵥ u l = 0) ∧
  y ∈ Submodule.span ℝ (Set.range fun k => isAdicCompleteIdeal (u k))
def IsNeronIsProperCondition (γ : memPts D.n) (δ : SiegelModularVarieties.submoduleAddSubmonoid g) : Prop := γ ∈ D.subMembership 3 ∧ ∀ x ∈ D.X, τ (arithmeticAction γ x) = SiegelModularVarieties.arithmeticActionImpl δ.1 (τ x)
def submoduleRatFunc (M : ℕ) (Λ : Subgroup (memPts D.n)) : Prop := (∀ γ, γ ∈ Λ ↔ ∃ δ ∈ adjoinLeSubmodule g M, IsNeronIsProperCondition τ γ δ) ∧
  ∀ δ ∈ adjoinLeSubmodule g M, ∀ x ∈ D.X, ∀ x' ∈ D.X, τ x' = SiegelModularVarieties.arithmeticActionImpl δ.1 (τ x) → ∃ γ, IsNeronIsProperCondition τ γ δ
def cardIdentity_2 (D : Dt) (f : FrameMatrix D.L D.y₀ → ℂ) : Set (MatrixMvPolynomialCondition D.n ℝ) := {x ∈ D.X | ∀ B, IsFrame D.L D.y₀ x B → f B = 0}
def ArithmeticActionSubmoduleCondition (g R : ℕ) : Prop := ∃ c : ℝ, 0 < c ∧ c⁻¹ ≤ R ∧ ∀ σ ∈ pNeEval g, ∃ γ : SiegelModularVarieties.submoduleAddSubmonoid g, MatrixIsSymmHermiteHermiteData c (SiegelModularVarieties.arithmeticActionImpl γ.1 σ)
def ZModTailDistSigData {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (Δ : ℕ) : Prop := ∀ (U : Submodule ℂ (κ → ℂ)) (F P : Finset A),
  (∀ x ∈ X, θ x ∈ U → ∃ y ∈ F, y ∈ X ∧ IdealIndRenameBindData (θ y) (θ x)) →
  (∀ x ∈ P, x ∈ X ∧ θ x ∈ U ∧ ∀ x' ∈ P, IdealIndRenameBindData (θ x) (θ x') → x = x') → P.card ≤ Δ
def subalgebraMvPolynomial (M a : ℕ) (S V : Set (Pt g)) : Prop := SiegelModularVarieties.ClosedImpl (SiegelModularVarieties.univSubgroup M) V ∧ ∀ Y, Sub M Y → Y ⊆ S → ¬ Y ⊆ V →
  ∃ Θ, SubfieldWittVectorCondition Set.univ a Θ ∧ (∃ σ ∈ Y, eval (spanBound M σ) Θ ≠ 0) ∧ ∀ σ ∈ Y ∩ V, eval (spanBound M σ) Θ = 0
def NcardUnivCondition_2 (M ω : ℕ) (V : Set (Pt g)) : Prop := {W | NcardUnivCondition M V W}.Finite ∧ {W | NcardUnivCondition M V W}.ncard ≤ ω ∧
  ∀ W, NcardUnivCondition M V W → MvPolynomialEvalCondition_9 Set.univ M ω W
end
def FinrankConditionDimCondition (P : ∀ (D : Dt) {g m : ℕ}, UniformlyEncardCondition D.L D.y₀ g m → ℕ → Prop) : Prop :=
  ∀ (D : Dt) g m (c : UniformlyEncardCondition D.L D.y₀ g m) R, CondSuccCondition D R → MatrixCondition_22 c R → P D c R

def CardCondition_2 : Prop := ∀ (a b : Type) [Fintype a] [Fintype b] R (A : Matrix a b ℚ), ContainsSpecialLinearImpl R → Fintype.card a ≤ R → Fintype.card b ≤ R →
  (∀ i j, matrixInProof_38 R (A i j)) → ∃ G : Matrix b a ℚ, A * G * A = A ∧ ∀ i j, matrixInProof_38 (E 1 R) (G i j)
def ValuationConditionLieCondition : Prop := ∀ D R, CondSuccCondition D R → ∃ y u, DimFinrankCondition D y u ∧ ∀ k i, matrixInProof_38 (E 5 R) (u k i)
def CardConditionSubmonoidEndCondition : Prop := CardCondition_2 → ValuationConditionLieCondition
def CardConditionSubmonoidEndCondition_2 : Prop := FinrankConditionDimCondition fun D _ _ _ R => ∃ g m, ∃ (c : UniformlyEncardCondition D.L D.y₀ g m) (q : ℕ), 0 < q ∧ q ≤ E 8 R ∧ MatrixCondition_22 c (E 8 R) ∧ LocPosCondition c q
def CardConditionSubmonoidEndCondition_4 : Prop := CardCondition_2 → ValuationConditionLieCondition → CardConditionSubmonoidEndCondition_2
def SubmonoidEndCardConditionCondition : Prop := FinrankConditionDimCondition fun D _ _ c R => ∀ q τ, 0 < q → LocPosCondition c q → KInProof c τ → ∃ B ≤ E 3 R, submonoidEnd_2 D 1 c.ρ τ B q
def CardConditionCoreConditionCondition : Prop := CardCondition_2 → SubmonoidEndCardConditionCondition
def IsAlgClosedMvPolynomialCondition_2 : Prop := FinrankConditionDimCondition fun _ g _ c R => ∃ N ≤ E 16 R, SiegelModularVarieties.MatrixSubmoduleCondition (c.prodMemF : Set (matrixSymplecticGroup g ℚ)) N
def PolynomialNatDegreeCondition : Prop := FinrankConditionDimCondition fun D g _ c R => ArithmeticActionSubmoduleCondition g R → ∀ τ, KInProof c τ → ∃ N, 0 < N ∧ N ≤ E 20 R ∧ ∀ δ : SiegelModularVarieties.submoduleAddSubmonoid g, CoreCondition N δ.1 1 →
  ∀ x ∈ D.X, ∀ x' ∈ D.X, τ x' = SiegelModularVarieties.arithmeticActionImpl δ.1 (τ x) → ∃ γ, IsNeronIsProperCondition τ γ δ
def CardConditionSubmonoidEndCondition_3 : Prop := CardCondition_2 → IsAlgClosedMvPolynomialCondition_2 → SiegelOptimalBounds.ContainsSpecialLinearCondition_5 → PolynomialNatDegreeCondition
def ContainsSpecialLinearCardCondition : Prop := ∀ D g r τ (B q N R : ℕ) Λ, CondSuccCondition D R → submonoidEnd_2 (g := g) D 1 r τ B q → ArithmeticActionSubmoduleCondition g R → g ≤ R → B ≤ R → q ≤ R → 0 < N → N ≤ R →
  (∀ γ ∈ Λ, ArithmeticActionCondition_2 D.L D.y₀ γ) → (∀ γ δ, CoreCondition N δ.1 1 → IsNeronIsProperCondition τ γ δ → γ ∈ Λ) → Index D.L D.y₀ Λ (E 12 R)

def SubmonoidEndIntermediateField_3 : Prop := ∀ D g r τ (B q : ℕ) y u, submonoidEnd_2 (g := g) D 1 r τ B q → DimFinrankCondition D y u → ∃ 𝒥, intermediateFieldInProof D 1 τ (2 * q) 1 𝒥
def CardFactorialCondition : Prop := ∀ g M 𝒯, MatrixZModCondition g M 𝒯 → ArithmeticActionDenCondition g M (8 * M ^ 2 * (Fintype.card (toLexInProof g M)).factorial) ∧
  ∀ δ : SiegelModularVarieties.submoduleAddSubmonoid g, CoreCondition (2 * M ^ 2) δ.1 1 → δ ∈ adjoinLeSubmodule g M
def SubMembershipIsFormCondition : Prop := ∀ D : Dt, ∀ Γ ≤ D.subMembership 1, ∀ k Z, (∃ f, IsForm D.L D.y₀ Γ k f ∧ Z = cardIdentity_2 D f) ↔
  ∃ f, D.OpensDifferentiableAtToMulData f ∧ mvPolynomialInProof_2.matrixInProof_18 D Γ k f ∧ AutomorphicForms.Bd D k f ∧ Z = {x ∈ D.X | f x = 0}
def FrameElimCondition_2 (P : ∀ (D : Dt) {g m : ℕ}, UniformlyEncardCondition D.L D.y₀ g m → (MatrixMvPolynomialCondition D.n ℝ → Pt g) → ℕ → Subgroup (memPts D.n) → ℕ → ℕ → Prop) : Prop :=
  ∀ (D : Dt) g m (c : UniformlyEncardCondition D.L D.y₀ g m) τ M 𝒯 Λ p b 𝒥, KInProof c τ → MatrixZModCondition g M 𝒯 → 3 ∣ M → submoduleRatFunc τ M Λ → 0 < p → 0 < b → Even b →
    ArithmeticActionDenCondition g M b → intermediateFieldInProof D 1 τ p 1 𝒥 → P D c τ M Λ p b
def EvalInlCondition : Prop := FrameElimCondition_2 fun D g _ _ τ M Λ p b => ∀ ω W, MvPolynomialEvalCondition_9 Set.univ M ω W → CutOutInWeight D.L D.y₀ Λ (p * b * (ω + 4 ^ g)) {x ∈ D.X | τ x ∈ W}
def IsFormCardIdentityCondition : Prop := SubMembershipIsFormCondition → EvalInlCondition
def IsFormCardIdentityCondition_2 : Prop := FrameElimCondition_2 fun D _ _ c τ M Λ _ b => ∀ k f, IsForm D.L D.y₀ Λ k f →
  ∃ u, SubdomainZilberPink.SpanBoundBddMvPolynomialLieData (SiegelModularVarieties.existsSurjectiveMapRingHom c.prodMemF) M (2 * b * k) u ∧ ∀ x ∈ D.X, u (τ x) = 0 ↔ x ∈ cardIdentity_2 D f
def VanishingIdealCondition : Prop := SubMembershipIsFormCondition → IsFormCardIdentityCondition_2

def IdealMvPolynomialCondition_3 : Prop := ∀ g M b₀ b₁ b N (𝔥 : Lie g) σ, SiegelOptimalBounds.ValuationCondition g M b₀ → SiegelOptimalBounds.SubmoduleCardCondition_13 g M b₁ → b₀ ≤ b → b₁ ≤ b →
  SiegelOptimalBounds.FlipConditionCondition g (1 / SiegelModularVarieties.N.polynomialIdentity g) b → IntegralIdentityLogCondition 𝔥 σ → SiegelModularVarieties.MatrixSubmoduleCondition (𝔥 : Set (matrixSymplecticGroup g ℚ)) N → N ≤ b → ZModTailDistSigData (SiegelModularVarieties.existsSurjectiveMapRingHom 𝔥) (spanBound M) (E 2 b)
def MvPolynomialEvalCondition_25 : Prop := SiegelOptimalBounds.SubmoduleSubmoduleExtCondition → ModularOptimalSubvarieties.SubmoduleCardCondition_6 → IdealMvPolynomialCondition_3
def CharZeroFamCondition : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (h : MvPolynomial κ ℂ) Δ, (∃ x ∈ X, eval (θ x) h ≠ 0) →
  ZModTailDistSigData X θ Δ → let G := fun b (u : A → ℂ) => mvPolynomialInProof_2.distBound_5 (Sum.elim (fun _ => 1) fun _ : Unit => b) (fun x => Sum.elim (θ x) fun _ => u x) X
  let Ok := fun b (u : A → ℂ) => (∀ x ∈ X, ∀ x' ∈ X, ∀ s : ℂ, θ x' = s • θ x → u x' = s ^ b * u x) ∧
    (∃ C : ℝ, ∀ x ∈ X, ‖u x‖ ≤ C * ‖θ x‖ ^ b) ∧ (vanishingIdeal ℂ (G b u)).IsPrime ∧
    ∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ (G b u)), eval (z ∘ Sum.inl) h ≠ 0 → z ∈ G b u
  ∃ (d : ℕ) (S : Matrix (Fin d) κ ℂ), (∀ k (P : MvPolynomial (Fin d) ℂ), P.IsHomogeneous k → (∀ x ∈ X, eval (S *ᵥ θ x) P = 0) → P = 0) ∧
    ∀ b u, Ok b u → ∃ Q : Polynomial (MvPolynomial (Fin d) ℂ), Q.Monic ∧ Q.natDegree ≤ Δ ∧
      (∀ j, (Q.coeff j).IsHomogeneous ((Q.natDegree - j) * b)) ∧ ∀ x ∈ X, Q.eval₂ (eval (S *ᵥ θ x)) (u x) = 0
def coreCondition_5 : Prop := Z.IdealMvPolynomialCondition_7 → CharZeroFamCondition
def LieSubringCondition_6 : Prop := ∀ g M (𝔥 : Lie g) σ Δ, subringInProof g M → IntegralIdentityLogCondition 𝔥 σ → ZModTailDistSigData (SiegelModularVarieties.existsSurjectiveMapRingHom 𝔥) (spanBound M) Δ →
  let S := SiegelModularVarieties.fixedFieldMemIcc (adjoinLeSubmodule g M) (SiegelModularVarieties.existsSurjectiveMapRingHom 𝔥)
  (∃ Z, MvPolynomialEvalCondition_9 Set.univ M Δ Z ∧ NcardUnivCondition M Z S) ∧ ∀ b u, SubdomainZilberPink.SpanBoundBddMvPolynomialLieData (SiegelModularVarieties.existsSurjectiveMapRingHom 𝔥) M b u →
    subalgebraMvPolynomial M (Δ * b) S (SiegelModularVarieties.fixedFieldMemIcc (adjoinLeSubmodule g M) {σ ∈ SiegelModularVarieties.existsSurjectiveMapRingHom 𝔥 | u σ = 0})
def SubMembershipSubringCondition_2 : Prop := CharZeroFamCondition → LieSubringCondition_6
def ElimInrAckCondition : Prop := ∀ g M, 0 < M → SiegelOptimalBounds.subMembership g ∣ M → subringInProof g M ∧ SiegelOptimalBounds.SubmoduleCardCondition_13 g M (E 23 M) ∧
  ∀ δ (V : Set (Pt g)), MvPolynomialEvalCondition_9 Set.univ M δ V → NcardUnivCondition_2 M (ack 8 (δ + M + 3)) V
def SubringContainsSpecialLinear_4 : Prop := ∀ g M a (C : ℕ → ℕ) (S V : Set (Pt g)), subringInProof g M → Monotone C → (∀ x, x ≤ C x) →
  (∀ δ (V : Set (Pt g)), MvPolynomialEvalCondition_9 Set.univ M δ V → NcardUnivCondition_2 M (C δ) V) → Sub M S → MvPolynomialEvalCondition_9 Set.univ M a S → V ⊆ S → subalgebraMvPolynomial M a S V →
    NcardUnivCondition_2 M (C^[g ^ 2 + 2] a ^ (g ^ 2 + 2)) V

def CharZeroIsAlgClosedCondition_3 : Prop := ∀ (D : Dt) g m (c : UniformlyEncardCondition D.L D.y₀ g m) τ M Λ (a w F : ℕ → ℕ), KInProof c τ → subringInProof g M → submoduleRatFunc τ M Λ → Monotone a →
  (∀ x, x ≤ w x) → (∀ ω W, MvPolynomialEvalCondition_9 Set.univ M ω W → CutOutInWeight D.L D.y₀ Λ (w ω) {x ∈ D.X | τ x ∈ W}) →
  (∀ k f, IsForm D.L D.y₀ Λ k f → subalgebraMvPolynomial M (a k) (SiegelModularVarieties.fixedFieldMemIcc (adjoinLeSubmodule g M) (SiegelModularVarieties.existsSurjectiveMapRingHom c.prodMemF)) (SiegelModularVarieties.fixedFieldMemIcc (adjoinLeSubmodule g M) (τ '' cardIdentity_2 D f))) →
  (∀ δ, ∀ V ⊆ SiegelModularVarieties.fixedFieldMemIcc (adjoinLeSubmodule g M) (SiegelModularVarieties.existsSurjectiveMapRingHom c.prodMemF), subalgebraMvPolynomial M (a δ) (SiegelModularVarieties.fixedFieldMemIcc (adjoinLeSubmodule g M) (SiegelModularVarieties.existsSurjectiveMapRingHom c.prodMemF)) V → NcardUnivCondition_2 M (F δ) V) →
    OptimalBound D.L D.y₀ Λ fun δ => w (F δ)
def GaussianRealDistCondition : Prop := ∀ (D : Dt) Γ, DimCondition D.L D.y₀ Γ → SiegelModularVarieties.F.EmptyClosedUnionDimData D.X (mvPolynomialInProof_2.coeffEqSign D Γ) ∧ WellDefined D.L D.y₀ Γ
def SubgroupMemPtsCondition : Prop := ∀ (D : Dt) (Γ₀ Λ : Subgroup (memPts D.n)) i δ V, Index D.L D.y₀ Γ₀ i → Γ₀ ≤ Λ → Λ ≤ D.subMembership 1 →
  (∀ γ ∈ Λ, ∀ β ∈ Γ₀, γ * β * γ⁻¹ ∈ Γ₀) → CutOutInWeight D.L D.y₀ Γ₀ δ V →
    (∀ γ ∈ Λ, CutOutInWeight D.L D.y₀ Γ₀ δ (arithmeticAction γ '' V)) ∧ CutOutInWeight D.L D.y₀ Λ (i ^ 2 * δ) (fixedFieldMemIcc Λ V)
def OneCardCondition : Prop := ∀ (D : Dt) Λ Γ R (C : ℕ → ℕ), ContainsSpecialLinearImpl R → Index D.L D.y₀ Λ R → Index D.L D.y₀ Γ R → Monotone C →
  OptimalBound D.L D.y₀ Λ C → OptimalBound D.L D.y₀ Γ fun δ => E 1 (C (E 1 (δ + R)) + R)
def CanonicalHeightsBaseCondition_2 : Prop := GaussianRealDistCondition → SubgroupMemPtsCondition → OneCardCondition
def HImageDisjointAckConditionCondition : Prop := ValuationConditionLieCondition → CardConditionSubmonoidEndCondition_2 → SubmonoidEndCardConditionCondition → IsAlgClosedMvPolynomialCondition_2 → PolynomialNatDegreeCondition → ContainsSpecialLinearCardCondition → SubmonoidEndIntermediateField_3 → CardFactorialCondition → EvalInlCondition → IsFormCardIdentityCondition_2 → IdealMvPolynomialCondition_3 → LieSubringCondition_6 → ElimInrAckCondition → SubringContainsSpecialLinear_4 → CharZeroIsAlgClosedCondition_3 → OneCardCondition →
  SiegelOptimalBounds.SubMembershipValuationCondition → SiegelOptimalBounds.ContainsSpecialLinearCondition_5 → SubgroupPtsCondition_5

end PureShimuraBounds.B
