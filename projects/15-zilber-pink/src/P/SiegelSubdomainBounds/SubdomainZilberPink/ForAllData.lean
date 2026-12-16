import P.SiegelSubdomainBounds.SubdomainZilberPink.HImageDisjointAckConditionCondition
import P.PureShimuraVarieties.LieLattices.SubgroupFormsCondition

set_option autoImplicit false
noncomputable section
namespace SymplecticEmbeddingZilberPink
open Matrix Complex SubdomainZilberPink SubdomainZilberPink.ColIdentityBallData
open SiegelModularVarieties (Pt matrixSymplecticGroup submoduleAddSubmonoid Lie arithmeticActionImpl den OfRealFromRowsCondition existsSurjectiveMapRingHom pNeEval ofRealIdentity toR derivationInProof IntegralIdentityLogCondition minpolyIdentity)
open PureShimura (LieLattice ad isKillingDistinct pts hermitianDomain complexDimension FrameMatrix IsFrame ArithmeticActionCondition_2 DimCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def sumIffAeval (τ : Pt g) : ℝ := 1 + ((ofRealIdentity τ)ᵀ * ofRealIdentity τ).trace
def castGtDet (𝔥 : Lie g) : Set (Pt g → ℂ) := {f | OpensDifferentiableAtToMulData (existsSurjectiveMapRingHom 𝔥) f ∧ ∃ (C : ℝ) (n : ℕ), ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, ‖f τ‖ ≤ C * sumIffAeval τ ^ n}
def subgroupInProof_19 (𝔥 : Lie g) : Subgroup (submoduleAddSubmonoid g) := Subgroup.closure {δ | matrixInProof_2 𝔥 (matrixInProof_65 δ)}
section
variable (𝔥 : Lie g) {G : Type} [Group G] (a : G → Pt g → Pt g) (j : G → Pt g → ℂ) (ν : Pt g → ℝ)
def mvPolynomialInProof_6 : Prop := ∃ G₀ : Subgroup G, G₀.FiniteIndex ∧ ∀ γ ∈ G₀, ∃ δ ∈ subgroupInProof_19 𝔥, ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, a γ τ = arithmeticActionImpl δ.1 τ
def MvPolynomialIsHomogeneousCondition_2 : Prop := ∃ Λ : Subgroup (subgroupInProof_19 𝔥), Λ.FiniteIndex ∧ ∀ δ ∈ Λ, ∃ γ, ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, a γ τ = arithmeticActionImpl δ.1.1 τ
def ArithmeticSubmoduleMatrixCarrier : Prop := ∃ (C : ℝ) (n : ℕ), 0 < n ∧ ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, 0 < ν τ ∧ 1 ≤ C * ν τ * sumIffAeval τ ^ n ∧ ν τ ^ n * sumIffAeval τ ≤ C
structure CardSubMembershipCondition : Prop where
  sp : SiegelModularVarieties.MatrixMatrixCondition 𝔥
  ne : (existsSurjectiveMapRingHom 𝔥).Nonempty
  mul : ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, a 1 τ = τ ∧ ∀ γ, a γ τ ∈ existsSurjectiveMapRingHom 𝔥 ∧
    ∀ δ, a (δ * γ) τ = a δ (a γ τ) ∧ j (δ * γ) τ = j δ (a γ τ) * j γ τ
  differentiableAtGtTop : ∀ γ, OpensDifferentiableAtToMulData (existsSurjectiveMapRingHom 𝔥) (j γ) ∧ ∀ p q, OpensDifferentiableAtToMulData (existsSurjectiveMapRingHom 𝔥) fun τ => a γ τ p q
  rat : ∀ γ, ∃ (φ : 𝔥 ≃ₗ⁅ℚ⁆ 𝔥) (ψ : matrixSymplecticGroup g ℝ →ₗ[ℝ] matrixSymplecticGroup g ℝ), (∀ A : 𝔥, ψ (toR A.1) = toR (φ A).1) ∧
    ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, ofRealIdentity (a γ τ) = ψ (ofRealIdentity τ)
  aevalIdentity : ∀ γ, ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, ‖j γ τ‖ ^ 2 * ν (a γ τ) = ν τ
  nu : ArithmeticSubmoduleMatrixCarrier 𝔥 ν
  ker : {γ | ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, a γ τ = τ}.Finite
  up : mvPolynomialInProof_6 𝔥 a
def analyticOnInProof (Γ : Subgroup G) : Set (Pt g → ℂ) := {f | ∃ k : ℕ, OpensDifferentiableAtToMulData (existsSurjectiveMapRingHom 𝔥) f ∧
  (∀ γ ∈ Γ, ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, f (a γ τ) = j γ τ ^ k * f τ) ∧ ∃ C : ℝ, ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, ‖f τ‖ ^ 2 * ν τ ^ k ≤ C}
end

def IsOpenDifferentiableOnCondition_2 : Prop := ∀ g (𝔥 : Lie g) τ₀, IntegralIdentityLogCondition 𝔥 τ₀ → (∀ f, OpensDifferentiableAtToMulData (existsSurjectiveMapRingHom 𝔥) f →
    AnalyticOn ℂ (fun τ : Fin g → Fin g → ℂ => f (Matrix.of τ)) {τ | Matrix.of τ ∈ existsSurjectiveMapRingHom 𝔥}) ∧
  ∀ (ι : Type) (f : ι → Pt g → ℂ), (∀ i, OpensDifferentiableAtToMulData (existsSurjectiveMapRingHom 𝔥) (f i)) →
    (∀ R : ℝ, ∃ u : ι → ℝ, Summable u ∧ ∀ i, ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, sumIffAeval τ ≤ R → ‖f i τ‖ ≤ u i) →
      OpensDifferentiableAtToMulData (existsSurjectiveMapRingHom 𝔥) fun τ => ∑' i, f i τ
def SubMembershipClosedCondition : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → Pt g → Pt g) j ν, CardSubMembershipCondition 𝔥 a j ν → ∀ Γ W,
  Closed (existsSurjectiveMapRingHom 𝔥) (analyticOnInProof 𝔥 a j ν Γ) W ↔ Closed (existsSurjectiveMapRingHom 𝔥) (castGtDet 𝔥) W ∧ inrBound a Γ W = W
def CanonicalHeightsSubMembership_2 : Prop := IsOpenDifferentiableOnCondition_2 → SubMembershipClosedCondition
def LieSubgroupCondition : Prop := ∀ g (𝔥 : Lie g) τ₀, IntegralIdentityLogCondition 𝔥 τ₀ →
  BaseRedAlgebraMapOnFunData 𝔥 (fun δ : subgroupInProof_19 𝔥 => arithmeticActionImpl δ.1.1) (fun δ τ => (den δ.1.1 τ).det) 1 ∧ ∀ Γ W,
    Closed (existsSurjectiveMapRingHom 𝔥) (formsImpl 𝔥 (fun δ : subgroupInProof_19 𝔥 => arithmeticActionImpl δ.1.1) (fun δ τ => (den δ.1.1 τ).det) 1 Γ) W ↔
      Closed (existsSurjectiveMapRingHom 𝔥) (castGtDet 𝔥) W ∧ inrBound (fun δ : subgroupInProof_19 𝔥 => arithmeticActionImpl δ.1.1) Γ W = W
def zMembershipLeRfl : Prop := SubringCoreConditionCondition → SubMembershipClosedCondition → LieSubgroupCondition
def DiffContDiffOnDifferentiableOnData : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → Pt g → Pt g) j w, BaseRedAlgebraMapOnFunData 𝔥 a j w →
  ∀ Λ : Subgroup G, Λ.FiniteIndex → SiegelModularVarieties.F.EmptyClosedUnionDimData (existsSurjectiveMapRingHom 𝔥) (formsImpl 𝔥 a j w Λ) ∧ ∀ τ ∈ existsSurjectiveMapRingHom 𝔥,
    ZilberPinkHolds (existsSurjectiveMapRingHom 𝔥) (formsImpl 𝔥 a j w Λ) (ArithmeticActionCondition 𝔥 a Λ) (fun p q => ∃ γ ∈ Λ, q = a γ p) (minpolyIdentity 𝔥 τ)
def CoeffConditionUniformPointsCondition : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → Pt g → Pt g) j ν, CardSubMembershipCondition 𝔥 a j ν → MvPolynomialIsHomogeneousCondition_2 𝔥 a →
  ∀ τ ∈ existsSurjectiveMapRingHom 𝔥, ZilberPinkHolds (existsSurjectiveMapRingHom 𝔥) (analyticOnInProof 𝔥 a j ν ⊤) (ArithmeticActionCondition 𝔥 a ⊤) (fun p q => ∃ γ, q = a γ p) (minpolyIdentity 𝔥 τ)
def ExplicitConstantsFormCondition : Prop := SubMembershipClosedCondition → LieSubgroupCondition → DiffContDiffOnDifferentiableOnData → CoeffConditionUniformPointsCondition

namespace UniformlyEncardCondition
variable {n m : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ} (c : UniformlyEncardCondition L J₀ g m)
def matrixZMod (R : Type) [Field R] (x : Fin n → R) : matrixSymplecticGroup g R := ∑ i, x i • (c.ρ i).map (Rat.cast : ℚ → R)
def matrixInProof_73 (x : Fin n → ℝ) : matrixSymplecticGroup g ℝ := (2 : ℝ) • c.matrixZMod ℝ x + ∑ k, c.t k • toR (c.z k)
def prodMemF : Lie g := LieSubalgebra.lieSpan ℚ _ (Set.range c.ρ ∪ Set.range c.z)
def subringMvPolynomial_3 (τ : Pt g) (x : Fin n → ℝ) : Prop := τ ∈ existsSurjectiveMapRingHom c.prodMemF ∧ SiegelModularVarieties.ofRealIdentity τ = c.matrixInProof_73 x
def ClosedAppSubAppData {Γ : Subgroup (GL (Fin n) ℤ)} (a : Γ → Pt g → Pt g) : Prop := ∀ γ τ x, c.subringMvPolynomial_3 τ x → c.subringMvPolynomial_3 (a γ τ) (PureShimura.arithmeticAction γ.1 x)
end UniformlyEncardCondition
def ForAllDataInProof (P : ∀ {g n m : ℕ} {L : LieLattice n} {J₀ : Fin n → ℝ}, UniformlyEncardCondition L J₀ g m → Prop) : Prop :=
  ∀ g n m (L : LieLattice n) J₀ (c : UniformlyEncardCondition L J₀ g m), J₀ ∈ pts L → P c

def NumberFieldMulVecCondition : Prop := ForAllDataInProof fun {_ n m L J₀} c => IntegralIdentityLogCondition c.prodMemF c.τ₀ ∧ c.subringMvPolynomial_3 c.τ₀ J₀ ∧ complexDimension L J₀ = minpolyIdentity c.prodMemF c.τ₀ ∧ (isKillingDistinct L ℚ).det ≠ 0 ∧
  (∀ A, A ∈ c.prodMemF ↔ ∃ (x : Fin n → ℚ) (y : Fin m → ℚ), A = c.matrixZMod ℚ x + ∑ k, y k • c.z k) ∧
  ∀ (R : Type) [Field R] [CharZero R], Function.Injective (c.matrixZMod R) ∧ Function.Injective (ad L R) ∧ ∀ x y,
    c.matrixZMod R (ad L R x *ᵥ y) = c.matrixZMod R x * c.matrixZMod R y - c.matrixZMod R y * c.matrixZMod R x ∧
    ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x ∧
    x ⬝ᵥ isKillingDistinct L R *ᵥ y = (ad L R x * ad L R y).trace ∧ (ad L R x)ᵀ * isKillingDistinct L R + isKillingDistinct L R * ad L R x = 0
def FamIsAlgClosedCondition : Prop := ForAllDataInProof fun {_ _ _ L J₀} c => ∀ τ ∈ existsSurjectiveMapRingHom c.prodMemF, ∃ x ∈ hermitianDomain L J₀, c.subringMvPolynomial_3 τ x
def ForAllDataFrameCondition_2 : Prop := ForAllDataInProof fun {_ _ _ L J₀} c => ∀ x ∈ hermitianDomain L J₀, ∃ τ, c.subringMvPolynomial_3 τ x
def MatrixIsHomogeneousCondition : Prop := ForAllDataInProof fun {g _ _ L J₀} c => ∃ (B : Pt g → FrameMatrix L J₀) (T : FrameMatrix L J₀ → Fin g → Fin g → ℂ) (d : FrameMatrix L J₀ → ℂ),
  (∀ p q, OpensDifferentiableAtToMulData (existsSurjectiveMapRingHom c.prodMemF) fun τ => B τ p q) ∧ AnalyticOn ℂ T {F | ∃ x, IsFrame L J₀ x F} ∧
  AnalyticOn ℂ d {F | ∃ x, IsFrame L J₀ x F} ∧ ∀ τ x, c.subringMvPolynomial_3 τ x → IsFrame L J₀ x (B τ) ∧
    (of (B c.τ₀))ᴴ * isKillingDistinct L ℂ * of (B τ) = (of (B c.τ₀))ᴴ * isKillingDistinct L ℂ * of (B c.τ₀) ∧
    ∀ F, IsFrame L J₀ x F → of (T F) = τ ∧ ∃ u : Matrix _ _ ℂ, u.det ≠ 0 ∧ of F = of (B τ) * u ∧ d F = u.det
def ForAllDataFrameCondition : Prop := ForAllDataInProof fun {g _ _ L J₀} c => ∀ B : Pt g → FrameMatrix L J₀, (∀ τ x, c.subringMvPolynomial_3 τ x → IsFrame L J₀ x (B τ) ∧
    (of (B c.τ₀))ᴴ * isKillingDistinct L ℂ * of (B τ) = (of (B c.τ₀))ᴴ * isKillingDistinct L ℂ * of (B c.τ₀)) →
  ArithmeticSubmoduleMatrixCarrier c.prodMemF fun τ => ‖((of (B τ))ᴴ * isKillingDistinct L ℂ * of (B τ)).det‖
def ForAllDataSubgroupCondition_2 : Prop := ForAllDataInProof fun {g n _ L J₀} c => ∀ (Γ : Subgroup (GL (Fin n) ℤ)) (a : Γ → Pt g → Pt g),
  (∀ γ ∈ Γ, ArithmeticActionCondition_2 L J₀ γ) → c.ClosedAppSubAppData a → mvPolynomialInProof_6 c.prodMemF a ∧ {γ | ∀ τ ∈ existsSurjectiveMapRingHom c.prodMemF, a γ τ = τ}.Finite
def SubringSpanCondition : Prop := ForAllDataInProof fun {g n _ L J₀} c => ∀ (Γ : Subgroup (GL (Fin n) ℤ)) (a : Γ → Pt g → Pt g),
  DimCondition L J₀ Γ → c.ClosedAppSubAppData a → MvPolynomialIsHomogeneousCondition_2 c.prodMemF a
def UniformBoundsIsTranscendenceBasis : Prop := ForAllDataInProof fun {g n _ L J₀} c => (∀ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) →
    ∃ 𝔨 ≤ c.prodMemF, ∀ τ x, c.subringMvPolynomial_3 τ x → (τ ∈ existsSurjectiveMapRingHom 𝔨 ↔ x ∈ PureShimura.existsSurjectiveMapRingHom L J₀ U)) ∧
  (∀ 𝔨 ≤ c.prodMemF, (existsSurjectiveMapRingHom 𝔨).Nonempty → ∃ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) ∧
    ∀ τ x, c.subringMvPolynomial_3 τ x → (τ ∈ existsSurjectiveMapRingHom 𝔨 ↔ x ∈ PureShimura.existsSurjectiveMapRingHom L J₀ U)) ∧
  ∀ γ, ArithmeticActionCondition_2 L J₀ γ → ∃ (φ : c.prodMemF ≃ₗ⁅ℚ⁆ c.prodMemF) (ψ : matrixSymplecticGroup g ℝ →ₗ[ℝ] matrixSymplecticGroup g ℝ), (∀ A : c.prodMemF, ψ (toR A.1) = toR (φ A).1) ∧
    ∀ x, c.matrixInProof_73 (PureShimura.arithmeticAction γ x) = ψ (c.matrixInProof_73 x)
def AnalyticOnCondition : Prop := IsOpenDifferentiableOnCondition_2 → CoeffConditionUniformPointsCondition → NumberFieldMulVecCondition → FamIsAlgClosedCondition → ForAllDataFrameCondition_2 → MatrixIsHomogeneousCondition → ForAllDataFrameCondition → ForAllDataSubgroupCondition_2 → SubringSpanCondition → UniformBoundsIsTranscendenceBasis → SubgroupFormsCondition

end SymplecticEmbeddingZilberPink
