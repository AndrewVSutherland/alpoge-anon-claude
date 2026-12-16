import Mathlib
import P.SiegelModularVarieties.EtaleCoordinates.SymFderiv
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.SequenceOfBlowupsCondition
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def MvPolynomialSubgroupCondition_15 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (inrIdentitySubmodule g d e)) (Γ : Subgroup (submoduleAddSubmonoid g)), MvPolynomialSubgroupMemZeroLocusData h S Γ → IsPreconnected S → ∀ F F' : inrIdentitySubmodule g d e → ℂ,
    (∀ p ∈ S, AnalyticAt ℂ F p ∧ AnalyticAt ℂ F' p ∧ F p * F' p = 0) → (∀ p ∈ S, F p = 0) ∨ ∀ p ∈ S, F' p = 0
def HscalarEmptyCondition : Prop := AddSubgroupCardCondition → MvPolynomialSubgroupCondition_15
def hcoordEach : Prop := ∀ (m d : Type) [Fintype m] [Fintype d] (Z : Set (m → ℂ)) (i : d → m) (Q : MvPolynomialTotalDegreeCondition_2 d m),
  MvPolynomialEvalCondition_14 Z (fun z => z ∘ i) → (∀ z ∈ Z, ∀ j, subInProof_4 (Q.P j) (z ∘ i) (z j) = 0) →
    ∀ w, MvPolynomial.eval w Q.h ≠ 0 →
      ∃ z ∈ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ Z), z ∘ i = w
def NumberFieldLamCondition : Prop := ∀ (m : Type) [Fintype m] (n : ℕ) (P : Ideal (MvPolynomial m ℂ)) (i : Fin n → m), P.IsPrime →
  MvPolynomialEvalCondition_14 (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) →
    (∀ j, PolynomialMvPolynomialCondition_2 (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j) →
    (∀ f, f ∉ P → ∃ R : MvPolynomial (Fin n) ℂ, R ≠ 0 ∧ ∀ z ∈ MvPolynomial.zeroLocus ℂ P,
      MvPolynomial.eval z f = 0 → MvPolynomial.eval (z ∘ i) R = 0) ∧
    ∀ q : Fin (n + 1) → MvPolynomial m ℂ, ∃ R : MvPolynomial (Fin (n + 1)) ℂ, R ≠ 0 ∧ MvPolynomial.aeval q R ∈ P
def hscalarImpl : Prop := ∀ (g : ℕ) (m d : Type) [Fintype m] [Fintype d] (U : IooCarrierCondition g m) (Q : MvPolynomialTotalDegreeCondition_2 d (m ⊕ Empty))
  (Z : Set (m → ℂ)) (i : d → m), IsClosed Z → Z ⊆ U.x '' U.Ω →
    (∀ z ∈ Z, ∀ j, subInProof_4 (Q.P (.inl j)) (z ∘ i) (z j) = 0) →
    (∀ w, MvPolynomial.eval w Q.h ≠ 0 → ∃ z ∈ Z, z ∘ i = w) →
    ∃ (finsuppStrictBound : d → ℂ) (σ : (d → ℂ) → ZModTailDistSigData g Empty), AnalyticAt ℂ σ finsuppStrictBound ∧
      ∀ᶠ w in 𝓝 finsuppStrictBound, SubMatrixRelEqCases U Q w (σ w) ∧ U.x (σ w).1 ∈ Z ∧ U.x (σ w).1 ∘ i = w
def HscalarIdealCondition : Prop := MvPolynomialIsConnectedCondition → MvPolynomialEvalCondition_16 → hscalarImpl
def FrameCondition_2 : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : IooCarrierCondition g m) (n : ℕ) (P : Ideal (MvPolynomial m ℂ))
  (i : Fin n → m) (h : MvPolynomial (Fin n) ℂ) (S : Set (inrIdentitySubmodule g (Fin n) Empty)) (Γ : Subgroup (submoduleAddSubmonoid g)), P.IsPrime →
    MvPolynomialEvalCondition_14 (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) →
    (∀ j, PolynomialMvPolynomialCondition_2 (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j) → Γ ≤ U.Γ → MvPolynomialSubgroupMemZeroLocusData h S Γ → S.Nonempty →
    (∀ p ∈ S, p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) →
    ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def IdealMvPolynomialCondition_27 : Prop := IdealMvPolynomialCondition_4 → NumberFieldLamCondition → FrameCondition_2
def IdealMvPolynomialCondition_61 : Prop := ∀ (g : ℕ) (m : Type) [Fintype m] (U : IooCarrierCondition g m) (P : Ideal (MvPolynomial m ℂ)), P.IsPrime →
  MvPolynomial.zeroLocus ℂ P ⊆ U.x '' U.Ω → ∃ (n : ℕ) (i : Fin n → m) (h : MvPolynomial (Fin n) ℂ)
    (S : Set (inrIdentitySubmodule g (Fin n) Empty)) (Γ : Subgroup (submoduleAddSubmonoid g)), Γ ≤ U.Γ ∧ MvPolynomialSubgroupMemZeroLocusData h S Γ ∧ IsConnected S ∧
      (∀ p ∈ S, p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ MvPolynomial.zeroLocus ℂ P ∧ U.x p.2.1 ∘ i = p.1) ∧
      ∀ z ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval (z ∘ i) h ≠ 0 → ∃ p ∈ S, U.x p.2.1 = z
def ElimConditionHcoordEachCondition : Prop := ElimCondition_3 → PolynomialMvPolynomialCondition_4 → MvPolynomialAlgebraicNumbers → MatrixIntermediateFieldCondition → AddSubgroupCardCondition → hcoordEach → hscalarImpl → FrameCondition_2 → IdealMvPolynomialCondition_61
def CardMvPolynomialCondition_2 : Prop := ∀ (g M : ℕ) (c₀ : toLexInProof g M) (T : Finset (toLexInProof g M)), T.card = 4 ^ g →
  (∀ f : MvPolynomial (Option (toLexInProof g M)) ℂ, ∃ F ∈ univSubgroup M, ∀ v ∈ submoduleInProof_11 g,
    (F (sym v) ≠ 0 ↔ v ∈ submoduleInProof M c₀ T ∧ MvPolynomial.eval (elimSpanBound M c₀ T v) f ≠ 0)) ∧
  ∀ F ∈ univSubgroup M, ∃ f : MvPolynomial (Option (toLexInProof g M)) ℂ, ∀ v ∈ submoduleInProof M c₀ T,
    (F (sym v) = 0 ↔ MvPolynomial.eval (elimSpanBound M c₀ T v) f = 0)
def ClosedConditionSubmoduleCondition : Prop := ∀ g M 𝒯, MatrixZModCondition g M 𝒯 → ∀ c₀, ∀ T ∈ 𝒯, ∀ W : Set (Pt g), ClosedCondition (univSubgroup M) W →
  (∃ v ∈ submoduleInProof M c₀ T, sym v ∈ W) → ∃ P : Ideal (MvPolynomial (Option (toLexInProof g M)) ℂ), P.IsPrime ∧
    MvPolynomial.zeroLocus ℂ P ⊆ elimSpanBound M c₀ T '' submoduleInProof M c₀ T ∧
    ∀ v ∈ submoduleInProof M c₀ T, (elimSpanBound M c₀ T v ∈ MvPolynomial.zeroLocus ℂ P ↔ sym v ∈ W)
def SubmoduleConditionCondition_9 : Prop := NumberFieldIsCMCondition → CardMvPolynomialCondition_2 → ClosedConditionSubmoduleCondition
def SubmoduleConditionUniformBounds : Prop := EtaleCoordinatesIsOpenCondition → NumberFieldIsCMCondition → SubmoduleSubalgebraSubringCondition → SubmoduleSymCondition → AlgebraicNumbersIsCMCondition → CardMvPolynomialCondition_2 → ClosedConditionSubmoduleCondition → IdealMvPolynomialCondition_61 → MvPolynomialSubgroupCondition_15 → SubmoduleCondition_7 → MvPolynomialSubgroupCondition_20 → SiegelModularVarieties.TorCondition

theorem maxIdentityPairIdentity_2 (maxIdentity : EtaleCoordinatesIsOpenCondition) (fill : IdealMvPolynomialCondition_4) (j2Impl : NumberFieldIsCMCondition) (exactsSubmoduleIdentity : SubmoduleSubalgebraSubringCondition) (coreInProof_12 : SubmoduleSymCondition) (prodEqMul : AlgebraicNumbersIsCMCondition) (mon : SubmoduleCondition_7) (valuationPrimesMulVecLin : MvPolynomialSubgroupCondition_20)
    (elimCondition : ElimCondition_3) (coreInProof_13 : PolynomialMvPolynomialCondition_4) (c1 : MvPolynomialAlgebraicNumbers) (coreInProof_20 : MvPolynomialEvalCondition_16) (coreInProof_10 : MvPolynomialIsConnectedCondition) (coreInProof_11 : MatrixIntermediateFieldCondition) (coreInProof_9 : AddSubgroupCardCondition) (coreInProof_38 : HscalarEmptyCondition) (f1 : hcoordEach)
    (f2 : NumberFieldLamCondition) (f3Impl : HscalarIdealCondition) (f4 : IdealMvPolynomialCondition_27) (zeroLocusInProof_3 : ElimConditionHcoordEachCondition) (f5 : CardMvPolynomialCondition_2) (pairIdentity_2 : SubmoduleConditionCondition_9) (fpImpl : SubmoduleConditionUniformBounds) : SiegelModularVarieties.TorCondition :=
  fpImpl maxIdentity j2Impl exactsSubmoduleIdentity coreInProof_12 prodEqMul f5 (pairIdentity_2 j2Impl f5) (zeroLocusInProof_3 elimCondition coreInProof_13 c1 coreInProof_11 coreInProof_9 f1 (f3Impl coreInProof_10 coreInProof_20) (f4 fill f2)) (coreInProof_38 coreInProof_9) mon valuationPrimesMulVecLin
end SiegelModularVarieties.SequenceOfBlowupsCondition
