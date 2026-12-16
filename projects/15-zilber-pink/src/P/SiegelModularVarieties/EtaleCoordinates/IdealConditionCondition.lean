import Mathlib
import P.SiegelModularVarieties.SiegelSpaceAction.SymFromRows
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.SequenceOfBlowupsCondition
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def NormedAddCommGroupNormedSpace_3 : Prop := ∀ (p : Type) [Fintype p] [DecidableEq p] (Λ : Submodule ℤ (p → ℤ)),
  ∃ (r : ℕ) (B : Matrix p (Fin r) ℤ), (∀ b, b ∈ Λ ↔ ∃ c, b = B *ᵥ c) ∧
    Function.Injective (B.map (Int.cast : ℤ → ℝ)).mulVec ∧
    ∀ M M' : Matrix p p ℤ, M * M' = 1 → (∀ b ∈ Λ, M *ᵥ b ∈ Λ ∧ M' *ᵥ b ∈ Λ) →
      ∃ C : Matrix (Fin r) (Fin r) ℤ, M * B = B * C ∧ C.det ^ 2 = 1
structure SubmoduleAnalyticOnNhdAnalyticAtIs {g : ℕ} (φ : submoduleInProof_9 g → ℝ) : Prop where
  analyticAtGtPolynomial : AnalyticOnNhd ℝ φ (submoduleInProof_11 g)
  sub : ∀ (τ : ℂ → submoduleInProof_9 g) (u : ℂ), AnalyticAt ℂ τ u → τ u ∈ submoduleInProof_11 g → 0 ≤ relativeInequalityAtDet (fun z => φ (τ z)) u
  matrixEqFinitePlace : ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ submoduleInProof_11 g, ∀ X : ℝ, 2 ≤ X → (∀ i j, |castAddNatAdd v i j| ≤ X) → φ v ≤ C * Real.log X
def NormedAddCommGroupNormedSpace_10 : Prop := ∀ (g : ℕ) (p r : Type) [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
  (R : MatrixMatrixMvPolynomialSymData g p) (B : Matrix p r ℝ), Function.Injective B.mulVec →
    SubmoduleAnalyticOnNhdAnalyticAtIs (fun v => logDet_2 (matrixMvPolynomial_6 R.Hp (castAddNatAdd v)) B) ∧
    ∀ (τ : ℂ → submoduleInProof_9 g) (u : ℂ), AnalyticAt ℂ τ u → τ u ∈ submoduleInProof_11 g →
      relativeInequalityAtDet (fun z => logDet_2 (matrixMvPolynomial_6 R.Hp (castAddNatAdd (τ z))) B) u = 0 →
      ∃ C : Matrix r r ℝ, R.matrixInProof_114 (matrixInProof_35 ℝ (fun z => castAddNatAdd (τ z)) u 1) * B = B * C
def existsBoundOfContinuousOnMap : Prop := U1Impl → IdealCondition → submoduleMatrix_9 → NormedAddCommGroupNormedSpace_10
def MvPolynomialSubgroupCondition_35 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (inrIdentitySubmodule g d e)) (Γ : Subgroup (submoduleAddSubmonoid g)), MvPolynomialSubgroupMemZeroLocusData h S Γ → ∀ (g' : ℕ) (X : PderivGtCondition S Γ g'), ∀ φ : submoduleInProof_9 g' → ℝ, SubmoduleAnalyticOnNhdAnalyticAtIs φ →
    (∀ γ : Γ, ∀ v ∈ submoduleInProof_11 g', φ (submoduleInProof_13 (X.π γ) v) = φ v) → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f HsInProof →
    (∀ u ∈ HsInProof, MvPolynomial.eval (f u) h ≠ 0) → ∃ C : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im →
      ∀ q, (f u, q) ∈ S → φ (X.pr q.1) ≤ C + C * Real.log u.im
def SubgroupMvPolynomialCondition_3 : Prop := SubmoduleSubalgebraSubringCondition → MvPolynomialSubgroupCondition_4 → subgroupInProof_7 → MvPolynomialSubgroupCondition_35
def MvPolynomialSubgroupCondition_39 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (inrIdentitySubmodule g d e)) (Γ : Subgroup (submoduleAddSubmonoid g)), MvPolynomialSubgroupMemZeroLocusData h S Γ → S.Nonempty →
    ∀ (g' : ℕ) (X : PderivGtCondition S Γ g'), ∀ φ : submoduleInProof_9 g' → ℝ, SubmoduleAnalyticOnNhdAnalyticAtIs φ →
    (∀ γ : Γ, ∀ v ∈ submoduleInProof_11 g', φ (submoduleInProof_13 (X.π γ) v) = φ v) →
    ∃ c : ℝ, ∀ w, MvPolynomial.eval w h ≠ 0 → ∃ q, (w, q) ∈ S ∧ φ (X.pr q.1) = c
def MvPolynomialSubgroupCondition_32 : Prop := MatrixIntermediateFieldCondition_3 → ModelClosedConditionCondition_2 → MvPolynomialSubgroupCondition_35 → MvPolynomialSubgroupCondition_39
def MvPolynomialSubgroupCondition_27 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (inrIdentitySubmodule g d e)) (Γ : Subgroup (submoduleAddSubmonoid g)), MvPolynomialSubgroupMemZeroLocusData h S Γ →
    ∀ (g' : ℕ) (X : PderivGtCondition S Γ g'), ∀ (φ : submoduleInProof_9 g' → ℝ) (c : ℝ), ContinuousOn φ (submoduleInProof_11 g') →
    (∀ γ : Γ, ∀ v ∈ submoduleInProof_11 g', φ (submoduleInProof_13 (X.π γ) v) = φ v) →
    (∀ w, MvPolynomial.eval w h ≠ 0 → ∃ q, (w, q) ∈ S ∧ φ (X.pr q.1) = c) →
    ∃ finsuppStrictBound σ, AnalyticAt ℂ σ finsuppStrictBound ∧ ∀ᶠ w in 𝓝 finsuppStrictBound, (w, σ w) ∈ S ∧ φ (X.pr (σ w).1) = c
def MvPolynomialSubgroupCondition_38 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (inrIdentitySubmodule g d e)) (Γ : Subgroup (submoduleAddSubmonoid g)), MvPolynomialSubgroupMemZeroLocusData h S Γ → IsPreconnected S →
    ∀ (g' : ℕ) (X : PderivGtCondition S Γ g'), ∀ L : Submodule ℝ (matrixSymplecticGroup g' ℝ),
    (∃ finsuppStrictBound σ, AnalyticAt ℂ σ finsuppStrictBound ∧ ∀ᶠ w in 𝓝 finsuppStrictBound, (w, σ w) ∈ S ∧
      ∀ z : d → ℂ, matrixInProof_35 ℝ (fun y => castAddNatAdd (X.pr (σ y).1)) w z ∈ L) →
    ∀ p ∈ S, ∀ p' ∈ S, castAddNatAdd (X.pr p.2.1) - castAddNatAdd (X.pr p'.2.1) ∈ L
def IdealConditionMvPolynomialCondition : Prop := IdealCondition → AddSubgroupCardCondition → MvPolynomialSubgroupCondition_38
def IntermediateFieldSubgroupEquiv : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (inrIdentitySubmodule g d e)) (Γ : Subgroup (submoduleAddSubmonoid g)), MvPolynomialSubgroupMemZeroLocusData h S Γ → IsConnected S →
    ∀ (g' : ℕ) (X : PderivGtCondition S Γ g'), ∀ (p : Type) [Fintype p] [DecidableEq p] (R : MatrixMatrixMvPolynomialSymData g' p) (Λ : Submodule ℤ (p → ℤ)),
    (∀ γ : Γ, ∀ b ∈ Λ, R.ρ (X.π γ) *ᵥ b ∈ Λ) → ∀ q ∈ S, ∀ q' ∈ S, ∀ b ∈ Λ,
      R.matrixInProof_114 (castAddNatAdd (X.pr q.2.1) - castAddNatAdd (X.pr q'.2.1)) *ᵥ (fun i => (b i : ℝ)) ∈
        Submodule.span ℝ ((fun (b : p → ℤ) i => (b i : ℝ)) '' (Λ : Set (p → ℤ)))
def IdealConditionSubgroupCondition : Prop := IdealCondition → NormedAddCommGroupNormedSpace_3 → NormedAddCommGroupNormedSpace_10 → MvPolynomialSubgroupCondition_39 → MvPolynomialSubgroupCondition_27 → MvPolynomialSubgroupCondition_38 → IntermediateFieldSubgroupEquiv
def MvPolynomialSubgroupCondition_43 {g : ℕ} (Γ : Subgroup (submoduleAddSubmonoid g)) (a : matrixSymplecticGroup g ℝ) : Prop :=
  ∃ (s : Finset (submoduleAddSubmonoid g)) (c : submoduleAddSubmonoid g → ℝ), (∀ γ ∈ s, γ ∈ Γ) ∧
    ∀ b : matrixSymplecticGroup g ℝ, a * b - b * a = ∑ γ ∈ s, c γ • castMatrixMatrix ℝ γ b
def NormedAddCommGroupNormedSpace_6 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (inrIdentitySubmodule g d e)) (Γ : Subgroup (submoduleAddSubmonoid g)), MvPolynomialSubgroupMemZeroLocusData h S Γ → IsConnected S →
    ∀ (g' : ℕ) (X : PderivGtCondition S Γ g'), ∀ q ∈ S, ∀ q' ∈ S,
      MvPolynomialSubgroupCondition_43 X.π.range (castAddNatAdd (X.pr q.2.1) - castAddNatAdd (X.pr q'.2.1))
def submoduleMatrix_55 : Prop := MatrixIdealConditionCondition → BlockDiagonalMatrixCondition → IntermediateFieldSubgroupEquiv → NormedAddCommGroupNormedSpace_6

def IsOpenIsConnectedCondition_3 : Prop := ∀ (g : ℕ) (U : Set (matrixSymplecticGroup g ℚ)) (a : matrixSymplecticGroup g ℝ),
  a ∈ submoduleInProof_81 U ↔ ∀ l : ℝ →ₗ[ℚ] ℚ, a.map l ∈ Submodule.span ℚ U
def IsOpenIsConnectedCondition_4 : Prop := ∀ (g : ℕ) (Γ : Subgroup (submoduleAddSubmonoid g)) (a : matrixSymplecticGroup g ℝ) (l : ℝ →ₗ[ℚ] ℚ),
  (MvPolynomialSubgroupCondition_43 Γ a → CastCondition ℚ Γ (a.map l)) ∧ (MatrixMatrixCondition a → MatrixMatrixCondition (a.map l))
def SubgroupLieSubalgebraCondition : Prop := ∀ (g : ℕ) (Γ : Subgroup (submoduleAddSubmonoid g)),
  (∃ L : LieSubalgebra ℚ (matrixSymplecticGroup g ℚ), ∀ a, a ∈ L ↔ MatrixMatrixCondition a ∧ CastCondition ℚ Γ a) ∧
  ∀ a, CastCondition ℚ Γ a → CastCondition ℝ Γ a ∧ CastCondition ℂ Γ a
def LieSubalgebraSubmoduleCondition : Prop := ∀ (g : ℕ) (𝔫 : LieSubalgebra ℚ (matrixSymplecticGroup g ℚ)),
  (∀ a ∈ submoduleInProof_81 (𝔫 : Set (matrixSymplecticGroup g ℚ)), ∀ b ∈ submoduleInProof_81 (𝔫 : Set (matrixSymplecticGroup g ℚ)),
    a * b - b * a ∈ submoduleInProof_81 (𝔫 : Set (matrixSymplecticGroup g ℚ))) ∧
  ((∀ a ∈ 𝔫, MatrixMatrixCondition a) → ∀ a ∈ submoduleInProof_81 (𝔫 : Set (matrixSymplecticGroup g ℚ)), MatrixMatrixCondition a)
def SubmoduleConditionSubgroupCondition : Prop := LamAlgebraicNumbersCondition → IdealCondition → NormedAddCommGroupNormedSpace_6 → IsOpenIsConnectedCondition_3 → IsOpenIsConnectedCondition_4 → SubgroupLieSubalgebraCondition → SubmoduleCondition_7
def BallEncardCondition : Prop := ∀ (g : ℕ) (J : matrixSymplecticGroup g ℝ) (L : Submodule ℝ (matrixSymplecticGroup g ℝ)), MatrixPosDefCondition_9 J → (∀ a ∈ L, MatrixMatrixCondition a) →
  (∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) → SubMatrixLowRelEqCases J L → L ⊓ pp J ≤ singleIdentity_5 (L : Set (matrixSymplecticGroup g ℝ))
def TopologicalSpaceSubmoduleCondition : Prop := ∀ (g : ℕ) (X : Type) [TopologicalSpace X] (s : Set X) (J : X → matrixSymplecticGroup g ℝ)
  (L : Submodule ℝ (matrixSymplecticGroup g ℝ)), IsPreconnected s → ContinuousOn J s →
    (∀ x ∈ s, J x * J x = -1 ∧ SubMatrixLowRelEqCases (J x) L) → ∀ x ∈ s, ∀ y ∈ s,
      Module.finrank ℝ ↥(L ⊓ pp (J x)) = Module.finrank ℝ ↥(L ⊓ pp (J y))
def SubmoduleOfRealCondition : Prop := ∀ (g : ℕ), ∀ τ ∈ pNeEval g, ∀ (L : Submodule ℝ (matrixSymplecticGroup g ℝ)) (E : Submodule ℂ (Pt g)),
  L ≤ pp (Jm τ) → (∀ a ∈ L, ev τ (a.map ofReal) ∈ E) → Module.finrank ℝ L ≤ 2 * Module.finrank ℂ E
def SubmoduleSingleIdentityCondition : Prop := LamAlgebraicNumbersCondition → SubmoduleOfRealCondition
def BallDifferentiableOnCondition : Prop := ∀ (g : ℕ) (J : matrixSymplecticGroup g ℝ) (L : Submodule ℝ (matrixSymplecticGroup g ℝ)), J * J = -1 →
  (∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) → SubMatrixLowRelEqCases J L →
    SubMatrixLowRelEqCases J ((L ⊓ pp J) ⊔ singleIdentity_5 ((L ⊓ pp J : Submodule ℝ _) : Set (matrixSymplecticGroup g ℝ))) ∧
    ∀ b ∈ L, SubMatrixLowRelEqCases b ((L ⊓ pp J) ⊔ singleIdentity_5 ((L ⊓ pp J : Submodule ℝ _) : Set (matrixSymplecticGroup g ℝ)))
def MvPolynomialSubgroupCondition_20 : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (inrIdentitySubmodule g d e)) (Γ : Subgroup (submoduleAddSubmonoid g)), MvPolynomialSubgroupMemZeroLocusData h S Γ → IsConnected S →
    ∀ (g' : ℕ) (X : PderivGtCondition S Γ g'), ∀ 𝔫, MonomialTotalDegreeCondition ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫 →
    ∀ p ∈ S, ∀ 𝔪 : LieSubalgebra ℚ (matrixSymplecticGroup g' ℚ),
      submoduleInProof_81 (𝔫 : Set (matrixSymplecticGroup g' ℚ)) ⊓ pp (castAddNatAdd (X.pr p.2.1)) ≤ submoduleInProof_81 (𝔪 : Set (matrixSymplecticGroup g' ℚ)) → 𝔫 ≤ 𝔪
def IdealConditionCondition : Prop := LamAlgebraicNumbersCondition → IdealCondition → SubmoduleIdealConditionCondition → MvPolynomialSubgroupCondition_38 → LieSubalgebraSubmoduleCondition → TopologicalSpaceSubmoduleCondition → BallDifferentiableOnCondition → MvPolynomialSubgroupCondition_20

theorem submoduleCondition_10 (u1 : U1Impl) (primrecGtUnpair : SymCondition_2) (j1Impl : LamAlgebraicNumbersCondition) (j2Impl : NumberFieldIsCMCondition) (exactsSubmoduleIdentity : IdealConditionIsOpenCondition) (hValuationSubringGtPowerSeries : submoduleMatrixIdealCondition_2) (hPowerSeriesGt : IdealConditionMatrixCondition) (sumBound : IdealConditionBlockDiagonalCondition)
    (hs : BlockDiagonalMatrixCondition) (comapIdentityLeMul : MatrixPosDefCondition_5) (k1Impl : submoduleMatrix_31) (coreInProof_48 : NormedAddCommGroupNormedSpace_5) (k2Impl : DifferentiableOnMapsToCondition_2) (coreInProof_51 : DifferentiableOnMapsToCondition) (k3 : subgroupInProof_36) (coreInProof_10 : MvPolynomialIsConnectedCondition)
    (powBoundLeTrans : MvPolynomialSubgroupCondition_11) (coreInProof_9 : MvPolynomialSubgroupCondition_14) (analyticOnNhdInProof_2 : MvPolynomialSubgroupCondition_19) (analyticOnNhdInProof_3 : MvPolynomialSubgroupCondition_18) (coreInProof_29 : NormedAddCommGroupNormedSpace_3) (coreInProof_33 : existsBoundOfContinuousOnMap) (coreInProof_55 : SubgroupMvPolynomialCondition_3)
    (coreInProof_56 : MvPolynomialSubgroupCondition_32) (coreInProof_49 : MvPolynomialSubgroupCondition_27) (coreInProof_47 : IdealConditionMvPolynomialCondition) (k4 : IdealConditionSubgroupCondition) (k5 : submoduleMatrix_55) (coreInProof_32 : IsOpenIsConnectedCondition_3) (coreInProof_36 : IsOpenIsConnectedCondition_4)
    (coreInProof_8 : SubgroupLieSubalgebraCondition) (mon : SubmoduleConditionSubgroupCondition) : SubmoduleCondition_7 :=
  have hAnalyticAt := hValuationSubringGtPowerSeries u1 j1Impl j2Impl
  mon j1Impl hAnalyticAt (k5 (sumBound u1 j1Impl j2Impl hAnalyticAt (hPowerSeriesGt u1 j1Impl hAnalyticAt)) hs
    (k4 hAnalyticAt coreInProof_29 (coreInProof_33 u1 hAnalyticAt (k1Impl u1 (primrecGtUnpair u1) comapIdentityLeMul))
      (coreInProof_56 (powBoundLeTrans coreInProof_10) (k2Impl coreInProof_48) (coreInProof_55 (exactsSubmoduleIdentity u1) (analyticOnNhdInProof_3 (exactsSubmoduleIdentity u1) (analyticOnNhdInProof_2 (exactsSubmoduleIdentity u1))) (k3 coreInProof_51))) coreInProof_49
      (coreInProof_47 hAnalyticAt (coreInProof_9 (exactsSubmoduleIdentity u1))))) coreInProof_32 coreInProof_36 coreInProof_8
end SiegelModularVarieties.SequenceOfBlowupsCondition
