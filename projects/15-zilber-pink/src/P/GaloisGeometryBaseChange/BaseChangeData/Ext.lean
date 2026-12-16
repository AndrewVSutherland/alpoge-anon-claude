module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.IntegralMatricesOverCommRings
public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField Kronecker ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

def DerivationIntermediateFieldCondition {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] (b : Module.Basis D ℚ L) (A : ArithmeticGaussianGeometry)
    {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)) : Prop :=
  ∀ a : L, S.map (idealMemAdjoin b (a • (1 : Matrix κ κ L))) ≤ S

abbrev valuationSubringInProof (L : Type) [Field L] [NumberField L] : Type := {p : Pair (𝓞 L) // ValuationCondition L p.P}

structure Ext (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] where
  D : Type
  [mvPolynomialLam : Fintype D]
  [derivationInProof_6 : DecidableEq D]
  ω : Module.Basis D ℤ (𝓞 L)
  b : Module.Basis D ℚ L
  b_eq : ∀ j, b j = (ω j : L)
  A : ArithmeticGaussianGeometry
  deg : ArakelovDegree A
  bGt : deg.NumberFieldAlgebraMapCondition 2000
  exact : PreservesStepJoinsAtPrimes A
  frob : IsFrobeniusRankInvariant A
  W : GaussianGeometry L
  dense : ∀ (κ : Type) [Fintype κ] (S : W.M.Sub κ), ∀ ε > 0, ∃ S', W.IsStepGenerated S' ∧ RealValuedLattice.rankDistance S S' < ε
  e : ∀ (κ : Type) [Fintype κ], BoundedLatticeHom (W.M.Sub κ) (A.M.Sub (κ × D))
  e_inj : ∀ (κ : Type) [Fintype κ], Function.Injective (e κ)
  hCardIdentity : ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), FiniteMassSubmoduleSystem.rank (e κ S) = Fintype.card D * FiniteMassSubmoduleSystem.rank S
  e_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : W.M.Sub κ),
    e κ' (S.map t) = (e κ S).map (idealMemAdjoin b t)
  matrixSub : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : W.M.Sub κ'),
    e κ (S.comap t) = (e κ' S).comap (idealMemAdjoin b t)
  hSIdentity : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)), DerivationIntermediateFieldCondition b A S → ∃ S', e κ S' = S
  eqvInProof_3 : ∀ (g : renamingGroup MixedAlphabetIndex) {κ : Type} [Fintype κ] (S : W.M.Sub κ),
    e κ ((W.act.hom g).app κ S) = (A.act.hom g).app (κ × D) (e κ S)
  ext : ∀ (κ : Type) [Fintype κ], A.M.Sub κ →o W.M.Sub κ
  zEqW : ∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), e κ (ext κ U) = SubmoduleSystem.Sub.pi fun _ : D => U
  hStepIdentity : ∀ (x : PartitionPath MixedAlphabetIndex) (a : ℝ), x.IsFinitelySupportedFiltration → (W.F x).step a = ext Unit ((A.F x).step a)
  submoduleSystemFinrank : ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), W.IsStepGenerated S → A.IsStepGenerated (e κ S)
  submoduleSystem_3 : ∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), A.IsStepGenerated U → W.IsStepGenerated (ext κ U)
  overSpec : (L ≃ₐ[ℚ] L) → ∀ (κ : Type) [Fintype κ], W.M.Sub κ → W.M.Sub κ
  subInProof_71 : ∀ (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ),
    e κ (overSpec σ κ S) = (e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ matrixInProof_214 b σ)
  scalar : ∀ (ℓ : Nat.Primes) {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ) (a : 𝓞 L), a ≠ 0 →
    A.localImageDefectENNReal ℓ (idealMemAdjoin ω (a • (1 : Matrix κ κ (𝓞 L)))) (e κ S) =
      (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (FiniteMassSubmoduleSystem.rank S)
  polynomialIdentityEqFinrankBound : ∀ (P : Nat.Primes), ValuationCondition L P → ∀ (ι : 𝓞 L →+* AlgebraicClosureZMod P) (g : renamingGroup MixedAlphabetIndex) {κ : Type} [Fintype κ]
    [DecidableEq κ] (S : W.M.Sub κ), (A.red P (e κ ((W.act.hom g).app κ S))).map (matrixInProof_108 ω ι κ) =
      ((A.res P).act.hom g).app κ ((A.red P (e κ S)).map (matrixInProof_108 ω ι κ))
  polynomialIdentityIdentity_3 : ∀ (P : Nat.Primes), ValuationCondition L P → ∀ (ι : 𝓞 L →+* AlgebraicClosureZMod P) {κ κ' : Type} [Fintype κ] [Fintype κ']
    [DecidableEq κ] [DecidableEq κ'] (S : W.M.Sub κ) (S' : W.M.Sub κ'),
    (A.red P (e (κ ⊕ κ') (S.directSum S'))).map (matrixInProof_108 ω ι (κ ⊕ κ')) =
      ((A.red P (e κ S)).map (matrixInProof_108 ω ι κ)).directSum ((A.red P (e κ' S')).map (matrixInProof_108 ω ι κ'))
  polynomialIdentityBound : ∀ (P : Nat.Primes), ValuationCondition L P → ∀ (ι : 𝓞 L →+* AlgebraicClosureZMod P) {κ κ' : Type} [Fintype κ] [Fintype κ']
    [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : W.M.Sub κ),
    ((A.red P (e κ S)).map (matrixInProof_108 ω ι κ)).map (t.map ι) ≤ (A.red P (e κ' (S.map (toF t)))).map (matrixInProof_108 ω ι κ')
  hRedIdentity : ∀ (P : Nat.Primes), ValuationCondition L P → ∀ (ι : 𝓞 L →+* AlgebraicClosureZMod P) (U : A.M.Sub Unit),
    (A.red P (e Unit (ext Unit U))).map (matrixInProof_108 ω ι Unit) = A.red P U

attribute [instance] Ext.mvPolynomialLam Ext.derivationInProof_6

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

def onePoint {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) : ℝ := h.deg.deg (h.e κ S) / Fintype.card h.D

def RangeStepCondition (y : h.W.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, h.W.IsStepGenerated (y.step a)

def logCard (p : valuationSubringInProof L) : ℝ := Real.log (p.1.P : ℕ) / Fintype.card h.D

end Ext

structure SubmoduleMaskElimMaskData (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] extends Ext L where
  detEqFromCols : ∀ p : valuationSubringInProof L, PairCondition L (𝓞 L) W.M p.1.P p.1.isPrimeIffEval
  res : ∀ p : valuationSubringInProof L, DepSubalgebraEndDegreeDepData (detEqFromCols p) p.1.ι (A.res p.1.P).M
  finrankBoundEqPolynomialIdentity : ∀ (p : valuationSubringInProof L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ),
    (res p).red S = (A.red p.1.P (e κ S)).map (matrixInProof_108 ω p.1.ι κ)
  aevalEqValuationSubring : ∀ p : valuationSubringInProof L, (detEqFromCols p).T.Action (renamingGroup MixedAlphabetIndex)
  actIdentity_2 : ∀ (p : valuationSubringInProof L) (g : renamingGroup MixedAlphabetIndex) {κ : Type} [Fintype κ] (S : W.M.Sub κ),
    (aevalEqValuationSubring p).app g ((detEqFromCols p).grpOver S) = (detEqFromCols p).grpOver ((W.act.hom g).app κ S)
  appEqLogIdeal : ∀ (p : valuationSubringInProof L) (g : renamingGroup MixedAlphabetIndex) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)),
    ∀ S ∈ (detEqFromCols p).T.C κ, (aevalEqValuationSubring p).app g ((detEqFromCols p).optionEquivLeftEqAeval_3 t S) = (detEqFromCols p).optionEquivLeftEqAeval_3 t ((aevalEqValuationSubring p).app g S)
  hGrpOverIdentity_6 : ∀ (p : valuationSubringInProof L), ∀ U ∈ W.stepSubspaces, ∀ U' ∈ W.stepSubspaces, (detEqFromCols p).grpOver (U ⊔ U') = (detEqFromCols p).grpOver U ⊔ (detEqFromCols p).grpOver U'
  matrixIdentity_85 : ∀ (P : Nat.Primes) (s : Finset (valuationSubringInProof L)), (∀ p ∈ s, p.1.P = P) →
    ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : W.M.Sub κ),
      ∑ p ∈ s, (detEqFromCols p).rankLeMinpoly t S ≤ A.localImageDefectENNReal P (idealMemAdjoin ω t) (e κ S)

namespace SubmoduleMaskElimMaskData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

def surjectiveIffValuation (p : valuationSubringInProof L) : GeometryPlace (h.W.M.Sub Unit) := (h.detEqFromCols p).surjectiveIffValuation

def resInProof (p : valuationSubringInProof L) (y : h.W.M.F) : (h.A.res p.1.P).M.F := (h.res p).resInProof y

end SubmoduleMaskElimMaskData

end ZeroFreeHalfPlane.Field
