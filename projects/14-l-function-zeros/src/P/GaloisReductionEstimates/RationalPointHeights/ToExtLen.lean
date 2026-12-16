module

public import P.GaloisReductionEstimates.RationalPointHeights.ModelCondition
public import P.GaloisReductionEstimates.LiftingModels.Height
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.GaussianGeometryIsDense
public import P.Framework.GaussianModels.StepRankIntegrals.ClosedSubmoduleSystemAction
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ComapSubmodule2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure ExtSpecSubgroupEquivToExtData (h : Ext L) where
  φ : h.W.M.F → h.W.M.F
  spec : ∀ I : Finset MixedAlphabetIndex, ∃ g : renamingGroup MixedAlphabetIndex, ∀ y : h.W.M.F, RenamingDisjointCondition I y → φ y = g • y

structure LamDenseIsDenseLamData (h : SubmoduleMaskElimMaskData L) (c : ExtSpecSubgroupEquivToExtData h.toExt) (p : valuationSubringInProof L) where
  detEqFromCols : PairCondition L (𝓞 L) h.W.M p.1.P p.1.isPrimeIffEval
  R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod p.1.P)
  res : DepSubalgebraEndDegreeDepData detEqFromCols p.1.ι R
  aevalEqValuationSubring : detEqFromCols.T.Action (renamingGroup MixedAlphabetIndex)
  actIdentity_2 : ∀ (g : renamingGroup MixedAlphabetIndex) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ),
    aevalEqValuationSubring.app g (detEqFromCols.grpOver S) = detEqFromCols.grpOver ((h.W.act.hom g).app κ S)
  appEqLogIdeal : ∀ (g : renamingGroup MixedAlphabetIndex) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)),
    ∀ S ∈ detEqFromCols.T.C κ, aevalEqValuationSubring.app g (detEqFromCols.optionEquivLeftEqAeval_3 t S) = detEqFromCols.optionEquivLeftEqAeval_3 t (aevalEqValuationSubring.app g S)
  elimPos_3 : FiniteMassSubmoduleSystem.ClosedAppSubAppData (renamingGroup MixedAlphabetIndex) R
  polynomialIdentityEqFinrankBound : ∀ (g : renamingGroup MixedAlphabetIndex) {κ : Type} [Fintype κ] (S : h.W.M.Sub κ),
    res.red ((h.W.act.hom g).app κ S) = (elimPos_3.hom g).app κ (res.red S)
  line : ∀ x x' : PartitionPath MixedAlphabetIndex, x.IsFinitelySupportedFiltration → x'.IsFinitelySupportedFiltration → L2Filtration.IsOpposite (h.W.F x) (h.W.F x') →
    ∀ n : detEqFromCols.surjectiveIffValuation.T.toLatticeSystem.X, detEqFromCols.surjectiveIffValuation.integralIdentity n = 0 →
      detEqFromCols.surjectiveIffValuation.b (h.W.F x) n + detEqFromCols.surjectiveIffValuation.b (h.W.F x') n ≤ 0
  len : ℝ
  expNonneg : 0 ≤ len
  off : h.W.M.F → ℝ
  unfoldInlEq : ∀ (g : renamingGroup MixedAlphabetIndex) (y : h.W.M.F), off (g • y) = off y
  distUnfold_2 : ∀ y y' : h.W.M.F, y.firstMoment = 0 → y'.firstMoment = 0 → |off y - off y'| ≤ dist y y' * len
  valueNeZero_57 : off 0 = 0
  placeCondition_4 : ∀ y : h.W.M.F, y.firstMoment = 0 → -(radius (polynomialIff y) * len) ≤ off y
  unfoldMatrixIdentityEq : ∀ y : h.W.M.F, off y = off y.shiftByNegFirstMoment
  link : ∀ n' : detEqFromCols.surjectiveIffValuation.T.toLatticeSystem.X, detEqFromCols.surjectiveIffValuation.integralIdentity n' = 0 →
    ∃ n : (h.surjectiveIffValuation p).T.toLatticeSystem.X, (h.surjectiveIffValuation p).integralIdentity n = 0 ∧
      ∀ y : h.W.M.F, (h.surjectiveIffValuation p).b (c.φ y) n = off y + detEqFromCols.surjectiveIffValuation.b y n'

namespace LamDenseIsDenseLamData
variable {h : SubmoduleMaskElimMaskData L} {c : ExtSpecSubgroupEquivToExtData h.toExt} {p : valuationSubringInProof L} (S : LamDenseIsDenseLamData h c p)

abbrev surjectiveIffValuation : GeometryPlace (h.W.M.Sub Unit) := S.detEqFromCols.surjectiveIffValuation

abbrev X : Type := S.detEqFromCols.T.X

abbrev integralIdentity (n : S.X) : ℝ := S.surjectiveIffValuation.integralIdentity n

abbrev b (y : h.W.M.F) (n : S.X) : ℝ := S.surjectiveIffValuation.b y n

abbrev isUnitIffEval (y : h.W.M.F) : S.X := S.surjectiveIffValuation.isUnitIffEval y

abbrev polynomialIdentity (y : h.W.M.F) : S.R.F := S.res.resInProof y

abbrev repEqZero {Γ : Type} (Z : MixedSampleSpace → Γ) : S.R.F := S.polynomialIdentity (entropyFiltration h.W Z)

instance instMulActionSubgroupEquiv_2 : MulAction (renamingGroup MixedAlphabetIndex) S.R.F := S.elimPos_3.mulActionInProof

instance instIsIsometricSMulSubgroupEquiv : IsIsometricSMul (renamingGroup MixedAlphabetIndex) S.R.F :=
  ⟨fun g => FiniteMassSubmoduleSystem.isometryCone (S.elimPos_3.hom g) (S.elimPos_3.logLeNatAbs g Unit)⟩

instance instSMulCommClassSubgroupEquiv : SMulCommClass (renamingGroup MixedAlphabetIndex) ℝ≥0 S.R.F :=
  ⟨fun g t x => FiniteMassSubmoduleSystem.coneIdentity_2 (S.elimPos_3.hom g) (S.elimPos_3.logLeNatAbs g Unit) t x⟩

instance instMulActionSubgroupEquiv : MulAction (renamingGroup MixedAlphabetIndex) S.X := S.aevalEqValuationSubring.mulActionInProof

end LamDenseIsDenseLamData

def OrderDualCondition (h : Ext L) (A B : Set h.W.M.F) : Prop :=
  ∃ (g : renamingGroup MixedAlphabetIndex) (I I' : Finset MixedAlphabetIndex), Disjoint I I' ∧ (∀ y ∈ A, RenamingDisjointCondition I (g • y)) ∧
    ∀ z ∈ B, RenamingDisjointCondition I' (g • z)

def subringPadicAlgCl (h : Ext L) (ρ o : ℝ) (z : h.W.M.F) : Prop := ∃ z' : h.W.M.F, StepCondition z' ρ ∧ dist z z' ≤ o

def MatrixDerivationCondition (h : Ext L) (ρ : ℝ) (z : h.W.M.F) : Prop := z.firstMoment = 0 ∧ radius z ≤ ρ

structure Indep {h : SubmoduleMaskElimMaskData L} {c : ExtSpecSubgroupEquivToExtData h.toExt} {p : valuationSubringInProof L} (S : LamDenseIsDenseLamData h c p) (𝒢 : Set (h.W.M.F × h.W.M.F))
    (A : ℝ≥0) (ρ γ : ℝ) : Prop where
  size : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → MatrixDerivationCondition h.toExt ρ y ∧ MatrixDerivationCondition h.toExt ρ u
  sup : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z : h.W.M.F, MatrixDerivationCondition h.toExt ρ z → OrderDualCondition h.toExt {y} {z} →
    ∀ m : S.X, S.integralIdentity m = 0 → dist m L2Point.o ≤ A * ρ → S.b y m + S.b z m - A * γ ≤ S.b (y ⊞₂ z) m
  supportIdentity : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z : h.W.M.F, MatrixDerivationCondition h.toExt ρ z → OrderDualCondition h.toExt {y} {z} →
    ∀ o : ℝ, 0 ≤ o → subringPadicAlgCl h.toExt ρ o z → conePairing (S.polynomialIdentity y) (S.polynomialIdentity z) ≤ γ + ρ * o
  toExtInProof_4 : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z w : h.W.M.F, MatrixDerivationCondition h.toExt ρ z → MatrixDerivationCondition h.toExt ρ w →
    OrderDualCondition h.toExt {y, u} {z, w} → |S.b y (S.isUnitIffEval (A • (u ⊞₂ w))) - S.b y (S.isUnitIffEval (A • u))| ≤ A * γ
  drop : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z w : h.W.M.F, MatrixDerivationCondition h.toExt ρ z → MatrixDerivationCondition h.toExt ρ w →
    OrderDualCondition h.toExt {u} {z, w} → |S.b z (S.isUnitIffEval (A • (u ⊞₂ w))) - S.b z (S.isUnitIffEval (A • w))| ≤ A * γ
  sub : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z w : h.W.M.F, MatrixDerivationCondition h.toExt ρ z → MatrixDerivationCondition h.toExt ρ w →
    OrderDualCondition h.toExt {y, u} {z, w} →
      S.b (y ⊞₂ z) (S.isUnitIffEval (A • (u ⊞₂ w))) ≤ S.b y (S.isUnitIffEval (A • u)) + S.b z (S.isUnitIffEval (A • (u ⊞₂ w))) + A * γ
  strip : ∀ y u : h.W.M.F, (y, u) ∈ 𝒢 → ∀ z w : h.W.M.F, MatrixDerivationCondition h.toExt ρ z → MatrixDerivationCondition h.toExt ρ w →
    OrderDualCondition h.toExt {y} {z, w} → ∀ o : ℝ, 0 ≤ o → subringPadicAlgCl h.toExt ρ o w →
      conePairing (S.polynomialIdentity (y ⊞₂ z)) (S.polynomialIdentity w) ≤ conePairing (S.polynomialIdentity z) (S.polynomialIdentity w) + γ + 3 * ρ * o

def SingleLieSubalgebraCases (h : Ext L) {ι : Type} (ℓ : ι → h.W.M.F × h.W.M.F) (o : ℝ) : Set (h.W.M.F × h.W.M.F) :=
  {q | q.1.firstMoment = 0 ∧ q.2.firstMoment = 0 ∧ ∃ (i : ι) (g : renamingGroup MixedAlphabetIndex), dist q.1 (g • (ℓ i).1) ≤ o ∧ dist q.2 (g • (ℓ i).2) ≤ o}

def AlgebraMapToExtCondition (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ (h : SubmoduleMaskElimMaskData L) (algebraMapInProof : ℝ) (m0 : ℕ), ModelCondition h algebraMapInProof m0 → ∃ cp : ExtSpecSubgroupEquivToExtData h.toExt,
    ∀ (p : valuationSubringInProof L) (ι : Type) [Fintype ι] (ℓ : ι → h.W.M.F × h.W.M.F) (A : ℝ≥0) (R B ρ o E : ℝ),
      1 ≤ A → 2 ≤ ρ → 0 < o → o ≤ ρ⁻¹ →
      (∀ i, h.IsRat (ℓ i).1 R B ∧ h.IsRat (ℓ i).2 R B) →
      (∀ i, radius (polynomialIff (ℓ i).1) ≤ o ∧ radius (polynomialIff (ℓ i).2) ≤ o) →
      (∀ i, radius (ℓ i).1 ≤ ρ / 2 ∧ radius (ℓ i).2 ≤ ρ / 2) →
      2 ≤ E → (Fintype.card ι : ℝ) ≤ Real.exp E → R ≤ Real.exp E → B ≤ Real.exp E →
      (A : ℝ) ≤ Real.exp E → ρ ≤ Real.exp E → o⁻¹ ≤ Real.exp E → algebraMapInProof ≤ Real.exp E →
      ∃ S : LamDenseIsDenseLamData h cp p, S.len ≤ Real.exp (E ^ c * c) ∧ Indep S (SingleLieSubalgebraCases h.toExt ℓ o) A ρ (c * algebraMapInProof * ρ ^ 2 * o)

structure ToExtValuationSubringSuppToExtData {h : SubmoduleMaskElimMaskData L} {c : ExtSpecSubgroupEquivToExtData h.toExt} (S : ∀ p : valuationSubringInProof L, LamDenseIsDenseLamData h c p) where
  supp : Finset (valuationSubringInProof L)
  n : ∀ p : valuationSubringInProof L, (S p).X
  integralIdentity : ∀ p : valuationSubringInProof L, (S p).integralIdentity (n p) = 0

namespace ToExtValuationSubringSuppToExtData
variable {h : SubmoduleMaskElimMaskData L} {c : ExtSpecSubgroupEquivToExtData h.toExt} {S : ∀ p : valuationSubringInProof L, LamDenseIsDenseLamData h c p}

def DsImpl (ν : ToExtValuationSubringSuppToExtData S) (y : h.W.M.F) : ℝ :=
  h.heightImpl y - ∑ p ∈ ν.supp, h.logCard p * ((S p).off y + (S p).b y (ν.n p))

end ToExtValuationSubringSuppToExtData

def HsImpl {h : SubmoduleMaskElimMaskData L} {c : ExtSpecSubgroupEquivToExtData h.toExt} (S : ∀ p : valuationSubringInProof L, LamDenseIsDenseLamData h c p) (s : Finset (valuationSubringInProof L)) (y : h.W.M.F) : ℝ :=
  h.heightImpl y - ∑ p ∈ s, h.logCard p * (S p).off y

def aevalIdentity_4 {h : SubmoduleMaskElimMaskData L} {c : ExtSpecSubgroupEquivToExtData h.toExt} (S : ∀ p : valuationSubringInProof L, LamDenseIsDenseLamData h c p) (s : Finset (valuationSubringInProof L)) : ℝ :=
  ∑ p ∈ s, h.logCard p * (S p).len

end ArtinLSeries
