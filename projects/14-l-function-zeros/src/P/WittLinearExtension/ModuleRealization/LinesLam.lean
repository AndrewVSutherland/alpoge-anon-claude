module

public import P.WittLinearExtension.ModuleRealization.LamSubmoduleCondition
public import P.WittLinearExtension.ModuleRealization.LamZModCondition
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.TendstoNhdsUniqueLeAntisymm

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization
open ArtinLSeries.WittLinearExtension ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure VectorModPow stableGLModPow basisVec ResidueGaussianGeometry PrimeDigitModel Core)

theorem linesLam (data : LamCondition_7) (dataInProof_12 : PrimeNeZeroCondition_11) (move : ArithmeticAllDegreesFormCondition_34) (base : LamSubmoduleCondition_10)
    (congr : LamSubmoduleCondition_7) (zMod_5 : LamSubmoduleCondition_3) (names : PrimeSubmoduleCondition_3) (pull : LamSubmoduleCondition_8) (comapBound : LamSubmoduleCondition_6)
    (dataInProof_13 : LamSubmoduleCondition_4) (indepFunGt : LamSubmoduleCondition_5) (mvPolynomialDvdAeval : SubmoduleZModCondition_16) (second : LamZModCondition) (dataInProof_14 : PrimeNeZeroCondition_4)
    (maxIdentity : PrimeNeZeroCondition_7) : LamCondition_4 := by
  intro _ supportEqAlgebraMap lines p _ _ W _ D S U lam m hU hI ok
  have hCardEqBy_5 : LamSubgroupEquivCondition := move supportEqAlgebraMap
  obtain ⟨R⟩ := data lines p W D S U lam m hU hI ok
  refine ⟨actSpan R, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro σ _ _ E a hE
    exact base dataInProof_12 p W D S U lam m hU hI ok R E a hE
  · intro A A' σ _ _ _ _ _ Z L w a hZImpl hLogDerivIdealSheafIterateLePow hw
    exact pull dataInProof_12 hCardEqBy_5 names p W D S U lam m hU hI ok R Z L w a hZImpl hLogDerivIdealSheafIterateLePow hw
  · intro A σ _ _ _ Z w a g hZImpl hw
    exact zMod_5 dataInProof_12 hCardEqBy_5 p W D S U lam m hU hI ok R Z w a g hZImpl hw
  · intro A σ _ _ _ Z w w' a hZImpl hw hc
    exact congr p W D S U lam m hU hI ok R Z w w' a hZImpl hw hc
  · intro A _ _ Z l hZImpl
    have e0 : (1 : stableGLModPow p m).1 (basisVec 0) = basisVec 0 := rfl
    have e1 : valuationStrictBound (1 : stableGLModPow p m) (hyp 1 0) = hyp 1 0 := Submodule.map_id _
    have spec : ∀ k, moveVar (actInProof_4 m Z) (isHomogeneousIdentity (Function.Embedding.refl ℕ) ((1 : stableGLModPow p m).1 (basisVec (matrixInProof_57 A k)))) = Z k :=
      dataInProof_12 p m Z hZImpl
    exact ⟨_, comapBound p W D S U lam m hU hI ok R Z _ 1 l hZImpl e0 e1 spec,
      dataInProof_13 dataInProof_12 hCardEqBy_5 p W D S U lam m hU hI ok R Z _ 1 l hZImpl e0 e1 spec⟩
  · intro A B _ _ _ _ Z Z' hZImpl hZ'
    exact indepFunGt dataInProof_12 hCardEqBy_5 comapBound dataInProof_13 dataInProof_14 maxIdentity p W D S U lam m hU hI ok R Z Z' hZImpl hZ'
  · intro σ _ _ E a α γ i χ ne hE hl
    exact mvPolynomialDvdAeval p W D S U lam m hU hI ok E a α γ i χ ne hE hl
  · intro ι A _ _ i l c hc
    exact second dataInProof_12 hCardEqBy_5 comapBound dataInProof_13 dataInProof_14 maxIdentity p W D S U lam m hU hI ok R ι i l c hc

end ArtinLSeries.WittLinearExtension.ModuleRealization
