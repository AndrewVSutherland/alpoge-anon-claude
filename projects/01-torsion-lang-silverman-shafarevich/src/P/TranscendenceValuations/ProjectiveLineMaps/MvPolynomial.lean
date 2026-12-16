import P.TranscendenceValuations.ProjectiveLineMaps.BinaryPolynomialSubIff
import P.TranscendenceValuations.ProjectiveLineMaps.Mono
import P.TranscendenceValuations.ProjectiveLineMaps.Conj
import P.TranscendenceValuations.ProjectiveLineMaps.UnfoldMatrix
import P.TranscendenceValuations.ProjectiveLineMaps.EvalComp
import P.TranscendenceValuations.ProjectiveLineMaps.RowForallFinTwo
import P.TranscendenceValuations.ProjectiveLineMaps.MaxLeMaxRightMap
import P.TranscendenceValuations.ProjectiveLineMaps.EvalEqZero
import P.TranscendenceValuations.ProjectiveLineMaps.MvPolynomial2
import P.TranscendenceValuations.ProjectiveLineMaps.SubMatrixRelEqCases
import P.TranscendenceValuations.ProjectiveLineMaps.PairEqInt
import P.TranscendenceValuations.ProjectiveLineMaps.PowBoundCardGtMap
import P.TranscendenceValuations.ProjectiveLineMaps.CenterInvariantModel
import P.TranscendenceValuations.ProjectiveLineMaps.Model

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveLineDynamics

theorem mvPolynomialInProof_2.mvPolynomialInProof_237 : mvPolynomialInProof_2.ModelSizeData where
  m0 := M.mvPolynomialModel
  m1 := M.unfoldMatrix
  prodEqMul := M.LieSubringCondition
  maxLeMaxRightMap := mvPolynomialInProof_2.maxLeMaxRightMap
  modelInProof := M.mvPolynomialModel_2
  sizeInProof := M.lamHnLamHu
  modelInProof_3 := M.mvPolynomialInProof_474
  sizeInProof_9 := M.mvPolynomialInProof_459
  modelInProof_10 := M.mvPolynomialInProof_627
  modelInProof_4 := M.mvPolynomialInProof_538
  modelInProof_5 := M.mvPolynomialInProof_598
  modelInProof_8 _ := M.mvPolynomialInProof_375
  f1 := mvPolynomialInProof_2.pairEqBase
  f2 := mvPolynomialInProof_2.pairEqInt
  powBoundCardGtMap := mvPolynomialInProof_2.powBoundCardGtMap
  centerInvariantModel := mvPolynomialInProof_2.centerInvariantModel
  mvPolynomialIInfNonnegMap := mvPolynomialInProof_2.mvPolynomialIInfNonnegMap
  f3Impl := mvPolynomialInProof_2.f3Impl

theorem binaryPolynomialLam (de : ℕ) : ContainsSpecialLinearNumberField de := mvPolynomialInProof_2.powBoundCardGt mvPolynomialInProof_2.binaryPolynomialSubIff mvPolynomialInProof_2.mvPolynomialInProof_237 de

theorem mvPolynomialInProof_583 (de : ℕ) : ContainsSpecialLinearNumberField_5 de :=
  have maxLeMaxRightMap := mvPolynomialInProof_2.maxLeMaxRightMap M.mvPolynomialModel (M.LieSubringCondition C.mvPolynomialInProof_142 M.mvPolynomialModel)
  mvPolynomialInProof_2.modelInProof_31 M.mvPolynomialModel maxLeMaxRightMap (mvPolynomialInProof_2.mvPolynomialIInfNonnegMap maxLeMaxRightMap (M.mvPolynomialModel_2 M.mvPolynomialModel maxLeMaxRightMap)) de (binaryPolynomialLam de)

end ProjectiveLineDynamics
