import P.FunctionFieldValuations.UltraproductFunctionFields.AIdentityHi
import P.FunctionFieldValuations.UltraproductFunctionFields.FiniteDimensionalRangeToRatAlgHom
import P.FunctionFieldValuations.UltraproductFunctionFields.Isomorphic
import P.FunctionFieldValuations.UltraproductFunctionFields.JoinFilter
import P.FunctionFieldValuations.UltraproductFunctionFields.ClosedPointSpec
import P.FunctionFieldValuations.UltraproductFunctionFields.GenMembership
import P.FunctionFieldValuations.UltraproductFunctionFields.ReduceSize
import P.FunctionFieldValuations.UltraproductFunctionFields.ValuationConditionAevalIdentity
import P.FunctionFieldValuations.UltraproductFunctionFields.CardEqLinearMap
import P.FunctionFieldValuations.UltraproductFunctionFields.PowBoundCardGt
import P.FunctionFieldValuations.UltraproductFunctionFields.IsAlgClosedOfExistsRoot
import P.FunctionFieldValuations.UltraproductFunctionFields.SurjInvValuationIff
import P.FunctionFieldValuations.UltraproductFunctionFields.IsClosedRangeIsClosedEmbedding
import P.FunctionFieldValuations.UltraproductFunctionFields.ExistsEtaleChartLoc
import P.FunctionFieldValuations.UltraproductFunctionFields.TranscendentalMinpoly
import P.FunctionFieldValuations.UltraproductFunctionFields.LocAlgebraMap
import P.FunctionFieldValuations.UltraproductFunctionFields.TopLoc
import P.FunctionFieldValuations.UltraproductFunctionFields.TransitionMap
import P.FunctionFieldValuations.UltraproductFunctionFields.IsAlgebraicTowerTop
import P.FunctionFieldValuations.UltraproductFunctionFields.Restrict
import P.FunctionFieldValuations.UltraproductFunctionFields.DistIdentity
import P.FunctionFieldValuations.UltraproductFunctionFields.StatementEqProofType

namespace Arithmetic.FunctionFieldValuations
open SubringMapsCondition

theorem smoothCurve_2 (h : DescendProjectiveData) : SmoothCurve.Comparable :=
  have h0 : ValuationData_7 := ⟨h⟩
  have h1 : ValuationDataValuationData_5 := ⟨h0, aIdentityHi h0⟩
  have h2 : ValuationData_8 := ⟨h1, posExistsNatOneDivLt h1⟩
  have h3 : ValuationDataValuationData_7 := ⟨h2, haHb_3 h2⟩
  have h4 : ValuationData_5 := ⟨h3, joinFilter h3⟩
  have h5 : ValuationDataValuationData := ⟨h4, specMapPreimage h4⟩
  have h6Impl : GeneralPositionValuationData := ⟨h5, genMembership_3 h5⟩
  have h7 : ValuationData := ⟨h6Impl, reduceSize h6Impl⟩
  have h8Impl : LogValuationData := ⟨h7, valuationConditionAevalIdentity h7⟩
  have h9Impl : ValuationSubringData := ⟨h8Impl, placeScheme h8Impl⟩
  have h10Impl : ValuationData_2 := ⟨h9Impl, powBoundCardGt h9Impl⟩
  have h11Impl : ValuationDataValuationData_4 := ⟨h10Impl, isAlgClosedOfExistsRoot h10Impl⟩
  have h12 : DerivationConditionValuationData := ⟨h11Impl, surjInvValuationIff h11Impl⟩
  have h13 : ValuationData_4 := ⟨h12, locInProof_38 h12⟩
  have depCondition_6 : ValuationDataValuationData_3 := ⟨h13, existsEtaleChartLoc h13⟩
  have depInProof_131 : ValuationData_3 := ⟨depCondition_6, transcendentalMinpoly depCondition_6⟩
  have expInProof_148 : ValuationDataValuationData_6 := ⟨depInProof_131, locAlgebraMap depInProof_131⟩
  have depInProof_132 : ValuationSubringData_2 := ⟨expInProof_148, topLoc expInProof_148⟩
  have memComplSingletonIff_4 : BoundedDegreeValuationData := ⟨depInProof_132, boundedDegree_43 depInProof_132⟩
  have memComplSingletonIff_6 : ValuationData_6 := ⟨memComplSingletonIff_4, isAlgebraicTowerTop memComplSingletonIff_4⟩
  have memComplSingletonIff : ValuationDataValuationData_2 := ⟨memComplSingletonIff_6, locGen memComplSingletonIff_6⟩
  have h21 : ValuationSubringData_3 := ⟨memComplSingletonIff, distIdentity_96 memComplSingletonIff⟩
  haveIAlgebraMap h21

end Arithmetic.FunctionFieldValuations
