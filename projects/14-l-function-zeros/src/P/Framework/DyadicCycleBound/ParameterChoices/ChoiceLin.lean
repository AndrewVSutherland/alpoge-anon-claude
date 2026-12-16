module
public import P.Framework.DyadicCycleBound.ParameterChoices.TacticMacroIdent

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.Choice
open LogImpl hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Fintype (card)

variable {k : FrameElimCondition} {k4 : PreData} {P : PowBoundAddBoundLamSqLeData} {g : TacticDataInProof} (h : Choice k k4 P g)
include h

theorem oneBound_62 : 1 ≤ P.C₀ := by
  macroIdent h; iBound h
theorem x2Impl : 32 * (k4.x + 1 + 1) * (P.C₀ + k4.β) ≤ P.C₀' := by
  macroIdent h; iBound h
theorem powBoundInProof_2 : k4.n₀ * (P.C₀ + P.C₀') ^ 3 ≤ P.n := by
  macroIdent h; iBound h
theorem powBoundInProof_8 : P.Δ ≤ P.v₀ * 2 ^ P.T := by
  macroIdent h; iBound h
theorem valuePos_6 : 0 < P.n := by
  macroIdent h; iBound h
theorem powBoundAddBoundLe : P.n ≤ P.T := by
  macroIdent h; iBound h
theorem mulLePow_7 : 256 * k4.C * P.h ≤ P.C₀ * P.v₀ * 2 ^ P.T := by
  macroIdent h; iBound h
theorem powBoundInProof_43 : 512 * k4.C ^ 2 ≤ P.C₀ := by
  macroIdent h; iBound h
theorem powBoundInProof_63 : 256 * k4.C ^ 2 * (k4.x + 2) * (P.C₀ + k4.β) ≤ P.C₀' := by
  macroIdent h; iBound h
theorem addBound_49 : (P.C₀ + P.C₀' + k4.β) * P.n ≤ P.D := by
  macroIdent h; iBound h
theorem powBoundInProof_88 : (P.T + P.T + P.T) ^ k4.C₂ ≤ 2 ^ (P.l + 1) := by
  refine xLeY ((Choice.mvPolynomialInProof_331 h).pow _) (idealMvPolynomial_2.powLeExp_3 _) ?_
  have := (Choice.lin h).l; omega
theorem cardBound_24 : (card P.TwoNegCondition * card (P.lst k) + (P.π + (P.ratFuncSubmodule + (P.SubmoduleMatrixCondition * 2 + P.matrixInProof_10)))) * 2 ^ (P.l + 1) ≤ P.v := by
  macroIdent h; iBound h
theorem powBoundInProof_93 : 2 ^ (3 * P.T / 4 + k4.C₂) * 2 ^ (P.l + 1) ≤ P.v := by
  refine xLeY (mvPolynomialInProof_6.mul (mvPolynomialInProof_6.powLeExp_3 _) (mvPolynomialInProof_6.powLeExp_3 _)) (Choice.finrankEqSubmodule h).v.lo ?_
  have := (Choice.sc h).valueEqZero_23; topSetoid h
theorem mulBoundInProof_31 : k4.C₂ * P.v₀ ≤ P.v := by
  macroIdent h; iBound h
theorem mulLePow_18 : k4.C₂ * P.v ≤ 2 ^ P.T := by
  macroIdent h; iBound h
theorem powLeLamSubmodule : (P.T + P.T + P.T) ^ k4.C₂ ≤ P.lamSubmodule k := by
  refine xLeY ((Choice.mvPolynomialInProof_331 h).pow _) Choice.lamSubmodule_2 ?_
  have := (Choice.lin h).l; omega
theorem submoduleBound_12 : (P.W₀ + P.submoduleInProof_29) * P.lamSubmodule k ≤ P.v := by
  macroIdent h; iBound h
theorem lamSubmoduleBound : 2 ^ (3 * P.T / 4 + k4.C₂) * P.lamSubmodule k ≤ P.v := by
  refine xLeY (mvPolynomialInProof_6.mul (mvPolynomialInProof_6.powLeExp_3 _) (Choice.mvPolynomialLamSubmodule h)) (Choice.finrankEqSubmodule h).v.lo ?_
  have := (Choice.sc h).valueEqZero_23; topSetoid h
theorem logLamLe_2 : P.kkImpl ≤ P.T := by
  macroIdent h; iBound h
theorem powBoundInProof_106 : P.kkImpl ^ 2 ≤ P.z ^ k4.e' := by
  exact xLeY ((Choice.finrankEqSubmodule h).kkImpl.up.pow 2) ((Choice.finrankEqSubmodule h).z.lo.pow _) (Choice.sc h).τ
theorem logLamLe : k4.C₃ ≤ P.z := by
  macroIdent h; iBound h
theorem logLeLam : (Nat.log 2 P.T + 2) ^ k4.C₃ ≤ P.lam := by
  exact xLeY ((Choice.mvPolynomialLog_3 h).pow _) (Choice.finrankEqSubmodule h).lam.lo (Choice.sc h).ζ
theorem logBound_56 : k4.C₃ * (P.n + (Nat.log 2 P.T + 2) ^ 2) ≤ P.kt := by
  macroIdent h; iBound h
theorem powBoundInProof_111 : P.W₃ * 2 ^ (2 * P.kkImpl) * (P.kkImpl + 1) ≤ P.v := by
  refine xLeY (mvPolynomialInProof_6.mul (mvPolynomialInProof_6.mul (Choice.finrankEqSubmodule h).W₃.up (mvPolynomialInProof_6.powLeExp_3 _)) (mvPolynomialInProof_6.add (Choice.finrankEqSubmodule h).kkImpl.up mvPolynomialInProof_6.ackMembership))
    (Choice.finrankEqSubmodule h).v.lo ?_
  have := (Choice.sc h).w₃; topSetoid h
theorem powBoundInProof_103 : 2 ^ (P.T / 2 + 2 * P.kkImpl + P.kt) * P.T ^ k4.C₃ ≤ P.v := by
  have hτ : k4.C₃ * (g.τ + 16) ≤ k4.C₃ * (2 * g.τ) := Nat.mul_le_mul_left _ (by topSetoid h)
  refine xLeY (mvPolynomialInProof_6.mul (mvPolynomialInProof_6.powLeExp_3 _) ((Choice.mvPolynomialInProof_158 h).pow _)) (Choice.finrankEqSubmodule h).v.lo ?_
  have := (Choice.sc h).valueEqZero_23; have := (Choice.sc h).kt; topSetoid h
theorem mulBoundInProof_30 : k4.C₃ * P.v₀ ≤ P.v := by
  macroIdent h; iBound h
theorem lamLePow : P.z ^ 2 * P.lam * P.v ≤ 2 ^ P.T := by
  macroIdent h; iBound h
theorem topSetoidLe : 2 ≤ P.kkImpl := by
  macroIdent h; iBound h

end ArithmeticProofFramework.DyadicCycleBound.Choice
