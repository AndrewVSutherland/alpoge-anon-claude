module
public import P.Framework.DyadicCycleBound.ParameterChoices.Small
import P.Framework.DyadicCycleBound.ParameterChoices.BoxUse

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.Choice
open LogImpl hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Fintype (card)

variable {k : FrameElimCondition} {k4 : PreData} {P : PowBoundAddBoundLamSqLeData} {g : TacticDataInProof} (h : Choice k k4 P g)
include h

theorem mvPolynomialInProof_615 : mvPolynomialInProof_6 P.n₁ (g.Γ + g.p + P.T + g.ν) := by
  unfold PowBoundAddBoundLamSqLeData.n₁; choiceInProof_2 h; submoduleMembership_14 h
theorem unfoldMvPolynomial_5 : idealMvPolynomial_2 P.n₁ (g.Γ + g.p + P.T) := by
  unfold PowBoundAddBoundLamSqLeData.n₁; choiceInProof_2 h
  have : idealMvPolynomial_2 (0 + 3) 0 := idealMvPolynomial_2.aIdentityTwoPowPos (by omega)
  choiceInProof_3 h
theorem mvPolynomialInProof_470 : mvPolynomialInProof_6 (P.y₂ k) (g.A₁ + g.Γ + (P.l + 1) + 60 * g.ν) := by
  unfold PowBoundAddBoundLamSqLeData.y₂; choiceInProof_2 h; submoduleMembership_14 h
theorem unfoldMvPolynomial_3 : idealMvPolynomial_2 (P.y₂ k) (g.A₁ + g.Γ + (P.l + 1)) := by
  unfold PowBoundAddBoundLamSqLeData.y₂; choiceInProof_2 h
  have := idealMvPolynomial_2.logLeNatAbs (2 ^ (P.l + 1))
  have : idealMvPolynomial_2 (k.a * P.I₁ + 2) 0 := idealMvPolynomial_2.aIdentityTwoPowPos (by omega)
  have : idealMvPolynomial_2 P.q₁ 0 := idealMvPolynomial_2.aIdentityTwoPowPos (by have := h.lin.q₁; have := h.sc.valueEqZero_23; omega)
  choiceInProof_3 h
theorem mvPolynomialInProof_578 : mvPolynomialInProof_6 (P.preInProof k) (g.A₁ + g.Γ + (P.l + 1) + 10 * g.ν) := by
  unfold PowBoundAddBoundLamSqLeData.preInProof; choiceInProof_2 h; submoduleMembership_14 h

theorem mvPolynomialInProof_539 : mvPolynomialInProof_6 (P.n₂ k) (g.A₁ + P.I₂ + (P.l + 1) + P.T₂) := by
  unfold PowBoundAddBoundLamSqLeData.n₂; choiceInProof_2 h; have := mvPolynomialInProof_470 h; submoduleMembership_14 h
theorem unfoldMvPolynomial_4 : idealMvPolynomial_2 (P.n₂ k) (g.A₁ + g.Γ + (P.l + 1) + P.T₂) := by
  unfold PowBoundAddBoundLamSqLeData.n₂; choiceInProof_2 h
  have := unfoldMvPolynomial_3 h
  have : idealMvPolynomial_2 (P.α k + 3) 0 := idealMvPolynomial_2.aIdentityTwoPowPos (by omega)
  choiceInProof_3 h
theorem mvPolynomialInProof_640 : mvPolynomialInProof_6 (P.linearIndependentCond k) (g.A₂ + g.A₁ + P.I₂ + (P.l + 1) + P.T₂) := by
  unfold PowBoundAddBoundLamSqLeData.linearIndependentCond; choiceInProof_2 h; have := mvPolynomialInProof_539 h; submoduleMembership_14 h
theorem mvPolynomialInProof_672 : mvPolynomialInProof_6 (P.linearIndependentCond_2 k) (g.A₂ + P.I₂ + g.α₀ + P.l₂) := by
  unfold PowBoundAddBoundLamSqLeData.linearIndependentCond_2; choiceInProof_2 h; submoduleMembership_14 h
theorem mvPolynomialInProof_585 : mvPolynomialInProof_6 (P.q₂ k) (g.A₂ + P.I₂ + g.ν) := by
  unfold PowBoundAddBoundLamSqLeData.q₂; choiceInProof_2 h; submoduleMembership_14 h
theorem mvPolynomialCardSubmodule : mvPolynomialInProof_6 (P.cardSubmodule k) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + 4 * g.ν) := by
  unfold PowBoundAddBoundLamSqLeData.cardSubmodule; choiceInProof_2 h; have := mvPolynomialCard_2 h; submoduleMembership_14 h
theorem mvPolynomialLamSubmodule : mvPolynomialInProof_6 (P.lamSubmodule k) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + 5 * g.ν) := by
  unfold PowBoundAddBoundLamSqLeData.lamSubmodule; choiceInProof_2 h; have := mvPolynomialCardSubmodule h; have := mvPolynomialInProof_640 h; submoduleMembership_14 h
omit h in
theorem lamSubmodule_2 : idealMvPolynomial_2 (P.lamSubmodule k) (P.l + 1) := by
  unfold PowBoundAddBoundLamSqLeData.lamSubmodule PowBoundAddBoundLamSqLeData.cardSubmodule
  exact idealMvPolynomial_2.lamInProof_2 (idealMvPolynomial_2.lamInProof_2 cardInProof_63 (Nat.le_mul_of_pos_left _ (by positivity))) (Nat.le_add_left _ _)
theorem mvPolynomialLamSubmodule_2 : mvPolynomialInProof_6 (logLeNatAbs (P.lamSubmodule k)) (3 * g.ν) := by
  exact mvPolynomialInProof_6.logLeNatAbs (mvPolynomialLamSubmodule h) (small h (by topSetoid h))
theorem mvPolynomialInProof_454 : mvPolynomialInProof_6 (P.logHeightLeFinrank_2 k false) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.ζ + 12 * g.ν) := by
  simp only [PowBoundAddBoundLamSqLeData.logHeightLeFinrank_2, PowBoundAddBoundLamSqLeData.linearIndependentInProof, cond]; choiceInProof_2 h
  have := mvPolynomialInProof_585 h; have := mvPolynomialInProof_640 h; have := mvPolynomialCard_4 h; have := mvPolynomialCardSubmodule h
  submoduleMembership_14 h
theorem mvPolynomialInProof_553 : mvPolynomialInProof_6 (P.logHeightLeFinrank_2 k true) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.A₂ + P.I₂ + g.ζ + 12 * g.ν) := by
  simp only [PowBoundAddBoundLamSqLeData.logHeightLeFinrank_2, PowBoundAddBoundLamSqLeData.linearIndependentInProof, cond]; choiceInProof_2 h
  have := mvPolynomialInProof_585 h; have := mvPolynomialInProof_640 h; have := mvPolynomialCard_4 h; have := mvPolynomialCardSubmodule h
  submoduleMembership_14 h
theorem mvPolynomialInProof_301 : mvPolynomialInProof_6 P.submoduleMvPolynomial (g.w₀ + 2 * g.A₁ + 2 * (P.l + 1) + P.I₂ + 2 * g.ζ + 1) := by
  unfold PowBoundAddBoundLamSqLeData.submoduleMvPolynomial; choiceInProof_2 h; submoduleMembership_14 h
theorem mvPolynomialInProof_401 : mvPolynomialInProof_6 (P.mvPolynomialInProof_9 k) (g.Ω + g.ζ + 3 * g.ν) := by
  unfold PowBoundAddBoundLamSqLeData.mvPolynomialInProof_9; choiceInProof_2 h; have := cardInProof_49 h; have := mvPolynomialCard_5 h; submoduleMembership_14 h

macro "macroIdent " h:ident : tactic => `(tactic|
  (choiceInProof_2 $h
   have := Choice.mvPolynomialCard_5 $h; have := Choice.mvPolynomialCard_3 $h; have := Choice.mvPolynomialCard_2 $h; have := Choice.mvPolynomialCard_4 $h
   have := Choice.cardInProof_49 $h; have := Choice.mvPolynomialInProof_615 $h; have := Choice.unfoldMvPolynomial_5 $h; have := Choice.mvPolynomialInProof_470 $h
   have := Choice.unfoldMvPolynomial_3 $h; have := Choice.mvPolynomialInProof_578 $h; have := Choice.mvPolynomialInProof_539 $h; have := Choice.unfoldMvPolynomial_4 $h
   have := Choice.mvPolynomialInProof_640 $h; have := Choice.mvPolynomialInProof_672 $h; have := Choice.mvPolynomialInProof_585 $h; have := Choice.mvPolynomialCardSubmodule $h
   have := Choice.mvPolynomialLamSubmodule $h; have := Choice.mvPolynomialInProof_301 $h; have := Choice.mvPolynomialInProof_401 $h))

theorem mvPolynomialInProof_647 : mvPolynomialInProof_6 (P.p₂ k).s (g.Ω + 3 * g.ζ) := by
  simp only [PowBoundAddBoundLamSqLeData.p₂]; macroIdent h; have := mvPolynomialInProof_454 h; have := mvPolynomialInProof_553 h; submoduleMembership_14 h
theorem mvPolynomialInProof_620 : mvPolynomialInProof_6 (P.p₂ k).α (g.w₀ + 8 * g.τ) := by
  simp only [PowBoundAddBoundLamSqLeData.p₂]; macroIdent h; submoduleMembership_14 h
theorem mvPolynomialInProof_357 : mvPolynomialInProof_6 (P.p₂ k).S (g.Ω + 3 * g.ζ) := by
  simp only [PowBoundAddBoundLamSqLeData.p₂]; macroIdent h; submoduleMembership_14 h
theorem mvPolynomialPre : mvPolynomialInProof_6 (P.pre k).cm (g.Ω + 4 * g.ζ) := by
  simp only [PowBoundAddBoundLamSqLeData.pre, PowBoundAddBoundLamSqLeData.p₁, PowBoundAddBoundLamSqLeData.p₂, PowBoundAddBoundLamSqLeData.p₃, LtMulDivSuccLogMonoRightTheory.addIdentity_92]; macroIdent h; submoduleMembership_14 h
theorem mvPolynomialPre_4 : mvPolynomialInProof_6 (P.pre k).s (g.Ω + 4 * g.ζ) := by
  simp only [PowBoundAddBoundLamSqLeData.pre, PowBoundAddBoundLamSqLeData.p₁, PowBoundAddBoundLamSqLeData.p₃, LtMulDivSuccLogMonoRightTheory.addIdentity_95]; macroIdent h; have := mvPolynomialInProof_647 h; submoduleMembership_14 h
theorem mvPolynomialPre_3 : mvPolynomialInProof_6 (P.pre k).α (g.w₀ + 9 * g.τ) := by
  simp only [PowBoundAddBoundLamSqLeData.pre, PowBoundAddBoundLamSqLeData.p₁, PowBoundAddBoundLamSqLeData.p₃, LtMulDivSuccLogMonoRightTheory.addIdentity_114]; macroIdent h; have := mvPolynomialInProof_620 h; submoduleMembership_14 h
theorem mvPolynomialPre_2 : mvPolynomialInProof_6 (P.pre k).S (g.Ω + 4 * g.ζ) := by
  simp only [PowBoundAddBoundLamSqLeData.pre, PowBoundAddBoundLamSqLeData.p₁, PowBoundAddBoundLamSqLeData.p₃, LtMulDivSuccLogMonoRightTheory.addIdentity_103]; macroIdent h; have := mvPolynomialInProof_357 h; submoduleMembership_14 h

theorem mvPolynomialInProof_525 : mvPolynomialInProof_6 (P.p k k4).epImpl (g.ζ + g.ν) := by
  simp only [PowBoundAddBoundLamSqLeData.p, PowBoundAddBoundLamSqLeData.powBoundCastInjective, PowBoundAddBoundLamSqLeData.submoduleInProof_41, PowBoundAddBoundLamSqLeData.cbImpl, cInProof_2, LtMulDivSuccLogMonoRightTheory.addIdentity_91]; macroIdent h; submoduleMembership_14 h
theorem mvPolynomialInProof_362 : mvPolynomialInProof_6 (P.p k k4).cm (g.Ω + 8 * g.ζ + 2 * g.ν) := by
  simp only [PowBoundAddBoundLamSqLeData.p, PowBoundAddBoundLamSqLeData.powBoundCastInjective, PowBoundAddBoundLamSqLeData.submoduleInProof_41, PowBoundAddBoundLamSqLeData.cbImpl, cInProof_2, LtMulDivSuccLogMonoRightTheory.addIdentity_92]; macroIdent h
  have := mvPolynomialPre_2 h; have := mvPolynomialPre h; have := mvPolynomialLamSubmodule_2 h
  submoduleMembership_14 h
theorem mvPolynomialInProof_364 : mvPolynomialInProof_6 (P.p k k4).s (g.Ω + 156 * g.ζ + 2 * g.ν) := by
  simp only [PowBoundAddBoundLamSqLeData.p, PowBoundAddBoundLamSqLeData.powBoundCastInjective, PowBoundAddBoundLamSqLeData.submoduleInProof_41, PowBoundAddBoundLamSqLeData.cbImpl, cInProof_2, LtMulDivSuccLogMonoRightTheory.addIdentity_95]; macroIdent h
  have := mvPolynomialPre_2 h; have := mvPolynomialPre_4 h; have := mvPolynomialLamSubmodule_2 h
  submoduleMembership_14 h
theorem mvPolynomialInProof_318 : mvPolynomialInProof_6 (P.p k k4).α (g.p + 12 * g.τ) := by
  have a₁ : mvPolynomialInProof_6 (P.v / 2 ^ (P.l + 1)) (g.p + 5 * g.ζ) :=
    (h.finrankEqSubmodule.v.up.evalLePow (idealMvPolynomial_2.powLeExp_3 _)).mono (by topSetoid h)
  have a₂ : mvPolynomialInProof_6 (P.v / P.lamSubmodule k) (g.p + 5 * g.ζ) := (h.finrankEqSubmodule.v.up.evalLePow lamSubmodule_2).mono (by topSetoid h)
  simp only [PowBoundAddBoundLamSqLeData.p, PowBoundAddBoundLamSqLeData.powBoundCastInjective, PowBoundAddBoundLamSqLeData.submoduleInProof_41, PowBoundAddBoundLamSqLeData.cbImpl, cInProof_2, LtMulDivSuccLogMonoRightTheory.addIdentity_114]; macroIdent h
  have := mvPolynomialPre_3 h
  submoduleMembership_14 h
theorem mvPolynomialInProof_348 : mvPolynomialInProof_6 (P.p k k4).S (g.Ω + 9 * g.ζ) := by
  simp only [PowBoundAddBoundLamSqLeData.p, PowBoundAddBoundLamSqLeData.powBoundCastInjective, PowBoundAddBoundLamSqLeData.submoduleInProof_41, PowBoundAddBoundLamSqLeData.cbImpl, cInProof_2, LtMulDivSuccLogMonoRightTheory.addIdentity_103]; macroIdent h; submoduleMembership_14 h

theorem mvPolynomialFrameFrame : mvPolynomialInProof_6 (P.frameFrame k) (10 * g.ζ + 3 * g.ν) := by
  unfold PowBoundAddBoundLamSqLeData.frameFrame PowBoundAddBoundLamSqLeData.i₁ PowBoundAddBoundLamSqLeData.k₁; macroIdent h; submoduleMembership_14 h
theorem mvPolynomialInProof_176 : mvPolynomialInProof_6 (P.r k k4) (12 * g.ζ) := by
  unfold PowBoundAddBoundLamSqLeData.r; macroIdent h; have := mvPolynomialFrameFrame h; have := mvPolynomialInProof_525 h; submoduleMembership_14 h

end ArithmeticProofFramework.DyadicCycleBound.Choice
