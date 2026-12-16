module
public import P.ThetaIntegralModels.ThetaConstants.MatrixOpensCondition

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open Arithmetic.MatrixConditionSubmonoidSingleData

def expInProof_7 (M : ℕ) : ℂ := exp (2 * Real.pi * I / (8 * M ^ 2))

def subalgebraSubalgebraOpens (g M : ℕ) : Subalgebra ℚ (subalgebraOpens g) :=
  sInf {S | algebraMap ℂ (subalgebraOpens g) (expInProof_7 M) ∈ S ∧ (∀ c, expInProof_5 M c ∈ S) ∧ (∀ E, subalgebraOpens_4 M E ∈ S) ∧
    ∀ F ∈ S, ∀ (f : Frame g M) (i : arithmeticAbelianHeights_4 g),
      subalgebraOpens_5 (Function.update (fun s => expInProof_5 M (f s)) i F) ∈ S}

def ArithmeticAbelianHeightsCondition_16 {M : ℕ} (a b : CharZeroDerivationRankGermData g M) : Prop :=
  ∀ j, (a.1 j : ℕ) % 2 = (b.1 j : ℕ) % 2 ∧ (a.2 j : ℕ) % 2 = (b.2 j : ℕ) % 2

structure ContDiffOnContDiffOnOpensPermData (g M : ℕ) where
  map : (arithmeticAbelianHeights_4 g → ℂ) → arithmeticAbelianHeights_4 g → ℂ
  contDiffOn : ContDiffOn ℂ ∞ map (opensInProof g)
  mapsTo : Set.MapsTo map (opensInProof g) (opensInProof g)
  surjOn : Set.SurjOn map (opensInProof g) (opensInProof g)
  act : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ
  factor : Matrix (Fin g) (Fin g) ℂ → ℂ
  hMatrixEqAct : ∀ x : opensInProof g, matrixInProof_68 (map x) = act (matrixInProof_68 x.1)
  map_none : ∀ x : opensInProof g, map x none = x.1 none * factor (matrixInProof_68 x.1)
  cNeZero : ∀ τ, SiegelImpl τ → factor τ ≠ 0
  perm : Equiv.Perm (CharZeroDerivationRankGermData g M)
  equivPerm_10 : Equiv.Perm (CharZeroDerivationRankGermData g 2)
  exponent : CharZeroDerivationRankGermData g M → ℕ
  naturalInProof_9 : ℕ
  naturalInProof_10 : ℕ
  permEquivPerm : ∀ a s, ArithmeticAbelianHeightsCondition_47 a s → ArithmeticAbelianHeightsCondition_47 (perm a) (equivPerm_10 s)
  permInProof_2 : ∀ a b, ArithmeticAbelianHeightsCondition_16 a b → ArithmeticAbelianHeightsCondition_16 (perm a) (perm b)
  expEqIntermediateField : ∀ τ, SiegelImpl τ → ∀ a,
    expInProof M τ a = expInProof_7 M ^ exponent a * factor τ * expInProof M (act τ) (perm a)
  matrixDetEqDet : ∀ τ, SiegelImpl τ → ∀ E : Fin g → CharZeroDerivationRankGermData g M,
    matrixDet_5 M τ E = expInProof_7 M ^ (naturalInProof_10 + ∑ i, exponent (E i)) * factor τ ^ (g + 2) *
      matrixDet_5 M (act τ) (perm ∘ E)
  opensLinearMap : ∀ x : opensInProof g, LinearMap.det (fderiv ℂ map x : (arithmeticAbelianHeights_4 g → ℂ) →ₗ[ℂ] arithmeticAbelianHeights_4 g → ℂ) =
    expInProof_7 M ^ naturalInProof_9 * factor (matrixInProof_68 x.1) ^ (2 * g + 3)

def ContDiffOnContDiffOnOpensPermData.preimageImpl {M : ℕ} (Γ : ContDiffOnContDiffOnOpensPermData g M) : subalgebraOpens g →ₐ[ℂ] subalgebraOpens g :=
  subalgebraInProof_12.preimageImpl Γ.map Γ.contDiffOn Γ.mapsTo

def MatrixSiegelCondition_53 (g M : ℕ) (c : ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ → ∃ Γ : ContDiffOnContDiffOnOpensPermData g M, SiegelCondition c (Γ.act τ)

def ArithmeticAbelianHeightsCondition_7 : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, 0 < M → 4 ∣ M → MatrixSiegelCondition_53 g M c

end Arithmetic.AbelianHeights
