import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SubIffIdeal
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ComputablePredComputable
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SpecMap2

set_option linter.unusedSectionVars false
open Module Matrix ThetaCharacteristics.K ChartsAndUniformization AlgebraicNumberSetting
noncomputable section
namespace ThetaConstants.K.frameInProof

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def normedFieldEqNorm (r : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (b : toLexInProof (Fin g) r) : ℂ := intermediateFieldInProof Ω (existsEncArr (natDegreeEqEval b))

def frameInProof_34 (g r : ℕ) : Set (toLexInProof (Fin g) r → ℂ) := {y | ∃ (Ω : _) (c : ℂ), subringMvPolynomial Ω ∧ c ≠ 0 ∧ y = c • normedFieldEqNorm r Ω}

structure subringInProof_17 (M : End ℂ (toLexInProof (Fin g) r → ℂ)) : Prop where
  mon : ∃ (π : Equiv.Perm (toLexInProof (Fin g) r)) (ε : toLexInProof (Fin g) r → ℂ), (∀ b, ε b ^ (2 * r ^ 2) = 1) ∧
    (∀ b b', 4 • (natDegreeEqEval b' - natDegreeEqEval b) ∈ submoduleInProof_19 _ → 4 • (natDegreeEqEval (π b') - natDegreeEqEval (π b)) ∈ submoduleInProof_19 _) ∧
    ∀ y b, M y b = ε b * y (π b)
  map : ∀ y ∈ frameInProof_34 g r, M y ∈ frameInProof_34 g r

def FrameCondition (K : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  subringMvPolynomial Ω ∧ ∀ x : Fin g → ℝ, x ⬝ᵥ x ≤ K * x ⬝ᵥ Ω.map Complex.im *ᵥ x

def mvPowerSeries (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop := FrameCondition (2 * (g + 1) ^ g) Ω ∧ ∀ i j, |(Ω i j).re| ≤ 1

def submoduleMvPowerSeries (r N : ℕ) (h : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop :=
  ∀ Ω, subringMvPolynomial Ω → ∃ φ : ℂ → ℂ, DiffContOnCl ℂ φ (Metric.ball 0 1) ∧ ∀ t : ℂ, 0 ≤ t.im →
    h (Ω + t • 1) = ex (t / r ^ 2) ^ N * φ (ex (t / r ^ 2))

abbrev matrixInProof_9 (g : ℕ) : Type := ℂ × (Sym2 (Fin g) → ℂ)

def smImpl (u : matrixInProof_9 g) : Matrix (Fin g) (Fin g) ℂ := .of fun i j => u.2 s(i, j)

def distBound_5 (r : ℕ) (u : matrixInProof_9 g) : toLexInProof (Fin g) r → ℂ := Complex.exp u.1 • normedFieldEqNorm r (smImpl u)

end ThetaConstants.K.frameInProof

end
