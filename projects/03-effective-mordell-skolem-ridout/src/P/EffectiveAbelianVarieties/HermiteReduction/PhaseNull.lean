import P.EffectiveAbelianVarieties.HermiteReduction.FoundationsLemmas2
import P.EffectiveAbelianVarieties.HermiteReduction.Factorial
import P.EffectiveAbelianVarieties.HermiteReduction.Factorial2

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K Matrix Complex Arithmetic.AbelianHeights

variable {g M : ℕ}

def mvPolynomialInProof_172 (t : Option (arithmeticAbelianHeights g)) (x : Fin g → ℝ) : ℂ := t.elim 1 fun p => x p.1.1 * x p.1.2

noncomputable def mvPolynomialInProof_140 (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (t : Option (arithmeticAbelianHeights g)) : ℂ :=
  hermiteInProof_4 Ω a (mvPolynomialInProof_172 t)

noncomputable def mvPolynomialDet (Ω : Matrix (Fin g) (Fin g) ℂ) (A : Option (arithmeticAbelianHeights g) → V (Fin g)) : ℂ :=
  (of fun s t => mvPolynomialInProof_140 Ω (A s) t).det

noncomputable def phaseInProof_2 (b : toLexInProof (Fin g) M) : ℂ := ex (ofRealIdentity (mvPolynomialEqAeval b).1 ⬝ᵥ ofRealIdentity (mvPolynomialEqAeval b).2)

@[ext] structure PhaseSurjectiveSurjectivePhaseData (g M : ℕ) where
  map : toLexInProof (Fin g) M → toLexInProof (Fin g) M
  phase : toLexInProof (Fin g) M → ℂ
  surjective : Function.Surjective map
  powEqOne : ∀ b, phase b ^ (4 * M ^ 2) = 1
  relBound_6 : ∀ χ, PhaseCondition χ → PhaseCondition (map ∘ χ)

namespace PhaseSurjectiveSurjectivePhaseData

variable (s : PhaseSurjectiveSurjectivePhaseData g M)

noncomputable def null (Ω : Matrix (Fin g) (Fin g) ℂ) (b : toLexInProof (Fin g) M) : ℂ :=
  s.phase b * expInProof M Ω (s.map b)

noncomputable def natDegreeIdentity (Ω : Matrix (Fin g) (Fin g) ℂ) (f : Frame g M) : ℂ :=
  ((∏ i, s.phase (f i)) * genFinsuppMembership M Ω (s.map ∘ f)) ^ 4

def NullCondition (Ω W : Matrix (Fin g) (Fin g) ℂ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ expInProof M Ω = c • s.null W ∧
  (fun f => genFinsuppMembership M Ω f ^ 4) = c ^ (4 * arithmeticAbelianHeights_2 g) • s.natDegreeIdentity W

def NullConditionCondition : Prop := (∀ Ω, subringMvPolynomial Ω → ∃ W, subringMvPolynomial W ∧ s.NullCondition Ω W) ∧ ∀ W, subringMvPolynomial W → ∃ Ω, subringMvPolynomial Ω ∧ s.NullCondition Ω W

end PhaseSurjectiveSurjectivePhaseData

end ExplicitAbelianVarieties
