import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ComputablePredComputable
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.SpecMap2
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsRat

namespace submoduleInProof_12.H

open NumberField AlgebraicNumberSetting AllData Matrix Complex
open ThetaCharacteristics.K (V toLexInProof subringMvPolynomial intermediateFieldInProof algebraicIndependentEqZero mvPolynomialEqAeval weierstrassPIdentity sym mapsToIdentity)

def MvPolynomialValuationCondition (Φ : ℕ → ℕ) : Prop := Computable Φ ∧ Monotone Φ ∧ ∀ n, n < Φ n

def FormsNcardCondition {E ι : Type} [AddCommGroup E] [Module ℂ E] (U : Set E) (g : E → ι → ℂ) (C : ℕ) : Prop :=
  ∀ (k r : ℕ) (P : Fin r → MvPolynomial ι ℂ), (∀ a, (P a).IsHomogeneous k) →
    LinearIndependent ℂ (fun a (u : U) => MvPolynomial.eval (g u) (P a)) →
      r ≤ (C * (k + 1)) ^ Module.finrank ℂ E

def ext {E ι : Type} (F : E → ℂ) (g : E → ι → ℂ) (u : E) (o : Option ι) : ℂ := o.elim (F u) (g u)

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

structure ValuationSubringOverCondition (N : ℕ) (T : V ν →ₗ[ℝ] V ν) (Ω Ω' u : Matrix ν ν ℂ) : Prop where
  ne : N ≠ 0
  sym : ∀ a b, sym (T a) (T b) = sym a b
  mapsToIdentity : ∀ a, mapsToIdentity Ω' (T a) = u *ᵥ mapsToIdentity Ω a
  int : ∀ l, ∃ l', (N : ℝ) • T (weierstrassPIdentity l) = weierstrassPIdentity l'

def One (m : ℕ) (T : V ν →ₗ[ℝ] V ν) : Prop := ∀ l, ∃ l', T (weierstrassPIdentity l) = weierstrassPIdentity l + (m : ℝ) • weierstrassPIdentity l'

def ValuationLamCondition (m : ℕ) (a : V ν) : Prop := m ≠ 0 ∧ ∃ l, (m : ℝ) • a = weierstrassPIdentity l

end

variable {L : snocLast} [NumberField L]
variable {r : ℕ} (ω ω' : Fin r → L)
end submoduleInProof_12.H
