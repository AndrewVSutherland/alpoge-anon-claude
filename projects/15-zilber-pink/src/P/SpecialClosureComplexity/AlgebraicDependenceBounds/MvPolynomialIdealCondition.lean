import P.PureShimuraVarieties.LieLattices.CutOutInWeight

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel
open MvPolynomial
open W hiding MvPolynomialAevalCondition_7 AlgebraicIndependentUnivCondition_2 MvPolynomialIdealCondition_4 AlgebraicIndependentUnivCondition
open SiegelModularVarieties.F (AlgebraicNumbersImpl)

section
variable {e : ℕ} (t : Fin e → ℂ)
def MvPolynomialAevalCondition_7 (O : ValuationSubring ℂ) : Prop := ∀ p : MvPolynomial (Fin e) ℂ, (∀ μ, p.coeff μ ∈ AlgebraicNumbersImpl) → ∀ ρ : ℂ,
  (ρ * eval t p ∈ O ↔ ∀ μ, ρ * p.coeff μ ∈ O)
def AlgebraicIndependentUnivCondition_2 (δ : Fin e → Derivation ℚ ℂ ℂ) (ν : ℕ) (E : Subfield ℂ) : Prop :=
  ∀ O, MvPolynomialAevalCondition_7 t O → ∀ f ∈ E, ∀ j, ν * (δ j f / f) ∈ O
end
def AlgebraicIndependentUnivCondition : Prop := ∀ e, ∃ c : ℝ, ∀ (t : Fin e → ℂ) (k : ℕ) (B : ℝ) (a : ℂ), AlgebraicIndependent ℚ t →
  Int (Set.univ : Set Unit) AlgebraicNumbersImpl k (fun _ => a) (fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)) → (∀ O, MvPolynomialAevalCondition_7 t O → a ∈ O) →
  EvalGtNcardCondition t 2 (Real.exp B) a → SubmoduleMvPolynomialCondition (Set.univ : Set Unit) (B + c * k) k (fun _ => a) fun _ => (Fin.cons 1 t : Fin (e + 1) → ℂ)
def MvPolynomialIdealCondition_4 : Prop := ∀ e (t : Fin e → ℂ) δ, Dual t δ → AlgebraicIndependentUnivCondition_2 t δ 1 (subfieldInProof_5 t) ∧ ∀ (E : IntermediateField (subfieldInProof_5 t) ℂ) (ν μ : ℕ)
  (E' : IntermediateField E ℂ), FiniteDimensional (subfieldInProof_5 t) E → FiniteDimensional E E' → AlgebraicIndependentUnivCondition_2 t δ ν E.toSubfield →
    (IsGalois E E' ∧ Module.finrank E E' ∣ μ ∨ (Module.finrank E E').factorial ∣ μ) → AlgebraicIndependentUnivCondition_2 t δ (ν * μ) E'.toSubfield

end PureShimura.InvariantKernel
