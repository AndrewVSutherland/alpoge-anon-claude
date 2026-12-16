import P.AbcPolynomialMethod.NullSpaceVanishing.PrimeCharPCondition
import P.AbcPolynomialMethod.NullSpaceVanishing.CoeffIdentity

open MvPolynomial
noncomputable section
namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials ConstantTuple

theorem depSubfield_3 (h₁ : DepMapCoeffTheory.PrimeCharPCondition_89) (h₂ : DepMapCoeffTheory.PrimeCharPCondition_111) (h₃ : DepMapCoeffTheory.PrimeCharPCondition_90) {B : ℕ → ℕ → ℕ → ℕ}
    (normLePow : ∀ (d n M p : ℕ) [Fact p.Prime], B d n M < p → ∀ (N θ : ℝ) (Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ submoduleDep p _ _ 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) → Q ∈ submoduleDep_4 _ _ (wittVector_2 p _ ω) 1 θ) → Q = 0) :
    PrimeDepCondition_8 B := by
  intro d n M p _ hp ι _ _ dep Ξ e₀ T N θ θ' Q hn powerSeriesCoeff_13 hθ hN hQ hω z
  refine depEqZero_2.2 fun I _ => ?_
  have hdegImpl : D p (ResidueGeometry.PrimeFieldClosure p) I Q ∈ submoduleDep p dep (ResidueGeometry.PrimeFieldClosure p) 1 N := depIffSupport.2 fun a ha =>
    (depIffSupport.1 (depMembership I hQ) a ha).trans (sub_le_self _ (degreeNonneg (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
      D p (ResidueGeometry.PrimeFieldClosure p) I Q ∈ submoduleDep_4 dep (ResidueGeometry.PrimeFieldClosure p)
        (Pt.valuationBound_3 (fun l => n - dep l) fun l => eval (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) ω) (Ξ l)) 1 θ :=
    fun ω h => depIffSupport_5.2 fun a ha => by
      have h1 := depIffSupport_5.1 (depMembership_14 I (hω ω h)) a ha
      have h2 : asIdealEqP p (valuationLtOne_2 T) a ≤ asIdealEqP p 1 a := supportIdentitySumLeSumLe (fun l => by unfold valuationLtOne_2; split_ifs <;> simp) a
      linarith
  have h0 := normLePow d n M p hp _ θ _ hθ hN (h₂ p _ ι dep d n e₀ Ξ N _ hn powerSeriesCoeff_13 hdegImpl)
    fun ω h => h₃ p _ ι dep d n Ξ (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) ω) θ _ hn (hind ω h)
  rw [← h₁ p _ ι dep d n Ξ z _ hn, h0, map_zero]

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
