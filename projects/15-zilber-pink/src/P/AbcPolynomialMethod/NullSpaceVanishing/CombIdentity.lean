module
public import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.RenameEqTotalDegree
import P.AbcPolynomialMethod.NumberFieldAtomBounds.DepWittVector

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial

theorem addLeENNReal (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : idealMvPowerSeries K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ submoduleDep p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → Q ∈ submoduleDep_4 _ K (wittVector_2 p K ω) 1 θ) → Q = 0 :=
  ArithmeticAllDegreesFormCondition.normLePow d n M

theorem combIdentity (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : idealMvPowerSeries K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ submoduleDep p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) →
        Q ∈ submoduleDep_4 dep K (wittVector_2 p K fun l => eval ω (Ξ l)) (valuationLtOne_2 T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ submoduleDep_4 dep K (wittVector_2 p K fun l => eval z (Ξ l)) (valuationLtOne_2 T) θ' := by
  obtain ⟨B, hB⟩ := ArithmeticAllDegreesFormCondition.normLePow d n M
  refine ⟨B, fun p _ hBLtP K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn powerSeriesCoeff_13 hθ hN hQ hω z =>
    depEqZero_2.2 fun I hI => ?_⟩
  have hT : ∀ l, valuationLtOne_2 T l ≤ (1 : ι → ℝ) l := fun l => by unfold valuationLtOne_2; split_ifs <;> norm_num
  have hR : D p K I Q ∈ submoduleDep p dep K 1 N := depIffSupport.2 fun a ha => by
    have := depIffSupport.1 (depMembership I hQ) a ha
    linarith [degreeNonneg (p := p) (ω := (1 : ι → ℝ)) (fun _ => zero_le_one) I]
  have hMulLeMax : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) →
      D p K I Q ∈ submoduleDep_4 dep K (wittVector_2 p K fun l => eval ω (Ξ l)) 1 θ := fun ω h => by
    refine depEqZero_2.2 fun J hJImpl => ?_
    refine depEqZero_2.1 (depMembership_14 I (hω ω h)) J ?_
    linarith [supportIdentitySumLeSumLe (p := p) hT J]
  have h0 := hB p hBLtP K (e₀ * N) θ _ hθ hN (ArithmeticAllDegreesFormCondition.depMemMul hn powerSeriesCoeff_13 hR)
    fun ω h => ArithmeticAllDegreesFormCondition.depMembership_17 hn ω (hMulLeMax ω h)
  rw [← ArithmeticAllDegreesFormCondition.evalIdentity_45 hn z, h0, map_zero]

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
