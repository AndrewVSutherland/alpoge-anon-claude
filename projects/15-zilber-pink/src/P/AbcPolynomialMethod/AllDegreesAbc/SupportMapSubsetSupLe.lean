import P.AbcPolynomialMethod.AllDegreesAbc.NumberFieldMvPolynomialCondition

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField
open Arithmetic.E.ConstantHAbcStatementCondition (mvPolynomialSupport zilberPinkHeightsIdentity)

namespace SupportMapSubsetCeilLeTheory

theorem powLePowRightLeTransLe {ι : Type} (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) (l : ι) :
    zilberPinkHeightsIdentity n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold zilberPinkHeightsIdentity mvPolynomialSupport
  rw [Nat.ceil_le]
  have h := (hτ l).2
  push_cast
  nlinarith [(hτ l).1, show (0 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 by positivity]

theorem finsuppLeSum_2 {ι : Type} (w : ι → ℕ) (C : ℕ) (hw : ∀ l, w l ≤ C) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ C * a.sum fun _ e => e := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [smul_eq_mul, mul_comm C]
  exact Nat.mul_le_mul_left _ (hw l)

end SupportMapSubsetCeilLeTheory

open SupportMapSubsetCeilLeTheory in
theorem supportMapSubsetSupLe : NumberFieldMvPolynomialCondition_70 := by
  intro F _ _ ι κ n k τ ρ R _ σ hτ hdegImpl i
  have hsub := support_map_subset σ (ρ i)
  refine ⟨?_, fun a ha => ?_, ?_⟩
  · exact Finset.sup_le fun a ha => (le_totalDegree (hsub ha)).trans (hdegImpl i)
  · exact Finset.le_sup (f := fun a => Finsupp.weight (zilberPinkHeightsIdentity n k τ) a) (hsub ha)
  · refine Finset.sup_le fun a ha => ?_
    calc Finsupp.weight (zilberPinkHeightsIdentity n k τ) a ≤ (n + 1) * k ^ 2 * a.sum fun _ e => e :=
          finsuppLeSum_2 _ _ (powLePowRightLeTransLe n k τ hτ) a
      _ ≤ (n + 1) * k ^ 2 * k := Nat.mul_le_mul_left _ ((le_totalDegree ha).trans (hdegImpl i))
      _ = (n + 1) * k ^ 3 := by ring

end Arithmetic.AllDegreesForm.WeightedHomogenization
