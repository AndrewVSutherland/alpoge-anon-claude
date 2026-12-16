import P.NumberFieldHouses.WeightedWittVectors.PrimeGrpOverCondition
import P.NumberFieldHouses.WeightedWittVectors.MvPolynomial

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open MvPolynomial Arithmetic.AllDegreesForm.BinaryForms

namespace MvPolynomialIsHomogeneousCondition_29

theorem renameEqAeval_4 {σ τ ι K : Type} [Field K] (f : σ → τ) (g : ι → MvPolynomial σ K)
    (h : MvPolynomial ι K) : rename f (aeval g h) = aeval (fun i => rename f (g i)) h := by
  induction h using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, algebraMap_eq, rename_C, algebraMap_eq]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, aeval_X]

theorem elimInlIdentity_3 (r : ℕ) : elimInl r BinaryForms.IhCases.polynomialMvPolynomial_4 = IhCases.polynomialMvPolynomial_4 := rfl

theorem elimInlIdentity_2 (r : ℕ) : elimInl r BinaryForms.IhCases.valuationEqSubring = IhCases.valuationEqSubring := rfl

theorem elimInlEqInlInr_2 (r : ℕ) : elimInl r BinaryForms.IhCases.inlInr_9 = IhCases.inlInr_9 := rfl

theorem elimInlEqInlInr (r : ℕ) : elimInl r BinaryForms.IhCases.inlInr_12 = IhCases.inlInr_12 := rfl

end MvPolynomialIsHomogeneousCondition_29

open MvPolynomialIsHomogeneousCondition_29 in
theorem arithmeticAlg_2 : MvPolynomialIsHomogeneousCondition_29 := by
  intro K _ r h δ G c h0 hh hc
  obtain ⟨Q₁, Q₂, Q₃, h₁, h₂, h₃, hQ⟩ :=
    Arithmetic.BinaryForms.WittVectorWeights.mvPolynomialTotalDegreeNeg K 1 r (fun _ => h) (fun _ => δ) G c 0 h0 hh hc
  refine ⟨rename (fun y => elimInl r y.1) Q₁, rename (fun y => elimInl r y.1) Q₂,
    rename (fun y => elimInl r y.1) Q₃, (totalDegree_rename_le _ _).trans h₁,
    (totalDegree_rename_le _ _).trans h₂, (totalDegree_rename_le _ _).trans h₃, ?_⟩
  have hR := congrArg (rename (fun y : BinaryForms.IhCases r × Fin 1 => elimInl r y.1)) hQ
  simp only [Arithmetic.BinaryForms.WittVectorWeights.mvPolynomialInProof_63, Arithmetic.BinaryForms.WittVectorWeights.mvPolynomialInProof_157, map_add, map_mul, map_sub, map_pow,
    rename_X, rename_C, renameEqAeval_4, elimInlIdentity_3, elimInlIdentity_2, elimInlEqInlInr_2,
    elimInlEqInlInr] at hR
  have hvImpl : (fun i => rename (fun y : BinaryForms.IhCases r × Fin 1 => elimInl r y.1)
      (![X (BinaryForms.IhCases.polynomialMvPolynomial_4, 0), X (BinaryForms.IhCases.valuationEqSubring, 0)] i)) =
      ![(X IhCases.polynomialMvPolynomial_4 : MvPolynomial (IhCases r) K), X IhCases.valuationEqSubring] := by
    funext i
    fin_cases i <;> simp [elimInlIdentity_3, elimInlIdentity_2]
  rw [hvImpl] at hR
  exact hR

end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
