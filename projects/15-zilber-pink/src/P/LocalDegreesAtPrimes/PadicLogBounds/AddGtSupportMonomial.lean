module
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
public import P.LocalDegreesAtPrimes.PrimeWeightedDegrees.AtTop

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem addGtSupportMonomial (w : PairMemDomUpperData) (ω : TotalDegreeRegularCondition) {k : ℕ} (E : ArithmeticGaussianGeometry.SupportMonomialDataMatrixDegData w.A k) (Q : ℕ) {M : ℝ}
    (logInProof_165 : w.d.logInProof_14 2000 E ((Q : ℤ), 1) ≤ M)
    (hZInProof : ∀ v : Fin k, w.d.logInProof_14 2000 E (-((v : ℕ) : ℤ), 1) ≤ M) :
    ω.EvalGtNcardCondition (((k : ℝ) + 1) * (4 * ((E.sumR : ℝ) + 1) * M / ω.Λ)) fun P =>
      ∀ E' : BinaryForms.Data (w.A.res P).M k, E.ResCondition P E' →
        dist (w.A.reduceFiltration P ((E.h w.A.mass).fiber (atTopElim ((Q : ℤ), 1))))
            ((E'.h (w.A.res P).mass).fiber (((Q : ℤ) : AlgebraicClosureZMod P), ((1 : ℤ) : AlgebraicClosureZMod P))) ≤ 1 ∧
        ∀ v : Fin k, dist (w.A.reduceFiltration P ((E.h w.A.mass).fiber (atTopElim (-((v : ℕ) : ℤ), 1))))
            ((E'.h (w.A.res P).mass).fiber (((-((v : ℕ) : ℤ) : ℤ) : AlgebraicClosureZMod P), ((1 : ℤ) : AlgebraicClosureZMod P))) ≤ 1 := by
  classical
  have hCardLeR : (0 : ℝ) ≤ (E.sumR : ℝ) := Nat.cast_nonneg _
  set K : ℝ := 1 / (4 * ((E.sumR : ℝ) + 1)) with hLogIdentity_4
  have hCoefficientNormEqMulPos : 0 < K := by rw [hLogIdentity_4]; positivity
  let pt : Option (Fin k) → ℤ × ℤ := fun o => match o with
    | none => ((Q : ℤ), 1)
    | some v => (-((v : ℕ) : ℤ), 1)
  have hM : ∀ o, w.d.logInProof_14 2000 E (pt o) ≤ M := by
    intro o
    cases o with
    | none => exact logInProof_165
    | some v => exact hZInProof v
  have key : ∀ o : Option (Fin k), ω.EvalGtNcardCondition (4 * ((E.sumR : ℝ) + 1) * M / ω.Λ) fun P =>
      ∀ E' : BinaryForms.Data (w.A.res P).M k, E.ResCondition P E' →
        dist (w.A.reduceFiltration P ((E.h w.A.mass).fiber (atTopElim (pt o))))
          ((E'.h (w.A.res P).mass).fiber (((pt o).1 : AlgebraicClosureZMod P), ((pt o).2 : AlgebraicClosureZMod P))) ≤ 1 := by
    intro o
    have hcop : IsCoprime (pt o).1 (pt o).2 := by
      cases o <;> exact isCoprime_one_right
    obtain ⟨-, -, err, hUnfoldIdentity_2, hErrHdist, hdist⟩ := w.bGt.node E (pt o) hcop
    have hB : ∑ P ∈ ω.S, err P * Real.log P ≤ M := (hErrHdist ω.S).trans (hM o)
    have hm := TotalDegreeRegularCondition.mulGt ω err hUnfoldIdentity_2 hCoefficientNormEqMulPos hB
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hm (le_of_eq ?_) ?_
    · rw [hLogIdentity_4]
      have hΛ : ω.Λ ≠ 0 := ne_of_gt ω.hValuePos_5
      have h4 : (4 * ((E.sumR : ℝ) + 1)) ≠ 0 := by positivity
      field_simp
    · intro P _ hP E' hEImpl
      have h2 := hdist P E' hEImpl
      have hlt : 4 * (E.sumR : ℝ) * err P < 1 := by
        have h1 : 4 * (E.sumR : ℝ) * err P ≤ 4 * (E.sumR : ℝ) * K :=
          mul_le_mul_of_nonneg_left hP.le (by positivity)
        have h3 : 4 * (E.sumR : ℝ) * K < 1 := by
          rw [hLogIdentity_4]
          have hpos : (0 : ℝ) < 4 * ((E.sumR : ℝ) + 1) := by positivity
          rw [mul_one_div, div_lt_one hpos]
          linarith
        linarith
      have hd := dist_nonneg (x := w.A.reduceFiltration P ((E.h w.A.mass).fiber (atTopElim (pt o))))
        (y := (E'.h (w.A.res P).mass).fiber (((pt o).1 : AlgebraicClosureZMod P), ((pt o).2 : AlgebraicClosureZMod P)))
      nlinarith
  have hallImpl := TotalDegreeRegularCondition.inductionOnEmptyMem ω (Finset.univ : Finset (Option (Fin k)))
    (fun _ => 4 * ((E.sumR : ℝ) + 1) * M / ω.Λ) _ (fun o _ => key o)
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hallImpl (le_of_eq ?_) ?_
  · simp [Finset.sum_const, Finset.card_univ, Fintype.card_option]
  · intro P _ hP E' hEImpl
    refine ⟨?_, fun v => ?_⟩
    · simpa [pt] using hP none (Finset.mem_univ _) E' hEImpl
    · simpa [pt] using hP (some v) (Finset.mem_univ _) E' hEImpl

end ZeroFreeHalfPlane
