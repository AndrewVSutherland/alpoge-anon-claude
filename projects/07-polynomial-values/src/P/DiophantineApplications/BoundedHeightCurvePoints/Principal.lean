module
public import P.DiophantineApplications.BoundedHeightCurvePoints.ArithmeticConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.MvPolynomialPolynomialConstBallData
open Polynomial

namespace NcardConditionCondition_8

theorem evalEqEvalEval (G : ℚ[X][X]) (s t : ℚ) :
    G.eval₂ (eval₂RingHom (algebraMap ℚ ℚ) s) t = G.evalEval s t := by
  rw [show G.evalEval s t = evalRingHom s (G.eval₂ (RingHom.id _) (C t)) from rfl, hom_eval₂, coe_evalRingHom,
    eval_C]
  congr 1

theorem gNeZero_6 {G : ℚ[X][X]} (hG : IrreducibleMapRingHomCondition G) : G ≠ 0 := by
  rintro rfl
  exact hG.ne_zero (Polynomial.map_zero _)

def principalInProof (a b : ℤ) (p : ℤ × ℤ) : Fin 2 → ℤ := ![p.1 - a, p.2 - b]

theorem injectivePrincipal (a b : ℤ) : Function.Injective (principalInProof a b) := by
  intro p q h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [principalInProof, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext (by omega) (by omega)

end NcardConditionCondition_8

open NcardConditionCondition_8 in
theorem boundMulNonneg : NcardConditionCondition_8 := by
  intro V bound evalRingHomCompRingHom mapSumSumMembership shiftCondition corollariesCurves_6 polynomialHomEval mvPolynomialTotalDegreeFinsetSum isIntegralEqMul boundInProof_10 r g hrgImpl
    hg G a b N hG hdegImpl ⟨e, he, hsmoothInProof⟩ hN
  have hrhs : (0 : ℝ) ≤ V g * N ^ (1 / (g + 1) : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by linarith) _)
  by_cases hfin : (evalEvalInProof G a b N).Finite
  swap
  · rw [Set.Infinite.ncard hfin]
    simpa using hrhs
  set G₁ := shift G (a : ℚ) (b : ℚ) with hG₁
  have hEvalEval_3 : IrreducibleMapRingHomCondition G₁ := shiftCondition G a b hG
  have hCorollariesCurvesIdentity_3 : AlgebraMapRangeCondition G₁ e := corollariesCurves_6 G a b e hsmoothInProof
  have hCoeffConditionIdentity_8 : CoeffCondition_12 G₁ r := mapSumSumMembership G a b r hdegImpl
  have hImageIdentity := hfin.image (principalInProof a b)
  have hcard : (evalEvalInProof G a b N).ncard = hImageIdentity.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card _ hImageIdentity, Set.ncard_image_of_injective _ (injectivePrincipal a b)]
  rw [hcard]
  refine bound g 2 hg N hN {zMod_33 G₁} hImageIdentity.toFinset ?_ ?_ ?_
  · intro F hF
    rw [Set.mem_singleton_iff.mp hF]
    exact (mvPolynomialTotalDegreeFinsetSum G₁ r hCoeffConditionIdentity_8).trans hrgImpl
  · exact isIntegralEqMul G₁ (gNeZero_6 hEvalEval_3)
  · intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    obtain ⟨p, ⟨hpa, hMulIdentity_52, hpb, hEvalEval_8, hp0⟩, rfl⟩ := hx
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · show |((p.1 - a : ℤ) : ℝ)| ≤ N
        have : (0 : ℝ) ≤ ((p.1 - a : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hpa
        rw [abs_of_nonneg this]
        exact hMulIdentity_52
      · show |((p.2 - b : ℤ) : ℝ)| ≤ N
        have : (0 : ℝ) ≤ ((p.2 - b : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hpb
        rw [abs_of_nonneg this]
        exact hEvalEval_8
    · intro F hF
      rw [Set.mem_singleton_iff.mp hF]
      have hptImpl : (fun i => ((principalInProof a b p i : ℤ) : ℚ)) = ![((p.1 - a : ℤ) : ℚ), ((p.2 - b : ℤ) : ℚ)] := by
        funext i
        fin_cases i <;> rfl
      rw [hptImpl, polynomialHomEval ℚ G₁, evalEqEvalEval, hG₁, evalRingHomCompRingHom]
      push_cast
      simpa using hp0
    · rintro ⟨q, ⟨i, hi⟩, -, hq⟩
      have hq0Impl : MvPolynomial.aeval q (zMod_33 G₁) = 0 := hq _ (Set.mem_singleton _)
      have hqv : q = ![q 0, q 1] := by
        funext j
        fin_cases j <;> rfl
      rw [hqv, polynomialHomEval ℚ[X] G₁] at hq0Impl
      obtain ⟨h0, h1⟩ := boundInProof_10 G₁ e (q 0) (q 1) hEvalEval_3 hCorollariesCurvesIdentity_3 he hq0Impl
      fin_cases i
      · exact absurd h0 (Nat.pos_iff_ne_zero.mp hi)
      · exact absurd h1 (Nat.pos_iff_ne_zero.mp hi)

end Arithmetic.IntegerPointCounting.MvPolynomialPolynomialConstBallData
