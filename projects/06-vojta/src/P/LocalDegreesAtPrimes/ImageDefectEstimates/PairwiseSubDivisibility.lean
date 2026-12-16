import P.LocalDegreesAtPrimes.ImageDefectEstimates.DataResCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace DataResCondition_3

theorem subDivisibility_11 {P H : ℕ} {a b : ℤ} (hab : a ≠ b) (ha : |a| ≤ H) (hb : |b| ≤ H) (hP : 2 * H < P) :
    ¬ (P : ℤ) ∣ a - b := by
  intro h
  have hpos : 0 < |a - b| := abs_pos.2 (sub_ne_zero.2 hab)
  have hle : (P : ℤ) ≤ |a - b| := Int.le_of_dvd hpos ((dvd_abs _ _).2 h)
  have hPz : 2 * (H : ℤ) < P := by exact_mod_cast hP
  linarith [abs_sub a b]

theorem injectiveGtZMod_9 {P H k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective N) (hle : ∀ v, |N v| ≤ H)
    (hP : 2 * H < P) : Function.Injective (fun v => (N v : ZMod P)) := by
  intro v w h
  by_contra hvw
  refine subDivisibility_11 (fun e => hvw (hN e)) (hle v) (hle w) hP ?_
  rw [← CharP.intCast_eq_zero_iff (ZMod P) P]
  push_cast
  exact sub_eq_zero.2 h

end DataResCondition_3

open DataResCondition_3 in
theorem pairwiseSubDivisibility : DataResCondition_3 := by
  intro A k R H N z C π hP
  have hNeInProof : Pairwise fun v w => ¬ ((π.1 : ℕ) : ℤ) ∣ N v - N w := fun v w hvw =>
    subDivisibility_11 (fun e => hvw (C.inj e)) (C.le v) (C.le w) hP
  refine ⟨⟨⟨fun v => intMatrixCast _ (C.E.existsIsUnitFactorial v), fun v => ?_, fun v w hvw e => hNeInProof hvw ?_,
    fun v => A.resInProof π (C.E.z v), C.E.R, fun v => A.supportMonomialRes π (C.E.int v)⟩, fun _ => rfl, fun _ => rfl, rfl⟩,
    injectiveGtZMod_9 C.inj C.le hP⟩
  · rw [← Int.cast_det, C.E.one, Int.cast_one]
    exact one_ne_zero
  · rw [← CharP.intCast_eq_zero_iff (AlgebraicClosureZMod π.1) (π.1 : ℕ)]
    simp only [intMatrixCast, Matrix.map_apply, C.existsIsUnitFactorial, PrimesMassTheory.existsIdealMvPolynomial] at e
    simp at e
    push_cast
    exact sub_eq_zero.2 e.symm

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SubBigOperatorsTheory
