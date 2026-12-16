import P.NumberFieldHouses.FixedDegreeWittVectors.PrimeCharPCondition

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps

theorem wittVectorMatrix : PrimeShiftCondition_2 := by
  intro p _ m K S ι _ _ _ _ _ x Q
  show ev K _ _ Q = ev K _ _ Q
  have h : (fun l => WittVector.map (C : S →+* idealMvPowerSeries S fun _ : ι => m + 1) (x l) +
      ∑ k, WittVector.map C ((1 : Matrix ι ι (WittVector p S)) l k) * aevalIdentity p (fun _ : ι => m + 1) S k) =
      Pt.map (C : S →+* idealMvPowerSeries S fun _ : ι => m + 1) x + aevalIdentity p _ S := by
    funext l
    simp only [Matrix.one_apply, apply_ite (WittVector.map _), map_one, map_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.add_apply]
    rfl
  exact congrArg (fun y => ev K _ y Q) h

end Arithmetic.FixedDegree
