import P.NumberFieldHouses.SlopeTwoReduction.PrimeMvPolynomialCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace RenameCRenameXTheory

theorem wittVectorEqAevalIdentity_2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι') (l : ι) :
    WittVector.map (renameElimInr K n f).toRingHom (aevalIdentity p (fun _ : ι => n) K l) = aevalIdentity p (fun _ : ι' => n) K (f l) := by
  refine WittVector.ext fun j => ?_
  simp only [WittVector.map_coeff, aevalIdentity, WittVector.coeff_mk]
  split_ifs with h
  · simp only [renameElimInr, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact rename_X _ _
  · simp

theorem wittVectorIdentity_12 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (a : WittVector p K) :
    WittVector.map (renameElimInr K n f).toRingHom (WittVector.map (C : K →+* idealMvPowerSeries K fun _ : ι => n) a) =
      WittVector.map (C : K →+* idealMvPowerSeries K fun _ : ι' => n) a := by
  refine WittVector.ext fun j => ?_
  simp [WittVector.map_coeff, renameElimInr]

end RenameCRenameXTheory

theorem mvPolynomialInductionOn_2 : PrimeMvPolynomialCondition_11 := by
  intro p _ ι ι' n f P
  induction P using MvPolynomial.induction_on with
  | C a => simp only [rename_C, eval₂_C, RenameCRenameXTheory.wittVectorIdentity_12]
  | add P Q hP hQ => simp only [map_add, eval₂_add, hP, hQ]
  | mul_X P l hP => simp only [map_mul, rename_X, eval₂_mul, eval₂_X, hP, RenameCRenameXTheory.wittVectorEqAevalIdentity_2]

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
