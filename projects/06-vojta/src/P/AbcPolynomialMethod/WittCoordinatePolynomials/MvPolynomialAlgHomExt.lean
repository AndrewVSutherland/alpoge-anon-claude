module
public import P.EffectiveVojtaInequality.RestrictionOfScalars.ArithmeticCondition
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem mvPolynomialAlgHomExt : PrimeWittVectorCondition_25 := by
  intro p _ K _ ι d n c S _ _ z
  refine MvPolynomial.algHom_ext fun v => ?_
  obtain ⟨⟨q, j⟩, hj⟩ := v
  have hjn : j < n := hj
  rw [AlgHom.comp_apply]
  have e1 := depEqCoeff (K := K) (dep := fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d, WittVector.map (algebraMap K S) (c q.2 a) * z (q.1, a)) ⟨(q, j), hj⟩
  rw [e1]
  unfold wittVectorAevalIdentity_2
  have e2 := depEqCoeff (K := K) (dep := fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* idealMvPowerSeries K (fun _ : ι × Fin d => n)) (c q.2 a) * aevalIdentity p (fun _ : ι × Fin d => n) K (q.1, a)) ⟨(q, j), hj⟩
  rw [e2]
  let f : idealMvPowerSeries K (fun _ : ι × Fin d => n) →+* S := (ev K (fun _ : ι × Fin d => n) z : idealMvPowerSeries K _ →+* S)
  have h1 : ev K (fun _ : ι × Fin d => n) z
      ((∑ a : Fin d, WittVector.map (C : K →+* idealMvPowerSeries K (fun _ : ι × Fin d => n)) (c q.2 a) *
        aevalIdentity p (fun _ : ι × Fin d => n) K (q.1, a)).coeff j) =
      (WittVector.map f (∑ a : Fin d, WittVector.map (C : K →+* idealMvPowerSeries K (fun _ : ι × Fin d => n)) (c q.2 a) *
        aevalIdentity p (fun _ : ι × Fin d => n) K (q.1, a))).coeff j := by
    rw [WittVector.map_coeff]
    rfl
  rw [h1]
  refine (DepWittVectorTheory.wittVectorIffCoeff (n := n)).1 ?_ j hjn
  simp only [map_sum, map_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  · congr 1
    ext i
    rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
    exact MvPolynomial.aeval_C _ _
  · exact wittVectorIdentity_2 (K := K) (dep := fun _ : ι × Fin d => n) z (q.1, a)

end Arithmetic
