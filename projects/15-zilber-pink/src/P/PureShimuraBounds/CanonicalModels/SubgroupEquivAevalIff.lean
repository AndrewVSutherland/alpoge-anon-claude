import P.PureShimuraBounds.CanonicalModels.MatrixIdentity
import P.PureShimuraBounds.CanonicalModels.ArithmeticAction

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace PureShimuraBounds.CanonicalModels.IsHomogeneousMaxSizeTheory
open PureShimura PureShimuraBounds.K Matrix MvPolynomial
variable {σ κ ι β : Type} [Fintype σ] [Fintype κ] {Z j n w : ℕ} (z : ContainsSpecialLinearImpl Z) {P : MvPolynomial σ ℂ}
theorem detBound_3 {D : Dt} (s : mvPowerSeries_3 D Z) : (isKillingDistinct D.L ℤ).det.natAbs ≤ A 1 Z := by
  have : submoduleInProof_25 (cardGt s.1) D.L 0 := ⟨s.2.1⟩
  have := ((ForAllDataInProof.denIsIntegral _ _ (impOfNatLe (K.integralBound (K := ℂ) (cardGt s.1) 99 (b := (isKillingDistinct D.L ℂ).det) (by decide) ()) (cardGtMvPolynomial s.1 99))).2.2.2.2.2.2 (isKillingDistinct D.L ℤ).det
    ((Int.cast_det (isKillingDistinct D.L ℤ)).symm.trans (Rat.cast_intCast _).symm)).2
  rw [Rat.num_intCast, Int.abs_eq_natAbs] at this
  exact Int.ofNat_le.1 this
theorem lamDvdS {q : ℚ} (h : IsAlgebraicSubringCondition Z q) : q.den ∣ Z.factorial :=
  Nat.dvd_factorial q.den_pos ((ForAllDataInProof.denIsIntegral _ _ (K.P.algebraMapIff_2 (Rat.castHom ℂ) h)).2.2.2.2.2.2 q rfl).1
theorem subgroupEquivAevalIff (addBound_3 : PureShimura.F.LieSubmoduleCondition) (mulVecLinArithmeticAction : PureShimura.F.SymplecticGroupSubDepCondition) (lieClosure : PureShimura.F.LieClosureCondition) {D : Dt} {α y} (s : mvPowerSeries_3 D Z) (a : D.subsemiringDep D α) (q : subalgebraInProof_3 Z α) (c : subgroupEquiv_3 D Z y) :
    subgroupEquiv_3 D (A 1 Z) (W.aevalIff_2 α y) := by
  obtain ⟨-, -, e, b, -⟩ := mulVecLinArithmeticAction D D _ _ y a (L.submoduleSpanInduction (addBound_3 D ⊤ y ⟨c.1.1, fun _ _ _ _ => trivial, fun _ _ => L.yMemSubmodule⟩).2.2.2.2.1)
  exact ⟨((lieClosure D).2.1 _ (a.2.2.2 y c.1.1)).2 ((congrArg (D.minpolyIdentity · _) b).trans (e.trans (((lieClosure D).2.1 y c.1.1).1 c.1))),
    MaxSizeSynthInstanceTheory.valuationStrictBound s.1 s.2.1.1 (fun x => K.P.algebraMapIff_2 (Rat.castHom ℝ) (q x.1 x.2.1)) c.2⟩
end PureShimuraBounds.CanonicalModels.IsHomogeneousMaxSizeTheory
