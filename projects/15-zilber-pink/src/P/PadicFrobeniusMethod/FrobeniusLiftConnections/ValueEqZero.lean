import P.PadicFrobeniusMethod.FrobeniusLiftConnections.SubalgebraStdCondition
import P.PadicFrobeniusMethod.WeightSupportedMatrices.MonotoneMapIsLocalHom

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.hInlGt
open Matrix

theorem subringInProof_264 : IntegralLieConnections.SubalgebraStdCondition_5 := fun _ _ _ σ => by
  obtain ⟨c, -, c1⟩ := σ.existsIsUnitFactorial
  refine ⟨c, fun k _ _ ok ψ a f => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  obtain ⟨h, d, hd, h0, -, d2⟩ := γ.idealMemAdjoin
  refine ChevalleyGroups.gMembership (δ.tor a.2 a.1.exists_right_inv.choose_spec (fun i j t => ?_) fun _ => trivial)
  have e := congrFun₂ (a.2 h) i j
  rw [f h h0, hd, mul_diagonal, diagonal_mul, mul_comm, eq_comm, ← sub_eq_zero, ← sub_mul] at e
  exact (d2 i j (sub_ne_zero.1 t)).mul_right_eq_zero.1 e
theorem valueEqZero_146 (hR : ChevalleyGroups.MvPolynomialCardCondition) (hB : ChevalleyGroups.NumberFieldFinrankCondition_2) (hbasisInr : ChevalleyGroups.ForAllDataSubringCondition) (hA : ChevalleyGroups.SubfieldCountableCondition) (hI : ChevalleyGroups.IdealValuationSubringCondition) : IntegralLieConnections.SubalgebraStdCondition_3 := IntegralLieConnections.hbasisInrMax hR hB hbasisInr hA hI subringInProof_264

end PureShimura.PadicFrobenius.hInlGt
