import P.PureShimuraVarieties.HermitianSymmetricDomains.OfRealAmToLinearMap

set_option autoImplicit false
noncomputable section
namespace PureShimura.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : Dt} {y b : MatrixMvPolynomialCondition D.n ℝ} {w : MatrixMvPolynomialCondition D.n ℂ}

theorem specInProof_9 : N.IsDomainFiniteTypeCondition := fun D y h H m => by
  have p := yMemPts h
  obtain ⟨c⟩ := mulEqOneCommMatrix (matrixPosDef p) (((iffMulVecLinApplyMulVecNeg p).1 m).sym p)
  obtain ⟨t, t1, o, k⟩ := spec p ((iffMulVecLinApplyMulVecNeg p).1 m) c
  let σ : Fin t.card ≃ t := Fin.revPerm.trans (t.orderIsoOfFin rfl).toEquiv
  have o' : MatrixDecData D.L y fun i => c.E (σ i) *ᵥ y := ⟨fun i j => ⟨(o.mvPolynomialNeAeval _ _).1, fun d => (o.mvPolynomialNeAeval _ _).2 (σ.injective.ne d)⟩, fun i => by
    rw [σ.sum_comp fun a => c.E a *ᵥ y + matrixInProof_21 D.L y *ᵥ c.E a *ᵥ y]; exact o.sumMemSubmodule_2 _, fun i => o.sl2 _⟩
  exact ⟨_, _, fun i => σ i, fun i j d => (t.orderIsoOfFin rfl).strictMono (Fin.rev_lt_rev.2 d), fun i => t1 _ (σ i).2,
    ⟨o'.mvPolynomialNeAeval, o'.sumMemSubmodule_2, o'.sl2, o'.aevalEqZero_2 p⟩, k.trans ((σ.sum_comp _).symm.trans (sum_congr rfl fun i _ => by
      rw [fderivEqZero, smul_smul, mul_comm]; rfl))⟩


end PureShimura.L
