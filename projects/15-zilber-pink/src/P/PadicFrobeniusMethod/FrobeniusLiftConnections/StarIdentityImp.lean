import P.PureShimuraBounds.CongruenceSpans.WithReducibleMaxLtIff
import P.PureShimuraBounds.EffectiveWitnesses.StarCondition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M
open PureShimura PureShimura.GradedRingModels PureShimura.HeckeFrobenius Matrix
variable {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (g : submoduleCompletion F) (sp : ComplexityBounds.SubmonoidCondition F) {D : Dt} {c : MatrixMvPolynomialCondition D.n ℝ} {𝔱 : CoeffConstantZeroCondition D.n} {R : ℕ}
theorem matrixInProof_334 (h : ExplicitInequalitiesImpl F S) : isLeftIsRight F S := fun D _ R e s M l => e ▸ h.nm D M R s l
include sp
theorem KerIsOfFinAddOrderRangeKerData.submoduleIffSubalgebra (h : KerIsOfFinAddOrderRangeKerData D c 𝔱 R) : ComplexityBounds.MatrixContainsSpecialLinearCondition_2 R D c 𝔱 := ⟨h.1, h.2.1, (sp R _ 𝔱 h.1.1 h.1.2.1.1).2 h.2.2.2, ComplexityBounds.submoduleIff_15.1 h.2.2.1⟩
theorem subalgebraInProof_32 (pderivGt : ComplexityBounds.MatrixEncardCondition_2 F) : matrixInProof_72 F := fun D c 𝔱 R h => (pderivGt.1 D c 𝔱 R (h.submoduleIffSubalgebra sp)).2.2
include g
theorem inlInrDet (h : ComplexityBounds.MatrixContainsSpecialLinearCondition_2 R D c 𝔱) : KerIsOfFinAddOrderRangeKerData D c 𝔱 (F R) :=
  ⟨castLeMatrix h.1 (g.auxTerm R), h.2.1, subringMonoMatrix (ComplexityBounds.submoduleIff_15.2 h.2.2.2) (g.auxTerm R), (sp R _ 𝔱 h.1.1 h.1.2.1.1).1 h.2.2.1⟩
theorem impSubmoduleIff (toPArithmeticAction : ComplexityBounds.PolynomialSubringCondition F) : PolynomialSubringCondition F := fun D 𝔱 R o h => (toPArithmeticAction D 𝔱 R h.1 (h.submoduleIffSubalgebra sp).2.2.1 o).imp fun _ k =>
  ⟨o, withReducibleLeRfl_7 h.2.2.2 (g.auxTerm R), fun i => ComplexityBounds.submoduleIff_15.2 (k.1 i), fun i j => castRingHomIsAlgebraic (k.2 i j)⟩
theorem injectiveIdentitySubmoduleIff (injectiveIdentity : ComplexityBounds.SubalgebraCastCondition F) : SubalgebraCastCondition (casesZero F) := fun D c 𝔱 R h U r =>
  let ⟨D₁, differentiableAtInProof_34, φ, z, l, a, b, e, f⟩ := injectiveIdentity D c 𝔱 U R (h.submoduleIffSubalgebra sp) r
  ⟨D₁, differentiableAtInProof_34, φ, z, l, (inlInrDet g sp ⟨a, l.one.1.1, b, ComplexityBounds.submoduleIff_15.1 a.2.2⟩).up (g.valuationBound 2), powBoundInProof_34 (fun i j => castRingHomIsAlgebraic (e i j)) (g.valuationBound 1),
    subringMonoMatrix (ComplexityBounds.submoduleIff_15.2 f) (g.valuationBound 1)⟩
theorem starIdentityImp (tr : ComplexityBounds.TorsionPointsIsOfFinAddOrder F) (starIdentity_2 : ComplexityBounds.ValuationSubringTranscendental F) : ValuationSubringTranscendental (casesZero F) := fun D R s => by
  refine ⟨?_, fun k => (starIdentity_2 D R s k).1.imp fun _ h => (inlInrDet g sp h).up (g.valuationBound 2)⟩
  obtain ⟨y, -, 𝔱, a, b, -, e⟩ := tr D R Set.univ s isOpen_univ (fun _ _ _ _ _ _ => trivial) ⟨_, trivial, mem_connectedComponentIn D.mem⟩
  have le : D.subDep y ≤ 𝔱 := sInf_le a.2
  refine ⟨y, ⟨a.1, Submodule.span_eq_bot.2 ?_⟩, subringMonoMatrix (ComplexityBounds.submoduleIff_15.2 e) (g.valuationBound 1)⟩
  rintro _ ⟨x, hx, x', hx', rfl⟩
  exact L.cenIff.1 (b.ge (le hx')) x (le hx)

end PureShimuraBounds.M
