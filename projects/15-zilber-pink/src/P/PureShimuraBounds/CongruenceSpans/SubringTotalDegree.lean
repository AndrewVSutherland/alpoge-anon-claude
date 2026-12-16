import P.PureShimuraBounds.CongruenceSpans.WithReducibleMaxLtIff
import P.PureShimuraBounds.CongruenceSpans.MvPolynomialSubgroupCondition
import P.PureShimuraBounds.EffectiveWitnesses.SubalgebraCondition
import P.PureShimuraBounds.CanonicalModels.ValSpan
import P.IntegralShimuraModels.AutomorphicGradedModel.DvdThreePos
import P.PureShimuraVarieties.RootsAndWeights.OutParamNoIndex

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M
open PureShimura PureShimura.GradedRingModels PureShimura.HeckeFrobenius Matrix
variable {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData}
theorem matrixIffAddMul (h : X.PtsTailGtCondition F S) : PtsTailGtCondition F S := by
  rintro D _ R rfl s k f σ x x' x'' u u'' α β fx
  obtain ⟨ζ, z, -, h⟩ := h D R k s f
  exact h σ x x' x'' u u'' α β (fx ζ (withReducibleLeRfl z))
theorem selSubmoduleCompletion (g : submoduleCompletion F) (h : NumberFieldPrimeCondition F S) : X.NumberFieldPrimeCondition F S := fun D R s selImpl =>
  let ⟨c, l, h⟩ := h D R s selImpl; ⟨c, l, D.n, s.2.1.1.trans (g.auxTerm R), h⟩
theorem subringTotalDegree (finrankEqProd : CanonicalModels.SubgroupEquivSubalgebraCondition (A 20)) (g : submoduleCompletion F) (starIdentity_2 : ValuationSubringTranscendental F) (hk : SubsemiringDepMatrixCondition_3 F S) : MatrixCondition_3 (casesZero F) S := fun D C M T o m R z => by
  have := g.subMemSubmodule z.sd.1
  obtain ⟨c, cm⟩ := (starIdentity_2 D R z.sd).1
  obtain ⟨α, q, -, a, -, f, n⟩ := finrankEqProd D _ c (castLeMatrix z.sd) cm
  obtain ⟨γ, rfl⟩ := (o.inj.2 α).2 (MBImpl.existsExistsImpMulIdentity a.1)
  obtain ⟨h1, h2⟩ := hk (F (F (F (F R)))) T D D o 1 M m z.withLpEqStar.up
  obtain ⟨x, e, xs⟩ := h2 c cm.1 (subringMonoMatrix cm.2)
  rw [MBImpl.adjoinIff] at e
  subst e
  exact ⟨(castLeMatrix z.sd).2.1.1, z.mvPolynomialIdentity_20.up, x, γ, ⟨f, n⟩, xs.up, (h1 D 1 M m γ _ z.withLpEqStar.up (powBoundInProof_34 q (K.powBoundInProof_5 g (n := 3) (by decide) _)) (by rw [Matrix.mul_one, Matrix.one_mul])).up⟩

end PureShimuraBounds.M
