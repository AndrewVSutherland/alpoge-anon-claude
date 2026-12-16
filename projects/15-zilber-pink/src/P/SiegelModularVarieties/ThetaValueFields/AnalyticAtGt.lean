import P.SiegelModularVarieties.ThetaValueFields.SubmoduleIdentity
import P.PureShimuraVarieties.LieLattices.SubmoduleMatrixBinaryPolynomial

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.E
open Matrix Complex MvPolynomial PureShimura.Dt Filter Topology
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 HsImpl submoduleInProof_10 ModelInProof SubmoduleLiftCondition IsSaturatedImpl)
open SiegelModularVarieties.GaloisOrbitLemmas (CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialEqLam padicIntDistinct mvPolynomialInProof_26 AnalyticOnNhdPolynomialCondition TendstoComapCondition ValuationLamCondition ArithmeticSubmoduleMatrixCondition finrankBound natDegreeNeEval_2 finSuccEquivIdentity)
open SiegelModularVarieties.SequenceOfBlowupsCondition (HsInProof)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open PureShimura.MonodromyFramework (MatrixMvPolynomialMatrixZeroLocus inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData inrIdentity submoduleInProof_13 submoduleAddSubmonoid submoduleInProof_9)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {m₀ l Y : ℕ} {ζ : ℂ} {c₀ : Fin (C.r 3)} {g : MatrixMvPolynomialMatrixZeroLocus} (hx : mvPolynomialInProof_2.CastGtContinuousOnCondition) (R : PrImpl D g) {j : Bool}
  {v : submoduleInProof_9 g} (hvImpl : v ∈ g.X)
include hx hvImpl

theorem analyticAtGt_29 {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : f ∈ D.castGtDet) : AnalyticAt ℂ (fun v => f (R.pt j v)) v :=
  let ⟨_, a, e⟩ := ((hx D).2.1 f hf.1).2.1
  ((a _ ⟨_, (R.mem j v hvImpl).1, rfl⟩).comp_of_eq (R.analyticAtGtPolynomial j v hvImpl) rfl).congr
    ((g.op.eventually_mem hvImpl).mono fun w b => (e _ (R.mem j w b).1).symm)
theorem analyticAtGt_22 (Λ : Ls C ζ m₀ l Y) (h0 : C.θ 3 (R.pt j v) c₀ ≠ 0) (a : Λ.A) : AnalyticAt ℂ (fun v => Λ.U c₀ (R.pt j v) a) v :=
  (analyticAtGt_29 hx R hvImpl (Λ.differentiableAtGtTop a)).fun_div ((analyticAtGt_29 hx R hvImpl ((powIdentity_2 C).differentiableAtGtTop c₀)).fun_pow _) (pow_ne_zero _ h0)

end PureShimura.H.E
