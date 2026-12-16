import P.PureShimuraBounds.AlgebraicPointConditions.InvHasDerivAtPi
import P.PureShimuraBounds.CanonicalModels.BijCompOfEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.NeIffEvalMvPolynomialTheory.hDataConditionGtPolynomialIdentity
open PureShimura MvPolynomial Filter Topology
open SiegelModularVarieties (IdealIndRenameBindData)
theorem bijFderivIdentity (finsuppAntidiagIffDegree : MonodromyFramework.CharZeroCardCondition) (natDegreeEqQ : PureShimura.Z.CardAlgOfSizeCondition) (lv : PureShimura.F.CanonicalHeightsImpl) : BaseConditionAnalyticOnNhdCondition := fun D M κ _ θ 𝒯 M0 M3Impl b c => by
  have q := c.bij.1
  refine ⟨fun v m => (q v m).2 ▸ CanonicalModels.EvalMvPolynomialBijTheory.analyticAtGtPolynomial finsuppAntidiagIffDegree c b (q v m).1, fun v m q₀ r => ?_, fun v m v' m' r => ?_⟩
  · obtain ⟨S, Ψ, e, k⟩ := CanonicalModels.EvalMvPolynomialBijTheory.fderivIdentity finsuppAntidiagIffDegree natDegreeEqQ c M0 M3Impl b (q v m).1
    obtain ⟨a1, a2, a3, -, a4Impl⟩ := k q₀ r
    rw [(q v m).2] at e
    refine ⟨Ψ, a2, ?_, ((continuousAt_fst (p := (v, q₀))).eventually e).mono fun z h ⟨s, s0, u⟩ => u ▸ (h s s0).2⟩
    filter_upwards [a4Impl, a1.continuousAt.eventually_ne a3] with p h n ⟨y, y1Impl, s, _, u⟩
    exact ⟨_, n, h fun j P i o => by rw [u, mvPowerSeriesDvdDiagonal i, o _ (q y y1Impl).1, mul_zero]⟩
  obtain ⟨γ, g, e⟩ := (b.sep _ (q v m).1 _ (q v' m').1).1 r
  have a := ((lv D M).1 γ).1 g
  refine ⟨_, c.differentiableAtGtTop γ a.1, by rw [← e]; exact (q v' m').2, fun w u => ?_⟩
  have n : arithmeticAction γ (c.pt w) ∈ D.X := a.1.2.subset ⟨_, (q w u).1, rfl⟩
  exact ⟨(c.bij.2 _ n).1, (b.sep _ (q w u).1 _ (q _ (c.bij.2 _ n).1).1).2 ⟨γ, g, (c.bij.2 _ n).2.1⟩⟩

end PureShimuraBounds.NeIffEvalMvPolynomialTheory.hDataConditionGtPolynomialIdentity
