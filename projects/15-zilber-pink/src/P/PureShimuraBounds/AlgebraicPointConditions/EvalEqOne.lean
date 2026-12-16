import P.SiegelSubdomainBounds.SubdomainZilberPink.VanishingIdealLie
import P.PureShimuraVarieties.GeneralPosition.SchemeBranchSmoothCurveIntegralData

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B.OptMemAlgebraicClosureIffTheory
open PureShimura PureShimura.mvPolynomialInProof_2

theorem evalEqOne (n1 : SiegelModularVarieties.F.submoduleMatrix) (n2Impl : SiegelModularVarieties.F.submoduleMatrix_16) (aLePow : SiegelModularVarieties.F.SubgroupClosedCondition) (kroneckerMapEqTrace : SiegelModularVarieties.F.ModelClosedConditionCondition) (p2 : SiegelModularVarieties.F.BinaryPolynomialImpl) (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition)
    (al : PureShimura.CharZeroFamCondition) (subringInProof_18 : CharZeroFamCondition_2) (ixImpl : mvPolynomialInProof_2.OneCardCondition) (ho : CastGtContinuousOnCondition) (psImpl : SubMembershipClosedCondition) (isHomogeneousIdentity : MatrixIsHomogeneousCondition) (sp : SubringCharZeroCondition_3) (boundedDegreePolynomial : PureShimura.SubringBaseCondition) : GaussianRealDistCondition := fun D Γ ar => by
  have s := (mulEqDiagonal n1 n2Impl aLePow kroneckerMapEqTrace p2 lv addBound_3 mulVecLinArithmeticAction al subringInProof_18 ixImpl ho psImpl isHomogeneousIdentity sp).1 boundedDegreePolynomial D.n D.L D.y₀ Γ D.mem ar
  obtain ⟨_, θ, _, B⟩ := boundedDegreePolynomial D 3 three_pos dvd_rfl
  obtain ⟨Λ, k⟩ := evalEqPow n1 kroneckerMapEqTrace p2 lv subringInProof_18 ixImpl ho psImpl isHomogeneousIdentity sp B ar
  have c : ∀ W, SiegelModularVarieties.F.ClosedImpl D.X (coeffEqSign D Γ) W ↔ SiegelModularVarieties.F.ClosedImpl D.X (coeffEqSign D Λ) W ∧ ∀ γ ∈ Γ, ∀ x ∈ W, arithmeticAction γ x ∈ W := fun W => by
    rw [k.c'.cl, topIdentity_2, inrBoundIdentity]
  refine ⟨⟨(c _).2 ⟨k.n.empty, nofun⟩, fun Y Z y z => (c _).2 ⟨k.n.union Y Z ((c Y).1 y).1 ((c Z).1 z).1, fun γ g x u =>
    u.imp (((c Y).1 y).2 γ g x) (((c Z).1 z).2 γ g x)⟩, fun 𝒞 n h => k.n.wf 𝒞 n fun Y u => ((c Y).1 (h Y u)).1, ?_⟩, s⟩
  have b := s.2.2.1.bddAbove
  unfold PureShimura.chains PureShimura.Subvariety at b
  rw [k.e] at b
  exact b

end PureShimuraBounds.B.OptMemAlgebraicClosureIffTheory
