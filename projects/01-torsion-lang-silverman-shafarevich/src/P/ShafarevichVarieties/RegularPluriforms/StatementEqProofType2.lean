import P.ShafarevichVarieties.PeriodMaps.ProjectiveVarietiesLemmas
import P.ShafarevichVarieties.RegularPluriforms.AddSubmonoidCondition
set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces SmoothHypersurfaces.Hodge

namespace ProjectiveVarieties.Hodge

theorem statement_eq_proof_type (o : DepConditionSourceData) : DataCondition fun _ J _ _ _ D => AddSubmonoidValuationBoundCondition J D.ϑ := by
  intro σ J J' _ _ D hD p U G G' P hc G₂ P₂ hc₂ smImpl y hy j v
  have h := fun t ht => hD (G' t) (o.aLeCard _ _ _ _ 0 0 J' U G' hc.top t ht)
  obtain ⟨pj, h1, h2⟩ := h y hy
  obtain ⟨b, -, ι, -, -, e⟩ := h1 _ rfl
  choose μ hμ using fun i => (o.submoduleZMod_5.2 _ _ _ _ 0 0 J' U G' (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) hc.top
    (fun t ht => (h t ht).1) y hy (v i)).1
  have q : D.Ω (G' y) (P₂ y) = D.Ω (G' y) (P y) := _root_.funext fun x => by
    obtain ⟨a, ha⟩ := (pj.differentiableAtGtTop _).1 ((D.Z (G' y)).differentiableAtGtTop x) x (mem_chart_source _ x)
    have u := ha.2.self_of_nhds
    have on := (o.sourceInProof_3 _ _ (G' y) _).1.2 u.2.1
    obtain ⟨β, hβ⟩ := ((hc.patch y hy).pts ℂ (RingHom.id ℂ) _ on).1
    obtain ⟨β', hβ'⟩ := ((hc₂.patch y hy).pts ℂ (RingHom.id ℂ) _ on).1
    have t := (((h2 (G₂ y) (P₂ y) (hc₂.patch y hy)).1.2 _ a x β' ((D.Z (G' y)).differentiableAtGtTop x) ha hβ').trans
      (smImpl y hy ℂ (RingHom.id ℂ) _ on β β' hβ hβ' _ fun i => ((o.sourceInProof_3 _ _ (G' y) _).2.1 u.2.1 _).2
        ((u.2.2.2 _).2 ⟨0, Pi.single (finProdFinEquiv i) 1, by rw [zero_smul, zero_add]; rfl⟩))).trans
      ((h2 (G y) (P y) (hc.patch y hy)).1.2 _ a x β ((D.Z (G' y)).differentiableAtGtTop x) ha hβ).symm
    rwa [toPDet_2, toPDet_2, ((o.D1 _ _).2.1 x).1, ContainsSpecialLinearCardCondition_7.oneIdentity_186, Matrix.det_one, one_mul, one_mul,
      OpenPartialHomeomorph.left_inv _ (mem_chart_source _ x)] at t
  rw [valuationBound_10, valuationBound_10, e (P y) j _ μ hμ, e (P₂ y) j _ μ hμ, q]

end ProjectiveVarieties.Hodge

namespace ProjectiveVarieties
open Hodge

theorem hv2Impl : AddSubmonoidCondition_2 := by
  have R := cardConditionDataCondition
  have o := submoduleZModProjectiveVarieties
  have z1Impl := R.SubmoduleMatrixCondition_2 o
  have z2Impl := R.DerivationMvPowerSeriesCondition o z1Impl
  have finCasesExacts := R.hasSumTerm o (R.hMap_124 o R.SubalgebraAddBoundMatrixIdentityData) (R.hMap_72 o R.SubalgebraAddBoundMatrixIdentityData)
  have hAIdentity := R.hMap_21 o R.SubalgebraAddBoundMatrixIdentityData
  have q : AnalyticAtData := ⟨o, R.SubalgebraAddBoundMatrixIdentityData, z1Impl, z2Impl, finCasesExacts, R.ContainsSpecialLinearCardCondition_8 o finCasesExacts, R.ContainsSpecialLinearCardCondition_11 o, R.MvPolynomialContainsSpecialLinear o R.SubalgebraAddBoundMatrixIdentityData, R.ContainsSpecialLinearCondition_4 o z1Impl z2Impl, R.hMap_102 o hAIdentity (R.hMap_94 o hAIdentity)⟩
  intro N n d
  obtain ⟨u, u', hl⟩ := R.dataCondition q N n d
  refine ⟨u, u', fun σ J J' _ _ hN hn hd => ?_⟩
  obtain ⟨D, hD⟩ := R.CardCondition_7 o z1Impl z2Impl σ J J'
  obtain ⟨κ, hκ⟩ := submoduleZMod_86 (σ.r * σ.n) σ.N' σ.d' J' D.θ ⟨D.m, D.𝒢, D.Z, D.ε, D.K, fun G' hG => ⟨(hD G' hG).1,
    fun k hk => let ⟨b, ι, _, h1, h2, _⟩ := (hD G' hG).2.1 k hk; ⟨b, ι, h1, h2⟩⟩⟩ 0 0
  have a := R.hDataConditionGtPolynomialIdentity q σ J J' D hD
  have b := R.hDataConditionGt_2 q σ J J' D hD
  have e := R.hDataConditionGtConst q σ J J' D hD
  exact ⟨κ, D.θ, D.ϑ, D.ν, hκ, ⟨a.1, e.1, a.2.1, a.2.2, b.1, b.2, e.2, hl σ J J' D hD hN hn hd, R.hDataConditionGt_3 q σ J J' D hD,
    R.hDataConditionGt q σ J J' D hD⟩, statement_eq_proof_type o σ J J' D hD⟩

end ProjectiveVarieties
