import P.PureShimuraBounds.CongruenceSpans.WithReducibleMaxLtIff
import P.PureShimuraBounds.CongruenceSpans.MvPolynomialSubgroupCondition

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.IntegralAffineCharts
open Matrix MvPolynomial NumberField PureShimura.matrixInProof_3 DetIdentityAlgAlgebraicNumbersToData
open IntegralLieConnections (subsemiringDep)
open Subring (inclusion)
theorem impOfNatLe_4 {σ B : Type} [CommRing B] {ρ : σ → B} {a : B} {R R'} (h : PureShimuraBounds.C.AnalyticOnNhdBallMapsToKroneckerData R ρ a) (l : R ≤ R') : PureShimuraBounds.C.AnalyticOnNhdBallMapsToKroneckerData R' ρ a :=
  h.imp fun _ p => ⟨⟨p.1.1.trans l, fun m => (p.1.2 m).trans (Int.ofNat_le.2 l)⟩, p.2⟩
theorem subringMonoEquivFin {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s K N R R'} {a : DomIsDomainIsUnitSubringData C s K N} (h : PureShimuraBounds.C.MatrixAttributeFromColsData R a) (l : R ≤ R') : PureShimuraBounds.C.MatrixAttributeFromColsData R' a :=
  let ⟨n, υ, ζ, p, q, u, v, w⟩ := h
  ⟨n, υ, ζ, ⟨p.1.trans l, p.2.1, PureShimuraBounds.K.P.eqvAddSubmonoid p.2.2 l⟩, ⟨PureShimuraBounds.AckLeAckLtAckRightTheory.subringMono q.1 l, q.2⟩, impOfNatLe_4 u l, fun i => impOfNatLe_4 (v i) l,
    fun b => ⟨(w b).1, fun i => impOfNatLe_4 ((w b).2.1 i) l, fun i => impOfNatLe_4 ((w b).2.2 i) l⟩⟩
theorem elimRangeIdentity {ℱ : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) (c1 : MvPolynomialAlgebraicNumbers) (c2 : C2Impl) (c3Impl : fEqFinrank) (ofNatCond : logHeightDistinct) (ofNatCond_2 : matrixLeSubmodule) (dvdRflAlg : evalNeEvalEval) (dvdRflMk : xMemCard) (htFinrankBound : derivativeEqSubmodule)
    (mkHu : CardMvPolynomialCondition) (inj : IntegralExpansions.ValuationSubringAevalCondition) (existsCastSubmatrix : PureShimuraBounds.C.LiePlaceMaxCondition) (rangeIdentity_3 : PureShimuraBounds.M.hcoordEachInl (fun R => ℱ (ℱ R)) S) : PureShimuraBounds.M.MvPolynomialSubgroupCondition_3 (PureShimuraBounds.casesZero ℱ) S := fun D 𝔱 T o m x R elimInProof_5 z₀ xs ε li => by
  obtain ⟨s, l, H, μ, N₀, K, W, sh, sz, h1, h2, A, g, prodEqZero, h⟩ := rangeIdentity_3 D 𝔱 T o m x R elimInProof_5 z₀ xs ε li
  obtain ⟨𝒢, ok, G, pr⟩ := existsCastSubmatrix _ _ _ _ W _ H _ A _ sz.2.2.2 g
  refine ⟨s, l, H, μ, N₀, K, 𝒢, sh, ⟨PureShimuraBounds.M.withReducibleLeRfl_6 sz.1 (equivFinInProof.valuationBound 2), sz.2.1.trans (equivFinInProof.valuationBound 2), sz.2.2.1.trans (PureShimuraBounds.M.withReducibleLeRfl_2 (equivFinInProof.valuationBound 2)),
    fun a k => subringMonoEquivFin (pr a k) (equivFinInProof.valuationBound 2)⟩, A.fin.2.2.1, h1, h2, G, fun p hp n v r m₀ δ inrLeValuation => ⟨W.etaleCoordinates_2 v, ?_⟩⟩
  have h := h p hp.out n v r m₀ δ inrLeValuation
  obtain ⟨a1, a2, a3, a4Impl, ackBound_2, ackBound_3, a7⟩ := c1 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨b1Impl, b2Impl, b3Impl, b4Impl⟩ := c2 _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨d1, d2, d3, mulLePow, valuationIdentity_8⟩ := c3Impl _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨e1, e2, e3Impl⟩ := ofNatCond _ _ _ _ W _ H _ A p v h 𝒢 ok
  obtain ⟨f1, f2⟩ := mkHu _ _ _ _ W _ H _ A p v h T o m _ _ _ _ prodEqZero ε.symm.surjective inrLeValuation.oneLtLog.dense.1 fun y I τ c i =>
    ((inj T m _ p inrLeValuation.finiteDimensionalEqFinrank.valuationLtOne y).2 I τ c ⟨_, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩).1
  exact { evalDistinct := f1, exp := f2, all := a1, dom := a2, subMembership := a3, evalGtToSubring := a4Impl, withLpEqStar := ackBound_2, sg := ackBound_3, xInProof_4 := a7, loc := b1Impl, ballContinuousAt := b2Impl, hValuationStrictBound := b3Impl, eta := b4Impl
          cover := d1, fin := d2, subringEqOver := d3, up := mulLePow, meet := valuationIdentity_8, idealMembership_2 := e1, idealEqP := e2, constantCoeffEqAlgebraMap := e3Impl
          fn := ofNatCond_2 _ _ _ _ W _ H _ A p v h 𝒢 ok, tg := dvdRflAlg _ _ _ _ W _ H _ A p v h 𝒢 ok
          xInProof_2 := dvdRflMk _ _ _ _ W _ H _ A p v h _ _ _ _ inrLeValuation.oneLtLog.subMembership, stabInProof_12 := htFinrankBound _ _ _ _ W _ H _ A p v h T o m _ prodEqZero }
end PureShimura.IntegralAffineCharts
namespace PureShimura.MulSemiringActionCarrier
open Matrix PureShimura.GradedRingModels PureShimura.matrixInProof_3 PureShimura.HeckeFrobenius
theorem elimEquivFinMem {ℱ : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (equivFinInProof : PureShimuraBounds.submoduleCompletion ℱ) (pderivGt : matrixInProof_72) (subfieldIff : PureShimuraBounds.M.SubgroupMvPolynomialCondition ℱ S) (factorialBoundIdentity : PureShimuraBounds.M.ElimMvPolynomialCondition ℱ S) (sp : PureShimuraBounds.M.MeasurableSpaceMeasureCondition_3 ℱ S) (submoduleEqM : PureShimuraBounds.M.QuotientSetoidCarrier ℱ S) (evalEqZero_3 : PureShimuraBounds.M.MvPolynomialSubgroupCondition_3 ℱ S) (phi : PureShimuraBounds.M.MvPolynomialAevalCondition_5 ℱ S) :
    PureShimuraBounds.M.CharZeroCardCondition (PureShimuraBounds.casesZero ℱ) S fun b 𝒢 => ∀ g ∈ 𝒢, PureShimuraBounds.C.MatrixAttributeFromColsData b g := fun D c 𝔱 m₀ R elimInProof_5 h₀ _ => by
  have := equivFinInProof.subMemSubmodule elimInProof_5.1.1
  obtain ⟨T, o, m, z₀, wt, ε, a, ha⟩ := subfieldIff D 3 R elimInProof_5.1 PureShimuraBounds.M.subringInProof_30
  obtain ⟨x, rfl, xs⟩ := (factorialBoundIdentity D _ 3 T o m _ z₀).1 c (pderivGt D c 𝔱 elimInProof_5.2.1).1 (PureShimuraBounds.M.subringMonoMatrix elimInProof_5.2.2.1)
  obtain ⟨r, _, r1, r2, h1⟩ := sp D 𝔱 T o m x _ elimInProof_5.up z₀.up xs m₀ h₀ (by omega)
  have h3 := submoduleEqM D _ 𝔱 3 T o m _ elimInProof_5.up z₀ rfl
  obtain ⟨s, l, H, μ, N₀, K, 𝒢, sh, ⟨s1, _, s3Impl, s4Impl⟩, a4Impl, ackBound_2, ackBound_3, a7, h2⟩ := evalEqZero_3 D 𝔱 T o m x (ℱ (ℱ (ℱ (ℱ R)))) elimInProof_5.up z₀.up xs.up ε ⟨wt, a, ha⟩
  have h4 := phi D 𝔱 T o m x _ elimInProof_5.up z₀.up xs.up ε ⟨wt, a, ha⟩ s l H μ N₀ K 𝒢 sh s1
  have := equivFinInProof.mul R (a := 3) (c := m₀)
  replace ackBound_2 := (Nat.dvd_factorial (by have := r1.pos; positivity) (equivFinInProof.mul (ℱ (ℱ (ℱ R))) (a := 3 * m₀) (c := r))).trans ackBound_2
  refine ⟨s, l, H, μ, r, N₀, K, 𝒢, sh, PureShimuraBounds.M.withReducibleLeRfl_6 s1, r1, r2, a4Impl, ackBound_2, by omega, s3Impl.trans PureShimuraBounds.M.withReducibleLeRfl_2, fun g k => IntegralAffineCharts.subringMonoEquivFin (s4Impl g k) (by omega), a7,
    fun p hp _ v => ?_⟩
  have n : (True ∧ (ℱ (ℱ R)) < p) ∧ ¬ p ∣ N₀ ∧ (ℱ (ℱ (ℱ (ℱ (ℱ (ℱ R)))))) < p := ⟨⟨trivial, by omega⟩, Nat.not_dvd_of_pos_of_lt a4Impl (by omega), by omega⟩
  replace h1 := PureShimuraBounds.M.primeWithReducible h1 hp.out v
  refine ⟨h1.1, fun k => ?_⟩
  obtain ⟨δ, s2, mapDomainEqDegree⟩ := h1.2 fun a ha => k a (ackBound_3 (PureShimuraBounds.M.withReducibleLeRfl_2 (by omega) ha))
  refine ⟨_, s2, fun isAdicCompleteIdeal => ?_⟩
  obtain ⟨j, A, e⟩ := s2.mulEqPow_2.2.2.1
  have g : SubgroupValuationSubringCoprimePhi (S.C D) 𝔱 o m x v K r m₀ δ := ⟨k, isAdicCompleteIdeal, ⟨(hp.out.coprime_iff_not_dvd.mpr fun d => n.2.1 ((d.mul_left _).trans ackBound_2)).symm,
    (hp.out.coprime_iff_not_dvd.mpr fun d => n.2.1 (((d.mul_left 3).mul_right _).trans ackBound_2)).symm⟩, s2, mapDomainEqDegree,
    h3 p hp.out n.1.2 v.V v.lt v.lt (fun a ha => k a (ackBound_3 (PureShimuraBounds.M.withReducibleLeRfl_2 (by omega) ha))) δ ⟨s2.mulEqPow_2.1, s2.mulEqPow_2.2.1,
      ⟨j, of fun i i' => m₀ * A i i', e.trans (by ext; simp [mul_assoc])⟩, s2.mulEqPow_2.2.2.2⟩⟩
  obtain ⟨𝒜, F⟩ := h2 p n.2.1 v r m₀ δ g
  obtain ⟨Φ, G⟩ := h4 p n.2.2 v r m₀ δ g 𝒜 F
  exact ⟨𝒜, Φ, phiDom F G⟩
end PureShimura.MulSemiringActionCarrier
