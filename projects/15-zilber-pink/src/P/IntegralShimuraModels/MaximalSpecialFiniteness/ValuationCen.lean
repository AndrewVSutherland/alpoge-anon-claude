import P.IntegralShimuraModels.HeckeFrobenius.ToSubringConstantCoeff
set_option autoImplicit false
noncomputable section
namespace PureShimura.HeckeFrobenius.ValuationMapSumLtTheory
open MvPowerSeries PureShimura.GradedRingModels PureShimura.IntegralExpansions PureShimura.distLeAdd.T
open PureShimura.GradedRingModels.subgroupInProof hiding X ext

theorem valuationCen (cn : ClosureIsPreconnectedCondition) (constantCoeffEqAdd : GeneralTypeIsAlgebraicCondition) (ijImpl : ValuationSubringAevalCondition) (eg : RationalPointAlgebraicNumbers_3) : ValuationRationalPointCondition_2 := by
  classical
  intro T m V p G
  obtain ⟨hp, K₀, π, s, differentiableOnGtEval, valuationLtOne⟩ := id G
  obtain ⟨w, u⟩ := valuationLtOne.algebraicIndependentIdentity
  have h1 : ∀ f ∈ m.B V ⊥, ConeConditionCastAddCondition m V f → ∀ y, m.Pt V y → V.valuation (T.ev y f) < 1 := fun f a n y h => by
    obtain ⟨P, -, l, e⟩ := cenImpl h
    exact algebraicIndependentEqZero G a (T.ev y : T.R →+* ℂ) V (vMembership_2 h a) (fun b k => (e b).1 (l k)) fun b k => (u b).2.1 (k _ T.ι w fun g o =>
      isFractionRingRingEquivOfRingEquivEq (T.ρ g).toRingEquiv f ▸ (comapIffValuation_8 w _ _).1 (n _ (u.comapSubmodule o)))
  refine ⟨h1, fun Δ x K le h d => ?_⟩
  have h2 : ∀ f ∈ m.B V ⊥, AevalNormCondition V Δ x f → ConeConditionCastAddCondition m V f := fun f a v w u =>
    algebraicIndependentEqZero G a T.ι w (u.int (m.valuationBound_12.1 a).2) (fun b => (u b).2.2) fun b k => d b fun η o t r =>
      k _ (T.ev (t • η • x) : T.R →+* ℂ) V fun g o' => mulSmulMulMem v (le o') η o t r
  refine ⟨h2, fun cp r Δ' ixImpl f a f' a' integrableGt v => ?_⟩
  obtain ⟨I, τ, k⟩ := (ijImpl T m V p G x).1 h
  have h3 : ∀ f ∈ m.B V ⊥, (∀ y I τ, OverValuationCondition m V y I τ → m.RationalPointInProof AlgebraicNumbersImpl y → subringInProof_21 V (τ f)) → ∀ η ∈ Δ, w.valuation (T.ι (T.ρ η f)) < 1 →
      ConeConditionCastAddCondition m V f := fun f a integrableGt η o s => by
    have b := ((K η o).1.1 f).2 a
    obtain ⟨A, l, e, fx⟩ := eg T m V p G x I τ k r {T.ρ η f} (fun _ z γ q => by
      rw [Finset.mem_singleton.1 z]
      have o' := mul_mem (le q) o
      obtain ⟨I', τ', k'⟩ := (ijImpl T m V p G _).1 (((K _ (inv_mem o')).1.2 x).2 h)
      rw [← mulIdentity_26]
      exact (valuationStrictBound constantCoeffEqAdd G k' (τ.comp (T.ρ (γ * η) : T.R →ₐ[AlgebraicNumbersImpl] T.R)) (fun f => (k.2.2.1 _).trans (smulInvSmulMulIdentityEq ..))
        (fun b => (K _ o').2 x I τ k _) f).1 (integrableGt _ _ _ k' fun i => smulInvSmulMulIdentityEq (γ * η) x _ ▸ totalDegreeEqAeval r _))
    refine h2 f a fun g o' t r => ?_
    rw [← T.algebraicNumbersIdentity η]
    exact h1 _ b (fun w' u' => cn T m V K₀ π _ p hp differentiableOnGtEval valuationLtOne cp A l.1 l.2.1 e w w' u u' _
      (m.valuationBound_12.2 ⟨fx _ (Finset.mem_singleton_self _), (m.valuationBound_12.1 b).2⟩) s) _ (((K η o).1.2 _).2 (fixedFieldMemIcc K h o' r))
  have := Subgroup.fintypeOfIndexNeZero ixImpl
  have b := fun q : Δ ⧸ Δ'.subgroupOf Δ => ((K _ q.out.2).1.1 _).2 (mul_mem a a')
  have := h2 _ (prod_mem fun q (_ : q ∈ Finset.univ) => b q) (fun η o t r => by
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (QuotientGroup.mk ⟨η, o⟩))]
    refine submatrixIdentity_9 V ?_ (prod_mem fun q _ => vMembership_2 (fixedFieldMemIcc K h o r) (b q))
    rw [smulInvSmulMulIdentityEq, T.mvPolynomialNeAeval, ← mul_smul _ η]
    exact v _ (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := Δ'.subgroupOf Δ) ⟨η, o⟩))))
      t r) w u
  rw [map_prod] at this
  obtain ⟨q, e⟩ := subringMembership_17 w this
  rw [map_mul, map_mul T.ι] at e
  exact (valuationStrictBound_15 w e).imp (h3 f a (fun y I τ k r => (integrableGt y I τ k r).1) _ q.out.2) (h3 f' a' (fun y I τ k r => (integrableGt y I τ k r).2) _ q.out.2)

end PureShimura.HeckeFrobenius.ValuationMapSumLtTheory
