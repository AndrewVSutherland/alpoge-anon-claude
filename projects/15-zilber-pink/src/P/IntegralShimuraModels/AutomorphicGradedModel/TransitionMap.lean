import P.IntegralShimuraModels.HeckeFrobenius.MvPowerSeriesValuation
import P.IntegralShimuraModels.AutomorphicGradedModel.MatRelIndex
import P.IntegralShimuraModels.AutomorphicGradedModel.ArithmeticAction
import P.PureShimuraVarieties.GaloisActionOnPoints.TransitionMap2

set_option autoImplicit false
noncomputable section
namespace PureShimura.HeckeFrobenius.ValuationAlgebraMapCondition
open MvPowerSeries PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions

theorem powDvdIdeal (h : PureShimura.MBImpl.ForAllDataIsLocalRingCondition) : HeckeFrobenius.MBImpl.ForAllDataIsLocalRingCondition := fun T m V p g A l => h T m V p g A ⟨l.1, l.2.1, l.2.2⟩
theorem hk2Impl (h : PureShimura.MBImpl.SubgroupSubsemiringDepCondition) : HeckeFrobenius.MBImpl.SubgroupSubsemiringDepCondition := h
theorem subtypeEqIdeal (h : PureShimura.MBImpl.FullCondition_2) : HeckeFrobenius.MBImpl.FullCondition_2 := h
theorem submoduleFiniteDimensional_2 (h : PureShimura.MBImpl.AlgSubfieldCondition) : HeckeFrobenius.MBImpl.AlgSubfieldCondition := h
theorem submoduleFiniteDimensional (h : SubgroupSubmoduleCondition) : PureShimura.MBImpl.AlgSubfieldCondition := fun T m c => by
  obtain ⟨K, π, s, d, H⟩ : ∃ K₀ π s, m.submoduleInProof_43 K₀ ∧ ∀ K, K₀ ≤ K → FiniteDimensional ℚ K →
    m.submoduleInProof_43 K ∧ PrimeValuationSubringCondition fun p V => m.ValuationCondition V K π s p := by first | exact h T m c | exact h T m
  obtain ⟨-, N, inlInr_2, a⟩ := H K le_rfl d.1
  exact ⟨N, inlInr_2, fun p hp nd V lt => ⟨hp, K, π, s, d, a p hp nd V lt⟩⟩
theorem valuationDistinct_9 (c : F.C2Impl) : PureShimura.MBImpl.SubMembershipArithmeticAction_3 := fun _ _ h _ hy e => PureShimura.GaloisActionOnPoints.IsPreconnectedConnectedComponentInTheory.vEqAlgebraicIndependent c h hy e
variable {T T' : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {m' : T'.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ}
theorem cardFiniteDimensional {n : ℕ} (h : n = T.n) (I : Fin (n + 1) → m.κ) (τ : T.R →ₐ[AlgebraicNumbersImpl] MvPowerSeries (Fin (n + 1)) ℂ) {x : T.X} (pt : m.Pt V x)
    (c : ∃ c ∈ m.χ, V.valuation (T.ev x (m.optionEquivLeftEqZero c * (m.z (I 0) * m.J fun b => I (b.cast (congrArg (· + 1) h.symm))))) = 1)
    (t : ∀ f, constantCoeff (τ f) = T.ev x f) (t' : ∀ b, τ (m.z (I b)) = C (T.ev x (m.z (I b))) + X b) {f : T.R}
    (H : ∀ y I τ, OverValuationCondition m V y I τ → subringInProof_21 V (τ f)) : subringInProof_21 V (τ f) := by
  subst h; exact H x I τ ⟨pt, c, t, t'⟩
variable (e : Ext m m')
theorem optionEquivLeftEqZero (c : m'.κ →₀ ℕ) : m'.optionEquivLeftEqZero c = e.r (m.optionEquivLeftEqZero (c.mapDomain e.κ)) := by
  rw [AlgebraicNumbersMatrixIntermediate.optionEquivLeftEqZero, AlgebraicNumbersMatrixIntermediate.optionEquivLeftEqZero, Finsupp.prod_mapDomain_index_inj e.κ.injective, map_finsuppProd]
  simp only [map_pow, e.minpolyIdentity.1]
theorem pNeNatDegree_2 (c : m.κ →₀ ℕ) : (c.mapDomain e.κ.symm).mapDomain e.κ = c := by
  rw [← Finsupp.mapDomain_comp, e.κ.self_comp_symm, Finsupp.mapDomain_id]
theorem mvPolynomialEqAeval (y : T'.X) : m'.Pt V y ↔ m.Pt V (e.x y) := by
  simp only [AlgebraicNumbersMatrixIntermediate.Pt, optionEquivLeftEqZero e, e.minpolyIdentity.1, (e.act y).2.2, e.minpolyIdentity.2.2.1]
  exact and_congr (e.κ.forall_congr_right (q := fun i => T.ev (e.x y) (m.z i) ∈ V))
    ⟨fun ⟨c, h⟩ => ⟨_, h⟩, fun ⟨c, h⟩ => ⟨c.mapDomain e.κ.symm, by rwa [pNeNatDegree_2]⟩⟩
theorem up {f : T.R} (h : f ∈ m.A V ⊤) : e.r f ∈ m'.A V ⊤ :=
  m.powBoundInProof_5 (S := (m'.A V ⊤).comap e.r.toRingHom) (fun c h => by
    show e.r _ ∈ m'.A V ⊤; rw [AlgHom.commutes]; exact m'.supportedMembership h) (fun i => by
    show e.r _ ∈ m'.A V ⊤; rw [← e.κ.apply_symm_apply i, ← e.minpolyIdentity.1]; exact m'.lamMembership V _) h
theorem transitionMapImpl {f : T'.R} (h : f ∈ m'.A V ⊤) : ∃ a ∈ m.A V ⊤, e.r a = f :=
  m'.powBoundInProof_5 (S := (m.A V ⊤).map e.r.toRingHom) (fun c h => ⟨_, m.supportedMembership h, e.r.commutes c⟩)
    (fun i => ⟨_, m.lamMembership V _, (e.minpolyIdentity.1 i).symm⟩) h
def submoduleValuationSubring (V : ValuationSubring ℂ) : m.A V ⊤ →+* m'.A V ⊤ := (e.r.toRingHom.comp (Subring.subtype _)).codRestrict _ fun a => up e a.2
theorem matrixZMod (η : T'.G) (f : T.R) : T'.ρ η (e.r f) = e.r (T.ρ (e.g η) f) := fIdentity_2 fun y => by
  rw [smulInvSmulMulIdentityEq, (e.act _).2.2, (e.act _).2.2, smulInvSmulMulIdentityEq, (e.act y).2.1, map_inv]
theorem numberFieldEqOne {T : subgroupInProof} (f : T.R) : f ∈ T.aevalEqU ⊥ := fun g h => by rw [Subgroup.mem_bot.1 h, map_one]; rfl
theorem mvPolynomialIffMatrix {η : T'.G} (h : m.subsemiringDep V m (e.g η)) {f : T'.R} (i : f ∈ m'.B V ⊥) : T'.ρ η f ∈ m'.B V ⊥ :=
  m'.valuationBound_12.2 ⟨numberFieldEqOne _, m'.isIntegralElemInProof (T'.ρ η : T'.R →+* T'.R) (fun a ha => by
    obtain ⟨a, b, rfl⟩ := transitionMapImpl e ha
    show IsIntegral _ (T'.ρ η _)
    rw [matrixZMod]
    exact (m.valuationBound_12.1 ((h.1 a).2 (m.topBound bot_le b))).2.map_of_comp_eq (submoduleValuationSubring e V) e.r.toRingHom rfl) (m'.valuationBound_12.1 i).2⟩
theorem derivationIdentity_6 : SubgroupExtCondition := fun T T' m m' e V _ _ _ => by
  refine ⟨mvPolynomialEqAeval e, fun h i => ?_, fun Δ => ⟨fun k η hη => ⟨⟨fun f => ⟨fun i => ?_, mvPolynomialIffMatrix e (k _ hη).1⟩, fun y => ?_⟩,
    fun y I τ c i => ?_⟩, fun y d a v => ?_⟩⟩
  · obtain ⟨N, a, s⟩ := h (e.κ i)
    refine ⟨N, fun c => submoduleValuationSubring e V (a (c.mapDomain e.κ)), ?_⟩
    rw [e.minpolyIdentity.1, ← map_pow, s, map_sum]
    refine (Finset.sum_nbij' (·.mapDomain e.κ) (·.mapDomain e.κ.symm) (fun c h => (e.minpolyIdentity.2.2.1 c).1 h)
      (fun c h => (e.minpolyIdentity.2.2.1 _).2 (by rwa [pNeNatDegree_2])) (fun c _ => ?_) (fun c _ => pNeNatDegree_2 e c) fun c _ => ?_).symm
    · rw [← Finsupp.mapDomain_comp, e.κ.symm_comp_self, Finsupp.mapDomain_id]
    · rw [map_mul, ← optionEquivLeftEqZero]; rfl
  · have := mvPolynomialIffMatrix e (k _ ((Δ.comap e.g.toMonoidHom).inv_mem hη)).1 i
    rwa [← mulIdentity_26, inv_mul_cancel, map_one] at this
  · rw [mvPolynomialEqAeval e, mvPolynomialEqAeval e, (e.act y).2.1]; exact (k _ hη).1.2 _
  · rw [e.minpolyIdentity.1, matrixZMod]
    obtain ⟨p, ⟨b, hb, v⟩, t, t'⟩ := c
    refine cardFiniteDimensional e.n (fun b => e.κ (I b)) (τ.comp e.r) ((mvPolynomialEqAeval e y).1 p) ⟨_, (e.minpolyIdentity.2.2.1 b).1 hb, ?_⟩
      (fun f => (t _).trans ((e.act y).2.2 f)) (fun b => ?_) fun y I τ c => (k _ hη).2 y I τ c _
    · rwa [prodMemF, optionEquivLeftEqZero e, e.minpolyIdentity.1, e.minpolyIdentity.2.2.2, ← map_mul, ← map_mul, (e.act y).2.2] at v
    · rw [← (e.act y).2.2, AlgHom.comp_apply, ← e.minpolyIdentity.1, t']
  · obtain ⟨_, ha⟩ := a
    obtain ⟨a, b, rfl⟩ := transitionMapImpl e ha
    have le : m.aevalIdentity_2 V ⊤ ≤ (m'.aevalIdentity_2 V ⊤).comap (submoduleValuationSubring e V) := Ideal.span_le.2 (by
      rintro c ⟨q, h, h'⟩; exact Ideal.subset_span ⟨q, h, (congrArg e.r h').trans (e.r.commutes q)⟩)
    refine le (d ⟨a, b⟩ fun η hη t ht => ?_)
    have := v (e.g.symm η) (show e.g _ ∈ Δ by rwa [MulEquiv.apply_symm_apply]) t ht
    rwa [(e.act _).2.2, (e.act _).1, (e.act _).2.1, MulEquiv.apply_symm_apply] at this

end PureShimura.HeckeFrobenius.ValuationAlgebraMapCondition
