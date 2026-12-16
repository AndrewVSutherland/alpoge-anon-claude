import P.IntegralShimuraModels.HeckeFrobenius.OneLtLog
set_option autoImplicit false
noncomputable section
namespace PureShimura.HeckeFrobenius.ValuationMapSumLtTheory
open PureShimura.GradedRingModels PureShimura.IntegralExpansions PureShimura.distLeAdd.T PureShimura.GradedRingModels.subgroupInProof

theorem cIdentity_47 {c : ℂ} (h : IsAlgebraic ℚ c) : PrimeValuationSubringCondition fun _ V => c ∈ V ∧ ∀ σ : ℂ ≃+* ℂ, V.valuation (σ c - c) < 1 → σ c = c := by
  obtain ⟨P, n, e⟩ := id h
  refine isAlgebraicAdjoin_8 (mulPosMulRightGt (den h) (ofFiniteProdPosGt_2 fun d : P.rootSet ℂ => den (((isAlgebraic_of_mem_rootSet d.2).sub h).inv))) fun _ V k => ⟨k.1, fun σ l =>
    sub_eq_zero.1 (((maximalIdealIff V).1 l).resolve_right fun z => z (k.2 ⟨σ c, (Polynomial.mem_rootSet_of_ne n).2 ?_⟩))⟩
  exact (Polynomial.aeval_algHom_apply σ.toRingHom.toRatAlgHom c P).trans (by rw [e, map_zero])
variable {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {x : T.X} {k : IntermediateField ℚ ℂ}
theorem algk (h : m.RationalPointInProof k x) (f : T.R) : IsAlgebraic k (T.ev x f) := by
  have a : ∀ a ∈ m.A ⊤ ⊤, T.ev x a ∈ integralClosure k ℂ := m.powBoundInProof_5 (S := (integralClosure k ℂ).toSubring.comap (T.ev x : T.R →+* ℂ))
    (fun c _ => show IsIntegral k (T.ev x _) from (T.ev x).commutes c ▸ (mem_algebraicClosure_iff'.1 c.2).tower_top)
    fun i => isIntegral_algebraMap (x := (⟨_, h i⟩ : k))
  exact (isIntegral_trans (A := integralClosure k ℂ) _ ((m.isIntegralInProof_2 f).map_of_comp_eq
    (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict _ fun b => a b b.2) (T.ev x : T.R →+* ℂ) rfl)).isAlgebraic
theorem isAlgebraicValuation {f : T.R} (h : f ∈ T.aevalEqU m.Γ) : PrimeValuationSubringCondition fun _ V => ∀ x (σ : ℂ ≃+* ℂ), (∀ a ∈ V, IsAlgebraic ℚ a → V.valuation (σ a - a) < 1) →
    (∀ i, σ (T.ev x (m.z i)) = T.ev x (m.z i)) → σ (T.ev x f) = T.ev x f := by
  refine isAlgebraicAdjoin_8 (mvPolynomialInlIdentityMem m (fun V => ⨅ s : {s : T.X × (ℂ ≃+* ℂ) // (∀ a ∈ V, IsAlgebraic ℚ a → V.valuation (s.2 a - a) < 1) ∧
    ∀ i, s.2 (T.ev s.1 (m.z i)) = T.ev s.1 (m.z i)}, (s.1.2.toRingHom.comp (T.ev s.1.1 : T.R →+* ℂ)).eqLocus (T.ev s.1.1))
    (fun c => isAlgebraicAdjoin_8 (cIdentity_47 (mem_algebraicClosure_iff.1 c.2)) fun _ V k => Subring.mem_iInf.2 fun s => ?_)
    (fun V i => Subring.mem_iInf.2 fun s => s.2.2 i) h) fun _ V k x σ a b => Subring.mem_iInf.1 k ⟨(x, σ), a, b⟩
  change s.1.2 (T.ev _ _) = T.ev _ _
  rw [AlgHom.commutes]
  exact k.2 _ (s.2.1 _ k.1 (mem_algebraicClosure_iff.1 c.2))

theorem powEqZero_2 (mvPolynomialInProof_10 : SubgroupSubringCondition) : CharZeroMatrixCondition_2 := by
  classical
  intro T m E
  obtain ⟨A, l, fx⟩ := m.intCard fun f : E => f.1
  obtain ⟨G, _, _, _, q, q1Impl, q2Impl, -, q3Impl⟩ := l.valuationIdentity_6 ⊤
  have up : ∀ {f}, f ∈ T.aevalEqU A → f ∈ m.B ⊤ A := fun h => m.valuationBound_12.2 ⟨h, m.isIntegralInProof_2 _⟩
  refine isAlgebraicAdjoin_8 (ofFiniteProdPosGt_2 (P := fun (i : E × m.χ) _ V => ∀ x (k : IntermediateField ℚ ℂ) (σ : ℂ ≃+* ℂ), m.Pt V x → m.RationalPointInProof k x →
    (∀ a ∈ V, IsAlgebraic k a → V.valuation (σ a - a) < 1) → (∀ i, σ (T.ev x (m.z i)) = T.ev x (m.z i)) →
    V.valuation (T.ev x (m.optionEquivLeftEqZero i.2)) = 1 → σ (T.ev x i.1) = T.ev x i.1) fun i => ?_) fun _ V h x k σ a b c d f u =>
      a.2.elim fun e v => h (⟨f, u⟩, ⟨e, v.1⟩) x k σ a b c d v.2
  obtain ⟨N, n, d, a, b, h1, h2⟩ := mvPolynomialInProof_10 T m A ⟨l.op, l.le, l.idealEqLog⟩ _ i.2.2
  have mu := pow_mem (m.aevalMemDegree (K := ⊤) ⊤ i.2) N
  obtain ⟨t, t1, t2⟩ := sumIdentity_346 (G := G) (a := fun j => ⟨_, up (h1 j).1⟩) (b := fun j => ⟨_, up (h1 j).2.1⟩) (μ := ⟨_, m.topBound l.le mu⟩)
    (q1Impl.forall.2 fun g => Subtype.ext (by
      simp only [q3Impl, q2Impl, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, h2 _ g.2, apply_ite Subtype.val, ZeroMemClass.coe_zero]))
    ⟨_, up (fx i.1)⟩
  refine isAlgebraicAdjoin_8 (mulPosMulRightGt (mulPosMulRightGt (ofFiniteProdPosGt_2 fun j => isAlgebraicValuation (f := (t j).1) fun g u => congrArg Subtype.val ((q3Impl ⟨g, u⟩ _).symm.trans (t1 ..)))
    (isAlgebraicValuation (m.fMembership_3 mu))) (ofFiniteProdPosGt_2 fun j => mulPosMulRightGt (botGt m (a j)) (botGt m (b j)))) fun _ V ⟨⟨e1, e2⟩, e3Impl⟩ x k σ h r s z v => ?_
  have s' := fun a u (w : IsAlgebraic ℚ a) => s a u (w.tower_top k)
  have v' : V.valuation (T.ev x (m.optionEquivLeftEqZero i.2 ^ N)) = 1 := by rw [map_pow, map_pow, v, one_pow]
  refine sub_eq_zero.1 ((mul_eq_zero.1 (t2 ℂ ((T.ev x : T.R →+* ℂ).comp (Subring.subtype _)) (σ.toRingHom.comp ((T.ev x : T.R →+* ℂ).comp
    (Subring.subtype _))) (fun j => e1 j x σ s' z) (e2 x σ s' z))).resolve_left (mul_ne_zero (fun e => ?_) fun e => ?_))
  · exact zero_ne_one ((map_zero _).symm.trans ((congrArg V.valuation e).symm.trans v'))
  have := V.valuation.map_sum_lt one_ne_zero fun j (_ : j ∈ Finset.univ) => submatrixIdentity_9 V (s _ (vMembership_2 h (e3Impl j).1) (algk r _)) (vMembership_2 h (e3Impl j).2)
  have e' : ∑ j, T.ev x (a j) * T.ev x (b j) = T.ev x (m.optionEquivLeftEqZero i.2 ^ N) := by simpa using congrArg (T.ev x) (h2 1 (one_mem _))
  simp only [sub_mul, Finset.sum_sub_distrib] at this
  rw [show ∑ j, σ (T.ev x (a j)) * T.ev x (b j) = 0 from e, e', zero_sub, Valuation.map_neg, v'] at this
  exact this.false

end PureShimura.HeckeFrobenius.ValuationMapSumLtTheory
