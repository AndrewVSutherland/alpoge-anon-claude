import P.IntegralShimuraModels.HeckeFrobenius.HasSubstOfConstantCoeffZeroMvPowerSeries
set_option autoImplicit false
set_option pp.maxSteps 9
noncomputable section
namespace PureShimura.HeckeFrobenius.MatrixDetCondition
open Matrix MvPowerSeries PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.IntegralExpansions
variable {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {V : ValuationSubring ℂ} {p : ℕ} {x : T.X} {I : toLexInProof m} {τ : matrixInProof_7 T}

theorem coeffEqConstantCoeff_8 {σ : Type} (b : σ) (F : MvPowerSeries σ ℂ) (n : ℕ) : coeff (.single b 1) (F ^ (n + 1)) =
    (n + 1 : ℕ) * constantCoeff F ^ n * coeff (.single b 1) F := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, coeffEqConstantCoeff_2, ih, map_pow]; push_cast; ring
theorem colIdentityIntegrableGt_2 (matrixMembership : FinrankValuationConditionCondition) (rangeGam : RationalPointAlgebraicNumbers) (ptr : SubmoduleValuationCondition_2) : CardRangeCondition := by
  intro T m V p G s g Φ x I τ A π s' θ Θ σ colIdentity mp x1 dt o le integrableGt pi pb fx isIntegralInProof algebraMapIdentity_5 mvPolynomialBound_2 hσ b
  obtain ⟨c, aevalMemSubmodule⟩ := colIdentity.isMaximalIffAlgebraMap
  obtain ⟨lt, hAlgebraMapNeZero_2, isUnitInProof_122⟩ := valuationDistinct_7 G pi
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 G.1.ne_zero
  have rNeEval := (rangeGam T m V p G x I τ c).1 aevalMemSubmodule
  have valuationSubringValuation : ∀ i, m.z i ∈ T.aevalEqU m.Γ := fun i => (m.full _).2 (Algebra.subset_adjoin ⟨i, rfl⟩)
  obtain ⟨ω, hω⟩ : ∃ ω, ω = σ π / π := ⟨_, rfl⟩
  have hOneLtIdentity : ω ∈ V := (aMemAlgebraicClosure V G.1.one_lt (by
    rw [← mul_pow_sub_one G.1.ne_zero, hω, div_pow, ← map_pow, pi, map_neg, map_natCast, div_self (neg_ne_zero.2 p0), mul_one])).1
  have hAlgebraicNumbersEqMemAlgebraic : π ∈ AlgebraicNumbersImpl := mem_algebraicClosure_iff.2 (.of_pow (Nat.sub_pos_of_lt G.1.one_lt) (pi ▸ (isAlgebraic_nat p).neg))
  rw [← hω]
  refine valuationLtOne_14 V G.1 lt _ (fun b d => ⟨?_, mul_mem (inv_mem (natCast_mem _ p)) (sub_mem (rNeEval _ _) (mul_mem (aevalMemSubmodule _) (rNeEval _ _)))⟩) dt _
    (fun d => sub_mem (sub_mem (isIntegralInProof _ _) (mul_mem (c.1.1 _) (isIntegralInProof _ _))) (ite_mem.2 ⟨fun _ => hOneLtIdentity, fun _ => zero_mem _⟩)) fun S hS => ?_
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero G.1.ne_zero
    have m0 := mp (I b.succ) (I 0) 0
    have m1 := mp (I b.succ) (I 0) (.single d.succ 1)
    simp only [coeff_zero_eq_constantCoeff_apply, map_sub, map_mul, map_pow, coeffEqConstantCoeff_2, coeffEqConstantCoeff_8, c.2.2.1, colIdentity.pb.1 x, colIdentity.pb.2, x1,
      coeffIdentity_201 c _ 0, if_neg (Fin.succ_ne_zero d)] at m0 m1
    refine Set.mem_of_eq_of_mem ?_ (sub_mem (add_mem m1 (mul_mem (pow_mem (c.1.1 (I b.succ)) n) (integrableGt _ (fMembership_2 (le.trans inf_le_left)
      (onePointSubfield m V (I b.succ)).2) (.single d.succ 1)))) (mul_mem m0 ((colIdentity.fr (I 0)).1 (.single d.succ 1))))
    simp only [Matrix.smul_apply, smul_eq_mul, zilberPinkConjectureEqToL, of_apply, onePointSubfield]
    field_simp
    ring
  obtain ⟨y, ⟨a, ha, t, e⟩, ry, evalMemMul⟩ := ptr T m V p G s g Φ x I τ A π S colIdentity mp x1 dt o (le.trans inf_le_left) integrableGt pi hS
  obtain ⟨t', ht⟩ := hσ a ha
  rw [← e, T.mvPolynomialNeAeval, inv_smul_smul, T.mvPolynomialNeAeval] at ht
  obtain ⟨u, hu⟩ : ∃ u : T.R → ℂ, ∀ f, u f = (T.ev y f - T.ev x f) / π := ⟨_, fun _ => rfl⟩
  simp only [← hu] at evalMemMul
  have hRangeEqZMod : ∀ f ∈ T.aevalEqU A, subringInProof_21 V (τ f) → u f ∈ V := fun f h i => sub_add_cancel (u f) _ ▸ add_mem (matrixMembership_7 (evalMemMul f h i))
    (sum_mem fun d _ => mul_mem (i _) (hS d).1)
  have z1Impl : ∀ i, m.z i ∈ T.aevalEqU A := fun i a k => valuationSubringValuation i a (le k).1
  have z2Impl : ∀ i, subringInProof_21 V (τ (m.z i)) := fun i => integrableGt _ (fMembership_2 (le.trans inf_le_left) (onePointSubfield m V i).2)
  have powMemAddSubmonoid : ∀ i, Θ (m.z i) ∈ T.aevalEqU A := fun i a k => subEqZeroMatrixMembershipEq matrixMembership pb (valuationSubringValuation i _ (le k).2)
  have injectiveIdentity : ∀ i, V.valuation (σ (u (m.z i)) - u (m.z i)) < 1 := fun i => by
    simpa only [pow_one] using algebraMapIdentity_5 _ (hRangeEqZMod _ (z1Impl i) (z2Impl i)) (mem_algebraicClosure_iff.1 (hu _ ▸ div_mem (sub_mem (ry i) (aevalMemSubmodule i)) hAlgebraicNumbersEqMemAlgebraic))
  have sV : ∀ i, σ (u (m.z i)) ∈ V := fun i => sub_add_cancel (σ (u (m.z i))) _ ▸ add_mem (matrixMembership_7 (injectiveIdentity i)) (hRangeEqZMod _ (z1Impl i) (z2Impl i))
  have hComapSubmoduleIdentity := fun i => hRangeEqZMod _ (powMemAddSubmonoid i) (isIntegralInProof i)
  have k1Impl : ∀ i, σ t.1 * (T.ev x (m.z i) + ω * π * σ (u (m.z i))) * s'.1 = t' * t.1 * (T.ev x (m.z i) + π * u (Θ (m.z i))) := fun i => by
    have a1 : T.ev (t • y) (m.z i) = _ := m.z1Impl i t y
    have a2 : T.ev (t • θ • y) (m.z i) = _ := m.z1Impl i t _
    have a3 : T.ev (s' • θ • y) (m.z i) = _ := m.z1Impl i s' _
    have := ht i
    rw [a1, a2, map_mul, pow_one] at this
    rw [hω, div_mul_cancel₀ _ hAlgebraMapNeZero_2, ← map_mul, hu, hu, mul_div_cancel₀ _ hAlgebraMapNeZero_2, mul_div_cancel₀ _ hAlgebraMapNeZero_2, map_sub, mvPolynomialBound_2, pb x, fx,
      add_sub_cancel, add_sub_cancel, this, pb, a3]
    ring
  have k2Impl := k1Impl (I 0)
  have k3 := k1Impl (I b.succ)
  have e0 := evalMemMul _ (z1Impl (I 0)) (z2Impl _)
  have evalIdentity := evalMemMul _ (z1Impl (I b.succ)) (z2Impl _)
  simp only [coeffIdentity_201 c, Fin.succ_ne_zero, Fin.succ_inj, if_false, ite_mul, one_mul, zero_mul, Finset.sum_const_zero, sub_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at e0 evalIdentity
  have zMod_34 := c.1.1 (I b.succ)
  refine Eq.trans_lt (congrArg _ ?_) (V.valuation.map_add_lt (V.valuation.map_sub_lt (V.valuation.map_add_lt (V.valuation.map_sub_lt
    (mulMemNonunits (evalMemMul _ (powMemAddSubmonoid (I 0)) (isIntegralInProof _)) zMod_34) (evalMemMul _ (powMemAddSubmonoid (I b.succ)) (isIntegralInProof _))) (mulMemNonunits (V.valuation.map_add_lt (injectiveIdentity (I b.succ)) evalIdentity) hOneLtIdentity))
    (mulMemNonunits (V.valuation.map_add_lt (injectiveIdentity (I 0)) e0) (mul_mem zMod_34 hOneLtIdentity))) (mulMemNonunits isUnitInProof_122 (mul_mem hOneLtIdentity (sub_mem
      (mul_mem (sV (I b.succ)) (hComapSubmoduleIdentity (I 0))) (mul_mem (sV (I 0)) (hComapSubmoduleIdentity (I b.succ)))))))
  simp only [dotProduct, zilberPinkConjectureEqToL, of_apply, sub_mul _ _ (S _), Finset.sum_sub_distrib, mul_assoc (T.ev x _), ← Finset.mul_sum, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ((map_ne_zero σ).2 t.ne_zero) s'.ne_zero) hAlgebraMapNeZero_2) ?_
  rw [x1] at k2Impl
  linear_combination (T.ev x (m.z (I b.succ)) + π * u (Θ (m.z (I b.succ)))) * k2Impl - (1 + π * u (Θ (m.z (I 0)))) * k3

end PureShimura.HeckeFrobenius.MatrixDetCondition
