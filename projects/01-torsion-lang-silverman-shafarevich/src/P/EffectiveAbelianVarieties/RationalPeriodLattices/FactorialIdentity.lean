import P.EffectiveAbelianVarieties.RationalPeriodLattices.AddSubgroup
import P.EffectiveAbelianVarieties.RationalPeriodLattices.TorsionBound
import P.EffectiveAbelianVarieties.RationalPeriodLattices.AddSubgroup2

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition ChartsAndUniformization Matrix

theorem SubgroupRingAutMatrixActionData.factorialIdentity_3 {g k r t : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : SubgroupRingAutMatrixActionData g k Γ)
    (ht : g + k + r ≤ t) (r₀ : r ≠ 0) (hr : Even r) (h : ¬ X.MvPolynomialTotalDegreeCondition_7 r) :
    ∃ p, X.LinearMatrixAdjointActionData p (factorialInProof_11 t).factorial ∧
      ∀ y ∈ X.isLocalRingIdentity, ∃ a, (factorialInProof_11 t).factorial • y = (p a : ZmultiplesCarrier (Fin g)) := by
  unfold factorialInProof_11
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have N₀ := mul_ne_zero r₀ X.ne_zero
  let H := (X.addSubgroupInProof_29 (r ^ 2)).comap (DistribSMul.toAddMonoidHom _ ((r : ℝ)⁻¹ * 2⁻¹))
  have mem (a) : (2 * r : ℝ) • a ∈ H ↔ a ∈ X.addSubgroupInProof_29 (r ^ 2) := by
    change ((r : ℝ)⁻¹ * 2⁻¹) • (2 * r : ℝ) • a ∈ X.addSubgroupInProof_29 (r ^ 2) ↔ _
    rw [← _root_.mul_inv_rev, inv_smul_smul₀ (mul_ne_zero two_ne_zero r₁)]
  obtain ⟨e, he, range, index⟩ := castNeZeroClosed g (2 * (r * k)) X.Ω H
    {G | WittVectorMvPolynomialCondition _ X.Ω 1 G ∧ ∀ x ∈ H, G x = 0} X.pNeEval
    (even_two_mul _) (mul_ne_zero two_ne_zero N₀) (fun _ => And.left) fun y => ⟨fun hy G hG => hG.2 y hy,
      fun hy F hF x z => by
        obtain ⟨u, u₀, hu⟩ := ((X.formInProof hF).evalIff r₀).pderivEqAeval X.pNeEval (hr.mul_right k) N₀ ((r : ℝ) • x) y
        simp only [smul_add, inv_smul_smul₀ r₁, smul_smul (r : ℝ)⁻¹ 2⁻¹] at hu
        exact eq_zero_of_ne_zero_of_mul_right_eq_zero u₀ (hy _ ⟨hu, fun a ha => mul_eq_zero_of_left (ha F hF x z) _⟩)⟩
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (show denseInProof g (2 * (r * k)) ^ 2 ≤
      denseInProof t (2 * (t * t)) ^ 2 by
    have : t ≠ 0 := by omega
    unfold denseInProof
    gcongr <;> first | omega | exact Nat.one_le_iff_ne_zero.2 (by positivity))
  have c₀ := (denseInProof t (2 * (t * t)) ^ 2).factorial_ne_zero
  generalize (denseInProof t _ ^ 2).factorial = c at hd c₀ ⊢
  have low {a} (ha : a ∈ X.addSubgroupInProof_30) : a ∈ X.subalgebraInProof_31 (r ^ 2) := fun _ _ _ z => z a ha
  have period {a} (ha : a ∈ X.lattice) : a ∈ X.subalgebraInProof_31 (r ^ 2) := low fun σ => by
    rw [(QuotientAddGroup.eq_zero_iff a).2 ha, map_zero]
  replace index {a} (ha : a ∈ X.subalgebraInProof_31 (r ^ 2)) : ∃ l, (c : ℝ) • (existsEncArr a - e (existsEncArr a)) = (k : ℝ) • weierstrassPIdentity l := by
    obtain ⟨l, hl⟩ := index _ ((mem _).2 (X.addSubgroupIffSubalgebra.2 ha))
    refine ⟨(d : ℤ) • l, smul_right_injective _ (mul_ne_zero two_ne_zero r₁) ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul] at hl
    simp only [hd, symEq, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast] at hl ⊢
    linear_combination (norm := module) (d : ℝ) • hl
  obtain ⟨p, hp⟩ := valueEqZero_117 (e := e) fun l => by
    obtain ⟨a, ha⟩ := PadicAlgClRingAutTheory.xIdentity_7 (isRatInProof_2 l)
    obtain ⟨l', hl'⟩ := index (period (X.exponent a (PadicAlgClRingAutTheory.submoduleIff_7.2 ⟨l, ha⟩)))
    rw [show existsEncArr (k • a) = k • existsEncArr a from map_nsmul toFunMapAdd k a, ha, ← Nat.cast_smul_eq_nsmul ℝ, map_smul, ← smul_sub,
      smul_comm] at hl'
    refine ⟨c, (c : ℤ) • l + (-1 : ℤ) • l', c₀, ?_⟩
    rw [addIdentity_8, symEq, symEq, ← smul_right_injective _ (Nat.cast_ne_zero.2 X.ne_zero) hl']
    simp [smul_sub]
  replace index {a} (ha : a ∈ X.subalgebraInProof_31 (r ^ 2)) : c • a - p (c • a) ∈ X.lattice := by
    obtain ⟨l, hl⟩ := index ha
    obtain ⟨b, hb⟩ := PadicAlgClRingAutTheory.xIdentity_7 (isRatInProof_2 l)
    convert X.exponent b (PadicAlgClRingAutTheory.submoduleIff_7.2 ⟨l, hb⟩) using 1
    refine PadicAlgClRingAutTheory.injectiveInProof_20 ?_
    rw [← hp, ← hb, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at hl
    rw [map_nsmul, ← smul_sub]
    exact (map_nsmul toFunMapAdd c _).trans (((congrArg _ (map_sub toFunMapAdd _ _)).trans hl).trans
      (map_nsmul toFunMapAdd k b).symm)
  replace range (a) : p a ∈ X.subalgebraInProof_31 (r ^ 2) := by
    rw [← X.addSubgroupIffSubalgebra, ← mem, hp, ← map_smul]
    exact range _
  have symIdentity_9 (a b : ZmultiplesCarrier (Fin g)) : sym (existsEncArr a) (existsEncArr b) = subIsSymm a b := by simp [sym, subIsSymm, existsEncArr, dotProduct]
  refine ⟨p, ⟨he.linear.imp fun A hA a => by rw [hp, hA], fun a b => ?_, fun a => PadicAlgClRingAutTheory.injectiveInProof_20 ?_, ?_, fun l hl => ?_,
    fun σ a => ?_⟩, fun y hy => ?_⟩
  · exact Rat.cast_injective (α := ℝ) (by rw [← symIdentity_9, ← symIdentity_9, hp, hp, he.adjoint])
  · rw [hp, hp, he.idempotent]
  · rintro rfl
    refine h fun F hF z => fEqZero X.pNeEval hF.1 fun a => ?_
    simpa using range a _ ⟨F, hF, rfl⟩ 0 fun m hm => by simpa using z m hm
  · simpa only [sub_sub_cancel, map_nsmul] using sub_mem (nsmul_mem hl c) (index (period hl))
  · obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (X.action σ (p ((c : ℚ)⁻¹ • a)))
    refine ⟨c • b, .trans ?_ (QuotientAddGroup.eq_iff_sub_mem.2 (index (X.subalgebraMembership_7 r₀ hr (range _) hb.symm)))⟩
    rw [QuotientAddGroup.mk_nsmul, hb, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 c₀)]
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨c • a, QuotientAddGroup.eq_iff_sub_mem.2 (index (low hy))⟩

end ExplicitAbelianVarieties
