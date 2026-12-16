module
public import P.DiophantineApplications.RationalDistanceSets.CorollariesCondition3
public import P.DiophantineApplications.RationalDistanceSets.FiniteDimensional

@[expose] public section

namespace Corollaries.RationalDistanceSets

open Polynomial IntermediateField Corollaries.Curves
open scoped IntermediateField.algebraAdjoinAdjoin

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem aevalIdentity_721 {t : K} (ht : Transcendental k t) {u : k⟮t⟯}
    (hu : IsIntegral (Algebra.adjoin k {t}) u) : ∃ p : k[X], (u : K) = aeval t p := by
  have := TranscendentalAlgebraAdjoinAdjoinTheory.isPrincipalIdealRingAdjoin ht
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 hu
  obtain ⟨p, hp⟩ := TranscendentalAlgebraAdjoinAdjoinTheory.yEqAeval r.2
  exact ⟨p, by rw [← hr, ← hp]; rfl⟩

private theorem algebraMapIdentity_19 {t : K} (ht : Transcendental k t) {u : k⟮t⟯}
    (hu : IsIntegral k u) : ∃ c : k, algebraMap k k⟮t⟯ c = u := by
  obtain ⟨p, hp⟩ := aevalIdentity_721 ht hu.tower_top
  have hK : IsAlgebraic k (aeval t p) := hp ▸ (hu.map (IntermediateField.val k⟮t⟯)).isAlgebraic
  have hdegImpl : p.natDegree = 0 := by
    by_contra h
    have hp0 : p ≠ 0 := ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero h)
    exact ht.aeval p h (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.2 hp0)) hK
  obtain ⟨c, rfl⟩ : ∃ c, p = C c := ⟨_, eq_C_of_natDegree_eq_zero hdegImpl⟩
  exact ⟨c, Subtype.ext (by rw [hp, aeval_C]; rfl)⟩

theorem transcendentalFinrank : CharZeroSquarefreeCondition_4 := by
  intro k K _ _ _ _ f t y hf hdegImpl hM
  have ht := hM.transcendental
  have h2 : Module.finrank k⟮t⟯ K = 2 := by
    rw [← hM.natDegree_eq, natDegree_X_pow_sub_C]
  have : FiniteDimensional k⟮t⟯ K := Module.finite_of_finrank_pos (by omega)
  refine ⟨⟨t, ht, this⟩, fun x hx => ?_⟩
  have hy : y ^ 2 = aeval t f := by
    have := hM.root
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at this
    exact sub_eq_zero.1 this
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  let finiteTypeEqSpec : k⟮t⟯ := aeval (AdjoinSimple.gen k t) f
  have hft : (finiteTypeEqSpec : K) = aeval t f := AdjoinSimple.coe_aeval_gen_apply ..
  have rEqZero : f ≠ 0 := by
    rintro rfl
    simp at hdegImpl
  have nonnegativeGt : y ∉ (algebraMap k⟮t⟯ K).range := by
    rintro ⟨c, hc⟩
    have htop : k⟮t⟯ = ⊤ := by
      rw [eq_top_iff, ← hM.adjoin_eq, adjoin_le_iff]
      rintro z (rfl | rfl)
      · exact mem_adjoin_simple_self k z
      · rw [← hc]
        exact c.2
    have h1 := IntermediateField.finrank_top (F := k) (E := K)
    rw [← htop] at h1
    omega
  have hint : IsIntegral k⟮t⟯ y := .of_finite _ _
  have oneLeExpExp : aeval y (X ^ 2 - C finiteTypeEqSpec) = 0 := by
    simp [hft, hy]
  have hminImpl : minpoly k⟮t⟯ y = X ^ 2 - C finiteTypeEqSpec := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
      (monic_X_pow_sub_C _ two_ne_zero) (minpoly.dvd _ _ oneLeExpExp) ?_).symm
    rw [natDegree_X_pow_sub_C]
    exact (minpoly.two_le_natDegree_iff hint).2 nonnegativeGt
  have htrImpl : Algebra.trace k⟮t⟯ K y = 0 := by
    rw [trace_eq_finrank_mul_minpoly_nextCoeff, hminImpl]
    simp [nextCoeff]
  have hli : LinearIndependent k⟮t⟯ ![1, y] := by
    rw [LinearIndependent.pair_iff]
    intro s r h
    by_cases hr : r = 0
    · subst hr
      simpa using h
    · refine absurd ⟨-s / r, ?_⟩ nonnegativeGt
      have h' : (s : K) + r * y = 0 := by simpa [Algebra.smul_def] using h
      have hr' : (r : K) ≠ 0 := by simpa using hr
      rw [IntermediateField.algebraMap_apply, IntermediateField.coe_div,
        IntermediateField.coe_neg, div_eq_iff hr']
      linear_combination -h'
  obtain ⟨a, b, hab⟩ : ∃ a b : k⟮t⟯, (a : K) + b * y = x := by
    let bs := basisOfLinearIndependentOfCardEqFinrank hli (by simp [h2])
    refine ⟨bs.repr x 0, bs.repr x 1, ?_⟩
    conv_rhs => rw [← bs.sum_repr x]
    simp [bs, Fin.sum_univ_two, Algebra.smul_def]
  have hxi : IsIntegral k x := hx.isIntegral
  have hTraceIdentity_3 : Algebra.trace k⟮t⟯ K x = 2 * a := by
    have e : x = algebraMap k⟮t⟯ K a + b • y := by
      rw [Algebra.smul_def, ← hab]
      rfl
    rw [e, map_add, Algebra.trace_algebraMap, LinearMap.map_smul, htrImpl, h2, smul_zero, add_zero,
      nsmul_eq_mul, Nat.cast_ofNat]
  have hai : IsIntegral k a := by
    have h := Algebra.isIntegral_trace (L := k⟮t⟯) hxi
    rw [hTraceIdentity_3] at h
    convert (isIntegral_algebraMap (R := k) (A := k⟮t⟯) (x := 2⁻¹)).mul h using 1
    rw [map_inv₀, map_ofNat, inv_mul_cancel_left₀ two_ne_zero]
  obtain ⟨c, hc⟩ := algebraMapIdentity_19 ht hai
  have hz : x - algebraMap k K c = b * y := by
    rw [← hab, ← hc]
    simp
  have hbiImpl : IsIntegral k (b ^ 2 * finiteTypeEqSpec) := by
    refine (isIntegral_algHom_iff (IntermediateField.val k⟮t⟯) Subtype.val_injective).1 ?_
    have e : IntermediateField.val k⟮t⟯ (b ^ 2 * finiteTypeEqSpec) = (x - algebraMap k K c) ^ 2 := by
      simp [hz, hft, ← hy]
      ring
    rw [e]
    exact (hxi.sub isIntegral_algebraMap).pow 2
  obtain ⟨d, hd⟩ := algebraMapIdentity_19 ht hbiImpl
  by_cases hb : b = 0
  · exact ⟨c, by rw [← hab, hb, ← hc]; simp⟩
  exfalso
  have hK : (b : K) ^ 2 * aeval t f = algebraMap k K d := by
    simpa [hft] using (congrArg Subtype.val hd).symm
  have hb' : (b : K) ≠ 0 := by simpa using hb
  have hValueEqZero_30 : aeval t f ≠ 0 := fun h =>
    rEqZero (transcendental_iff_injective.1 ht (by rw [h, map_zero]))
  have hd0Impl : d ≠ 0 := by
    rintro rfl
    simp [hb', hValueEqZero_30] at hK
  have hinv : ((b : K) ^ 2)⁻¹ = (algebraMap k K d)⁻¹ * aeval t f := by
    rw [← hK, mul_inv, inv_mul_cancel_right₀ hValueEqZero_30]
  have hAevalEqMapInv : IsIntegral (Algebra.adjoin k {t}) b⁻¹ := by
    refine IsIntegral.of_pow two_pos ?_
    have e : b⁻¹ ^ 2 = algebraMap (Algebra.adjoin k {t}) k⟮t⟯
        ⟨aeval t (C d⁻¹ * f), aeval_mem_adjoin_singleton k t⟩ := by
      apply Subtype.ext
      simpa using hinv
    rw [e]
    exact isIntegral_algebraMap
  obtain ⟨p, hp⟩ := aevalIdentity_721 ht hAevalEqMapInv
  have hpf : p ^ 2 = C d⁻¹ * f := transcendental_iff_injective.1 ht (by
    rw [map_pow, ← hp, map_mul, aeval_C, map_inv₀, ← hinv, IntermediateField.coe_inv,
      inv_pow])
  have hfp : f = C d * p ^ 2 := by
    rw [hpf, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hd0Impl, C_1, one_mul]
  have hp0 := natDegree_eq_zero_of_isUnit (hf p ⟨C d, by rw [hfp]; ring⟩)
  rw [hfp, natDegree_C_mul hd0Impl, natDegree_pow, hp0] at hdegImpl
  omega

end Corollaries.RationalDistanceSets
