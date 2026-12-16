import P.PointedCurveHeights.SharpnessExamples.HeightBelow

noncomputable section

namespace Arithmetic.MilnorWood.SharpnessExamples

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open Arithmetic.MilnorWood.Field Arithmetic.MilnorWood.GenusImpl

namespace aevalToRingHom_2

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {x : K}

@[reducible] def aevalMemAdjoinSimpleSelf (x : K) : Algebra k[X] k⟮x⟯ :=
  (aeval (⟨x, mem_adjoin_simple_self k x⟩ : k⟮x⟯)).toRingHom.toAlgebra

attribute [local instance] aevalMemAdjoinSimpleSelf

theorem algebraMapEqAeval_19 (p : k[X]) :
    algebraMap k[X] k⟮x⟯ p = aeval (⟨x, mem_adjoin_simple_self k x⟩ : k⟮x⟯) p := rfl

theorem algebraMapEqAeval_6 (p : k[X]) : ((algebraMap k[X] k⟮x⟯ p : k⟮x⟯) : K) = aeval x p := by
  change k⟮x⟯.val (aeval _ p) = _
  rw [← aeval_algHom_apply]
  rfl

theorem aevalMemAdjoin (p : k[X]) : aeval x p ∈ k⟮x⟯ := by
  rw [← algebraMapEqAeval_6]
  exact SetLike.coe_mem _

theorem injectiveAlgebraMap_2 (hx : Transcendental k x) :
    Function.Injective (algebraMap k[X] k⟮x⟯) := fun p q h => by
  apply transcendental_iff_injective.mp hx
  have := congrArg (fun z : k⟮x⟯ => (z : K)) h
  simpa only [algebraMapEqAeval_6] using this

theorem isFractionRingField (hx : Transcendental k x) : IsFractionRing k[X] k⟮x⟯ := by
  have : FaithfulSMul k[X] k⟮x⟯ := by
    rw [faithfulSMul_iff_algebraMap_injective]
    exact injectiveAlgebraMap_2 hx
  refine IsFractionRing.of_field (R := k[X]) (K := k⟮x⟯) fun z => ?_
  obtain ⟨r, s, h⟩ := (mem_adjoin_simple_iff (F := k) (α := x) (z : K)).mp z.2
  exact ⟨r, s, Subtype.ext (by rw [IntermediateField.coe_div, algebraMapEqAeval_6, algebraMapEqAeval_6, h])⟩

theorem powNeDet {G : k[X]} (hG : G.Separable) (hd : 0 < G.natDegree) (r : k[X]) : r ^ 2 ≠ G := by
  intro h
  have hu : IsUnit r := hG.squarefree r ⟨1, by rw [mul_one, ← sq, h]⟩
  have hG1Impl : IsUnit G := h ▸ hu.pow 2
  exact absurd (natDegree_eq_zero_of_isUnit hG1Impl) hd.ne'

theorem yNotMem (hx : Transcendental k x) {G : k[X]} (hG : G.Separable) (hd : 0 < G.natDegree)
    {y : K} (hy : y ^ 2 = aeval x G) : y ∉ k⟮x⟯ := by
  intro hm
  have := isFractionRingField hx
  have h2 : (⟨y, hm⟩ : k⟮x⟯) ^ 2 = algebraMap k[X] k⟮x⟯ G :=
    Subtype.ext (by rw [algebraMapEqAeval_6, ← hy]; rfl)
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := k[X])
    two_pos (h2 ▸ isIntegral_algebraMap)
  apply powNeDet hG hd r
  apply injectiveAlgebraMap_2 hx
  rw [map_pow, hr, h2]

theorem isIntegralAdjoin_9 {G : k[X]} {y : K} (hy : y ^ 2 = aeval x G) : IsIntegral k⟮x⟯ y :=
  ⟨X ^ 2 - C (algebraMap k[X] k⟮x⟯ G), monic_X_pow_sub_C _ two_ne_zero, by
    simp [IntermediateField.algebraMap_apply, algebraMapEqAeval_6, hy]⟩

theorem isIntegralEqNatDegree (hx : Transcendental k x) {G : k[X]} (hG : G.Separable)
    (hd : 0 < G.natDegree) {y : K} (hy : y ^ 2 = aeval x G) :
    (minpoly k⟮x⟯ y).natDegree = 2 := by
  have hi := isIntegralAdjoin_9 (x := x) hy
  have h1 : (minpoly k⟮x⟯ y).natDegree ≠ 1 := fun h => yNotMem hx hG hd hy (by
    obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp h
    rw [← hc]
    exact c.2)
  have h0 := minpoly.natDegree_pos hi
  have hq := monic_X_pow_sub_C (algebraMap k[X] k⟮x⟯ G) two_ne_zero
  have hle : (minpoly k⟮x⟯ y).natDegree ≤ 2 := by
    calc _ ≤ (X ^ 2 - C (algebraMap k[X] k⟮x⟯ G)).natDegree :=
          natDegree_le_of_dvd (minpoly.dvd _ _ (by
            simp [IntermediateField.algebraMap_apply, algebraMapEqAeval_6, hy])) hq.ne_zero
      _ = 2 := natDegree_X_pow_sub_C
  omega

theorem intermediateFieldEqTop {y : K} (h : adjoin k {x, y} = ⊤) : k⟮x⟯⟮y⟯ = ⊤ := by
  have := adjoin_simple_adjoin_simple (F := k) (α := x) y
  rw [h] at this
  exact IntermediateField.restrictScalars_eq_top_iff.mp this

theorem finrankIdentity_3 (hx : Transcendental k x) {G : k[X]} (hG : G.Separable)
    (hd : 0 < G.natDegree) {y : K} (hy : y ^ 2 = aeval x G) (h : adjoin k {x, y} = ⊤) :
    finrank k⟮x⟯ K = 2 := by
  rw [← IntermediateField.finrank_top', ← intermediateFieldEqTop h,
    IntermediateField.adjoin.finrank (isIntegralAdjoin_9 hy), isIntegralEqNatDegree hx hG hd hy]

theorem bNeNatDegree {G : k[X]} {y : K} (hy : y ^ 2 = aeval x G) (htop : k⟮x⟯⟮y⟯ = ⊤)
    (f : K) : ∃ a b : k⟮x⟯, f = a + b * y := by
  have hi := isIntegralAdjoin_9 (x := x) hy
  have hf : f ∈ (k⟮x⟯⟮y⟯).toSubalgebra := by rw [htop]; trivial
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hf
  obtain ⟨P, rfl⟩ := hf
  have hq : (X ^ 2 - C (algebraMap k[X] k⟮x⟯ G)).Monic := monic_X_pow_sub_C _ two_ne_zero
  have hq0Impl : aeval y (X ^ 2 - C (algebraMap k[X] k⟮x⟯ G)) = 0 := by
    simp [IntermediateField.algebraMap_apply, algebraMapEqAeval_6, hy]
  have hdegImpl : (P %ₘ (X ^ 2 - C (algebraMap k[X] k⟮x⟯ G))).natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt P hq (by
      intro h
      have h' := congrArg natDegree h
      rw [natDegree_X_pow_sub_C, natDegree_one] at h'
      omega)
    rw [natDegree_X_pow_sub_C] at this
    omega
  refine ⟨(P %ₘ (X ^ 2 - C (algebraMap k[X] k⟮x⟯ G))).coeff 0,
    (P %ₘ (X ^ 2 - C (algebraMap k[X] k⟮x⟯ G))).coeff 1, ?_⟩
  change aeval y P = _
  conv_lhs => rw [← aeval_modByMonic_eq_self_of_root hq0Impl, eq_X_add_C_of_natDegree_le_one hdegImpl]
  simp [IntermediateField.algebraMap_apply, add_comm]

theorem pEqZero (hx : Transcendental k x) {G : k[X]} (hG : G.Separable) (hd : 0 < G.natDegree)
    {y : K} (hy : y ^ 2 = aeval x G) (p q : k[X]) (h : aeval x p + aeval x q * y = 0) :
    p = 0 ∧ q = 0 := by
  have hq : q = 0 := by
    by_contra hq
    have hq' : aeval x q ≠ 0 := fun h0 => hq (transcendental_iff.mp hx q h0)
    apply yNotMem hx hG hd hy
    have hy' : y = -aeval x p / aeval x q := by
      rw [eq_div_iff hq']
      linear_combination h
    rw [hy']
    exact div_mem (neg_mem (aevalMemAdjoin p)) (aevalMemAdjoin q)
  subst hq
  exact ⟨transcendental_iff.mp hx p (by simpa using h), rfl⟩

theorem finitePlaceEqAlgebraMap (hx : Transcendental k x) {y : K} (f : K)
    (hrep : ∃ a b : k⟮x⟯, f = a + b * y) :
    ∃ p q s : k[X], s ≠ 0 ∧ f * aeval x s = aeval x p + aeval x q * y := by
  have := isFractionRingField hx
  obtain ⟨a, b, rfl⟩ := hrep
  obtain ⟨r1, s1, hs1, rfl⟩ := IsFractionRing.div_surjective (A := k[X]) a
  obtain ⟨r2, s2, hs2Impl, rfl⟩ := IsFractionRing.div_surjective (A := k[X]) b
  have h1 : s1 ≠ 0 := nonZeroDivisors.ne_zero hs1
  have h2 : s2 ≠ 0 := nonZeroDivisors.ne_zero hs2Impl
  have e1 : aeval x s1 ≠ 0 := fun h => h1 (transcendental_iff.mp hx _ h)
  have e2 : aeval x s2 ≠ 0 := fun h => h2 (transcendental_iff.mp hx _ h)
  refine ⟨r1 * s2, r2 * s1, s1 * s2, mul_ne_zero h1 h2, ?_⟩
  simp only [IntermediateField.coe_div, algebraMapEqAeval_6, map_mul]
  field_simp

theorem fEqAeval_2 [Algebra k[X] K] [IsScalarTower k[X] k⟮x⟯ K] (hx : Transcendental k x)
    (h2 : (2 : k) ≠ 0) {G : k[X]} (hG : G.Separable) (hd : 0 < G.natDegree) {y : K}
    (hy : y ^ 2 = aeval x G) (htop : k⟮x⟯⟮y⟯ = ⊤) (f : K) (hf : IsIntegral k[X] f) :
    ∃ p q : k[X], f = aeval x p + aeval x q * y := by
  have := isFractionRingField hx
  obtain ⟨a, b, rfl⟩ := bNeNatDegree hy htop f
  by_cases hb : b = 0
  · subst hb
    have ha : IsIntegral k[X] a :=
      (isIntegral_algebraMap_iff (A := k⟮x⟯) (B := K)).mp (by simpa using hf)
    obtain ⟨p, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp ha
    exact ⟨p, 0, by simp [algebraMapEqAeval_6]⟩
  have hValueEqZero_18 : (b : K) ≠ 0 := by exact_mod_cast hb
  have hToNatIdentity : ((algebraMap k[X] k⟮x⟯ G : k⟮x⟯) : K) = aeval x G := algebraMapEqAeval_6 G
  have isMaximalInProof_12 : (X ^ 2 - C (2 * a) * X + C (a ^ 2 - b ^ 2 * algebraMap k[X] k⟮x⟯ G)).Monic := by
    monicity!
  have hNatDegreeLeN_2 : (X ^ 2 - C (2 * a) * X + C (a ^ 2 - b ^ 2 * algebraMap k[X] k⟮x⟯ G)).natDegree
      = 2 := by
    compute_degree!
  have hQf : aeval ((a : K) + b * y)
      (X ^ 2 - C (2 * a) * X + C (a ^ 2 - b ^ 2 * algebraMap k[X] k⟮x⟯ G)) = 0 := by
    have h2InProof_4 : ((2 : k⟮x⟯) : K) = 2 := map_ofNat (algebraMap k⟮x⟯ K) 2
    have hsub : ∀ u v : k⟮x⟯, ((u - v : k⟮x⟯) : K) = u - v := map_sub (algebraMap k⟮x⟯ K)
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
      IntermediateField.algebraMap_apply, hToNatIdentity, h2InProof_4]
    linear_combination (b : K) ^ 2 * hy
  have hfi : IsIntegral k⟮x⟯ ((a : K) + b * y) := ⟨_, isMaximalInProof_12, hQf⟩
  have hminImpl : minpoly k⟮x⟯ ((a : K) + b * y)
      = X ^ 2 - C (2 * a) * X + C (a ^ 2 - b ^ 2 * algebraMap k[X] k⟮x⟯ G) := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hfi) isMaximalInProof_12
      (minpoly.dvd _ _ hQf) ?_).symm
    rw [hNatDegreeLeN_2]
    have h0 := minpoly.natDegree_pos hfi
    have h1 : (minpoly k⟮x⟯ ((a : K) + b * y)).natDegree ≠ 1 := by
      intro h
      obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp h
      apply yNotMem hx hG hd hy
      have hy' : y = (((c - a) / b : k⟮x⟯) : K) := by
        have hsub : ((c - a : k⟮x⟯) : K) = c - a := map_sub (algebraMap k⟮x⟯ K) c a
        rw [IntermediateField.algebraMap_apply] at hc
        rw [IntermediateField.coe_div, hsub, eq_div_iff hValueEqZero_18, hc]
        ring
      rw [hy']
      exact SetLike.coe_mem _
    omega
  have hmapImpl := minpoly.isIntegrallyClosed_eq_field_fractions' k⟮x⟯ hf
  rw [hminImpl] at hmapImpl
  have c1 := congrArg (fun P => P.coeff 1) hmapImpl
  have c0 := congrArg (fun P => P.coeff 0) hmapImpl
  simp only [coeff_map, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X, coeff_C] at c1 c0
  norm_num at c1 c0
  generalize minpoly k[X] ((a : K) + b * y) = m at c1 c0
  have hPowEqPowLePowRight_3 : (2 : k⟮x⟯) ≠ 0 := by
    have := (algebraMap k k⟮x⟯).injective.ne h2
    rwa [map_ofNat, map_zero] at this
  have ha : algebraMap k[X] k⟮x⟯ (C (-(2 : k)⁻¹) * m.coeff 1) = a := by
    rw [map_mul, ← c1, algebraMapEqAeval_19, aeval_C, map_neg, map_inv₀, map_ofNat]
    field_simp
  have hbg : b ^ 2 * algebraMap k[X] k⟮x⟯ G
      = algebraMap k[X] k⟮x⟯ ((C (-(2 : k)⁻¹) * m.coeff 1) ^ 2 - m.coeff 0) := by
    rw [map_sub, map_pow, ha, ← c0]
    ring
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := k[X])
    (x := b * algebraMap k[X] k⟮x⟯ G) two_pos (by
      rw [show (b * algebraMap k[X] k⟮x⟯ G) ^ 2 = algebraMap k[X] k⟮x⟯
          (((C (-(2 : k)⁻¹) * m.coeff 1) ^ 2 - m.coeff 0) * G) by rw [map_mul, ← hbg]; ring]
      exact isIntegral_algebraMap)
  have rangeConst : c ^ 2 = ((C (-(2 : k)⁻¹) * m.coeff 1) ^ 2 - m.coeff 0) * G :=
    injectiveAlgebraMap_2 hx (by rw [map_pow, hc, map_mul, ← hbg]; ring)
  obtain ⟨t, rfl⟩ : G ∣ c := (hG.squarefree.dvd_pow_iff_dvd two_ne_zero).mp
    ⟨_, by rw [rangeConst, mul_comm]⟩
  have hG0Impl : algebraMap k[X] k⟮x⟯ G ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap k[X] k⟮x⟯), (injectiveAlgebraMap_2 hx).eq_iff]
    rintro rfl
    simp at hd
  have hbt : b = algebraMap k[X] k⟮x⟯ t := by
    rw [map_mul] at hc
    exact mul_right_cancel₀ hG0Impl (by rw [← hc]; ring)
  refine ⟨C (-(2 : k)⁻¹) * m.coeff 1, t, ?_⟩
  rw [← algebraMapEqAeval_6, ← algebraMapEqAeval_6 t, ha, ← hbt]

end

end aevalToRingHom_2

theorem aevalToRingHom_2 : SubMatrixLowRelEqCases := by
  intro k K _ _ _ G x y h2 hG hd hxy
  obtain ⟨hx, hy, htop⟩ := hxy
  let _ : Algebra k[X] k⟮x⟯ := aevalToRingHom_2.aevalMemAdjoinSimpleSelf x
  let _ : Algebra k[X] K := (aeval x).toRingHom.toAlgebra
  have : IsScalarTower k[X] k⟮x⟯ K := IsScalarTower.of_algebraMap_eq fun p =>
    (aevalToRingHom_2.algebraMapEqAeval_6 p).symm
  have htop' := aevalToRingHom_2.intermediateFieldEqTop htop
  refine ⟨aevalToRingHom_2.finrankIdentity_3 hx hG hd hy htop, aevalToRingHom_2.pEqZero hx hG hd hy,
    fun f => ⟨aevalToRingHom_2.finitePlaceEqAlgebraMap hx f (aevalToRingHom_2.bNeNatDegree hy htop' f),
      ⟨fun hf => ?_, ?_⟩⟩⟩
  · have hinj : Function.Injective (aeval x : k[X] →ₐ[k] K) :=
      transcendental_iff_injective.mp hx
    let e : k[X] ≃ₐ[k] Algebra.adjoin k {x} := (AlgEquiv.ofInjective _ hinj).trans
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval k x).symm)
    have he : ∀ a : Algebra.adjoin k {x}, aeval x (e.symm a) = (a : K) := fun a => by
      conv_rhs => rw [← e.apply_symm_apply a]
      rfl
    have hf' : IsIntegral k[X] f := IsIntegral.map_of_comp_eq e.symm.toAlgHom.toRingHom
      (RingHom.id K) (RingHom.ext fun a => he a) hf
    exact aevalToRingHom_2.fEqAeval_2 hx h2 hG hd hy htop' f hf'
  · rintro ⟨p, q, rfl⟩
    have hA : ∀ r : k[X], IsIntegral (Algebra.adjoin k {x}) (aeval x r) := fun r =>
      isIntegral_algebraMap (x := (⟨aeval x r, by apply Polynomial.aeval_mem_adjoin_singleton⟩ :
        Algebra.adjoin k {x}))
    have hyA : IsIntegral (Algebra.adjoin k {x}) y :=
      ⟨X ^ 2 - C ⟨aeval x G, by apply Polynomial.aeval_mem_adjoin_singleton⟩,
        monic_X_pow_sub_C _ two_ne_zero, by simp [hy]⟩
    exact (hA p).add ((hA q).mul hyA)

end Arithmetic.MilnorWood.SharpnessExamples
