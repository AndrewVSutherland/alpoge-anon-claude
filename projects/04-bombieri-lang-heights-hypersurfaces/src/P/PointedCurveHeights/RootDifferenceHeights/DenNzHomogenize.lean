import P.PointedCurveHeights.RootDifferenceHeights.RothCondition

noncomputable section

namespace Arithmetic.MilnorWood.CoversAndRothBounds

open NumberField Height Module Polynomial

namespace maxInProof_52

theorem algebraicClosureEqProd (f : ℤ[X]) :
    ∃ α : Fin f.natDegree → ℂ, AlgebraMapLeadingCoeffCondition f α ∧ ∀ z ∈ f.rootSet ℂ, ∃ i, α i = z := by
  set p := f.map (algebraMap ℤ ℂ) with hp
  have hdegImpl : p.natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) f
  have hcard : p.roots.card = p.natDegree := splits_iff_card_roots.mp (IsAlgClosed.splits p)
  set l := p.roots.toList with hl
  have hlen : l.length = f.natDegree := by rw [Multiset.length_toList, hcard, hdegImpl]
  rw [← hlen]
  refine ⟨fun i => l[(i : ℕ)], ?_, ?_⟩
  · unfold AlgebraMapLeadingCoeffCondition
    rw [Fin.prod_univ_fun_getElem l (fun a => X - C a)]
    have h := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
    rw [← Multiset.coe_toList p.roots, Multiset.map_coe, Multiset.prod_coe] at h
    rw [← leadingCoeff_map_of_injective (RingHom.injective_int (algebraMap ℤ ℂ)) f]
    exact h.symm
  · intro z hz
    rw [mem_rootSet'] at hz
    have hzlImpl : z ∈ l := by
      rw [hl, Multiset.mem_toList, mem_roots']
      refine ⟨hz.1, ?_⟩
      rw [IsRoot, hp, eval_map, ← aeval_def]
      exact hz.2
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hzlImpl
    exact ⟨⟨i, hi⟩, e⟩

theorem finitePlaceLeInfinitePlace (α β q x pointSubmodule_2 : ℂ) (y : ℝ) (hy : 0 < y) (hyc : pointSubmodule_2 = y) (hx : x = q * pointSubmodule_2)
    (hq : ‖α - q‖ ≤ ‖α - β‖) (hqa : q ≠ α) (hqb : q ≠ β) :
    1 / (2 * y ^ 2 * ‖α - q‖) ≤ ‖(α - β) / ((x - α * pointSubmodule_2) * (x - β * pointSubmodule_2))‖ := by
  subst hyc hx
  have h1 : 0 < ‖α - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqa.symm)
  have h2 : 0 < ‖q - β‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqb)
  have hRenameInl_2 : ‖q - β‖ ≤ 2 * ‖α - β‖ := by
    calc ‖q - β‖ = ‖(q - α) + (α - β)‖ := by ring_nf
      _ ≤ ‖q - α‖ + ‖α - β‖ := norm_add_le _ _
      _ ≤ 2 * ‖α - β‖ := by rw [norm_sub_rev]; linarith
  have e1 : ‖q * (y : ℂ) - α * y‖ = y * ‖α - q‖ := by
    rw [← sub_mul, norm_mul, norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg hy.le, mul_comm]
  have e2 : ‖q * (y : ℂ) - β * y‖ = y * ‖q - β‖ := by
    rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.le, mul_comm]
  rw [norm_div, norm_mul, e1, e2, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hRenameInl_2 (by positivity : 0 ≤ y ^ 2 * ‖α - q‖)]

theorem logHeightLeFinrank_3 (c S Y X V D : ℝ) (d : ℕ) (hc : 1 ≤ c) (hS : 1 ≤ S) (hY : 1 ≤ Y)
    (hX : |X| ≤ 3 * c * (S * Y)) (hV : |V| ≤ c * S * max |X| |Y| ^ d)
    (hD : |D| ≤ c * S ^ (2 * d - 2)) :
    |V| * |D| ≤ c ^ 2 * (3 * c) ^ d * (S * Y) ^ (3 * d + 1) := by
  have hT : 1 ≤ S * Y := by nlinarith
  have hm : max |X| |Y| ≤ 3 * c * (S * Y) := by
    refine max_le hX ?_
    rw [abs_of_nonneg (by linarith)]
    nlinarith
  have hV' : |V| ≤ c * (3 * c) ^ d * (S * Y) ^ (d + 1) := by
    calc |V| ≤ c * S * max |X| |Y| ^ d := hV
      _ ≤ c * (S * Y) * (3 * c * (S * Y)) ^ d := by
          gcongr
          exact le_mul_of_one_le_right (by linarith) hY
      _ = c * (3 * c) ^ d * (S * Y) ^ (d + 1) := by ring
  have hD' : |D| ≤ c * (S * Y) ^ (2 * d) := by
    calc |D| ≤ c * S ^ (2 * d - 2) := hD
      _ ≤ c * (S * Y) ^ (2 * d - 2) := by
          gcongr
          exact le_mul_of_one_le_right (by linarith) hY
      _ ≤ c * (S * Y) ^ (2 * d) := by
          gcongr
          omega
  calc |V| * |D| ≤ (c * (3 * c) ^ d * (S * Y) ^ (d + 1)) * (c * (S * Y) ^ (2 * d)) :=
        mul_le_mul hV' hD' (abs_nonneg _) (by positivity)
    _ = c ^ 2 * (3 * c) ^ d * (S * Y) ^ (3 * d + 1) := by ring

end maxInProof_52

theorem maxInProof_52 : RothUniformConditionCondition_2 := by
  intro hS hT hD d ε hε
  obtain ⟨hradImpl, heightLeFinrank⟩ := hS
  obtain ⟨c0, hc0, hc⟩ := heightLeFinrank d
  set e : ℝ := ε / (3 * d + 1) with measurableEquivPiFinSuccAbove
  have he : 0 < e := by positivity
  obtain ⟨B, hB⟩ := hD d e he
  set B1Impl := max B 1 with hB1
  set K : ℝ := c0 ^ 2 * (3 * c0) ^ d with hK
  have hCoefficientNormEqMulPos : 0 < K := by positivity
  have hLtOfLtOfLeIdentity_32 : 0 < B1Impl := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨1 / (2 * B1Impl * K ^ e),
    div_pos one_pos (mul_pos (mul_pos two_pos hLtOfLtOfLeIdentity_32) (Real.rpow_pos_of_pos hCoefficientNormEqMulPos e)), ?_⟩
  intro f hf hdisc α hα β hβ q hq hQBound_4
  subst hf
  have hfne : f ≠ 0 := (mem_rootSet.mp hα).1
  obtain ⟨hS1, -, hHpdeg_3, oneLeExpExp, -, hHpdeg_4⟩ := hc f hfne rfl
  have hRootSet : ∀ z ∈ f.rootSet ℂ, (q : ℂ) ≠ z := by
    intro z hz hqz
    apply hq
    have h0 := (mem_rootSet.mp hz).2
    rw [← hqz] at h0
    have h1 : aeval ((algebraMap ℚ ℂ) q) f = algebraMap ℚ ℂ (aeval q f) :=
      aeval_algebraMap_apply ℂ q f
    rw [eq_ratCast, h0] at h1
    exact (map_eq_zero_iff (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective).mp h1.symm
  have hqa := hRootSet α hα
  have hqb := hRootSet β hβ
  have hm : 0 < ‖α - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqa.symm)
  set x : ℤ := q.num with hxdef
  set y : ℤ := (q.den : ℤ) with hydef
  have hyR : ((y : ℤ) : ℝ) = (q.den : ℝ) := by simp [hydef]
  have hy0 : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hy1 : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  have hxC : ((x : ℤ) : ℂ) = (q : ℂ) * ((y : ℤ) : ℂ) := by
    have := q.den_nz
    rw [hxdef, hydef, Rat.cast_def]
    push_cast
    field_simp
  have hDenIdentity_10 : ((y : ℤ) : ℂ) = ((q.den : ℝ) : ℂ) := by simp [hydef]
  have hcop : IsCoprime x y := Rat.isCoprime_num_den q
  set V : ℤ := MvPolynomial.eval ![x, y] (f.homogenize f.natDegree) with hVdef
  have hAevalIdentity_26 : ((V : ℤ) : ℚ) = aeval q f * (q.den : ℚ) ^ f.natDegree := by
    have h1 := MvPolynomial.map_eval (Int.castRingHom ℚ) ![x, y] (f.homogenize f.natDegree)
    have hx1 : ((Int.castRingHom ℚ) ∘ ![x, y]) 1 ≠ 0 := by simp [hydef, q.den_nz]
    rw [← homogenize_map, eval_homogenize natDegree_map_le _ hx1] at h1
    have hx0 : ((Int.castRingHom ℚ) ∘ ![x, y]) 0 / ((Int.castRingHom ℚ) ∘ ![x, y]) 1 = q := by
      simp [hxdef, hydef, Rat.num_div_den]
    have he : eval q (f.map (Int.castRingHom ℚ)) = aeval q f := by
      rw [eval_map, aeval_def]; rfl
    rw [hx0, he] at h1
    rw [← hVdef] at h1
    simpa [hydef] using h1
  have hV0 : V ≠ 0 := by
    intro h0
    have h2 : aeval q f * (q.den : ℚ) ^ f.natDegree = 0 := by rw [← hAevalIdentity_26, h0]; simp
    rcases mul_eq_zero.mp h2 with h | h
    · exact hq h
    · exact pow_ne_zero _ (by exact_mod_cast q.den_nz) h
  obtain ⟨αs, hAddIdentity_19, hmem⟩ := maxInProof_52.algebraicClosureEqProd f
  obtain ⟨a, ha⟩ := hmem α hα
  obtain ⟨b, hb⟩ := hmem β hβ
  obtain ⟨-, g, β', hNatDegreeMapOfLeadingCoeffNeZero, hetaleCoord, hFactorialIdentity_8, hHpdeg_6, hHpdeg_5⟩ :=
    hT f f.natDegree x y V αs rfl hAddIdentity_19 hcop hVdef hV0
  have hlowImpl := maxInProof_52.finitePlaceLeInfinitePlace α β q (x : ℂ) (y : ℂ) (q.den : ℝ) hy0 hDenIdentity_10 hxC hQBound_4 hqa hqb
  have hdiff := hHpdeg_5 a b
  rw [ha, hb] at hdiff
  rw [← hdiff] at hlowImpl
  have hupImpl := (hB g hNatDegreeMapOfLeadingCoeffNeZero (by rw [hFactorialIdentity_8]; exact hdisc) (β' a) (hHpdeg_6 a) (β' b) (hHpdeg_6 b)).1
  have hbal : minDiscr g = minDiscr f := by simp only [minDiscr, hFactorialIdentity_8, hNatDegreeMapOfLeadingCoeffNeZero]
  rw [hbal, hetaleCoord, hFactorialIdentity_8] at hupImpl
  have hDiscrNeMulNeZero : V * f.discr ≠ 0 := mul_ne_zero hV0 hdisc
  obtain ⟨hr1, hr2Impl, -⟩ := hradImpl (V * f.discr)
  have hDiscrIdentity_4 := hr2Impl hDiscrNeMulNeZero
  have hqnImpl : ‖(q : ℂ)‖ ≤ 3 * c0 * size f := by
    have h1 := oneLeExpExp α hα
    have h2 := oneLeExpExp β hβ
    have h3 : ‖(q : ℂ)‖ ≤ ‖α‖ + ‖α - q‖ := by
      calc ‖(q : ℂ)‖ = ‖α - (α - q)‖ := by ring_nf
        _ ≤ ‖α‖ + ‖α - q‖ := norm_sub_le _ _
    have h4 : ‖α - β‖ ≤ ‖α‖ + ‖β‖ := norm_sub_le _ _
    linarith
  have hxR : |((x : ℤ) : ℝ)| ≤ 3 * c0 * (size f * q.den) := by
    have h := congrArg norm hxC
    rw [norm_mul, Complex.norm_intCast, hDenIdentity_10, Complex.norm_real, Real.norm_of_nonneg hy0.le] at h
    rw [h]
    nlinarith [mul_le_mul_of_nonneg_right hqnImpl hy0.le]
  have hHpdeg_2 := hHpdeg_4 x y
  rw [← hVdef, hyR] at hHpdeg_2
  have hVD := maxInProof_52.logHeightLeFinrank_3 c0 (size f) (q.den : ℝ) (x : ℝ) (V : ℝ) (f.discr : ℝ) f.natDegree
    hc0 hS1 hy1 hxR hHpdeg_2 hHpdeg_3
  have hIdealMembershipEqDiscr_2 : idealMembership (V * f.discr) ≤ K * (size f * q.den) ^ (3 * f.natDegree + 1) := by
    calc idealMembership (V * f.discr) ≤ |((V * f.discr : ℤ) : ℝ)| := hDiscrIdentity_4
      _ = |(V : ℝ)| * |(f.discr : ℝ)| := by push_cast; exact abs_mul _ _
      _ ≤ _ := hVD
  set T := size f * (q.den : ℝ) with hTdef
  have coefficientNormInProof : 1 ≤ T := by nlinarith
  have hpowImpl : idealMembership (V * f.discr) ^ e ≤ K ^ e * T ^ ε := by
    calc idealMembership (V * f.discr) ^ e ≤ (K * T ^ (3 * f.natDegree + 1)) ^ e :=
          Real.rpow_le_rpow (by linarith) hIdealMembershipEqDiscr_2 he.le
      _ = K ^ e * T ^ ε := by
          rw [Real.mul_rpow hCoefficientNormEqMulPos.le (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul (by linarith)]
          congr 2
          have h3 : (3 * (f.natDegree : ℝ) + 1) ≠ 0 := by positivity
          rw [measurableEquivPiFinSuccAbove]
          push_cast
          field_simp
  have hMinDiscrEqBy : 0 < minDiscr f := by
    unfold minDiscr
    have hD0 : (0 : ℝ) < |(f.discr : ℝ)| := abs_pos.mpr (by exact_mod_cast hdisc)
    exact lt_min hD0 (mul_pos (lt_of_lt_of_le one_pos (hradImpl f.discr).1)
      (Real.rpow_pos_of_pos hD0 _))
  have hzeroZMOD : 0 < K ^ e := Real.rpow_pos_of_pos hCoefficientNormEqMulPos e
  have hTe : 0 < T ^ ε := Real.rpow_pos_of_pos (by linarith) ε
  have hP : ‖β' a - β' b‖ ≤ B1Impl * minDiscr f * (K ^ e * T ^ ε) := by
    calc ‖β' a - β' b‖ ≤ B * minDiscr f * idealMembership (V * f.discr) ^ e := hupImpl
      _ ≤ B1Impl * minDiscr f * idealMembership (V * f.discr) ^ e :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hMinDiscrEqBy.le)
            (Real.rpow_nonneg (by linarith) _)
      _ ≤ B1Impl * minDiscr f * (K ^ e * T ^ ε) :=
          mul_le_mul_of_nonneg_left hpowImpl (mul_pos hLtOfLtOfLeIdentity_32 hMinDiscrEqBy).le
  have h2 := hlowImpl.trans hP
  rw [div_le_iff₀ (mul_pos (mul_pos two_pos (pow_pos hy0 2)) hm)] at h2
  rw [div_div, div_le_iff₀ (mul_pos (mul_pos (mul_pos two_pos hLtOfLtOfLeIdentity_32) hzeroZMOD)
    (mul_pos (mul_pos hMinDiscrEqBy (pow_pos hy0 2)) hTe))]
  convert h2 using 1
  ring


end Arithmetic.MilnorWood.CoversAndRothBounds
