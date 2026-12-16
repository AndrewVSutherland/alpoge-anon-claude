import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.ExistsHeightOneSpectrumAsIdeal

namespace AllData.CardMvPolynomialCondition

open NumberField AlgebraicNumberSetting
variable {K : snocLast} [NumberField K]

theorem normStrictBound_23 {c : AlgebraicNumbers} (hc : IsIntegral ℤ c) (h0 : c ≠ 0) :
    {w : MatrixSubmoduleArithmeticAction K | ∃ E : RankMatrixCondition w, ‖E.e c‖ < 1}.Finite := by
  obtain ⟨c, rfl⟩ : ∃ x : 𝓞 AlgebraicNumbers, (x : AlgebraicNumbers) = c := ⟨⟨c, hc⟩, rfl⟩
  have h1 : c ≠ 0 := fun h => h0 (by rw [h]; rfl)
  obtain ⟨r, hr, d, hd⟩ := (Algebra.IsIntegral.isIntegral (R := ℤ) c).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero h1)
  obtain ⟨T, hT, -⟩ := existsHeightOneSpectrumAsIdeal (K := K) (Int.natAbs_ne_zero.2 hr)
  refine T.finite_toSet.subset fun w ⟨E, hE⟩ => (hT w).2 ?_
  rw [E.valuationIff_4, Int.dvd_natAbs, ← Padic.norm_intCast_lt_one_iff, ← PadicAlgClNormedFieldTheory.padicAlgClEqNorm,
    ← map_intCast E.e, ← map_intCast (algebraMap (𝓞 AlgebraicNumbers) AlgebraicNumbers), ← eq_intCast (algebraMap ℤ (𝓞 AlgebraicNumbers)),
    hd, map_mul, map_mul, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hE (PadicAlgClNormedFieldTheory.natAbsIsNonarchimedean E.e d)

theorem algIsAlgebraicNe (z : AlgebraicNumbers) : {w : MatrixSubmoduleArithmeticAction K | ∃ g, ValuationCondition_2 w g ∧ g.1 z ≠ z}.Finite := by
  have alg : IsAlgebraic ℤ z :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ AlgebraicNumbers).2 ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z)
  obtain ⟨m, hm, ha⟩ := alg.exists_integral_multiple
  rw [zsmul_eq_mul] at ha
  obtain ⟨P, hP, hPa⟩ := id ha
  have fin : {b : AlgebraicNumbers | (IsIntegral ℤ b ∧ b ≠ m * z) ∧ Polynomial.aeval b P = 0}.Finite :=
    (P.rootSet_finite AlgebraicNumbers).subset fun b hb => (hP.mem_rootSet).2 hb.2
  refine (fin.biUnion fun b hb =>
    normStrictBound_23 (K := K) (hb.1.1.sub ha) (sub_ne_zero.2 hb.1.2)).subset ?_
  rintro w ⟨g, ⟨E, hg⟩, hz⟩
  refine Set.mem_biUnion (x := g.1 (m * z)) ⟨⟨ha.map (g.1 : AlgebraicNumbers →+* AlgebraicNumbers).toIntAlgHom, ?_⟩, ?_⟩
    ⟨E, by simpa using hg _ (PadicAlgClNormedFieldTheory.normLeOneInProof_2 (ha.map E.e.toIntAlgHom))⟩
  · rw [map_mul, map_intCast]
    exact fun h => hz (mul_left_cancel₀ (Int.cast_ne_zero.2 hm) h)
  · exact (Polynomial.aeval_algHom_apply (g.1 : AlgebraicNumbers →+* AlgebraicNumbers).toIntAlgHom _ P).trans
      ((congrArg _ hPa).trans (map_zero _))

theorem finitePlaceIsUnramifiedIn {N : Subgroup (DualCondition K)} (ho : AlgebraicNumbersCondition_5 N) :
    {w : MatrixSubmoduleArithmeticAction K | ∃ g, ValuationCondition_2 w g ∧ g ∉ N}.Finite := by
  obtain ⟨S, hS⟩ := ho
  refine (S.finite_toSet.biUnion fun z _ => algIsAlgebraicNe (K := K) z).subset ?_
  rintro w ⟨g, hg, hN⟩
  by_contra h
  exact hN (hS g fun z hz => by_contra fun e => h (Set.mem_biUnion hz ⟨g, hg, e⟩))

end AllData.CardMvPolynomialCondition
