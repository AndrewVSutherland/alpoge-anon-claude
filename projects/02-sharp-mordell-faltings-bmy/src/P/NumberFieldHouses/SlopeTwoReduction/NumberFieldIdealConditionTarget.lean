import P.NumberFieldHouses.SlopeTwoReduction.SlopeTwoWithCondition

open scoped BigOperators nonZeroDivisors
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction
open NumberField modularFormCard Arithmetic.AllDegreesForm Module IsDedekindDomain

namespace NumberFieldIdealCondition

variable {F : Type} [Field F] [NumberField F]

theorem expEqMax_2 {x : ℝ} (hx : 0 ≤ x) : Real.exp (Real.posLog x) = max 1 x := by
  rw [Real.posLog_eq_log_max_one hx, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]

theorem jLeIdeal (v : HeightOneSpectrum (𝓞 F)) {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) {j : ℕ}
    (h : v.asIdeal ^ j ∣ I) : j ≤ Ideal.absNorm I := by
  have h2 : 2 ≤ Ideal.absNorm v.asIdeal := by
    have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
    have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
      rw [Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
    omega
  have hpos : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
  have hd := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd h)
  rw [map_pow] at hd
  have hle := Nat.le_of_dvd hpos hd
  calc j ≤ 2 ^ j := (Nat.lt_two_pow_self).le
    _ ≤ Ideal.absNorm v.asIdeal ^ j := Nat.pow_le_pow_left h2 j
    _ ≤ Ideal.absNorm I := hle

theorem asIdealMembership_9 (S : Finset (HeightOneSpectrum (𝓞 F))) (c : HeightOneSpectrum (𝓞 F) → 𝓞 F)
    (e : HeightOneSpectrum (𝓞 F) → ℕ) {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    ∃ z₀ : 𝓞 F, (∀ v ∈ S, z₀ - c v ∈ v.asIdeal ^ e v) ∧
      ∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ I → z₀ ∈ v.asIdeal ^ j := by
  classical
  set T : Finset (HeightOneSpectrum (𝓞 F)) := S ∪ (Ideal.finite_factors hI).toFinset
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := T) (fun v => v.asIdeal)
    (fun v => if v ∈ S then e v else Ideal.absNorm I) (fun v _ => v.prime)
    (fun v _ w _ hvw h => hvw (HeightOneSpectrum.ext h)) (fun v => if v.1 ∈ S then c v.1 else 0)
  refine ⟨y, fun v hvImpl => ?_, fun v hvImpl j hj => ?_⟩
  · have := hy v (Finset.mem_union_left _ hvImpl)
    simpa [hvImpl] using this
  · rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; simp
    · have hRangeNotMem : v.asIdeal ∣ I := dvd_trans (dvd_pow_self _ hpos.ne') hj
      have hmem : v ∈ T := Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hRangeNotMem)
      have := hy v hmem
      simp only [hvImpl, if_false, sub_zero] at this
      exact Ideal.pow_le_pow_right (jLeIdeal v hI hj) this

def target (r : InfinitePlace F → ℝ) : mixedEmbedding.mixedSpace F :=
  (fun w => r w.1, fun w => (r w.1 : ℂ))

theorem mixedEmbeddingIdentity_3 (r : InfinitePlace F → ℝ) (hr : ∀ w, 0 ≤ r w) (w : InfinitePlace F) :
    mixedEmbedding.normAtPlace w (target r) = r w := by
  rcases w.isReal_or_isComplex with hw | hw
  · rw [mixedEmbedding.normAtPlace_apply_of_isReal hw]
    simp [target, Real.norm_eq_abs, abs_of_nonneg (hr w)]
  · rw [mixedEmbedding.normAtPlace_apply_of_isComplex hw]
    simp only [target]
    exact Complex.norm_of_nonneg (hr w)

end NumberFieldIdealCondition


open NumberFieldIdealCondition in
theorem hfinCompIdeal : SubmonoidConditionCondition_2 := by
  intro hfinComp F _ _ S c e I η ν hI hsum
  classical
  obtain ⟨z₀, hSlice_2, hMixedEmbedding_2⟩ := asIdealMembership_9 S c e hI
  set J : Ideal (𝓞 F) := (∏ v ∈ S, v.asIdeal ^ e v) * I with hJdef
  have hvne : ∀ v : HeightOneSpectrum (𝓞 F), Ideal.absNorm v.asIdeal ≠ 0 := fun v => by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have hIneImpl : Ideal.absNorm I ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  have hIdealIdentity_28 : (Ideal.absNorm J : ℝ) = (∏ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ) ^ e v) * Ideal.absNorm I := by
    rw [hJdef, map_mul, map_prod]
    push_cast
    simp [map_pow]
  have hIdealEqBy : (0 : ℝ) < Ideal.absNorm J := by
    rw [hIdealIdentity_28]
    refine mul_pos (Finset.prod_pos fun v _ => pow_pos ?_ _) ?_
    · exact_mod_cast Nat.pos_of_ne_zero (hvne v)
    · exact_mod_cast Nat.pos_of_ne_zero hIneImpl
  have hJne : J ≠ ⊥ := by
    intro h
    rw [h, Ideal.absNorm_bot] at hIdealEqBy
    simp at hIdealEqBy
  have hLogIdentity_9 : Real.log (Ideal.absNorm J) = ∑ v ∈ S, e v * eNNRealLeMetric v + Real.log (Ideal.absNorm I) := by
    rw [hIdealIdentity_28, Real.log_mul (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (by exact_mod_cast hvne v))
      (by exact_mod_cast hIneImpl), Real.log_prod (fun v _ => pow_ne_zero _ (by exact_mod_cast hvne v))]
    simp [Real.log_pow, eNNRealLeMetric]
  set N : InfinitePlace F → ℝ := fun w => Real.exp (ν - Real.posLog (w η)) with hXIdentity_2
  have hNpos : ∀ w, 0 < N w := fun w => Real.exp_pos _
  have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  have hprodImpl : ∏ w, N w ^ w.mult = Real.exp (finrank ℚ F * ν - ∑ w : InfinitePlace F, w.mult * Real.posLog (w η)) := by
    calc ∏ w, N w ^ w.mult = ∏ w, Real.exp ((w.mult : ℝ) * (ν - Real.posLog (w η))) :=
          Finset.prod_congr rfl fun w _ => (Real.exp_nat_mul _ _).symm
      _ = Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * (ν - Real.posLog (w η))) := (Real.exp_sum _ _).symm
      _ = _ := by
          congr 1
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hm]
  have hnorm : ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult := by
    rw [FractionalIdeal.coeIdeal_absNorm, hprodImpl]
    push_cast
    rw [← Real.exp_log hIdealEqBy]
    exact Real.exp_le_exp.2 (by linarith)
  have hμ : 0 < finrankExp F := by
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    unfold finrankExp; positivity
  set t := target fun w => 2 * finrankExp F * N w with ht
  have subIff_4 : ∀ w, mixedEmbedding.normAtPlace w t = 2 * finrankExp F * N w := fun w =>
    mixedEmbeddingIdentity_3 _ (fun w => by have := hNpos w; positivity) w
  obtain ⟨u, hu, hcov⟩ := hfinComp F (J : FractionalIdeal (𝓞 F)⁰ F) N
    (FractionalIdeal.coeIdeal_ne_zero.2 hJne) hNpos hnorm (t - mixedEmbedding F (z₀ : F))
  obtain ⟨u', hFractionalIdealMemCoeIdeal, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  set z : 𝓞 F := z₀ + u' with hz
  have hdiff : ∀ w, mixedEmbedding.normAtPlace w (t - mixedEmbedding F (z : F)) ≤ finrankExp F * N w := by
    intro w
    have := hcov w
    have e1 : t - mixedEmbedding F (z₀ : F) - mixedEmbedding F ((algebraMap (𝓞 F) F) u') =
        t - mixedEmbedding F (z : F) := by
      have hzcImpl : ((z : 𝓞 F) : F) = (z₀ : F) + algebraMap (𝓞 F) F u' := rfl
      rw [hzcImpl, map_add]; abel
    rwa [e1] at this
  have hlowImpl : ∀ w : InfinitePlace F, finrankExp F * N w ≤ w (z : F) := by
    intro w
    have h1 := mixedEmbedding.normAtPlace_add_le w (t - mixedEmbedding F (z : F)) (mixedEmbedding F (z : F))
    rw [sub_add_cancel, subIff_4, mixedEmbedding.normAtPlace_apply] at h1
    linarith [hdiff w]
  have hupImpl : ∀ w : InfinitePlace F, w (z : F) ≤ 3 * finrankExp F * N w := by
    intro w
    have h1 := mixedEmbedding.normAtPlace_add_le w t (-(t - mixedEmbedding F (z : F)))
    have e1 : t + -(t - mixedEmbedding F (z : F)) = mixedEmbedding F (z : F) := by abel
    rw [e1, mixedEmbedding.normAtPlace_neg, subIff_4, mixedEmbedding.normAtPlace_apply] at h1
    linarith [hdiff w]
  refine ⟨z, ?_, fun v hvImpl => ?_, fun v hvImpl j hj => ?_, fun w => ?_⟩
  · obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
    intro h0
    have := hlowImpl w₀
    rw [h0] at this
    simp only [map_zero] at this
    nlinarith [hNpos w₀]
  · have hJvImpl : J ≤ v.asIdeal ^ e v := by
      rw [hJdef]
      exact le_trans (Ideal.mul_le_left (I := ∏ v ∈ S, v.asIdeal ^ e v) (J := I))
        (Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun v => v.asIdeal ^ e v) hvImpl))
    have : z - c v = (z₀ - c v) + u' := by rw [hz]; ring
    rw [this]
    exact Ideal.add_mem _ (hSlice_2 v hvImpl) (hJvImpl hFractionalIdealMemCoeIdeal)
  · exact Ideal.add_mem _ (hMixedEmbedding_2 v hvImpl j hj) (Ideal.le_of_dvd hj (Ideal.mul_le_right hFractionalIdealMemCoeIdeal))
  · have hx : N w * max 1 (w η) = Real.exp ν := by
      rw [hXIdentity_2]; dsimp only
      rw [Real.exp_sub, expEqMax_2 (apply_nonneg w η), div_mul_cancel₀ _ (by positivity)]
    calc w (z : F) * max 1 (w η) ≤ 3 * finrankExp F * N w * max 1 (w η) :=
          mul_le_mul_of_nonneg_right (hupImpl w) (by positivity)
      _ = 3 * finrankExp F * Real.exp ν := by rw [mul_assoc, hx]

end Arithmetic.Flat.SlopeTwoReduction
