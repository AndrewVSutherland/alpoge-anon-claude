module
public import P.DiophantineApplications.SuperellipticHeights.Superelliptic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

@[expose] public section

namespace Corollaries

open NumberField IsDedekindDomain Module Polynomial AbcStatement

open scoped NNReal nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

private theorem valuationEqWithZero_3 (v : HeightOneSpectrum (𝓞 F)) {u : F} (hu : u ≠ 0) :
    v.valuation F u =
      WithZero.exp (-FractionalIdeal.count F v (FractionalIdeal.spanSingleton (𝓞 F)⁰ u)) := by
  classical
  obtain ⟨⟨n, d⟩, rfl⟩ := IsLocalization.mk'_surjective (𝓞 F)⁰ u
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hu
  have hspanImpl : FractionalIdeal.spanSingleton (𝓞 F)⁰ (IsLocalization.mk' F n d) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ ((algebraMap (𝓞 F) F) d)⁻¹ *
        ((Ideal.span {n} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_mul_spanSingleton]
    apply congr_arg
    rw [IsFractionRing.mk'_eq_div, div_eq_mul_inv, mul_comm]
  rw [FractionalIdeal.count_well_defined F v
      (by rw [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hu) hspanImpl,
    HeightOneSpectrum.valuation_of_mk', HeightOneSpectrum.intValuation_if_neg _ hn,
    HeightOneSpectrum.intValuation_if_neg _ (nonZeroDivisors.coe_ne_zero d), ← WithZero.exp_sub]
  congr 1
  ring

private theorem fractionalIdealEqZero (v : HeightOneSpectrum (𝓞 F)) {u : F} (hu : u ≠ 0)
    (h : v.valuation F u = 1) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (𝓞 F)⁰ u) = 0 := by
  rw [valuationEqWithZero_3 v hu, ← WithZero.exp_zero, WithZero.exp_inj] at h
  omega

private theorem logBound_574 {k : F} (hk : IsIntegral ℤ k) {T : ℝ} (hT : 1 ≤ T)
    (hw : ∀ w : InfinitePlace F, w k ≤ T) : ht k ≤ Real.log T := by
  obtain ⟨x, rfl⟩ : ∃ x : 𝓞 F, algebraMap (𝓞 F) F x = k := ⟨⟨k, hk⟩, rfl⟩
  have hfin (v : FinitePlace F) : Real.posLog (v (algebraMap (𝓞 F) F x)) = 0 := by
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg _ _),
      ← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one F _ x
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  unfold ht
  rw [logHeight₁_eq, finsum_congr hfin, finsum_zero, add_zero, div_le_iff₀ hd]
  calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.posLog (w (algebraMap (𝓞 F) F x))
      ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log T := by
        gcongr with w
        rw [← Real.posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; exact hT)]
        exact Real.posLog_le_posLog (by linarith [apply_nonneg w (algebraMap (𝓞 F) F x)]) (hw w)
    _ = Real.log T * finrank ℚ F := by
        rw [← Finset.sum_mul, mul_comm]
        congr 1
        exact_mod_cast InfinitePlace.sum_mult_eq


private theorem aNeInfinitePlace_3 (J : FractionalIdeal (𝓞 F)⁰ F) (hJImpl : J ≠ 0)
    (f : InfinitePlace F → ℝ≥0)
    (h : (FractionalIdeal.absNorm J : ℝ) * 2 ^ finrank ℚ F * √|(discr F : ℝ)| <
      ∏ w : InfinitePlace F, (f w : ℝ) ^ w.mult) :
    ∃ a ∈ J, a ≠ 0 ∧ ∀ w : InfinitePlace F, w a < f w := by
  classical
  have key := mixedEmbedding.exists_ne_zero_mem_ideal_lt F (Units.mk0 J hJImpl) (f := f) ?_
  · simpa using key
  rw [mixedEmbedding.convexBodyLT_volume, mixedEmbedding.minkowskiBound,
    mixedEmbedding.volume_fundamentalDomain_fractionalIdealLatticeBasis,
    mixedEmbedding.volume_fundamentalDomain_latticeBasis, mixedEmbedding.finrank]
  have hN : (0 : ℝ) ≤ FractionalIdeal.absNorm J := by exact_mod_cast FractionalIdeal.absNorm_nonneg J
  have hsq : ENNReal.ofNNReal (NNReal.sqrt ‖discr F‖₊) = ENNReal.ofReal √|(discr F : ℝ)| := by
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  calc _ ≤ ENNReal.ofReal (FractionalIdeal.absNorm J : ℝ) * (1 * ENNReal.ofReal √|(discr F : ℝ)|) *
          2 ^ finrank ℚ F := by
        rw [← hsq]
        gcongr
        · simp
        · exact pow_le_one₀ bot_le (ENNReal.inv_le_one.2 one_le_two)
    _ = ENNReal.ofReal ((FractionalIdeal.absNorm J : ℝ) * 2 ^ finrank ℚ F * √|(discr F : ℝ)|) := by
        rw [one_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hN,
          ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
        ring
    _ < ENNReal.ofReal (∏ w : InfinitePlace F, (f w : ℝ) ^ w.mult) :=
        (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity) h)).2 h
    _ ≤ _ := by
        simp_rw [← NNReal.coe_pow, ← NNReal.coe_prod, ENNReal.ofReal_coe_nnreal]
        exact le_mul_of_one_le_left bot_le
          (by exact_mod_cast mixedEmbedding.one_le_convexBodyLTFactor F)

private theorem jNeIsIntegral (S : Finset (HeightOneSpectrum (𝓞 F))) {r : ℕ}
    (hr : 1 ≤ r) {z : F} (hz : z ≠ 0) (hpowImpl : ValuationCondition_10 S r z) :
    ∃ J : FractionalIdeal (𝓞 F)⁰ F, J ≠ 0 ∧ (∀ a ∈ J, IsIntegral ℤ (z * a ^ r)) ∧
      (FractionalIdeal.absNorm J : ℝ) ^ r * |(Algebra.norm ℚ z : ℝ)| ≤
        ∏ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ) ^ (r - 1) := by
  classical
  have hspanImpl {u : F} (hu : u ≠ 0) : FractionalIdeal.spanSingleton (𝓞 F)⁰ u ≠ 0 := by
    rw [ne_eq, FractionalIdeal.spanSingleton_eq_zero_iff]
    exact hu
  set Z := FractionalIdeal.spanSingleton (𝓞 F)⁰ z with spaceInProof_38
  set c : HeightOneSpectrum (𝓞 F) → ℤ := fun v ↦ FractionalIdeal.count F v Z with hc
  have hdvd (v : HeightOneSpectrum (𝓞 F)) (hvImpl : v ∉ S) : (r : ℤ) ∣ c v := by
    obtain ⟨w, hw0, hw⟩ := hpowImpl v hvImpl
    have hu : z / w ^ r ≠ 0 := div_ne_zero hz (pow_ne_zero _ hw0)
    have hsplit : Z = FractionalIdeal.spanSingleton (𝓞 F)⁰ (z / w ^ r) *
        FractionalIdeal.spanSingleton (𝓞 F)⁰ w ^ r := by
      rw [FractionalIdeal.spanSingleton_pow, FractionalIdeal.spanSingleton_mul_spanSingleton,
        div_mul_cancel₀ _ (pow_ne_zero _ hw0)]
    refine ⟨FractionalIdeal.count F v (FractionalIdeal.spanSingleton (𝓞 F)⁰ w), ?_⟩
    rw [hc]
    dsimp only
    rw [hsplit, FractionalIdeal.count_mul F v (hspanImpl hu) (pow_ne_zero _ (hspanImpl hw0)),
      FractionalIdeal.count_pow, fractionalIdealEqZero v hu hw, zero_add]
  have hfin : {v | c v ≠ 0}.Finite := Filter.eventually_cofinite.1 (FractionalIdeal.finite_factors Z)
  set T := hfin.toFinset with hT
  have hv0Impl (v : HeightOneSpectrum (𝓞 F)) : (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.2 v.ne_bot
  have hZT : Z = ∏ v ∈ T, (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ c v := by
    have hfac := FractionalIdeal.finprod_heightOneSpectrum_factorization' F (hspanImpl hz)
    rw [← spaceInProof_38] at hfac
    conv_lhs => rw [← hfac]
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hvImpl
    rw [Function.mem_mulSupport] at hvImpl
    simp only [hT, Finset.mem_coe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    intro h0
    exact hvImpl (by rw [hc] at h0; dsimp only at h0; rw [h0, zpow_zero])
  set J := ∏ v ∈ T, (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ (-(c v / r)) with hJdef
  have hJImpl : J ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ ↦ zpow_ne_zero _ (hv0Impl v)
  have hK : Z * J ^ r = ∏ v ∈ T, (v.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ (c v % r).toNat := by
    rw [hZT, hJdef, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (hv0Impl v), ← zpow_natCast,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    congr 1
    rw [Int.emod_def]
    ring
  refine ⟨J, hJImpl, fun a ha ↦ ?_, ?_⟩
  · have hSubgroupIdentity_5 : a ^ r ∈ J ^ r := by
      rw [← FractionalIdeal.mem_coe, FractionalIdeal.coe_pow]
      exact Submodule.pow_mem_pow _ ha r
    have hmem : z * a ^ r ∈ Z * J ^ r :=
      FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ z) hSubgroupIdentity_5
    have hle : Z * J ^ r ≤ 1 := by
      rw [hK]
      simp only [← FractionalIdeal.coeIdeal_pow]
      calc ∏ v ∈ T, ((v.asIdeal ^ (c v % r).toNat : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F)
          = FractionalIdeal.coeIdealHom (𝓞 F)⁰ F (∏ v ∈ T, v.asIdeal ^ (c v % r).toNat) :=
            by rw [map_prod]; rfl
        _ ≤ 1 := FractionalIdeal.coeIdeal_le_one
    obtain ⟨x, hx⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).1 (hle hmem)
    rw [← hx]
    exact RingOfIntegers.isIntegral_coe x
  · have h1 := congrArg (fun I ↦ (FractionalIdeal.absNorm I : ℝ)) hK
    simp only [map_mul, map_pow, map_prod, FractionalIdeal.coeIdeal_absNorm, spaceInProof_38,
      FractionalIdeal.absNorm_span_singleton, Rat.cast_mul, Rat.cast_pow, Rat.cast_prod,
      Rat.cast_abs, Rat.cast_natCast] at h1
    set g : HeightOneSpectrum (𝓞 F) → ℝ := fun v ↦
      (Ideal.absNorm v.asIdeal : ℝ) ^ (c v % r).toNat with hg
    have hg1 (v : HeightOneSpectrum (𝓞 F)) (hvImpl : v ∉ T ∨ v ∉ S) : g v = 1 := by
      have h0 : c v % r = 0 := by
        rcases hvImpl with hvImpl | hvImpl
        · simp only [hT, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hvImpl
          rw [hvImpl, Int.zero_emod]
        · exact Int.emod_eq_zero_of_dvd (hdvd v hvImpl)
      rw [hg]
      dsimp only
      rw [h0, Int.toNat_zero, pow_zero]
    have hTS : ∏ v ∈ T, g v = ∏ v ∈ S, g v := by
      rw [Finset.prod_subset Finset.subset_union_left fun v _ hvImpl ↦ hg1 v (Or.inl hvImpl),
        ← Finset.prod_subset Finset.subset_union_right fun v _ hvImpl ↦ hg1 v (Or.inr hvImpl)]
    rw [mul_comm, h1, hTS]
    refine Finset.prod_le_prod₀ (fun v _ ↦ by positivity) fun v _ ↦ ?_
    have hN : (1 : ℝ) ≤ Ideal.absNorm v.asIdeal := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h ↦ v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
    refine pow_le_pow_right₀ hN ?_
    have := Int.emod_lt_of_pos (c v) (by omega : (0 : ℤ) < r)
    omega

theorem hnormFinrank : NumberFieldHeightOneSpectrum_99 := by
  intro F _ _ S r z hr hz hpowImpl
  obtain ⟨J, hJImpl, hint, hnorm⟩ := jNeIsIntegral S hr hz hpowImpl
  set n := finrank ℚ F with hn
  have hd1Impl : (1 : ℝ) ≤ n := by exact_mod_cast finrank_pos
  set s : ℝ := (r : ℝ) with hsdef
  have hs : (1 : ℝ) ≤ s := by rw [hsdef]; exact_mod_cast hr
  set D : ℝ := |(discr F : ℝ)| with denInProof_12
  have hD : 1 ≤ D := by
    rw [denInProof_12, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have aevalInProof_81 (v : HeightOneSpectrum (𝓞 F)) : (1 : ℝ) ≤ Ideal.absNorm v.asIdeal := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h ↦ v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  set B := ∏ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ) ^ (r - 1) with hBdefImpl
  set L := Real.log B with hLdef
  have hLEqLog : L = (s - 1) * ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [hLdef, hBdefImpl, Real.log_prod fun v _ ↦ (pow_pos (by linarith [aevalInProof_81 v]) _).ne']
    simp_rw [Real.log_pow]
    rw [← Finset.mul_sum, Nat.cast_sub hr, Nat.cast_one]
  have hL0Impl : 0 ≤ L := by
    rw [hLEqLog]
    exact mul_nonneg (by linarith) (Finset.sum_nonneg fun v _ ↦ Real.log_nonneg (aevalInProof_81 v))
  set P := |(Algebra.norm ℚ z : ℝ)| with hPdef
  have hP : 0 < P := abs_pos.2 (by exact_mod_cast (Algebra.norm_ne_zero_iff.2 hz))
  set A := (FractionalIdeal.absNorm J : ℝ) with hAEqAdd
  have hA : 0 < A := by
    rw [hAEqAdd, Rat.cast_pos]
    exact lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg J)
      (Ne.symm fun h ↦ hJImpl (FractionalIdeal.absNorm_eq_zero_iff.1 h))
  set E := Real.log 2 + (Real.log 2 + Real.log √D + L / s) / n with hBallIdentity_2
  set t := Real.exp E with htdef
  set f : InfinitePlace F → ℝ≥0 := fun w ↦ ⟨t * Real.exp (-Real.log (w z) / s), by positivity⟩
    with hfdefImpl
  have hwz (w : InfinitePlace F) : 0 < w z := w.pos_iff.2 hz
  have hLogLeS : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w z) = Real.log P := by
    rw [hPdef, ← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm,
      Real.log_prod fun w _ ↦ (pow_pos (hwz w) _).ne']
    exact Finset.sum_congr rfl fun w _ ↦ (Real.log_pow _ _).symm
  have hm : ∑ w : InfinitePlace F, (w.mult : ℝ) = n := by exact_mod_cast InfinitePlace.sum_mult_eq
  have hprodImpl : ∏ w : InfinitePlace F, (f w : ℝ) ^ w.mult = Real.exp (n * E - Real.log P / s) := by
    calc ∏ w : InfinitePlace F, (f w : ℝ) ^ w.mult
        = ∏ w : InfinitePlace F, Real.exp ((w.mult : ℝ) * (E + -Real.log (w z) / s)) :=
          Finset.prod_congr rfl fun w _ ↦ by
            show (t * Real.exp (-Real.log (w z) / s)) ^ w.mult = _
            rw [htdef, ← Real.exp_add, ← Real.exp_nat_mul]
      _ = Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * (E + -Real.log (w z) / s)) :=
          (Real.exp_sum _ _).symm
      _ = _ := by
          congr 1
          rw [show ∑ w : InfinitePlace F, (w.mult : ℝ) * (E + -Real.log (w z) / s) =
              (∑ w : InfinitePlace F, (w.mult : ℝ)) * E -
                (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w z)) / s by
            rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun w _ ↦ by ring, hm, hLogLeS]
  have matrixCondition_94 : A * 2 ^ n * √D < ∏ w : InfinitePlace F, (f w : ℝ) ^ w.mult := by
    have hl : A * 2 ^ n * √D = Real.exp (Real.log A + n * Real.log 2 + Real.log √D) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hA, Real.exp_log (by positivity),
        Real.exp_nat_mul, Real.exp_log two_pos]
    have hkeyImpl : s * Real.log A + Real.log P ≤ L := by
      have := Real.log_le_log (by positivity) hnorm
      rwa [Real.log_mul (pow_pos hA r).ne' hP.ne', Real.log_pow] at this
    have hLogLeAdd_3 : Real.log A ≤ (L - Real.log P) / s := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hNLtE : n * E = n * Real.log 2 + (Real.log 2 + Real.log √D + L / s) := by
      rw [hBallIdentity_2]
      field_simp
    have h2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [hprodImpl, hl, Real.exp_lt_exp, hNLtE, sub_div] at *
    linarith
  obtain ⟨a, haJ, ha0, haw⟩ := aNeInfinitePlace_3 J hJImpl f matrixCondition_94
  refine ⟨z * a ^ r, a⁻¹, inv_ne_zero ha0, ?_, hint a haJ, ?_⟩
  · rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ ha0, one_pow, mul_one]
  have hw (w : InfinitePlace F) : w (z * a ^ r) ≤ t ^ r := by
    have h1 : (w a) ^ r ≤ (t * Real.exp (-Real.log (w z) / s)) ^ r :=
      pow_le_pow_left₀ (apply_nonneg w a) (haw w).le r
    have h2 : (t * Real.exp (-Real.log (w z) / s)) ^ r = t ^ r * (w z)⁻¹ := by
      rw [mul_pow, ← Real.exp_nat_mul (-Real.log (w z) / s) r, ← hsdef,
        show s * (-Real.log (w z) / s) = -Real.log (w z) by field_simp,
        Real.exp_neg, Real.exp_log (hwz w)]
    rw [map_mul, map_pow]
    calc w z * w a ^ r ≤ w z * (t ^ r * (w z)⁻¹) := by
          rw [← h2]
          exact mul_le_mul_of_nonneg_left h1 (hwz w).le
      _ = t ^ r := by rw [mul_left_comm, mul_inv_cancel₀ (hwz w).ne', mul_one]
  have hE0 : 0 ≤ E := by
    have := Real.log_nonneg (Real.one_le_sqrt.2 hD)
    have := Real.log_pos one_lt_two
    rw [hBallIdentity_2]
    have : 0 ≤ (Real.log 2 + Real.log √D + L / s) / n := by positivity
    linarith
  calc ht (z * a ^ r) ≤ Real.log (t ^ r) :=
        logBound_574 (hint a haJ) (one_le_pow₀ (Real.one_le_exp hE0)) hw
    _ = s * E := by rw [Real.log_pow, htdef, Real.log_exp]
    _ ≤ ((r : ℝ) - 1) * logIdeal_2 S + 2 * r * (1 + Real.log |(discr F : ℝ)|) := by
        have insertInProof_7 : s * E = s * Real.log 2 + s * (Real.log 2 + Real.log D / 2) / n +
            (s - 1) * ((∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ)) / n) := by
          rw [hBallIdentity_2, Real.log_sqrt (by linarith), hLEqLog]
          field_simp
          ring
        have h2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos two_pos
          linarith
        have hOneLeLogDiscr : 0 ≤ Real.log D := Real.log_nonneg hD
        have hdivImpl : s * (Real.log 2 + Real.log D / 2) / n ≤ s * (Real.log 2 + Real.log D / 2) :=
          div_le_self (by positivity) hd1Impl
        rw [insertInProof_7, logIdeal_2, ← hsdef, ← denInProof_12]
        nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ s),
          mul_nonneg (by linarith : (0 : ℝ) ≤ s) hOneLeLogDiscr]

end Corollaries
