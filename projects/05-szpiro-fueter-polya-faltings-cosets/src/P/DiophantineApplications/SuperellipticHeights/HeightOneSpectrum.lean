module
public import P.DiophantineApplications.SuperellipticHeights.Superelliptic

@[expose] public section

namespace Corollaries

open NumberField IsDedekindDomain AbcStatement

variable {F : Type} [Field F] [NumberField F]

private lemma finrankStrictBound_3 : (0 : ℝ) < Module.finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

theorem valueNonneg_2 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

@[simp] theorem valueEqZero_19 : ht (0 : F) = 0 := by
  simp [ht]

@[simp] theorem singleIdentity_7 : ht (1 : F) = 0 := by
  simp [ht]

@[simp] theorem unfoldLogHeightEq (x : F) : ht x⁻¹ = ht x := by
  rw [ht, ht, Height.logHeight₁_inv]

@[simp] theorem unfoldLogHeightEq_2 (x : F) : ht (-x) = ht x := by
  rw [ht, ht, Height.logHeight₁_neg]

theorem powEqMul_3 (x : F) (n : ℕ) : ht (x ^ n) = n * ht x := by
  rw [ht, ht, Height.logHeight₁_pow, mul_div_assoc]

theorem mulLeAdd_2 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (Nat.cast_nonneg _)

theorem logBound_11 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv, ← unfoldLogHeightEq y]
  exact mulLeAdd_2 x y⁻¹

theorem addLeLog_2 (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hd := finrankStrictBound_3 (F := F)
  have h := Height.logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at h
  rw [ht, ht, ht, div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne',
    div_mul_cancel₀ _ hd.ne']
  linarith

theorem subLeLog (x y : F) : ht (x - y) ≤ ht x + ht y + Real.log 2 := by
  rw [sub_eq_add_neg, ← unfoldLogHeightEq_2 y]
  exact addLeLog_2 x (-y)

private lemma oneBound_52 (w : FinitePlace F) (n : ℤ) : w (n : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding]
  exact NumberField.HeightOneSpectrum.adicAbv_intCast_le_one F _ n

theorem natAbsBound (n : ℤ) : ht (n : F) = Real.log (max |(n : ℝ)| 1) := by
  have hfin (w : FinitePlace F) : Real.posLog (w (n : F)) = 0 := by
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg w _)]
    exact oneBound_52 w n
  have hsum : (∑ v : InfinitePlace F, (v.mult : ℝ)) = Module.finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  rw [ht, NumberField.logHeight₁_eq]
  simp only [hfin, finsum_zero, add_zero, InfinitePlace.map_intCast, Int.norm_eq_abs,
    Real.posLog_abs]
  rw [← Finset.sum_mul, hsum, mul_div_cancel_left₀ _ finrankStrictBound_3.ne', ← Real.posLog_abs,
    Real.posLog_eq_log_max_one (abs_nonneg _), max_comm]

theorem logIdealNonneg (S : Finset (HeightOneSpectrum (𝓞 F))) : 0 ≤ logIdeal_2 S :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem logIdealBound_11 {S T : Finset (HeightOneSpectrum (𝓞 F))} (h : S ⊆ T) :
    logIdeal_2 S ≤ logIdeal_2 T :=
  div_le_div_of_nonneg_right
    (Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ ↦ Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)

open Classical in
theorem logIdealBound (S T : Finset (HeightOneSpectrum (𝓞 F))) :
    logIdeal_2 (S ∪ T) ≤ logIdeal_2 S + logIdeal_2 T := by
  rw [logIdeal_2, logIdeal_2, logIdeal_2, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Real.log_natCast_nonneg _)

open Classical in
noncomputable def heightOneSpectrum (x : F) : Finset (HeightOneSpectrum (𝓞 F)) :=
  if h : {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite then h.toFinset else ∅

private lemma finitePlaceEqWithZeroMulInt (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    FinitePlace.mk v x = (WithZeroMulInt.toNNReal
      (NumberField.HeightOneSpectrum.absNorm_ne_zero v) (v.valuation F x) : ℝ) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']

private lemma finitePlaceIffValuation_3 (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    FinitePlace.mk v x = 1 ↔ v.valuation F x = 1 := by
  rw [finitePlaceEqWithZeroMulInt, NNReal.coe_eq_one, WithZeroMulInt.toNNReal_eq_one_iff _ _
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v).ne']

private lemma injectiveFinitePlace_2 :
    Function.Injective (FinitePlace.mk : HeightOneSpectrum (𝓞 F) → FinitePlace F) :=
  fun _ _ h ↦ FinitePlace.mk_eq_iff.mp h

private lemma heightOneSpectrumDistinct_10 {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | FinitePlace.mk v x ≠ 1}.Finite :=
  Set.Finite.preimage (f := FinitePlace.mk) injectiveFinitePlace_2.injOn (FinitePlace.hasFiniteMulSupport hx)

private lemma heightOneSpectrumDistinct_3 {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  simpa only [ne_eq, finitePlaceIffValuation_3] using heightOneSpectrumDistinct_10 hx

theorem valuationIff_6 {x : F} (hx : x ≠ 0) {v : HeightOneSpectrum (𝓞 F)} :
    v ∈ heightOneSpectrum x ↔ v.valuation F x ≠ 1 := by
  simp only [heightOneSpectrum, heightOneSpectrumDistinct_3 hx, ↓reduceDIte,
    Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

private lemma oneStrictBound_118 (p : ℕ) (hp : 2 ≤ p) :
    ∃ w : FinitePlace F, w (p : F) < 1 := by
  by_contra! h
  have h1 (w : FinitePlace F) : w (p : F) = 1 :=
    le_antisymm (by simpa using oneBound_52 w p) (h w)
  have hprodImpl := prod_abs_eq_one (K := F) (x := (p : F)) (by exact_mod_cast (by omega : p ≠ 0))
  rw [finprod_eq_one_of_forall_eq_one h1, mul_one] at hprodImpl
  simp only [InfinitePlace.map_natCast, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    at hprodImpl
  have : (1 : ℝ) < (p : ℝ) ^ Module.finrank ℚ F :=
    one_lt_pow₀ (by exact_mod_cast hp) Module.finrank_pos.ne'
  linarith

private lemma infiniteHeightOneSpectrum : Infinite (HeightOneSpectrum (𝓞 F)) := by
  choose w hw using fun p : Nat.Primes ↦ oneStrictBound_118 (F := F) p p.2.two_le
  refine Infinite.of_injective (fun p ↦ (w p).maximalIdeal) fun p q hpq ↦ ?_
  have hw' : w p = w q := FinitePlace.maximalIdeal_injective hpq
  by_contra hNeInProof
  obtain ⟨a, b, hab⟩ : IsCoprime (p : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes p.2 q.2).mpr fun h ↦ hNeInProof (Subtype.ext h))
  have h1 : ((a * p + b * q : ℤ) : F) = 1 := by rw [hab, Int.cast_one]
  have key : w p ((a * p + b * q : ℤ) : F) < 1 := by
    push_cast
    refine lt_of_le_of_lt (FinitePlace.add_le _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact (mul_le_of_le_one_left (apply_nonneg _ _) (oneBound_52 _ a)).trans_lt
        (hw p)
    · rw [map_mul, hw']
      exact (mul_le_of_le_one_left (apply_nonneg _ _) (oneBound_52 _ b)).trans_lt
        (hw q)
  rw [h1, map_one] at key
  exact lt_irrefl _ key

private lemma emptyIdentity_9 : heightOneSpectrum (0 : F) = ∅ := by
  have := infiniteHeightOneSpectrum (F := F)
  have hinf : ¬ {v : HeightOneSpectrum (𝓞 F) | v.valuation F 0 ≠ 1}.Finite := by
    simpa using Set.infinite_univ (α := HeightOneSpectrum (𝓞 F))
  simp only [heightOneSpectrum, hinf, ↓reduceDIte]

private lemma aLeWithZero {a : WithZero (Multiplicative ℤ)} (h0 : a ≠ 0)
    (h : a < 1) : a ≤ WithZero.exp (-1) := by
  rw [← WithZero.exp_log h0] at h ⊢
  rw [WithZero.exp_lt_one_iff] at h
  rw [WithZero.exp_le_exp]
  omega

private lemma withZeroMulIntEqPow {e : NNReal} (he : e ≠ 0) (k : ℤ) :
    WithZeroMulInt.toNNReal he (WithZero.exp k) = e ^ k := by
  rw [WithZeroMulInt.toNNReal_neg_apply he WithZero.exp_ne_zero]
  rfl

private lemma logLePosLog_7 {x : F} (hx : x ≠ 0) (v : HeightOneSpectrum (𝓞 F)) (m : ℕ)
    (hvImpl : v.valuation F x ≤ WithZero.exp (-(m : ℤ))) :
    m * Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ Real.posLog (FinitePlace.mk v x⁻¹) := by
  have hN : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have ha : 0 < FinitePlace.mk v x := FinitePlace.pos_iff.mpr hx
  have hle : FinitePlace.mk v x ≤ ((Ideal.absNorm v.asIdeal : ℝ) ^ m)⁻¹ := by
    rw [finitePlaceEqWithZeroMulInt]
    have := (WithZeroMulInt.toNNReal_strictMono
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).monotone hvImpl
    rw [withZeroMulIntEqPow] at this
    have := NNReal.coe_le_coe.mpr this
    simpa [zpow_neg, zpow_natCast] using this
  have hMatrixBound_9 : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) ^ m := by positivity
  have hgeImpl : (Ideal.absNorm v.asIdeal : ℝ) ^ m ≤ (FinitePlace.mk v x)⁻¹ :=
    (le_inv_comm₀ ha hMatrixBound_9).mp hle
  rw [map_inv₀, ← Real.log_pow]
  exact (Real.log_le_log hMatrixBound_9 hgeImpl).trans (le_max_right _ _)

private lemma posLogLeHeight (y : F) (hy : y ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ T, Real.posLog (FinitePlace.mk v y) ≤ Height.logHeight₁ y := by
  classical
  have hfin := heightOneSpectrumDistinct_10 hy
  have hsupp : Function.support (fun v : HeightOneSpectrum (𝓞 F) ↦ Real.posLog (FinitePlace.mk v y))
      ⊆ ↑(T ∪ hfin.toFinset) := by
    intro v hvImpl
    simp only [Finset.coe_union, Set.Finite.coe_toFinset]
    right
    intro h1
    exact hvImpl (by simp only [h1, Real.posLog_one])
  have hfsImpl : ∑ᶠ w : FinitePlace F, Real.posLog (w y) =
      ∑ v ∈ T ∪ hfin.toFinset, Real.posLog (FinitePlace.mk v y) := by
    rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    exact finsum_eq_sum_of_support_subset _ hsupp
  rw [NumberField.logHeight₁_eq]
  calc ∑ v ∈ T, Real.posLog (FinitePlace.mk v y)
      ≤ ∑ v ∈ T ∪ hfin.toFinset, Real.posLog (FinitePlace.mk v y) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          fun _ _ _ ↦ Real.posLog_nonneg
    _ = ∑ᶠ w : FinitePlace F, Real.posLog (w y) := hfsImpl.symm
    _ ≤ _ := le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)

theorem logIdealBound_3 {x : F} (hx : x ≠ 0) (T : Finset (HeightOneSpectrum (𝓞 F))) (m : ℕ)
    (hT : ∀ v ∈ T, v.valuation F x ≤ WithZero.exp (-(m : ℤ))) : m * logIdeal_2 T ≤ ht x := by
  rw [logIdeal_2, ht, ← Height.logHeight₁_inv, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum fun v hvImpl ↦ logLePosLog_7 hx v m (hT v hvImpl)).trans
    (posLogLeHeight x⁻¹ (inv_ne_zero hx) T)

theorem logIdealLeMul (x : F) : logIdeal_2 (heightOneSpectrum x) ≤ 2 * ht x := by
  classical
  rcases eq_or_ne x 0 with rfl | hx
  · simp [emptyIdentity_9, logIdeal_2]
  set Z := (heightOneSpectrum x).filter (fun v ↦ v.valuation F x < 1)
  set P := (heightOneSpectrum x).filter (fun v ↦ ¬ v.valuation F x < 1)
  have hZImpl : (1 : ℕ) * logIdeal_2 Z ≤ ht x := by
    refine logIdealBound_3 hx Z 1 fun v hvImpl ↦ ?_
    exact aLeWithZero (by simpa using hx) (Finset.mem_filter.mp hvImpl).2
  have hP : (1 : ℕ) * logIdeal_2 P ≤ ht x⁻¹ := by
    refine logIdealBound_3 (inv_ne_zero hx) P 1 fun v hvImpl ↦ ?_
    obtain ⟨hs, hlt⟩ := Finset.mem_filter.mp hvImpl
    have hNeInProof := (valuationIff_6 hx).mp hs
    have hgt : 1 < v.valuation F x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hNeInProof)
    refine aLeWithZero (by simpa using hx) ?_
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hgt
  rw [unfoldLogHeightEq] at hP
  have hu := logIdealBound Z P
  rw [Finset.filter_union_filter_not_eq] at hu
  push_cast at hZImpl hP
  linarith

theorem ValuationCondition_5.placeSucc {S : Finset (HeightOneSpectrum (𝓞 F))} {y : F} {n : ℕ} (hn : 0 < n)
    (h : ValuationCondition_5 S (y ^ n)) : ValuationCondition_5 S y := by
  intro v hvImpl
  have := h v hvImpl
  rw [map_pow] at this
  exact (pow_le_one_iff hn.ne').mp this

end Corollaries
