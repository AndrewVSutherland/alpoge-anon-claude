module
public import P.DiophantineApplications.RationalDistanceSets.CorollariesCondition

@[expose] public section

noncomputable section

namespace Corollaries.IsSquareCosphericalTheory.MulIndicatorMulIndicatorOfMemTheory

open NumberField Height IsDedekindDomain Real Corollaries.CharZeroTrdegCondition

variable {K : Type} [Field K] [NumberField K]

lemma kNeAdd {M : ℕ} [NeZero M] (hM : 3 ≤ M) (k : Fin M) :
    k ≠ k + 1 ∧ k ≠ k + 2 ∧ k + 1 ≠ k + 2 := by
  have h1 : ((1 : Fin M) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (show 1 < M by omega)]
  have h2 : ((2 : Fin M) : ℕ) = 2 := by simp [Nat.mod_eq_of_lt (show 2 < M by omega)]
  have hk := k.isLt
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
  · have := congrArg Fin.val h
    simp only [Fin.val_add_eq_ite, h1, h2] at this
    split_ifs at this <;> omega

private lemma idealStrictBound_3 (Q : HeightOneSpectrum (𝓞 K)) :
    (1 : ℝ) < Ideal.absNorm Q.asIdeal := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm Q

private lemma finitePlaceEqIdeal_6 (Q : HeightOneSpectrum (𝓞 K)) {y : K} (hy : y ≠ 0) :
    FinitePlace.mk Q y = (Ideal.absNorm Q.asIdeal : ℝ) ^ WithZero.log (Q.valuation K y) := by
  have h0 : Q.valuation K y ≠ 0 := by simpa using hy
  have hn : Q.valuation K y = WithZero.exp (WithZero.log (Q.valuation K y)) :=
    (WithZero.exp_log h0).symm
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', hn,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, WithZero.log_exp]
  simp [WithZero.exp]

private lemma finitePlaceEqOne_3 (Q : HeightOneSpectrum (𝓞 K)) {y : K}
    (hy : Q.valuation K y = 1) : FinitePlace.mk Q y = 1 := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', hy, map_one, NNReal.coe_one]

private lemma finitePlaceNeOne (Q : HeightOneSpectrum (𝓞 K)) {y : K} (hy : y ≠ 0)
    (h : Q.valuation K y ≠ 1) : FinitePlace.mk Q y ≠ 1 := by
  rw [finitePlaceEqIdeal_6 Q hy]
  intro h1
  rw [zpow_eq_one_iff_right₀ (by positivity) (idealStrictBound_3 Q).ne'] at h1
  apply h
  rw [← WithZero.exp_log (by simpa using hy : Q.valuation K y ≠ 0), h1, WithZero.exp_zero]

omit [NumberField K] in
lemma subEqMul_5 {x a b : K} (ha : x ≠ a) (hb : x ≠ b) :
    (x - a)⁻¹ - (x - b)⁻¹ = (a - b) * (x - a)⁻¹ * (x - b)⁻¹ := by
  have ha' : x - a ≠ 0 := sub_ne_zero.mpr ha
  have hb' : x - b ≠ 0 := sub_ne_zero.mpr hb
  field_simp
  ring

lemma finitePlaceHasFiniteMulSupport {ι : Type} [Finite ι] {y : ι → K}
    (hy : y ≠ 0) : (fun v : FinitePlace K ↦ ⨆ i, v (y i)).HasFiniteMulSupport := by
  obtain ⟨i, hi⟩ : ∃ j, y j ≠ 0 := Function.ne_iff.mp hy
  have : Nonempty {j // y j ≠ 0} := ⟨⟨i, hi⟩⟩
  have : Nonempty ι := ⟨i⟩
  have H : (fun v : FinitePlace K ↦ ⨆ j : {j // y j ≠ 0}, v (y j)).HasFiniteMulSupport :=
    Function.HasFiniteMulSupport.iSup fun j ↦ FinitePlace.hasFiniteMulSupport j.2
  convert H using 2 with v
  refine le_antisymm (ciSup_le fun j ↦ ?_) (ciSup_le fun j ↦ Finite.le_ciSup_of_le j.1 le_rfl)
  rcases eq_or_ne (y j) 0 with h | h
  · rw [h, map_zero]
    exact le_trans (apply_nonneg v (y i))
      (Finite.le_ciSup_of_le (⟨i, hi⟩ : {j // y j ≠ 0}) le_rfl)
  · exact Finite.le_ciSup_of_le (⟨j, h⟩ : {j // y j ≠ 0}) le_rfl

def encardInProof_4 {M : ℕ} [NeZero M] (e : Fin M → K) (x : K) (k : Fin M) : Fin 2 → K :=
  ![encardInProof_2 e x k - encardInProof_2 e x (k + 2), encardInProof_2 e x k - encardInProof_2 e x (k + 1)]

def ValuationConditionValuationCondition_11 {M : ℕ} (e e' : Fin M → K) (x : K) (Q : HeightOneSpectrum (𝓞 K)) :
    Prop :=
  ValuationCondition_4 e Q ∧ ValuationCondition_4 e' Q ∧ (1 < Q.valuation K x ∨ ∃ a, Q.valuation K (x - e a) < 1)

def ValuationConditionValuationCondition_12 {M : ℕ} (e e' : Fin M → K) (x : K) (Q : HeightOneSpectrum (𝓞 K)) :
    Prop :=
  ValuationCondition_4 e Q ∧ ValuationCondition_4 e' Q ∧ ∃ a, Q.valuation K (x - e a) = WithZero.exp (-1 : ℤ)

def charZeroAlgebraicClosure (p : HeightOneSpectrum (𝓞 K) → Prop) (Q : HeightOneSpectrum (𝓞 K)) : ℝ :=
  {Q | p Q}.mulIndicator (fun Q ↦ (Ideal.absNorm Q.asIdeal : ℝ)) Q

private lemma idealIdentity_69 {p : HeightOneSpectrum (𝓞 K) → Prop} {Q : HeightOneSpectrum (𝓞 K)}
    (h : p Q) : charZeroAlgebraicClosure p Q = Ideal.absNorm Q.asIdeal :=
  Set.mulIndicator_of_mem (s := {Q | p Q}) h _

private lemma oneIdentity_297 {p : HeightOneSpectrum (𝓞 K) → Prop}
    {Q : HeightOneSpectrum (𝓞 K)} (h : ¬ p Q) : charZeroAlgebraicClosure p Q = 1 :=
  Set.mulIndicator_of_notMem (s := {Q | p Q}) h _

lemma oneBound_160 (p : HeightOneSpectrum (𝓞 K) → Prop)
    (Q : HeightOneSpectrum (𝓞 K)) : 1 ≤ charZeroAlgebraicClosure p Q := by
  by_cases h : p Q
  · rw [idealIdentity_69 h]
    exact (idealStrictBound_3 Q).le
  · rw [oneIdentity_297 h]

lemma heightOneSpectrumEqLog_2 (p : HeightOneSpectrum (𝓞 K) → Prop) :
    (∑ᶠ (Q : HeightOneSpectrum (𝓞 K)) (_ : p Q), log (Ideal.absNorm Q.asIdeal)) =
      log (∏ᶠ v : FinitePlace K, charZeroAlgebraicClosure p (FinitePlace.maximalIdeal v)) := by
  classical
  rw [log_finprod fun v ↦ zero_lt_one.trans_le (oneBound_160 p _),
    ← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  refine finsum_congr fun Q ↦ ?_
  rw [finsum_eq_if]
  have hQ : FinitePlace.maximalIdeal (FinitePlace.equivHeightOneSpectrum.symm Q) = Q :=
    FinitePlace.maximalIdeal_mk Q
  rw [hQ]
  by_cases h : p Q
  · simp only [h, ↓reduceIte, idealIdentity_69 h]
  · simp only [h, ↓reduceIte, oneIdentity_297 h, log_one]

lemma finitePlaceMaximalIdeal_3 {M : ℕ} {e : Fin M → K} {x : K}
    (hx : ∀ a, x ≠ e a) (p : HeightOneSpectrum (𝓞 K) → Prop)
    (hp : ∀ Q, p Q → ∃ a, Q.valuation K (x - e a) ≠ 1) :
    (fun v : FinitePlace K ↦ charZeroAlgebraicClosure p (FinitePlace.maximalIdeal v)).HasFiniteMulSupport := by
  refine (Set.finite_iUnion fun a ↦
    FinitePlace.hasFiniteMulSupport (sub_ne_zero.mpr (hx a))).subset fun v hvImpl ↦ ?_
  have h : p (FinitePlace.maximalIdeal v) := by
    by_contra h
    exact hvImpl (oneIdentity_297 h)
  obtain ⟨a, ha⟩ := hp _ h
  have hNeInProof := finitePlaceNeOne _ (sub_ne_zero.mpr (hx a)) ha
  rw [FinitePlace.mk_maximalIdeal] at hNeInProof
  exact Set.mem_iUnion.mpr ⟨a, hNeInProof⟩

omit [NumberField K] in
lemma mulBoundInProof_242 {M : ℕ} [NeZero M] (e : Fin M → K) (x : K)
    (v : InfinitePlace K) (k : Fin M) :
    ⨆ j, v (encardInProof_4 e x k j) ≤ 2 * ⨆ a, v (encardInProof_2 e x a) := by
  have hsub : ∀ a b, v (encardInProof_2 e x a - encardInProof_2 e x b) ≤
      2 * ⨆ a, v (encardInProof_2 e x a) := by
    intro a b
    have h1 : v (encardInProof_2 e x a) ≤ ⨆ a, v (encardInProof_2 e x a) :=
      Finite.le_ciSup_of_le a le_rfl
    have h2 : v (encardInProof_2 e x b) ≤ ⨆ a, v (encardInProof_2 e x a) :=
      Finite.le_ciSup_of_le b le_rfl
    have h3 : v (encardInProof_2 e x a - encardInProof_2 e x b) ≤
        v (encardInProof_2 e x a) + v (encardInProof_2 e x b) := by
      rw [InfinitePlace.coe_apply, InfinitePlace.coe_apply, InfinitePlace.coe_apply]
      have h := v.1.sub_le (encardInProof_2 e x a) 0 (encardInProof_2 e x b)
      rwa [sub_zero, zero_sub, AbsoluteValue.map_neg] at h
    linarith
  refine ciSup_le fun j ↦ ?_
  fin_cases j
  · exact hsub _ _
  · exact hsub _ _

private lemma maxBound_90 {M : ℕ} [NeZero M] (e : Fin M → K) (x : K)
    (v : FinitePlace K) (k : Fin M) :
    ⨆ j, v (encardInProof_4 e x k j) ≤ max (v (encardInProof_2 e x k))
      (max (v (encardInProof_2 e x (k + 1))) (v (encardInProof_2 e x (k + 2)))) := by
  have hsub : ∀ y z : K, v (y - z) ≤ max (v y) (v z) := fun y z ↦ by
    rw [sub_eq_add_neg]
    simpa using v.add_le y (-z)
  refine ciSup_le fun j ↦ ?_
  fin_cases j
  · exact (hsub _ _).trans (max_le_max le_rfl (le_max_right _ _))
  · exact (hsub _ _).trans (max_le_max le_rfl (le_max_left _ _))


private lemma finitePlaceLeOne_3 {M : ℕ} {e : Fin M → K} {x : K} (hx : ∀ a, x ≠ e a)
    (Q : HeightOneSpectrum (𝓞 K)) (hgood : ValuationCondition_4 e Q) (valuationWithZero_4 : 1 < Q.valuation K x)
    (a : Fin M) : FinitePlace.mk Q (encardInProof_2 e x a) * Ideal.absNorm Q.asIdeal ≤ 1 := by
  have hvalImpl : Q.valuation K (x - e a) = Q.valuation K x :=
    Valuation.map_sub_eq_of_lt_left _ (by rw [(hgood a).1]; exact valuationWithZero_4)
  have hn : 0 < WithZero.log (Q.valuation K (x - e a)) := by
    rw [hvalImpl, WithZero.lt_log_iff_exp_lt (zero_lt_one.trans valuationWithZero_4).ne', WithZero.exp_zero]
    exact valuationWithZero_4
  have hN : (Ideal.absNorm Q.asIdeal : ℝ) ≠ 0 := (zero_lt_one.trans (idealStrictBound_3 Q)).ne'
  change FinitePlace.mk Q (x - e a)⁻¹ * _ ≤ 1
  rw [map_inv₀, finitePlaceEqIdeal_6 Q (sub_ne_zero.mpr (hx a)), ← zpow_neg, ← zpow_add_one₀ hN]
  exact zpow_le_one_of_nonpos₀ (idealStrictBound_3 Q).le (by omega)

private lemma finitePlaceIdentity_7 {M : ℕ} {e : Fin M → K} {x : K} (hx : ∀ a, x ≠ e a)
    (Q : HeightOneSpectrum (𝓞 K)) (hgood : ValuationCondition_4 e Q) {a c : Fin M} (hac : a ≠ c) :
    FinitePlace.mk Q (encardInProof_2 e x a - encardInProof_2 e x c) =
      FinitePlace.mk Q (encardInProof_2 e x a) * FinitePlace.mk Q (encardInProof_2 e x c) := by
  rw [show encardInProof_2 e x a - encardInProof_2 e x c =
      (e a - e c) * encardInProof_2 e x a * encardInProof_2 e x c from subEqMul_5 (hx a) (hx c),
    map_mul, map_mul, finitePlaceEqOne_3 Q ((hgood a).2 c hac), one_mul]

private lemma finitePlaceBound_6 {M : ℕ} [NeZero M] (hM : 3 ≤ M) {e : Fin M → K}
    {x : K} (hx : ∀ a, x ≠ e a) (Q : HeightOneSpectrum (𝓞 K)) (hgood : ValuationCondition_4 e Q)
    (valuationWithZero_4 : 1 < Q.valuation K x) (k : Fin M) :
    (⨆ j, FinitePlace.mk Q (encardInProof_4 e x k j)) * Ideal.absNorm Q.asIdeal ≤
      ⨆ a, FinitePlace.mk Q (encardInProof_2 e x a) := by
  have hbound : ∀ c, k ≠ c → FinitePlace.mk Q (encardInProof_2 e x k - encardInProof_2 e x c) *
      Ideal.absNorm Q.asIdeal ≤ ⨆ a, FinitePlace.mk Q (encardInProof_2 e x a) := by
    intro c hc
    rw [finitePlaceIdentity_7 hx Q hgood hc, mul_assoc]
    calc _ ≤ FinitePlace.mk Q (encardInProof_2 e x k) * 1 :=
          mul_le_mul_of_nonneg_left (finitePlaceLeOne_3 hx Q hgood valuationWithZero_4 c)
            (apply_nonneg _ _)
      _ ≤ _ := by rw [mul_one]; exact Finite.le_ciSup_of_le k le_rfl
  obtain ⟨hk1Impl, hk2Impl, -⟩ := kNeAdd hM k
  rw [Real.iSup_mul_of_nonneg (Nat.cast_nonneg _)]
  refine ciSup_le fun j ↦ ?_
  fin_cases j
  · exact hbound _ hk2Impl
  · exact hbound _ hk1Impl

private lemma finitePlaceBound_5 {M : ℕ} [NeZero M] {e : Fin M → K} {x : K}
    (hx : ∀ a, x ≠ e a) (Q : HeightOneSpectrum (𝓞 K)) (hgood : ValuationCondition_4 e Q) {i : Fin M}
    (hi : Q.valuation K (x - e i) < 1) :
    (∀ a, FinitePlace.mk Q (encardInProof_2 e x a) ≤ FinitePlace.mk Q (encardInProof_2 e x i)) ∧
      ∏ k, ⨆ j, FinitePlace.mk Q (encardInProof_4 e x k j) ≤
        FinitePlace.mk Q (encardInProof_2 e x i) ^ 3 := by
  classical
  set R := FinitePlace.mk Q (encardInProof_2 e x i)
  have honeImpl : ∀ a, a ≠ i → FinitePlace.mk Q (encardInProof_2 e x a) = 1 := by
    intro a ha
    have hvalImpl : Q.valuation K (x - e a) = 1 := by
      rw [show x - e a = (e i - e a) + (x - e i) by ring,
        Valuation.map_add_eq_of_lt_left _ (by rw [(hgood i).2 a (Ne.symm ha)]; exact hi),
        (hgood i).2 a (Ne.symm ha)]
    change FinitePlace.mk Q (x - e a)⁻¹ = 1
    rw [map_inv₀, finitePlaceEqOne_3 Q hvalImpl, inv_one]
  have hR : 1 ≤ R := by
    have hlt : FinitePlace.mk Q (x - e i) < 1 := by
      rw [finitePlaceEqIdeal_6 Q (sub_ne_zero.mpr (hx i))]
      refine zpow_lt_one_of_neg₀ (idealStrictBound_3 Q) ?_
      rw [WithZero.log_lt_iff_lt_exp (by simpa using sub_ne_zero.mpr (hx i)), WithZero.exp_zero]
      exact hi
    change 1 ≤ FinitePlace.mk Q (x - e i)⁻¹
    rw [map_inv₀]
    exact one_le_inv₀ (FinitePlace.pos_iff.mpr (sub_ne_zero.mpr (hx i))) |>.mpr hlt.le
  have hle : ∀ a, FinitePlace.mk Q (encardInProof_2 e x a) ≤ R := fun a ↦ by
    rcases eq_or_ne a i with rfl | ha
    · exact le_rfl
    · rw [honeImpl a ha]
      exact hR
  refine ⟨hle, ?_⟩
  set T : Finset (Fin M) := {i, i - 1, i - 2}
  calc ∏ k, ⨆ j, FinitePlace.mk Q (encardInProof_4 e x k j) ≤ ∏ k, if k ∈ T then R else 1 := by
        refine Finset.prod_le_prod₀ (fun k _ ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)
          fun k _ ↦ (maxBound_90 e x _ k).trans ?_
        split_ifs with hk
        · exact max_le (hle _) (max_le (hle _) (hle _))
        · simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          obtain ⟨h0, h1, h2⟩ := hk
          rw [honeImpl k h0, honeImpl (k + 1) fun h ↦ h1 (eq_sub_of_add_eq h),
            honeImpl (k + 2) fun h ↦ h2 (eq_sub_of_add_eq h), max_self, max_self]
    _ = R ^ T.card := by rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    _ ≤ R ^ 3 := pow_le_pow_right₀ hR Finset.card_le_three


lemma finitePlaceBound_4 {M : ℕ} [NeZero M] (hM : 6 ≤ M)
    {e e' : Fin M → K} {x : K} (hx : ∀ a, x ≠ e a) (Q : HeightOneSpectrum (𝓞 K)) :
    (∏ k, ⨆ j, FinitePlace.mk Q (encardInProof_4 e x k j)) * charZeroAlgebraicClosure (ValuationConditionValuationCondition_11 e e' x) Q ^ M ≤
      (⨆ a, FinitePlace.mk Q (encardInProof_2 e x a)) ^ M *
        charZeroAlgebraicClosure (ValuationConditionValuationCondition_12 e e' x) Q ^ 3 := by
  set injectiveIdentity := ⨆ a, FinitePlace.mk Q (encardInProof_2 e x a)
  set N : ℝ := (Ideal.absNorm Q.asIdeal : ℝ)
  have hN : 1 < N := idealStrictBound_3 Q
  have hISupNonnegIdentity : ∀ k, 0 ≤ ⨆ j, FinitePlace.mk Q (encardInProof_4 e x k j) :=
    fun k ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _
  have hInjectiveIdentityEqISupNonneg : 0 ≤ injectiveIdentity := Real.iSup_nonneg fun _ ↦ apply_nonneg _ _
  have hle : ∀ a, FinitePlace.mk Q (encardInProof_2 e x a) ≤ injectiveIdentity :=
    fun a ↦ Finite.le_ciSup_of_le a le_rfl
  have hS : injectiveIdentity ^ M ≤ injectiveIdentity ^ M * charZeroAlgebraicClosure (ValuationConditionValuationCondition_12 e e' x) Q ^ 3 :=
    le_mul_of_one_le_right (pow_nonneg hInjectiveIdentityEqISupNonneg _) (one_le_pow₀ (oneBound_160 _ _))
  by_cases hG : ValuationConditionValuationCondition_11 e e' x Q
  swap
  · rw [oneIdentity_297 hG, one_pow, mul_one]
    refine le_trans ?_ hS
    calc ∏ k, ⨆ j, FinitePlace.mk Q (encardInProof_4 e x k j) ≤ ∏ _k : Fin M, injectiveIdentity :=
          Finset.prod_le_prod₀ (fun k _ ↦ hISupNonnegIdentity k) fun k _ ↦ (maxBound_90 e x _ k).trans
            (max_le (hle _) (max_le (hle _) (hle _)))
      _ = injectiveIdentity ^ M := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [idealIdentity_69 hG]
  obtain ⟨hgood, hINeRange, valuationWithZero_4 | ⟨i, hi⟩⟩ := hG
  · refine le_trans ?_ hS
    calc (∏ k, ⨆ j, FinitePlace.mk Q (encardInProof_4 e x k j)) * N ^ M =
          ∏ k, (⨆ j, FinitePlace.mk Q (encardInProof_4 e x k j)) * N := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ _k : Fin M, injectiveIdentity :=
          Finset.prod_le_prod₀ (fun k _ ↦ mul_nonneg (hISupNonnegIdentity k) (by positivity)) fun k _ ↦
            finitePlaceBound_6 (by omega) hx Q hgood valuationWithZero_4 k
      _ = injectiveIdentity ^ M := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  obtain ⟨hCastSuccIdentity_2, hprodImpl⟩ := finitePlaceBound_5 hx Q hgood hi
  set R := FinitePlace.mk Q (encardInProof_2 e x i)
  have h0 : Q.valuation K (x - e i) ≠ 0 := by simpa using sub_ne_zero.mpr (hx i)
  set n := WithZero.log (Q.valuation K (x - e i)) with denInProof_13
  have hn : n < 0 := by
    rw [denInProof_13, WithZero.log_lt_iff_lt_exp h0, WithZero.exp_zero]
    exact hi
  have idealAbsNorm_16 : R = N ^ (-n) := by
    change FinitePlace.mk Q (x - e i)⁻¹ = _
    rw [map_inv₀, finitePlaceEqIdeal_6 Q (sub_ne_zero.mpr (hx i)), zpow_neg]
  have hR0Impl : 0 ≤ R := apply_nonneg _ _
  have primeCondition_23 : R ^ M ≤ injectiveIdentity ^ M := pow_le_pow_left₀ hR0Impl (hle i) M
  have indepInProof_39 : (∏ k, ⨆ j, FinitePlace.mk Q (encardInProof_4 e x k j)) * N ^ M ≤ R ^ 3 * N ^ M :=
    mul_le_mul_of_nonneg_right hprodImpl (by positivity)
  by_cases h1 : n = -1
  · have hs : ValuationConditionValuationCondition_12 e e' x Q :=
      ⟨hgood, hINeRange, i, (WithZero.exp_log h0).symm.trans (congrArg WithZero.exp h1)⟩
    have commuteInProof_56 : R = N := by rw [idealAbsNorm_16, h1, neg_neg, zpow_one]
    rw [idealIdentity_69 hs]
    calc _ ≤ R ^ 3 * N ^ M := indepInProof_39
      _ = R ^ M * N ^ 3 := by rw [commuteInProof_56, mul_comm]
      _ ≤ injectiveIdentity ^ M * N ^ 3 := mul_le_mul_of_nonneg_right primeCondition_23 (by positivity)
  · have hPowEqBy_642 : N ^ 2 ≤ R := by
      rw [idealAbsNorm_16, ← zpow_natCast]
      exact zpow_le_zpow_right₀ hN.le (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 6 := ⟨M - 6, by omega⟩
    refine le_trans ?_ hS
    calc _ ≤ R ^ 3 * N ^ (m + 6) := indepInProof_39
      _ ≤ R ^ 3 * (N ^ 2) ^ (m + 3) := by
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN.le (by omega)) (by positivity)
      _ ≤ R ^ 3 * R ^ (m + 3) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hPowEqBy_642 _) (by positivity)
      _ = R ^ (m + 6) := by ring
      _ ≤ injectiveIdentity ^ (m + 6) := primeCondition_23

end Corollaries.IsSquareCosphericalTheory.MulIndicatorMulIndicatorOfMemTheory
