import P.CurvesOverFunctionFields.ChernInequality.CutOutInWeight

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]

def idealSpan (V : ValuationSubring K) (m : EvenAevalIdentityValuationData K →₀ ℤ) : V.ValueGroup := m.prod fun S k => S.1.sup V.valuation ^ k

theorem supNeZero (V : ValuationSubring K) (S : EvenAevalIdentityValuationData K) : S.1.sup V.valuation ≠ 0 := by
  obtain ⟨s, hs, h0⟩ := S.2
  intro h
  have := Finset.le_sup (f := V.valuation) hs
  rw [h] at this
  exact h0 (by simpa using this)

theorem idealSpanIffValuation (V : ValuationSubring K) (m : EvenAevalIdentityValuationData K →₀ ℤ) : idealSpan V m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun S _ => zpow_ne_zero _ (supNeZero V S)

theorem idealSpanIdentity_35 (V : ValuationSubring K) (m m' : EvenAevalIdentityValuationData K →₀ ℤ) : idealSpan V (m + m') = idealSpan V m * idealSpan V m' :=
  Finsupp.prod_add_index' (fun _ => zpow_zero _) fun S _ _ => zpow_add₀ (supNeZero V S) _ _

theorem idealSpanIdentity_28 (V : ValuationSubring K) (n : ℕ) (m : EvenAevalIdentityValuationData K →₀ ℤ) : idealSpan V (n • m) = idealSpan V m ^ n := by
  induction n with
  | zero => simp [idealSpan]
  | succ n ih => rw [succ_nsmul, idealSpanIdentity_35, ih, pow_succ]

theorem aEqB_12 {V : ValuationSubring K} {a b : V.ValueGroup} {n : ℕ} (hn : n ≠ 0) (h : a ^ n = b ^ n) : a = b :=
  (pow_left_inj₀ zero_le zero_le hn).mp h

theorem powIff_8 {V : ValuationSubring K} {a b : V.ValueGroup} {n : ℕ} (hn : n ≠ 0) : a ^ n ≤ b ^ n ↔ a ≤ b :=
  pow_le_pow_iff_left₀ zero_le zero_le hn

theorem existsMemNeZeroOfNeBotTopUnique {D D' : IsPrimeTrdegCondition K} {V : ValuationSubring K} {u u' : K} (h : GeneralPositionImpl D V u) (h' : GeneralPositionImpl D' V u') :
    GeneralPositionImpl (D + D') V (u * u') := by
  obtain ⟨n, m, hn, hm, hu⟩ := h
  obtain ⟨n', m', hn', hm', hu'⟩ := h'
  refine ⟨n * n', n' • m + n • m', Nat.mul_pos hn hn', fun S => by simp [hm, hm']; ring, ?_⟩
  change _ = idealSpan V _
  change _ = idealSpan V _ at hu hu'
  rw [idealSpanIdentity_35, idealSpanIdentity_28, idealSpanIdentity_28, ← hu, ← hu', map_mul, mul_pow, ← pow_mul, ← pow_mul, mul_comm n' n]

theorem valuationIdentity_171 {D : IsPrimeTrdegCondition K} {V : ValuationSubring K} {u u' : K} (h : GeneralPositionImpl D V u) (h' : GeneralPositionImpl D V u') :
    V.valuation u = V.valuation u' := by
  obtain ⟨n, m, hn, hm, hu⟩ := h
  obtain ⟨n', m', hn', hm', hu'⟩ := h'
  change _ = idealSpan V _ at hu hu'
  have e : n' • m = n • m' := by
    ext S
    have : ((n' • m) S : ℚ) = (n • m') S := by simp [hm, hm']; ring
    exact_mod_cast this
  apply aEqB_12 (Nat.mul_pos hn hn').ne'
  rw [pow_mul, hu, mul_comm n n', pow_mul, hu', ← idealSpanIdentity_28, ← idealSpanIdentity_28, e]

theorem generalPosition_21 {D : IsPrimeTrdegCondition K} {V : ValuationSubring K} {u u' : K} (h : GeneralPositionImpl D V u)
    (e : V.valuation u' = V.valuation u) : GeneralPositionImpl D V u' := by
  obtain ⟨n, m, hn, hm, hu⟩ := h
  exact ⟨n, m, hn, hm, e ▸ hu⟩

theorem uNeZero {D : IsPrimeTrdegCondition K} {V : ValuationSubring K} {u : K} (h : GeneralPositionImpl D V u) : u ≠ 0 := by
  obtain ⟨n, m, hn, -, hu⟩ := h
  rintro rfl
  exact idealSpanIffValuation V m (by rw [idealSpan, ← hu]; simp [hn.ne'])

variable [IsAlgClosed K]

theorem appIdentity_2 (D : IsPrimeTrdegCondition K) (V : ValuationSubring K) : ∃ u, GeneralPositionImpl D V u := by
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨1, 1, 0, one_pos, by simp, by simp⟩
  | add D D' h h' => exact ⟨_, existsMemNeZeroOfNeBotTopUnique h.choose_spec h'.choose_spec⟩
  | single S q =>
    obtain ⟨a, ha⟩ := V.valuation_surjective (idealSpan V (Finsupp.single S q.num))
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq a q.pos
    refine ⟨u, q.den, Finsupp.single S q.num, q.pos, fun T => ?_, by rw [← map_pow, hu, ha]; rfl⟩
    by_cases h : S = T
    · subst h; simp [Rat.den_mul_eq_num]
    · simp [h]

theorem gEqZero {D : IsPrimeTrdegCondition K} {V : ValuationSubring K} {u : K} : GeneralPositionImpl D V u ↔ V.valuation u = logHeightLeFinrank_2 D V :=
  ⟨fun h => valuationIdentity_171 h (Classical.epsilon_spec (appIdentity_2 D V)),
    generalPosition_21 (Classical.epsilon_spec (appIdentity_2 D V))⟩

theorem uNeValuation (D : IsPrimeTrdegCondition K) (V : ValuationSubring K) : ∃ u : K, u ≠ 0 ∧ V.valuation u = logHeightLeFinrank_2 D V :=
  let ⟨u, h⟩ := appIdentity_2 D V
  ⟨u, uNeZero h, gEqZero.mp h⟩

theorem valueNeZero_25 (D : IsPrimeTrdegCondition K) (V : ValuationSubring K) : logHeightLeFinrank_2 D V ≠ 0 := by
  obtain ⟨u, h0, h⟩ := uNeValuation D V
  rw [← h]; simpa using h0

theorem valuePos_32 (D : IsPrimeTrdegCondition K) (V : ValuationSubring K) : 0 < logHeightLeFinrank_2 D V := zero_lt_iff.mpr (valueNeZero_25 D V)

theorem addBound_14 (D D' : IsPrimeTrdegCondition K) (V : ValuationSubring K) : logHeightLeFinrank_2 (D + D') V = logHeightLeFinrank_2 D V * logHeightLeFinrank_2 D' V := by
  obtain ⟨u, h⟩ := appIdentity_2 D V
  obtain ⟨u', h'⟩ := appIdentity_2 D' V
  rw [← gEqZero.mp (existsMemNeZeroOfNeBotTopUnique h h'), map_mul, gEqZero.mp h, gEqZero.mp h']

theorem oneIdentity_51 (V : ValuationSubring K) : logHeightLeFinrank_2 (0 : IsPrimeTrdegCondition K) V = 1 := by
  have := addBound_14 (0 : IsPrimeTrdegCondition K) 0 V
  rw [add_zero] at this
  exact (mul_eq_left₀ (valueNeZero_25 _ V)).mp this.symm

theorem eqInvOfMulEqOneLeftAddBoundEq (D : IsPrimeTrdegCondition K) (V : ValuationSubring K) : logHeightLeFinrank_2 (-D) V = (logHeightLeFinrank_2 D V)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← addBound_14, neg_add_cancel, oneIdentity_51])

theorem subIdentity_14 (D D' : IsPrimeTrdegCondition K) (V : ValuationSubring K) : logHeightLeFinrank_2 (D - D') V = logHeightLeFinrank_2 D V / logHeightLeFinrank_2 D' V := by
  rw [sub_eq_add_neg, addBound_14, eqInvOfMulEqOneLeftAddBoundEq, div_eq_mul_inv]

theorem powIdentity_25 (n : ℕ) (D : IsPrimeTrdegCondition K) (V : ValuationSubring K) : logHeightLeFinrank_2 ((n : ℚ) • D) V = logHeightLeFinrank_2 D V ^ n := by
  induction n with
  | zero => simp [oneIdentity_51]
  | succ n ih => rw [Nat.cast_succ, add_smul, one_smul, addBound_14, ih, pow_succ]

theorem sumMemProd {ι : Type} (s : Finset ι) (D : ι → IsPrimeTrdegCondition K) (V : ValuationSubring K) :
    logHeightLeFinrank_2 (∑ i ∈ s, D i) V = ∏ i ∈ s, logHeightLeFinrank_2 (D i) V := by
  induction s using Finset.induction_on with
  | empty => simp [oneIdentity_51]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, addBound_14, ih]

theorem prodLeDegree {σ : Type} [Fintype σ] (M : σ → IsPrimeTrdegCondition K) (α : σ →₀ ℕ) (V : ValuationSubring K) :
    logHeightLeFinrank_2 (mono M α) V = ∏ i, logHeightLeFinrank_2 (M i) V ^ α i := by
  simp only [mono, sumMemProd, powIdentity_25]

theorem finsuppEqSup (S : EvenAevalIdentityValuationData K) (V : ValuationSubring K) : logHeightLeFinrank_2 (Finsupp.single S 1) V = S.1.sup V.valuation := by
  obtain ⟨a, ha⟩ := V.valuation_surjective (S.1.sup V.valuation)
  rw [← ha]
  refine (gEqZero.mp ⟨1, Finsupp.single S 1, one_pos, fun T => ?_, by simp [ha]⟩).symm
  by_cases h : S = T
  · subst h; simp
  · simp [h]

omit [IsAlgClosed K] in
theorem univIdentity_7 {ι : Type} [Fintype ι] {s : ι → K} (h : s ≠ 0) :
    ∃ S : EvenAevalIdentityValuationData K, S.1 = Finset.univ.image s ∧ idealInclusion s = Finsupp.single S 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have : ∃ a ∈ Finset.univ.image s, a ≠ 0 := ⟨s i, by simp, hi⟩
  exact ⟨⟨_, this⟩, rfl, dif_pos this⟩

theorem idealInclusionEqUniv {ι : Type} [Fintype ι] {s : ι → K} (h : s ≠ 0) (V : ValuationSubring K) :
    logHeightLeFinrank_2 (idealInclusion s) V = Finset.univ.sup fun i => V.valuation (s i) := by
  obtain ⟨S, h1, h2⟩ := univIdentity_7 h
  rw [h2, finsuppEqSup, h1, Finset.sup_image]; rfl

theorem valuationBound_29 {D : IsPrimeTrdegCondition K} : EffectiveFormImpl L Ω D ↔ ∃ s : K, s ≠ 0 ∧ ∀ V, Over L Ω V → V.valuation s ≤ logHeightLeFinrank_2 D V := by
  refine exists_congr fun s => and_congr_right fun _ => forall₂_congr fun V _ => ⟨fun h => ?_, fun h u hu => ?_⟩
  · obtain ⟨u, hu⟩ := appIdentity_2 D V
    have := (V.valuation_le_one_iff _).mpr (h u hu)
    rwa [map_div₀, gEqZero.mp hu, div_le_one₀ (valuePos_32 D V)] at this
  · rwa [← V.valuation_le_one_iff, map_div₀, gEqZero.mp hu, div_le_one₀ (valuePos_32 D V)]

theorem effectiveForm_19 : EffectiveFormImpl L Ω (0 : IsPrimeTrdegCondition K) := valuationBound_29.mpr ⟨1, one_ne_zero, fun V _ => by simp [oneIdentity_51]⟩

theorem effectiveForm_10 {D D' : IsPrimeTrdegCondition K} (h : EffectiveFormImpl L Ω D) (h' : EffectiveFormImpl L Ω D') : EffectiveFormImpl L Ω (D + D') := by
  obtain ⟨s, h0, hs⟩ := valuationBound_29.mp h
  obtain ⟨s', h0Impl, hs'⟩ := valuationBound_29.mp h'
  exact valuationBound_29.mpr ⟨s * s', mul_ne_zero h0 h0Impl, fun V hV => by
    rw [map_mul, addBound_14]; exact mul_le_mul' (hs V hV) (hs' V hV)⟩

theorem effectiveForm_7 {q : ℚ} (hq : 0 ≤ q) {D : IsPrimeTrdegCondition K} (h : EffectiveFormImpl L Ω D) : EffectiveFormImpl L Ω (q • D) := by
  obtain ⟨s, h0, hs⟩ := valuationBound_29.mp h
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ q.num.toNat) q.pos
  refine valuationBound_29.mpr ⟨u, ?_, fun V hV => ?_⟩
  · rintro rfl
    exact pow_ne_zero _ h0 (by rw [← hu]; simp [q.den_nz])
  · have e : (q.den : ℚ) • q • D = (q.num.toNat : ℚ) • D := by
      rw [smul_smul, Rat.den_mul_eq_num]
      congr 1
      exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)).symm
    rw [← powIff_8 q.den_nz, ← map_pow, hu, ← powIdentity_25, e, powIdentity_25, map_pow]
    exact pow_le_pow_left' (hs V hV) _

omit [IsAlgClosed K] in
theorem ReadCondition.natDegreeNeEval {D D' : IsPrimeTrdegCondition K} (h : ReadCondition L Ω D D') : ProjectiveVarietiesCondition_3 L Ω D D' := ⟨1, one_ne_zero, fun V hV => by simp [h V hV]⟩

omit [IsAlgClosed K] in
theorem ProjectiveVarietiesCondition_3.rfl {D : IsPrimeTrdegCondition K} : ProjectiveVarietiesCondition_3 L Ω D D := ReadCondition.natDegreeNeEval fun _ _ => Eq.refl _

omit [IsAlgClosed K] in
theorem ProjectiveVarietiesCondition_3.symm {D D' : IsPrimeTrdegCondition K} (h : ProjectiveVarietiesCondition_3 L Ω D D') : ProjectiveVarietiesCondition_3 L Ω D' D := by
  obtain ⟨s, h0, hs⟩ := h
  refine ⟨s⁻¹, inv_ne_zero h0, fun V hV => ?_⟩
  rw [hs V hV, map_inv₀, inv_mul_cancel_left₀ (by simpa using h0)]

omit [IsAlgClosed K] in
theorem ProjectiveVarietiesCondition_3.trans {D D' D'' : IsPrimeTrdegCondition K} (h : ProjectiveVarietiesCondition_3 L Ω D D') (h' : ProjectiveVarietiesCondition_3 L Ω D' D'') : ProjectiveVarietiesCondition_3 L Ω D D'' := by
  obtain ⟨s, h0, hs⟩ := h
  obtain ⟨s', h0Impl, hs'⟩ := h'
  exact ⟨s * s', mul_ne_zero h0 h0Impl, fun V hV => by rw [hs V hV, hs' V hV, map_mul, mul_assoc]⟩

theorem ProjectiveVarietiesCondition_3.add {D D' E E' : IsPrimeTrdegCondition K} (h : ProjectiveVarietiesCondition_3 L Ω D D') (h' : ProjectiveVarietiesCondition_3 L Ω E E') : ProjectiveVarietiesCondition_3 L Ω (D + E) (D' + E') := by
  obtain ⟨s, h0, hs⟩ := h
  obtain ⟨s', h0Impl, hs'⟩ := h'
  exact ⟨s * s', mul_ne_zero h0 h0Impl, fun V hV => by
    rw [addBound_14, addBound_14, hs V hV, hs' V hV, map_mul, mul_mul_mul_comm]⟩

theorem ProjectiveVarietiesCondition_3.existsCharZeroIsAlgClosed {D D' : IsPrimeTrdegCondition K} (h : ProjectiveVarietiesCondition_3 L Ω D D') : ProjectiveVarietiesCondition_3 L Ω (-D) (-D') := by
  have := h.symm.add (ProjectiveVarietiesCondition_3.rfl (D := -D - D'))
  convert this using 1 <;> abel

theorem ProjectiveVarietiesCondition_3.intermediateFieldGt {D D' E E' : IsPrimeTrdegCondition K} (h : ProjectiveVarietiesCondition_3 L Ω D D') (h' : ProjectiveVarietiesCondition_3 L Ω E E') : ProjectiveVarietiesCondition_3 L Ω (D - E) (D' - E') := by
  simpa only [sub_eq_add_neg] using h.add h'.existsCharZeroIsAlgClosed

theorem ProjectiveVarietiesCondition_3.mprInProof {ι : Type} (s : Finset ι) {D D' : ι → IsPrimeTrdegCondition K} (h : ∀ i ∈ s, ProjectiveVarietiesCondition_3 L Ω (D i) (D' i)) :
    ProjectiveVarietiesCondition_3 L Ω (∑ i ∈ s, D i) (∑ i ∈ s, D' i) := by
  induction s using Finset.induction_on with
  | empty => simpa using ProjectiveVarietiesCondition_3.rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem ProjectiveVarietiesCondition_3.effectiveForm_2 {D D' : IsPrimeTrdegCondition K} (h : ProjectiveVarietiesCondition_3 L Ω D D') (h' : EffectiveFormImpl L Ω D') : EffectiveFormImpl L Ω D := by
  obtain ⟨s, h0, hs⟩ := h
  obtain ⟨s', h0Impl, hs'⟩ := valuationBound_29.mp h'
  exact valuationBound_29.mpr ⟨s * s', mul_ne_zero h0 h0Impl, fun V hV => by
    rw [hs V hV, map_mul]; exact mul_le_mul' le_rfl (hs' V hV)⟩

theorem ProjectiveVarietiesCondition_3.effectiveForm_13 {D D' : IsPrimeTrdegCondition K} (h : ProjectiveVarietiesCondition_3 L Ω D D') : EffectiveFormImpl L Ω (D - D') :=
  (h.intermediateFieldGt ProjectiveVarietiesCondition_3.rfl).effectiveForm_2 (by simpa using effectiveForm_19)

variable {t : Ω} {x : K} {B : IsPrimeTrdegCondition K →ₗ[ℚ] IsPrimeTrdegCondition K →ₗ[ℚ] ℝ}

theorem ProjectiveVarietiesCondition_3.right (hB : FinEffectiveFormFinsuppBundleData L t x B) {D D' : IsPrimeTrdegCondition K} (h : ProjectiveVarietiesCondition_3 L Ω D D') (E : IsPrimeTrdegCondition K) : B E D = B E D' := by
  induction E using Finsupp.induction_linear with
  | zero => simp
  | add E E' a b => simp [a, b]
  | single S q =>
    have h1 := hB.finInProof_2 S _ h.effectiveForm_13
    have h2 := hB.finInProof_2 S _ h.symm.effectiveForm_13
    rw [map_sub] at h1 h2
    rw [← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
    congr 1; linarith

theorem ProjectiveVarietiesCondition_3.both (hB : FinEffectiveFormFinsuppBundleData L t x B) {D D' E E' : IsPrimeTrdegCondition K} (h : ProjectiveVarietiesCondition_3 L Ω D D') (h' : ProjectiveVarietiesCondition_3 L Ω E E') :
    B D E = B D' E' := by
  rw [h'.right hB, hB.symm, h.right hB, hB.symm]

end Arithmetic.Parshin.LatticeChernInequality
