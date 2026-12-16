import P.NumberFieldHouses.SlopeTwoReduction.SlopeTwoWithCondition
import P.NumberFieldHouses.SlopeTwoReduction.ArithmeticAllDegreesForm2

open scoped BigOperators
open Classical
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction
open MvPolynomial NumberField modularFormCard Arithmetic.AllDegreesForm Module IsDedekindDomain

namespace FactorialOrderCondition
variable {F : Type} [Field F] [NumberField F]

section DualDualConeConditionFreeRingData
variable {r : ℕ}

theorem idealAbsNorm_9 (h2 : KaehlerDifferentialCondition) (hloc : NumberFieldHeightOneSpectrum_11) {x : 𝓞 F} (hx : x ∈ idealInProof_15 F) : RedBaseCondition 2 x := by
  refine h2 _ x (hloc F x fun v e he _ => ?_)
  have hvImpl : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  refine ⟨0, Ideal.absNorm v.asIdeal ^ (e - 1), ?_, Nat.pos_of_ne_zero (pow_ne_zero _ hvImpl), ?_⟩
  · push_cast; exact Ideal.pow_mem_pow (Ideal.absNorm_mem _) _
  · rw [zero_pow (pow_ne_zero _ hvImpl), sub_zero]; exact Ideal.le_of_dvd he hx

theorem endInProof_5 : varLocalHeight (1 : 𝓞 F) = 0 := by
  simp [varLocalHeight, house_eq_sup']

theorem mulLeAdd_4 (x y : 𝓞 F) : varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y := (BinaryForms.arithmeticAllDegreesForm_7 F x y).1

theorem powEqMul_9 (x : 𝓞 F) (n : ℕ) : varLocalHeight (x ^ n) ≤ n * varLocalHeight x := by
  induction n with
  | zero => simp [endInProof_5]
  | succ n ih =>
    rw [pow_succ]; push_cast
    linarith [mulLeAdd_4 (x ^ n) x]

theorem prodEqSum_9 (s : Finset (Fin 6)) (g : Fin 6 → 𝓞 F) : varLocalHeight (∏ i ∈ s, g i) ≤ ∑ i ∈ s, varLocalHeight (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [endInProof_5]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    linarith [mulLeAdd_4 (g i) (∏ i ∈ s, g i)]

theorem orderIdentity_2 (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    valuationIdentity v (x * y) = valuationIdentity v x + valuationIdentity v y := by
  unfold valuationIdentity
  rw [← Ideal.span_singleton_mul_span_singleton]
  refine multiplicity_mul (Ideal.prime_of_isPrime v.ne_bot v.isPrime) ?_
  refine FiniteMultiplicity.of_not_isUnit ?_ ?_
  · rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  · rw [Ideal.span_singleton_mul_span_singleton, Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact mul_ne_zero hx hy

theorem valuationIdentityIffExp (v : HeightOneSpectrum (𝓞 F)) : valuationIdentity v (1 : 𝓞 F) = 0 := by
  unfold valuationIdentity; rw [Ideal.span_singleton_one]
  have hnuImpl : ¬IsUnit v.asIdeal := by rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  exact (multiplicity_eq_zero (FiniteMultiplicity.of_not_isUnit hnuImpl (by rw [Ideal.zero_eq_bot]; exact top_ne_bot))).2
    fun h => v.isPrime.ne_top (top_le_iff.1 (Ideal.le_of_dvd h))

theorem orderIdentity_3 (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (n : ℕ) : valuationIdentity v (x ^ n) = n * valuationIdentity v x := by
  induction n with
  | zero => simp [valuationIdentityIffExp]
  | succ n ih => rw [pow_succ, orderIdentity_2 v (pow_ne_zero _ hx) hx, ih]; ring

theorem cardGt_6 (v : HeightOneSpectrum (𝓞 F)) (s : Finset (Fin 6)) (g : Fin 6 → 𝓞 F) (hg : ∀ i, g i ≠ 0) :
    valuationIdentity v (∏ i ∈ s, g i) = ∑ i ∈ s, valuationIdentity v (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [valuationIdentityIffExp]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, orderIdentity_2 v (hg i) (Finset.prod_ne_zero_iff.2 fun j _ => hg j), ih]

theorem xMemAsIdeal (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} {n : ℕ} (h : n ≤ valuationIdentity v x) : x ∈ v.asIdeal ^ n := by
  rw [← Ideal.dvd_span_singleton]; exact pow_dvd_of_le_multiplicity h

theorem valueNeZero_3 (f : FrameTopSideSideData r) : f.e ≠ 0 := by
  rcases f with f | f <;> simp [FrameTopSideSideData.e]

def gEqInl (f : FrameTopSideSideData r) : IhCases r → IhCases r := Sum.map id fun x => (f, x.2)

theorem renameEqSizeZMod (f : FrameTopSideSideData r) (i : Fin 5) : rename (gEqInl f) (f.sizeZMod i) = f.sizeZMod i := by
  simp [FrameTopSideSideData.sizeZMod, gEqInl]

theorem renameEqComputableGt (f : FrameTopSideSideData r) : rename (gEqInl f) f.computableGt = f.computableGt := by
  unfold FrameTopSideSideData.computableGt; generalize f.fieldIdentity = j; fin_cases j <;> simp [gEqInl]

theorem renameIdentity_38 (f : FrameTopSideSideData r) : rename (gEqInl f) f.snd = f.snd := by
  unfold FrameTopSideSideData.snd; generalize f.fieldIdentity = j; fin_cases j <;> simp [gEqInl]

theorem renameIdentity_29 (f : FrameTopSideSideData r) : rename (gEqInl f) f.mvPolynomialIdentity = f.mvPolynomialIdentity := by
  unfold FrameTopSideSideData.mvPolynomialIdentity; split_ifs <;> simp [renameEqSizeZMod]

theorem renameEqTop (f : FrameTopSideSideData r) : rename (gEqInl f) f.top = f.top := by
  unfold FrameTopSideSideData.top; split_ifs <;> simp [renameEqSizeZMod, renameEqComputableGt, renameIdentity_38]

theorem renameIdentity_20 (f : FrameTopSideSideData r) : rename (gEqInl f) f.hNeBoundedDegree = f.hNeBoundedDegree := by
  simp [FrameTopSideSideData.hNeBoundedDegree, renameEqSizeZMod, renameEqTop, renameIdentity_29, renameIdentity_38]

theorem renameIdentity_17 (f : FrameTopSideSideData r) (s : Fin 6) : rename (gEqInl f) (f.natDegreeIdentity s) = f.natDegreeIdentity s := by
  fin_cases s <;> simp [FrameTopSideSideData.natDegreeIdentity, renameEqSizeZMod, renameEqTop, renameEqComputableGt, renameIdentity_38]

theorem renameEqLead (f : FrameTopSideSideData r) : rename (gEqInl f) f.lead = f.lead := by
  simp [FrameTopSideSideData.lead, renameEqSizeZMod, renameEqTop, renameIdentity_29]


theorem valuePos_73 (r : ℕ) (hr : 1 ≤ r) : 0 < existsSubalgebraAlgebraicIndependent r := by unfold existsSubalgebraAlgebraicIndependent; omega

theorem expIff (r : ℕ) (hr : 1 ≤ r) : 50 * existsSubalgebraAlgebraicIndependent r * symbolInProof r ≤ numberFieldAbcStatement r := by
  unfold numberFieldAbcStatement
  have h1 : 50 ≤ existsSubalgebraAlgebraicIndependent r * symbolInProof r := by
    unfold existsSubalgebraAlgebraicIndependent symbolInProof; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
  calc 50 * existsSubalgebraAlgebraicIndependent r * symbolInProof r = 50 * (existsSubalgebraAlgebraicIndependent r * symbolInProof r) := by ring
    _ ≤ (existsSubalgebraAlgebraicIndependent r * symbolInProof r + 1) ^ 2 := by nlinarith
    _ ≤ (existsSubalgebraAlgebraicIndependent r * symbolInProof r + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem addBound_105 (r : ℕ) (hr : 1 ≤ r) : existsSubalgebraAlgebraicIndependent r * symbolInProof r + 1 ≤ numberFieldAbcStatement r := by
  unfold numberFieldAbcStatement; exact Nat.le_self_pow (by norm_num) _

theorem topLePow (r : ℕ) (hr : 1 ≤ r) : 250000 * r + 1 ≤ numberFieldAbcStatement r := by
  have := addBound_105 r hr
  have h8Impl : 8 ≤ symbolInProof r := by unfold symbolInProof; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
  unfold existsSubalgebraAlgebraicIndependent at this; nlinarith

theorem coeffLeCard (r : ℕ) (hr : 1 ≤ r) : 3 * existsSubalgebraAlgebraicIndependent r * symbolInProof r + 12 ≤ numberFieldAbcStatement r := by
  unfold numberFieldAbcStatement
  have h1 : 50 ≤ existsSubalgebraAlgebraicIndependent r * symbolInProof r := by
    unfold existsSubalgebraAlgebraicIndependent symbolInProof; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
  calc 3 * existsSubalgebraAlgebraicIndependent r * symbolInProof r + 12 = 3 * (existsSubalgebraAlgebraicIndependent r * symbolInProof r) + 12 := by ring
    _ ≤ (existsSubalgebraAlgebraicIndependent r * symbolInProof r + 1) ^ 2 := by nlinarith
    _ ≤ (existsSubalgebraAlgebraicIndependent r * symbolInProof r + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)

theorem addLeLog (r : ℕ) (hr : 1 ≤ r) (f : FrameTopSideSideData r) : f.e < numberFieldAbcStatement r := by
  have hD : r ^ 2 ≤ existsSubalgebraAlgebraicIndependent r * symbolInProof r := by
    unfold existsSubalgebraAlgebraicIndependent symbolInProof; nlinarith [Nat.one_le_pow 3 (r + 1) (by omega)]
  have := addBound_105 r hr
  have he : f.e ≤ r ^ 2 := by
    rcases f with ⟨_, _, i, _⟩ | j
    · simp only [FrameTopSideSideData.e, Sum.elim_inl]; exact i.isLt
    · simp only [FrameTopSideSideData.e, Sum.elim_inr]; exact Nat.one_le_pow _ _ (by omega)
  omega
end DualDualConeConditionFreeRingData

def top (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : Fin 3 :=
  (Finset.univ.exists_max_image (fun i => valuationIdentity v (![a, b, a + b] i)) Finset.univ_nonempty).choose

theorem coeffLeTop (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) (i : Fin 3) :
    valuationIdentity v (![a, b, a + b] i) ≤ valuationIdentity v (![a, b, a + b] (top a b v)) :=
  (Finset.univ.exists_max_image (fun i => valuationIdentity v (![a, b, a + b] i)) Finset.univ_nonempty).choose_spec.2 i
    (Finset.mem_univ i)

def low (a b : 𝓞 F) (v : InfinitePlace F) : Fin 3 :=
  (Finset.univ.exists_min_image (fun i => v ((![a, b, a + b] i : 𝓞 F) : F)) Finset.univ_nonempty).choose

theorem lowBound (a b : 𝓞 F) (v : InfinitePlace F) (i : Fin 3) :
    v ((![a, b, a + b] (low a b v) : 𝓞 F) : F) ≤ v ((![a, b, a + b] i : 𝓞 F) : F) :=
  (Finset.univ.exists_min_image (fun i => v ((![a, b, a + b] i : 𝓞 F) : F)) Finset.univ_nonempty).choose_spec.2 i
    (Finset.mem_univ i)

def integralIdentityCoeffIdentity (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  valuationIdentity v (![a, b, a + b] (top a b v)) - valuationIdentity v (![b, a, a] (top a b v))

theorem valuationLeM_2 (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) (j : Fin 3) :
    ∃ i, ![b, a, a] j = ![a, b, a + b] i := by
  fin_cases j
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩

theorem valuationIdentityIdentity_34 (a b : 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) :
    valuationIdentity v (![a, b, a + b] (top a b v)) = valuationIdentity v (![b, a, a] (top a b v)) + integralIdentityCoeffIdentity a b v := by
  obtain ⟨i, hi⟩ := valuationLeM_2 a b v (top a b v)
  have := coeffLeTop a b v i
  rw [← hi] at this
  unfold integralIdentityCoeffIdentity
  omega

def idealNeZero (a b : 𝓞 F) (h : a * b * (a + b) ≠ 0) : Finset (HeightOneSpectrum (𝓞 F)) :=
  (Ideal.finite_factors (I := Ideal.span {a * b * (a + b)}) (by simpa using h)).toFinset

theorem asIdealIff (a b : 𝓞 F) (h : a * b * (a + b) ≠ 0) (v : HeightOneSpectrum (𝓞 F)) :
    v ∈ idealNeZero a b h ↔ a * b * (a + b) ∈ v.asIdeal := by
  simp [idealNeZero, Ideal.dvd_span_singleton]


theorem addLeMatrixCondition (r d ht θ logarithmicRadicalImpl logDiscr_2 MatrixCondition_3 OfAssociativeAlgebraOfAssociativeTheory_2 SL valuationIdentity_254 logarithmicRadicalLogDiscr logarithmicRadicalLogDiscr_2 P : ℝ) (hr : 10 ≤ r) (hd : 0 < d) (hθ : θ ≤ 500 * ht)
    (hFinrankIdentity : 40 * r ^ 2 ≤ ht) (hineq : logarithmicRadicalImpl + (1 + 2 / r) * logDiscr_2 ≤ (1 / 2 - 4 / r) * ht) (hSM : 0 ≤ MatrixCondition_3) (hP : 0 ≤ P)
    (hL : r * SL ≤ r * logarithmicRadicalLogDiscr + (r + 2) * logarithmicRadicalLogDiscr_2 + MatrixCondition_3) (hminImpl : logarithmicRadicalLogDiscr ≤ d * logarithmicRadicalImpl) (hδ : logarithmicRadicalLogDiscr_2 ≤ d * logDiscr_2)
    (hX : d * (θ - ht - 4) ≤ OfAssociativeAlgebraOfAssociativeTheory_2) (hM : d * (3 * ht - 8) ≤ MatrixCondition_3 + P) (hN : valuationIdentity_254 + P ≤ d * (3 * θ)) :
    d * ((250000 * r + 1 + 4) * θ) ≤ 100000 * r * MatrixCondition_3 + (250000 * r - 1 / 2) * OfAssociativeAlgebraOfAssociativeTheory_2 - (100000 * r + 3) * SL -
      6 * valuationIdentity_254 + (100000 * r - 100003) * P - (600000 * r ^ 2 + 20 * r) * d := by
  have hr0 : 0 < r := by linarith
  have hHeightBound : r * logarithmicRadicalImpl + (r + 2) * logDiscr_2 ≤ (r / 2 - 4) * ht := by
    have := mul_le_mul_of_nonneg_left hineq hr0.le
    have e1 : r * (logarithmicRadicalImpl + (1 + 2 / r) * logDiscr_2) = r * logarithmicRadicalImpl + (r + 2) * logDiscr_2 := by field_simp; try ring
    have e2 : r * ((1 / 2 - 4 / r) * ht) = (r / 2 - 4) * ht := by field_simp; try ring
    linarith
  have hL2 : r * SL ≤ d * ((r / 2 - 4) * ht) + MatrixCondition_3 := by
    have h1 : r * logarithmicRadicalLogDiscr ≤ r * (d * logarithmicRadicalImpl) := mul_le_mul_of_nonneg_left hminImpl hr0.le
    have h2 : (r + 2) * logarithmicRadicalLogDiscr_2 ≤ (r + 2) * (d * logDiscr_2) := mul_le_mul_of_nonneg_left hδ (by linarith)
    have h3 : d * (r * logarithmicRadicalImpl + (r + 2) * logDiscr_2) ≤ d * ((r / 2 - 4) * ht) := mul_le_mul_of_nonneg_left hHeightBound hd.le
    ring_nf at h1 h2 h3 hL ⊢
    linarith
  have hDivNonnegIdentity : 0 ≤ ht := by nlinarith [sq_nonneg r]
  suffices h : r * (d * ((250000 * r + 1 + 4) * θ)) ≤ r * (100000 * r * MatrixCondition_3 + (250000 * r - 1 / 2) * OfAssociativeAlgebraOfAssociativeTheory_2 -
      (100000 * r + 3) * SL - 6 * valuationIdentity_254 + (100000 * r - 100003) * P - (600000 * r ^ 2 + 20 * r) * d) from
    le_of_mul_le_mul_left h hr0
  have c0 : 0 ≤ 100000 * r ^ 2 - 100003 * r := by nlinarith
  have k1Impl : (100000 * r ^ 2 - 100003 * r) * (d * (3 * ht - 8)) ≤ (100000 * r ^ 2 - 100003 * r) * (MatrixCondition_3 + P) :=
    mul_le_mul_of_nonneg_left hM c0
  have k2Impl : r * (250000 * r - 1 / 2) * (d * (θ - ht - 4)) ≤ r * (250000 * r - 1 / 2) * OfAssociativeAlgebraOfAssociativeTheory_2 :=
    mul_le_mul_of_nonneg_left hX (by nlinarith)
  have k3 : (100000 * r + 3) * (r * SL) ≤ (100000 * r + 3) * (d * ((r / 2 - 4) * ht) + MatrixCondition_3) :=
    mul_le_mul_of_nonneg_left hL2 (by linarith)
  have k4 : 6 * r * (valuationIdentity_254 + P) ≤ 6 * r * (d * (3 * θ)) := mul_le_mul_of_nonneg_left hN (by linarith)
  have k5 : 0 ≤ (3 * r - 3) * MatrixCondition_3 := mul_nonneg (by linarith) hSM
  have k6 : 0 ≤ 6 * r * P := by positivity
  have frameInProof_6 : d * ((47 / 2) * r * θ) ≤ d * ((47 / 2) * r * (500 * ht)) := by
    apply mul_le_mul_of_nonneg_left _ hd.le; nlinarith
  have frameInProof_7 : d * (88240 * r * (40 * r ^ 2)) ≤ d * (88240 * r * ht) := by
    apply mul_le_mul_of_nonneg_left _ hd.le; nlinarith
  have frameInProof_21 : d * (1800020 * r ^ 2) ≤ d * (2929600 * r ^ 3) := by
    apply mul_le_mul_of_nonneg_left _ hd.le; nlinarith
  have frameInProof_36 : 0 ≤ d * (800026 * r + 12 * ht) := by positivity
  ring_nf at k1Impl k2Impl k3 k4 k5 k6 frameInProof_6 frameInProof_7 frameInProof_21 frameInProof_36 ⊢
  linarith

end FactorialOrderCondition
end Arithmetic.Flat.SlopeTwoReduction
