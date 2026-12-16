module
public import P.FixedDegreeWittMethod.LocalValuationBounds.GeneralPosition

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.Loc
open Polynomial Arithmetic.WittVectorMethod.Core

namespace IteCondEqFalseEpTheory

theorem prodLeMultiset {L α : Type} [CommRing L] (τ : L →+* ℂ) (r : α → L) (s : Finset α) :
    ∀ k, ‖τ ((∏ a ∈ s, (X - C (r a))).coeff k)‖ ≤ ∏ a ∈ s, (1 + ‖τ (r a)‖) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro k; rw [Finset.prod_empty, Finset.prod_empty, coeff_one]; split_ifs <;> simp
  | insert b s hb ih =>
    intro k
    rw [Finset.prod_insert hb, Finset.prod_insert hb, mul_comm (X - C (r b))]
    have hP : 0 ≤ ∏ a ∈ s, (1 + ‖τ (r a)‖) := Finset.prod_nonneg fun a _ => by positivity
    have hr := norm_nonneg (τ (r b))
    rcases k with _ | k
    · rw [mul_coeff_zero, map_mul, norm_mul]
      have : ‖τ ((X - C (r b)).coeff 0)‖ = ‖τ (r b)‖ := by simp
      rw [this]
      nlinarith [ih 0, norm_nonneg (τ ((∏ a ∈ s, (X - C (r a))).coeff 0))]
    · rw [coeff_mul_X_sub_C, map_sub, map_mul]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      nlinarith [ih k, ih (k + 1), norm_nonneg (τ ((∏ a ∈ s, (X - C (r a))).coeff (k + 1)))]

theorem powerSeriesEqMvPolynomial_4 {L : Type} [Field L] [NumberField L] (τ : L →+* ℂ) (p : ℚ[X]) (x : L) :
    τ (aeval x p) = aeval (τ x) p := by
  rw [aeval_def, aeval_def, hom_eval₂]; congr 1; exact Subsingleton.elim _ _

theorem aevalEqStarRingEnd (p : ℚ[X]) (z : ℂ) : aeval (starRingEnd ℂ z) p = starRingEnd ℂ (aeval z p) := by
  rw [aeval_def, aeval_def, hom_eval₂]; congr 1; exact Subsingleton.elim _ _

theorem aevalIdentity_426 {L : Type} [Field L] [NumberField L] (τ : L →+* ℂ) (p : ℚ[X]) {x y : L}
    (h : τ y = τ x ∨ τ y = starRingEnd ℂ (τ x)) :
    τ (aeval y p) = τ (aeval x p) ∨ τ (aeval y p) = starRingEnd ℂ (τ (aeval x p)) := by
  rw [powerSeriesEqMvPolynomial_4, powerSeriesEqMvPolynomial_4]
  rcases h with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h, aevalEqStarRingEnd])

theorem aevalIdentity_374 {L : Type} [Field L] [NumberField L] (τ : L →+* ℂ) (p : ℚ[X]) (D : ℚ)
    {x y : L} (h : τ y = τ x ∨ τ y = starRingEnd ℂ (τ x)) :
    ‖τ (aeval y p / (D : L))‖ = ‖τ (aeval x p / (D : L))‖ := by
  rw [map_div₀, map_div₀, norm_div, norm_div]
  rcases aevalIdentity_426 τ p h with h' | h'
  · rw [h']
  · rw [h', Complex.norm_conj]

theorem powEqAlgebraMap_3 {L ι : Type} [Field L] [NumberField L] [Fintype ι] (p : ℚ[X]) (r : ι → L)
    (hp : p.map (algebraMap ℚ L) = ∏ i, (X - C (r i))) (γ : L ≃ₐ[ℚ] L) (i : ι) : ∃ j, γ (r i) = r j := by
  have h0 : aeval (r i) p = 0 := by
    rw [aeval_def, ← eval_map, hp, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hz : (p.map (algebraMap ℚ L)).eval (γ (r i)) = 0 := by
    have := Polynomial.aeval_algHom_apply (γ : L →ₐ[ℚ] L) (r i) p
    rw [h0, map_zero] at this
    rw [eval_map, ← aeval_def]; simpa using this
  rw [hp, eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨j, -, hj⟩ := hz
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
  exact ⟨j, hj⟩

theorem starRingEndIdentity_10 {L ι : Type} [Field L] [NumberField L] [Fintype ι] (τ : L →+* ℂ) (p : ℚ[X])
    (r : ι → L) (hp : p.map (algebraMap ℚ L) = ∏ i, (X - C (r i))) (i : ι) :
    ∃ j, τ (r j) = starRingEnd ℂ (τ (r i)) := by
  have h0 : aeval (r i) p = 0 := by
    rw [aeval_def, ← eval_map, hp, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hq : p.map (algebraMap ℚ ℂ) = ∏ j, (X - C (τ (r j))) := by
    have : algebraMap ℚ ℂ = τ.comp (algebraMap ℚ L) := Subsingleton.elim _ _
    rw [this, ← Polynomial.map_map, hp, Polynomial.map_prod]; simp
  have hz : (p.map (algebraMap ℚ ℂ)).eval (starRingEnd ℂ (τ (r i))) = 0 := by
    rw [eval_map, ← aeval_def, aevalEqStarRingEnd, ← powerSeriesEqMvPolynomial_4, h0, map_zero, map_zero]
  rw [hq, eval_prod, Finset.prod_eq_zero_iff] at hz
  obtain ⟨j, -, hj⟩ := hz
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
  exact ⟨j, hj.symm⟩

def toLexInProof_9 (z : ℂ) : ℝ ×ₗ ℝ := toLex (z.re, |z.im|)

def starRingEndInProof_6 (z : ℂ) : ℂ := if 0 < z.im then Complex.I else if z.im < 0 then -Complex.I else 0

def univFilter_40 {ι : Type} [Fintype ι] (f : ι → ℂ) (z : ℂ) : ℂ :=
  ((Finset.univ.filter fun j => toLexInProof_9 (f j) < toLexInProof_9 z).card : ℂ) + starRingEndInProof_6 z

theorem toLexIdentity_5 (z : ℂ) : toLexInProof_9 (starRingEnd ℂ z) = toLexInProof_9 z := by
  simp [toLexInProof_9, abs_neg]

theorem starRingEndIdentity_20 (z : ℂ) : starRingEndInProof_6 (starRingEnd ℂ z) = starRingEnd ℂ (starRingEndInProof_6 z) := by
  unfold starRingEndInProof_6
  rw [Complex.conj_im]
  split_ifs <;> first | (exfalso; linarith) | simp

theorem valueEqZero_1270 (z : ℂ) : (starRingEndInProof_6 z).re = 0 := by
  unfold starRingEndInProof_6; split_ifs <;> simp

theorem unfoldLt_11 (z : ℂ) : (starRingEndInProof_6 z).im = if 0 < z.im then 1 else if z.im < 0 then -1 else 0 := by
  unfold starRingEndInProof_6; split_ifs <;> simp

theorem normLeOneInProof_47 (z : ℂ) : ‖starRingEndInProof_6 z‖ ≤ 1 := by
  unfold starRingEndInProof_6; split_ifs <;> simp

theorem univFilterEqStarRingEnd {ι : Type} [Fintype ι] (f : ι → ℂ) (z : ℂ) :
    univFilter_40 f (starRingEnd ℂ z) = starRingEnd ℂ (univFilter_40 f z) := by
  unfold univFilter_40
  rw [toLexIdentity_5, starRingEndIdentity_20, map_add, map_natCast]

theorem univFilterLeCard_2 {ι : Type} [Fintype ι] (f : ι → ℂ) (i : ι) :
    ‖univFilter_40 f (f i)‖ ≤ Fintype.card ι := by
  classical
  unfold univFilter_40
  have hsub : (Finset.univ.filter fun j => toLexInProof_9 (f j) < toLexInProof_9 (f i)) ⊆ Finset.univ.erase i := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    rintro rfl; exact lt_irrefl _ hj
  have hc := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ] at hc
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hc' : ((Finset.univ.filter fun j => toLexInProof_9 (f j) < toLexInProof_9 (f i)).card : ℝ) + 1 ≤ Fintype.card ι := by
    exact_mod_cast (by omega : (Finset.univ.filter fun j => toLexInProof_9 (f j) < toLexInProof_9 (f i)).card + 1 ≤ Fintype.card ι)
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_natCast]
  linarith [normLeOneInProof_47 (f i)]

theorem univFilterEqUniv_2 {ι : Type} [Fintype ι] (f : ι → ℂ) (z : ℂ) :
    (univFilter_40 f z).re = ((Finset.univ.filter fun j => toLexInProof_9 (f j) < toLexInProof_9 z).card : ℝ) := by
  simp [univFilter_40, valueEqZero_1270]

theorem univFilterIdentity_11 {ι : Type} [Fintype ι] (f : ι → ℂ) (z : ℂ) : (univFilter_40 f z).im = (starRingEndInProof_6 z).im := by
  simp [univFilter_40]

theorem oneLeUnivFilter {ι : Type} [Fintype ι] (f : ι → ℂ) (hf : Function.Injective f) {i j : ι}
    (hij : i ≠ j) : 1 ≤ ‖univFilter_40 f (f i) - univFilter_40 f (f j)‖ := by
  have key : ∀ i j, toLexInProof_9 (f i) < toLexInProof_9 (f j) → 1 ≤ ‖univFilter_40 f (f i) - univFilter_40 f (f j)‖ := by
    intro i j hlt
    have hsub : (Finset.univ.filter fun l => toLexInProof_9 (f l) < toLexInProof_9 (f i)) ⊂
        (Finset.univ.filter fun l => toLexInProof_9 (f l) < toLexInProof_9 (f j)) := by
      refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨i, ?_, ?_⟩
      · intro l hl
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        exact hl.trans hlt
      · simpa using hlt
      · simp
    have hc := Finset.card_lt_card hsub
    have hc' : ((Finset.univ.filter fun l => toLexInProof_9 (f l) < toLexInProof_9 (f i)).card : ℝ) + 1 ≤
        ((Finset.univ.filter fun l => toLexInProof_9 (f l) < toLexInProof_9 (f j)).card : ℝ) := by exact_mod_cast hc
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re, univFilterEqUniv_2, univFilterEqUniv_2, abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith
  rcases lt_trichotomy (toLexInProof_9 (f i)) (toLexInProof_9 (f j)) with h | h | h
  · exact key i j h
  · have hp : ((f i).re, |(f i).im|) = ((f j).re, |(f j).im|) := toLex.injective h
    simp only [Prod.mk.injEq] at hp
    have himImpl : (f i).im ≠ (f j).im := fun himImpl => hij (hf (Complex.ext hp.1 himImpl))
    have hneg : (f i).im = -(f j).im := by
      rcases abs_eq_abs.mp hp.2 with h' | h'
      · exact absurd h' himImpl
      · exact h'
    have hNeInProof : (f j).im ≠ 0 := fun h0 => himImpl (by rw [hneg, h0, neg_zero])
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im, univFilterIdentity_11, univFilterIdentity_11, unfoldLt_11, unfoldLt_11, hneg]
    rcases lt_or_gt_of_ne hNeInProof with h0 | h0
    · have : 0 < -(f j).im := by linarith
      simp only [this, ite_true, h0, not_lt.mpr h0.le]; norm_num
    · have : ¬ (0 < -(f j).im) := by linarith
      have : -(f j).im < 0 := by linarith
      simp only [*, ite_true, ite_false, not_lt.mpr h0.le]; norm_num
  · rw [norm_sub_rev]; exact key j i h

def expMax (w : ℂ) (a b : ℝ) (z : ℂ) : ℂ := if z = w ∨ z = starRingEnd ℂ w then a else b

theorem expMaxEqStarRingEnd (w : ℂ) (a b : ℝ) (z : ℂ) :
    expMax w a b (starRingEnd ℂ z) = starRingEnd ℂ (expMax w a b z) := by
  unfold expMax
  have hiff : (starRingEnd ℂ z = w ∨ starRingEnd ℂ z = starRingEnd ℂ w) ↔ (z = w ∨ z = starRingEnd ℂ w) := by
    constructor <;> rintro (h | h)
    · right; rw [← h, Complex.conj_conj]
    · left; exact (starRingEnd ℂ).injective h
    · right; rw [h]
    · left; rw [h, Complex.conj_conj]
  by_cases hz : z = w ∨ z = starRingEnd ℂ w
  · rw [ite_cond_eq_true _ _ (eq_true (hiff.mpr hz)), ite_cond_eq_true _ _ (eq_true hz),
      Complex.conj_ofReal]
  · rw [ite_cond_eq_false _ _ (eq_false (mt hiff.mp hz)), ite_cond_eq_false _ _ (eq_false hz),
      Complex.conj_ofReal]

theorem logHeightEqLog (z : ℤ) : Height.logHeight₁ (z : ℚ) = intLogHeight z := by
  rw [Rat.logHeight₁_eq_log_max, intLogHeight]
  congr 1
  simp [max_comm]

theorem logHeight₁_natCast {M : ℕ} (hM : 0 < M) : Height.logHeight₁ (M : ℚ) = Real.log M := by
  have h := logHeightEqLog (M : ℤ)
  rw [Int.cast_natCast] at h
  rw [h, intLogHeight]
  have : (1 : ℝ) ≤ M := by exact_mod_cast hM
  congr 1
  simp [max_eq_right this]

theorem heightLeMul_6 {a : ℚ[X]} {h : ℝ} (ha : matrixInProof_38 a h) (k : ℕ) :
    Height.logHeight₁ (a.coeff k) ≤ 2 * h := by
  obtain ⟨M, hM, hValuePos_36, hz⟩ := ha
  obtain ⟨z, hzkImpl, houseInProof_9⟩ := hz k
  rw [hzkImpl, div_eq_mul_inv]
  refine (Height.logHeight₁_mul_le _ _).trans ?_
  rw [Height.logHeight₁_inv, logHeightEqLog, logHeight₁_natCast hM]
  linarith

theorem vLeHeight (v B : ℝ) (hB : 0 ≤ B) (hvImpl : Real.exp (-B) ≤ v) (hv' : v ≤ Real.exp B) :
    ∃ β : ℚ, v ≤ β ∧ (β : ℝ) ≤ 2 * v ∧ Height.logHeight₁ β ≤ B + 1 := by
  have hv0Impl : 0 < v := (Real.exp_pos _).trans_le hvImpl
  have he := Real.exp_one_gt_d9
  by_cases h1 : 1 ≤ v
  · have hc1 : (1 : ℝ) ≤ ⌈v⌉₊ := h1.trans (Nat.le_ceil v)
    have hc2Impl := Nat.ceil_lt_add_one hv0Impl.le
    refine ⟨(⌈v⌉₊ : ℚ), by push_cast; exact Nat.le_ceil v, by push_cast; linarith, ?_⟩
    rw [logHeight₁_natCast (by exact_mod_cast (by linarith : (0 : ℝ) < ⌈v⌉₊)),
      Real.log_le_iff_le_exp (by linarith)]
    have : Real.exp (B + 1) = Real.exp B * Real.exp 1 := Real.exp_add B 1
    have : 1 ≤ Real.exp B := Real.one_le_exp hB
    nlinarith
  · push_neg at h1
    have hx : 1 ≤ 1 / v := by rw [le_div_iff₀ hv0Impl]; linarith
    set m := ⌊1 / v⌋₊ with hm
    have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hx)
    have hAStrictBound : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hmle : (m : ℝ) ≤ 1 / v := Nat.floor_le (by linarith)
    have hAddEqLtFloorAddOne_4 : 1 / v < m + 1 := Nat.lt_floor_add_one _
    have hvm : v * m ≤ 1 := by rw [le_div_iff₀ hv0Impl] at hmle; linarith
    have hZModEqIdealInclusion : 1 ≤ 2 * v * m := by
      have hAddEqOneMem : v * (1 / v) = 1 := by field_simp
      by_cases h2 : 1 / v ≤ 2
      · nlinarith
      · push_neg at h2; nlinarith
    refine ⟨((m : ℚ))⁻¹, ?_, ?_, ?_⟩
    · push_cast; rw [le_inv_comm₀ hv0Impl (by linarith), ← one_div]; exact hmle
    · push_cast; rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
    · rw [Height.logHeight₁_inv, logHeight₁_natCast (by omega), Real.log_le_iff_le_exp (by linarith)]
      have h3 : 1 / v ≤ Real.exp B := by
        rw [div_le_iff₀ hv0Impl]
        have := Real.exp_neg B
        calc (1 : ℝ) = Real.exp B * Real.exp (-B) := by rw [← Real.exp_add]; simp
          _ ≤ Real.exp B * v := by gcongr
      have : Real.exp B ≤ Real.exp (B + 1) := Real.exp_le_exp.mpr (by linarith)
      linarith

def starRingEndInProof_5 {L ι : Type} [Field L] [NumberField L] [Fintype ι] (p : ℚ[X]) (r : ι → L) (hr : Function.Injective r)
    (hp : p.map (algebraMap ℚ L) = ∏ i, (X - C (r i))) (i₀ : ι) : ZModTailDistSigData L ι :=
  ⟨r, hr, fun γ i => powEqAlgebraMap_3 p r hp γ i, i₀⟩

theorem degreeLtCard (supportCoeff_37 : NumberFieldStarRingEndCondition) {L ι : Type} [Field L] [NumberField L] [Fintype ι] (Φ : ZModTailDistSigData L ι)
    (τ : L →+* ℂ) (B N : ℝ) (g : ℂ → ℂ) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hg : ∀ z, g (starRingEnd ℂ z) = starRingEnd ℂ (g z))
    (hclImpl : ∀ i, ∃ j, τ (Φ.ρ j) = starRingEnd ℂ (τ (Φ.ρ i)))
    (hb : ∀ i, ‖τ (Φ.ρ i)‖ ≤ Real.exp B ∧ ‖g (τ (Φ.ρ i))‖ ≤ 2 * Fintype.card ι)
    (hsep : ∀ i j, i ≠ j → Real.exp (-B) ≤ ‖τ (Φ.ρ i - Φ.ρ j)‖) :
    ∃ b : ℚ[X], b.degree < Fintype.card ι ∧ matrixInProof_38 b (N + 6 * Fintype.card ι * (B + 2)) ∧
      ∀ i, ‖τ (aeval (Φ.ρ i) b) - g (τ (Φ.ρ i))‖ ≤ Real.exp (-N) :=
  supportCoeff_37 L ι Φ τ B N (fun i => g (τ (Φ.ρ i))) hB hN
    (fun i => by obtain ⟨j, hj⟩ := hclImpl i; exact ⟨j, hj, by rw [hj, hg]⟩) hb hsep

theorem powLeExp_4 (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h n
    _ = Real.exp n := by rw [← Real.exp_nat_mul, mul_one]

theorem powLeExp_19 (n : ℕ) : (3 : ℝ) ^ n ≤ Real.exp (2 * n) := by
  have h : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  calc (3 : ℝ) ^ n ≤ Real.exp 2 ^ n := pow_le_pow_left₀ (by norm_num) h n
    _ = Real.exp (2 * n) := by rw [← Real.exp_nat_mul, mul_comm]

theorem expMaxLeOne (w : ℂ) {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (z : ℂ) : ‖expMax w a b z‖ ≤ 1 := by
  unfold expMax
  split_ifs <;> rwa [Complex.norm_real, Real.norm_eq_abs]

theorem normBoundInProof_86 {L : Type} [CommRing L] (τ : L →+* ℂ) {x y : L} {m : ℝ} (hm : 0 < m)
    (hxy : x * y = 1) (hy : m ≤ ‖τ y‖) : ‖τ x‖ ≤ 1 / m := by
  have h1 : ‖τ x‖ * ‖τ y‖ = 1 := by rw [← norm_mul, ← map_mul, hxy, map_one, norm_one]
  rw [le_div_iff₀ hm]
  nlinarith [norm_nonneg (τ x)]

theorem sumBound_90 {A : Type} [Fintype A] (u : A → ℂ) (P : A → Prop) [DecidablePred P] (a₀ : A)
    (hP : P a₀) (η : ℝ) (hOneBound_22 : η ≤ 1) (k : ℕ) (hk : 0 < k) (h1 : ∀ a, P a → ‖u a - 1‖ ≤ η)
    (h0 : ∀ a, ¬ P a → ‖u a‖ ≤ η) (finsuppSingle_53 : Fintype.card A * (k * 2 ^ k) * η ≤ 1 / 2) :
    1 / 2 ≤ ‖∑ a, u a ^ k‖ := by
  have hk1Impl : (1 : ℝ) ≤ k * 2 ^ k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]
  have htermImpl : ∀ a, ‖u a ^ k - (if P a then 1 else 0)‖ ≤ k * 2 ^ k * η := by
    intro a
    by_cases ha : P a
    · rw [ite_cond_eq_true _ _ (eq_true ha)]
      have hValueNonneg_21 : 0 ≤ η := (norm_nonneg _).trans (h1 a ha)
      have hu : ‖u a‖ ≤ 2 := by
        have := norm_sub_norm_le (u a) 1
        rw [norm_one] at this
        linarith [h1 a ha]
      rw [← geom_sum_mul, norm_mul]
      have hs : ‖∑ i ∈ Finset.range k, u a ^ i‖ ≤ k * 2 ^ k := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ i ∈ Finset.range k, ‖u a ^ i‖ ≤ ∑ _i ∈ Finset.range k, (2 : ℝ) ^ k := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [norm_pow]
              exact (pow_le_pow_left₀ (norm_nonneg _) hu i).trans
                (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hi).le)
          _ = k * 2 ^ k := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact mul_le_mul hs (h1 a ha) (norm_nonneg _) (by positivity)
    · rw [ite_cond_eq_false _ _ (eq_false ha), sub_zero, norm_pow]
      have hu := h0 a ha
      have hu1 : ‖u a‖ ≤ 1 := hu.trans hOneBound_22
      calc ‖u a‖ ^ k ≤ ‖u a‖ := pow_le_of_le_one (norm_nonneg _) hu1 hk.ne'
        _ ≤ η := hu
        _ ≤ k * 2 ^ k * η := le_mul_of_one_le_left ((norm_nonneg _).trans hu) hk1Impl
  have hind : ∑ a, (if P a then (1 : ℂ) else 0) = ((Finset.univ.filter P).card : ℂ) := by
    rw [Finset.sum_boole]
  have hcard : (1 : ℝ) ≤ (Finset.univ.filter P).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨a₀, by simp [hP]⟩
  have hdiff : ‖∑ a, u a ^ k - ∑ a, (if P a then (1 : ℂ) else 0)‖ ≤ Fintype.card A * (k * 2 ^ k * η) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => htermImpl a).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have := norm_sub_norm_le (∑ a, (if P a then (1 : ℂ) else 0)) (∑ a, u a ^ k)
  rw [norm_sub_rev] at this
  rw [hind, Complex.norm_natCast] at this
  rw [hind] at hdiff
  rw [mul_assoc] at finsuppSingle_53
  linarith

theorem addLePow_102 (δ : ℕ) : (δ : ℝ) + 1 ≤ 3 ^ δ := by
  have := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 2) δ
  norm_num at this
  linarith [(Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)]

end IteCondEqFalseEpTheory

open IteCondEqFalseEpTheory

theorem MatrixInProof.matrixEqMul_46 {R η ζ A : Type} {E : ζ → Type} [CommRing R] [Fintype η] [Fintype ζ] [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (T : MatrixInProof R η ζ A E) (j : Fin 3 ⊕ η ⊕ Fin 3 × ζ) (a : A) :
    ∃ w, T.matrixInProof_43 j a = T.epImpl a * w ∧ (w = 1 ∨ w = T.vp ∨ w = T.aLePow a ∨ (∃ l, w = T.y l a) ∨
      ∃ i, w = T.polynomialMvPolynomial i (T.s i a) ∨ w = T.ia i a ∨ w = T.ib i a) := by
  rcases j with j | j | ⟨m, i⟩
  · fin_cases j
    · exact ⟨1, by simp [MatrixInProof.matrixInProof_43], Or.inl rfl⟩
    · exact ⟨T.vp, by simp [MatrixInProof.matrixInProof_43], Or.inr (Or.inl rfl)⟩
    · exact ⟨T.aLePow a, by simp [MatrixInProof.matrixInProof_43], Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨T.y j a, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)))⟩
  · fin_cases m
    · exact ⟨T.polynomialMvPolynomial i (T.s i a), by simp [MatrixInProof.matrixInProof_43], Or.inr (Or.inr (Or.inr (Or.inr ⟨i, Or.inl rfl⟩)))⟩
    · exact ⟨T.ia i a, by simp [MatrixInProof.matrixInProof_43], Or.inr (Or.inr (Or.inr (Or.inr ⟨i, Or.inr (Or.inl rfl)⟩)))⟩
    · exact ⟨T.ib i a, by simp [MatrixInProof.matrixInProof_43], Or.inr (Or.inr (Or.inr (Or.inr ⟨i, Or.inr (Or.inr rfl)⟩)))⟩

theorem MatrixInProof.normLePow_19 {L η ζ A : Type} {E : ζ → Type} [CommRing L] [Fintype η] [Fintype ζ] [Fintype A]
    [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (T : MatrixInProof L η ζ A E) (τ : L →+* ℂ) (δ c : ℕ) (G : ℝ)
    (hG : 1 ≤ G) (hA : Fintype.card A ≤ δ) (hE : ∀ i, Fintype.card (E i) ≤ δ)
    (hc : Fintype.card η + Fintype.card ζ ≤ c) (hyyImpl : ∀ j a, ‖τ (T.matrixInProof_43 j a)‖ ≤ G)
    (intermediateFieldAdjoin_53 : ∀ i σ, ‖τ (T.polynomialMvPolynomial i σ)‖ ≤ G) (hep : ∀ i σ, ‖τ (T.ep' i σ)‖ ≤ G)
    (epInProof_6 : ∀ i σ, ‖τ (T.ep' i σ * T.z i σ)‖ ≤ G) (hValuationLeOne : ‖τ T.normedFieldEqNorm‖ ≤ G) :
    ∀ t ∈ T.formsImpl, ‖τ t‖ ≤ (2 * ((δ : ℝ) + 1) * G) ^ ((3 * c + 5) * (δ + 1)) := by
  classical
  set Q := 2 * ((δ : ℝ) + 1) * G with hQ
  have hValueNonneg : (0 : ℝ) ≤ δ := Nat.cast_nonneg δ
  have hMvPolynomialIdentity_14 : G ≤ Q := by nlinarith
  have hQ1Impl : 1 ≤ Q := hG.trans hMvPolynomialIdentity_14
  have hQ2Impl : 2 * G ≤ Q := by nlinarith
  have hNatDegreeLeN_2 : (δ : ℝ) ≤ Q := by nlinarith
  set M := (3 * c + 5) * (δ + 1) with hM
  have hpowImpl : ∀ n, n ≤ M → Q ^ n ≤ Q ^ M := fun n hn => pow_le_pow_right₀ hQ1Impl hn
  have hDistEqBy_3 : δ + 2 ≤ M := by nlinarith
  have hprodImpl : ∀ {α : Type} (s : Finset α) (r : α → L), (∀ a ∈ s, ‖τ (r a)‖ ≤ G) → s.card ≤ δ →
      ∀ k, ‖τ ((∏ a ∈ s, (X - C (r a))).coeff k)‖ ≤ Q ^ δ := by
    intro α s r hr hs k
    refine (prodLeMultiset τ r s k).trans ?_
    calc ∏ a ∈ s, (1 + ‖τ (r a)‖) ≤ ∏ _a ∈ s, (2 * G) :=
          Finset.prod_le_prod₀ (fun a _ => by positivity) (fun a ha => by linarith [hr a ha])
      _ = (2 * G) ^ s.card := Finset.prod_const _
      _ ≤ Q ^ s.card := pow_le_pow_left₀ (by linarith) hQ2Impl _
      _ ≤ Q ^ δ := pow_le_pow_right₀ hQ1Impl hs
  have hlag : ∀ i (a : E i → L), (∀ σ, ‖τ (a σ)‖ ≤ G) → ∀ k, ‖τ ((T.zeroLocusNeEval i a).coeff k)‖ ≤ Q ^ M := by
    intro i a ha k
    unfold MatrixInProof.zeroLocusNeEval
    rw [finset_sum_coeff, map_sum]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ σ, ‖τ ((C (a σ) * ∏ σ' ∈ Finset.univ.erase σ, (X - C (T.polynomialMvPolynomial i σ'))).coeff k)‖
        ≤ ∑ _σ : E i, G * Q ^ δ := by
          refine Finset.sum_le_sum fun σ _ => ?_
          rw [coeff_C_mul, map_mul, norm_mul]
          exact mul_le_mul (ha σ) (hprodImpl _ _ (fun σ' _ => intermediateFieldAdjoin_53 i σ')
            ((Finset.card_erase_le).trans (by rw [Finset.card_univ]; exact hE i)) k)
            (norm_nonneg _) (by linarith)
      _ = Fintype.card (E i) * (G * Q ^ δ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ Q * (Q * Q ^ δ) := by
          have : (Fintype.card (E i) : ℝ) ≤ Q := le_trans (by exact_mod_cast hE i) hNatDegreeLeN_2
          have h0 : 0 ≤ G * Q ^ δ := by positivity
          calc _ ≤ Q * (G * Q ^ δ) := mul_le_mul_of_nonneg_right this h0
            _ ≤ Q * (Q * Q ^ δ) := by gcongr
      _ = Q ^ (δ + 2) := by ring
      _ ≤ Q ^ M := hpowImpl _ hDistEqBy_3
  intro t ht
  simp only [MatrixInProof.formsImpl, Set.mem_setOf_eq] at ht
  rcases ht with rfl | ⟨i, k, rfl | rfl | rfl⟩ | ⟨j, k, rfl⟩ | ⟨μ, hμ, rfl⟩
  · exact hValuationLeOne.trans (hMvPolynomialIdentity_14.trans (by simpa using hpowImpl 1 (by nlinarith)))
  · exact (hprodImpl _ _ (fun σ _ => intermediateFieldAdjoin_53 i σ) (by rw [Finset.card_univ]; exact hE i) k).trans (hpowImpl _ (by omega))
  · exact hlag i _ (hep i) k
  · exact hlag i _ (epInProof_6 i) k
  · exact (hprodImpl _ _ (fun a _ => hyyImpl j a) (by rw [Finset.card_univ]; exact hA) k).trans (hpowImpl _ (by omega))
  · rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    have hJImpl : Fintype.card (Fin 3 ⊕ η ⊕ Fin 3 × ζ) ≤ 3 + 3 * c := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega
    have hsum : ∑ j, μ j ≤ (3 + 3 * c) * δ := by
      calc ∑ j, μ j ≤ ∑ _j : Fin 3 ⊕ η ⊕ Fin 3 × ζ, δ :=
            Finset.sum_le_sum fun j _ => ((hμ j).le.trans (by omega))
        _ = Fintype.card (Fin 3 ⊕ η ⊕ Fin 3 × ζ) * δ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ (3 + 3 * c) * δ := Nat.mul_le_mul_right _ hJImpl
    calc ∑ a, ‖τ (∏ j, T.matrixInProof_43 j a ^ μ j)‖ ≤ ∑ _a : A, G ^ ((3 + 3 * c) * δ) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [map_prod, norm_prod]
          calc ∏ j, ‖τ (T.matrixInProof_43 j a ^ μ j)‖ ≤ ∏ j, G ^ μ j := by
                refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
                rw [map_pow, norm_pow]
                exact pow_le_pow_left₀ (norm_nonneg _) (hyyImpl j a) _
            _ = G ^ ∑ j, μ j := Finset.prod_pow_eq_pow_sum _ _ _
            _ ≤ G ^ ((3 + 3 * c) * δ) := pow_le_pow_right₀ hG hsum
      _ = Fintype.card A * G ^ ((3 + 3 * c) * δ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ Q * Q ^ ((3 + 3 * c) * δ) := by
          have : (Fintype.card A : ℝ) ≤ Q := le_trans (by exact_mod_cast hA) hNatDegreeLeN_2
          exact mul_le_mul this (pow_le_pow_left₀ (by linarith) hMvPolynomialIdentity_14 _) (by positivity) (by linarith)
      _ = Q ^ ((3 + 3 * c) * δ + 1) := by ring
      _ ≤ Q ^ M := hpowImpl _ (by nlinarith)


end Arithmetic.WittVectorMethod.Loc
