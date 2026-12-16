import P.NumberFieldHouses.SlopeTwoReduction.Count
import P.NumberFieldHouses.SlopeTwoReduction.FinrankFinrankPos
import P.NumberFieldHouses.SlopeTwoReduction.FinrankBoundValueNonneg

open scoped BigOperators nonZeroDivisors
noncomputable section
namespace Arithmetic.Flat.One
open NumberField modularFormCard Arithmetic.AllDegreesForm Module IsDedekindDomain

namespace NumberFieldInfinitePlaceCondition_18

variable {F : Type} [Field F] [NumberField F]

private theorem houseBound (v : InfinitePlace F) (x : F) : v x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]; exact norm_embedding_le_house x _

private theorem houseLeR {x : F} {B : ℝ} (h : ∀ v : InfinitePlace F, v x ≤ B) :
    house x ≤ B := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  rw [← InfinitePlace.apply]
  exact h (InfinitePlace.mk φ)

private theorem expBound_98 {x : 𝓞 F} {c : ℝ} (h : varLocalHeight x ≤ c) (v : InfinitePlace F) :
    v (x : F) ≤ Real.exp c := by
  unfold varLocalHeight at h
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)] at h
  exact (houseBound v _).trans ((le_max_right _ _).trans h)

omit [NumberField F] in
private theorem valuePos_54 {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : 0 < v (x : F) :=
  InfinitePlace.pos_iff.2 (by exact_mod_cast hx)

private theorem cBound_14 {x : 𝓞 F} (hx : x ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : InfinitePlace F, Real.log (v (x : F)) ≤ c) : varLocalHeight x ≤ c := by
  unfold varLocalHeight
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
  exact max_le (Real.one_le_exp hc)
    (houseLeR fun v => (Real.log_le_iff_le_exp (valuePos_54 hx v)).1 (h v))

private theorem logBound_396 {z s : ℝ} (hz : 0 < z) (h : Real.exp s / 3 ≤ z ∧ z ≤ Real.exp s) :
    s - Real.log 3 ≤ Real.log z ∧ Real.log z ≤ s := by
  constructor
  · rw [Real.le_log_iff_exp_le hz, Real.exp_sub, Real.exp_log (by norm_num)]; exact h.1
  · rw [Real.log_le_iff_le_exp hz]; exact h.2

omit [NumberField F] in
private theorem logIdentity_125 (v : InfinitePlace F) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (v ((x * y : 𝓞 F) : F)) = Real.log (v (x : F)) + Real.log (v (y : F)) := by
  have e : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := by norm_cast
  rw [e, map_mul, Real.log_mul (valuePos_54 hx v).ne' (valuePos_54 hy v).ne']

omit [NumberField F] in
private theorem logIdentity_126 (v : InfinitePlace F) (x : 𝓞 F) (n : ℕ) :
    Real.log (v ((x ^ n : 𝓞 F) : F)) = n * Real.log (v (x : F)) := by
  have e : ((x ^ n : 𝓞 F) : F) = (x : F) ^ n := by norm_cast
  rw [e, map_pow, Real.log_pow]

private theorem logNonneg_14 {l : 𝓞 F} (hl : l ≠ 0) :
    0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F)) := by
  have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F)) =
      Real.log (∏ v : InfinitePlace F, v (l : F) ^ v.mult) := by
    rw [Real.log_prod (fun v _ => pow_ne_zero _ (valuePos_54 hl v).ne')]
    exact Finset.sum_congr rfl fun v _ => (Real.log_pow _ _).symm
  have hn : (1 : ℤ) ≤ |Algebra.norm ℤ l| := Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hl)
  have hn' : (1 : ℝ) ≤ |((Algebra.norm ℚ (l : F) : ℚ) : ℝ)| := by
    rw [← Algebra.coe_norm_int]; exact_mod_cast hn
  rw [e, InfinitePlace.prod_eq_abs_norm]
  exact Real.log_nonneg (by push_cast; exact hn')

private theorem infinitePlaceDistinct_3 (hB : NumberFieldFractionalIdealCondition) {c : 𝓞 F} (hc : c ≠ 0) (T : InfinitePlace F → ℝ)
    (hT : ∀ v, 0 < T v)
    (hsum : finrank ℚ F * (Real.log (3 * finrankExp F) + normFinrank c) ≤ ∑ v, (v.mult : ℝ) * Real.log (T v)) :
    ∃ u : 𝓞 F, c ∣ u ∧ u ≠ 0 ∧ ∀ v : InfinitePlace F, T v / 3 ≤ v (u : F) ∧ v (u : F) ≤ T v := by
  have hμ : 0 < finrankExp F := by linarith [(Arithmetic.AllDegreesForm.BinaryForms.DataImpl.finrankBoundValueNonneg F).2.1]
  have h3μ : (0 : ℝ) < 3 * finrankExp F := by positivity
  set N : InfinitePlace F → ℝ := fun v => T v / (3 * finrankExp F) with hXIdentity_2
  have hN : ∀ v, 0 < N v := fun v => div_pos (hT v) h3μ
  have hmult : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hI : Ideal.span {c} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hnorm : ((Ideal.absNorm (Ideal.span {c}) : ℕ) : ℝ) = Real.exp (finrank ℚ F * normFinrank c) := by
    have hpos : (0 : ℝ) < |((Algebra.norm ℤ c : ℤ) : ℝ)| :=
      abs_pos.2 (by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hc)
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs,
      ← Arithmetic.AllDegreesForm.BinaryForms.DataImpl.NumberFieldNormFinrankCondition.logEqFinrank c hc, Real.exp_log hpos]
  have hprodImpl : ((Ideal.absNorm (Ideal.span {c}) : ℕ) : ℝ) ≤ ∏ w, N w ^ w.mult := by
    have h1 : ∏ w, N w ^ w.mult = Real.exp (∑ w, (w.mult : ℝ) * Real.log (N w)) := by
      rw [Real.exp_sum]; refine Finset.prod_congr rfl fun w _ => ?_
      rw [Real.exp_nat_mul, Real.exp_log (hN w)]
    have h2 : ∑ w, (w.mult : ℝ) * Real.log (N w) =
        ∑ w, (w.mult : ℝ) * Real.log (T w) - finrank ℚ F * Real.log (3 * finrankExp F) := by
      simp only [hXIdentity_2, Real.log_div (hT _).ne' h3μ.ne', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmult]
    rw [hnorm, h1, h2]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨u, hu, hw⟩ := hB F ((Ideal.span {c} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) N
    (FractionalIdeal.coeIdeal_ne_zero.2 hI) hN
    (by rw [FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]; exact hprodImpl)
  obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hb : ∀ v : InfinitePlace F, T v / 3 ≤ v (y : F) ∧ v (y : F) ≤ T v := by
    intro v
    have hvImpl := hw v
    have e1 : finrankExp F * N v = T v / 3 := by simp only [hXIdentity_2]; field_simp
    have e2 : 3 * finrankExp F * N v = T v := by simp only [hXIdentity_2]; field_simp
    exact ⟨e1 ▸ hvImpl.1, e2 ▸ hvImpl.2⟩
  refine ⟨y, Ideal.mem_span_singleton.1 hy, ?_, hb⟩
  rintro rfl
  have v0 := (hb (Classical.arbitrary (InfinitePlace F))).1
  simp at v0
  linarith [hT (Classical.arbitrary (InfinitePlace F))]

private theorem logBound_468 : Real.log 3 ≤ 4 / 3 := by
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
  have h2 := Real.log_two_lt_d9
  have e : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  linarith

end NumberFieldInfinitePlaceCondition_18

open NumberFieldInfinitePlaceCondition_18 in
theorem hrFinrankExp : FactorialOrderCondition_3 := by
  intro hB F _ _ x Δ θ a b r j hr hθ hb
  obtain ⟨⟨-, hAlgebraMapNeZero⟩, ⟨-, -, hΔ, hInfinitePlace_28⟩, ⟨-, hll⟩, -⟩ := hb
  have hl : aevalNeIdeal j a b ≠ 0 := hAlgebraMapNeZero j
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hμ : 2 ≤ finrankExp F := (Arithmetic.AllDegreesForm.BinaryForms.DataImpl.finrankBoundValueNonneg F).2.1
  have hLogEqLogNonneg_77 : 0 ≤ Real.log (3 * finrankExp F) := Real.log_nonneg (by linarith)
  have hLogNonnegIdentity_2 : 0 ≤ varLocalHeight Δ := Real.log_nonneg (le_max_left _ _)
  have hValuePos_26 : 0 ≤ θ := by linarith
  have hL : ∀ v : InfinitePlace F, Real.log (v ((aevalNeIdeal j a b : 𝓞 F) : F)) ≤ θ := fun v =>
    (Real.log_le_iff_le_exp (valuePos_54 hl v)).2 (expBound_98 (hll j) v)
  have hUnivEqLog := logNonneg_14 hl
  have hmult : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hArithmeticIdentity_2 := Arithmetic.AllDegreesForm.BinaryForms.DataImpl.finrankFinrankPos_5 F Δ Δ hΔ hΔ
  have realInProof_36 : Real.log 3 ≤ 4 / 3 := logBound_468
  have hLamDistinct : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  set s : InfinitePlace F → ℝ := fun v => (((r : ℝ) - 1) * θ + Real.log (v ((aevalNeIdeal j a b : 𝓞 F) : F))) / r
    with hs
  have hrs : ∀ v : InfinitePlace F, (r : ℝ) * s v = ((r : ℝ) - 1) * θ + Real.log (v ((aevalNeIdeal j a b : 𝓞 F) : F)) := fun v => by
    simp only [hs]; field_simp
  have hMinLeIffIdentity : ∀ v : InfinitePlace F, s v ≤ θ := fun v => by
    have := hrs v; have := hL v; nlinarith
  obtain ⟨Y, hPosLog_3, hY0Impl, hYbEqLam⟩ := infinitePlaceDistinct_3 hB hΔ (fun v => Real.exp (s v)) (fun v => Real.exp_pos _) (by
    simp only [Real.log_exp]
    have e : ∀ v : InfinitePlace F, (v.mult : ℝ) * s v =
        ((v.mult : ℝ) * (((r : ℝ) - 1) * θ) + (v.mult : ℝ) * Real.log (v ((aevalNeIdeal j a b : 𝓞 F) : F))) / r :=
      fun v => by simp only [hs]; ring
    rw [Finset.sum_congr rfl fun v _ => e v, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul, hmult,
      le_div_iff₀ (by linarith)]
    have hX : Real.log (3 * finrankExp F) + normFinrank Δ ≤ θ / 32 := by linarith [hArithmeticIdentity_2.2.1]
    have h1 : (Real.log (3 * finrankExp F) + normFinrank Δ) * r ≤ ((r : ℝ) - 1) * θ := by
      nlinarith [mul_nonneg (sub_nonneg.2 hX) (by linarith : (0 : ℝ) ≤ r),
        mul_nonneg hValuePos_26 (by linarith : (0 : ℝ) ≤ 31 * r / 32 - 1)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hd.le])
  have hLogIdentity_207 : ∀ v : InfinitePlace F, s v - Real.log 3 ≤ Real.log (v (Y : F)) ∧ Real.log (v (Y : F)) ≤ s v :=
    fun v => logBound_396 (valuePos_54 hY0Impl v) (hYbEqLam v)
  have hCBoundIdentity : varLocalHeight Y ≤ θ := cBound_14 hY0Impl hValuePos_26 fun v => (hLogIdentity_207 v).2.trans (hMinLeIffIdentity v)
  have hc0 : Δ * Y ^ r ≠ 0 := mul_ne_zero hΔ (pow_ne_zero _ hY0Impl)
  have hNLePow_3 := Arithmetic.AllDegreesForm.BinaryForms.DataImpl.finrankFinrankPos_5 F Δ (Y ^ r) hΔ (pow_ne_zero _ hY0Impl)
  have hArithmeticIdentity_8 := Arithmetic.AllDegreesForm.BinaryForms.DataImpl.finrankFinrankPos_5 F Y Y hY0Impl hY0Impl
  obtain ⟨n, hcnImpl, hn0Impl, hnb⟩ := infinitePlaceDistinct_3 hB hc0
    (fun _ => Real.exp (((r : ℝ) + 1) * θ - r * Real.log 3)) (fun _ => Real.exp_pos _) (by
      simp only [Real.log_exp, ← Finset.sum_mul, hmult]
      rw [hNLePow_3.2.2.1, hArithmeticIdentity_8.2.2.2.1 r]
      have h2 : (r : ℝ) * Real.log 3 ≤ r * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h3 : (r : ℝ) * normFinrank Y ≤ r * θ := mul_le_mul_of_nonneg_left (hArithmeticIdentity_8.2.1.trans hCBoundIdentity) (by linarith)
      have hinImpl : Real.log (3 * finrankExp F) + (normFinrank Δ + r * normFinrank Y) ≤
          ((r : ℝ) + 1) * θ - r * Real.log 3 := by linarith [hArithmeticIdentity_2.2.1]
      exact mul_le_mul_of_nonneg_left hinImpl hd.le)
  have naturalInProof_40 : ∀ v : InfinitePlace F, ((r : ℝ) + 1) * θ - r * Real.log 3 - Real.log 3 ≤ Real.log (v (n : F)) ∧
      Real.log (v (n : F)) ≤ ((r : ℝ) + 1) * θ - r * Real.log 3 :=
    fun v => logBound_396 (valuePos_54 hn0Impl v) (hnb v)
  obtain ⟨ε, rfl⟩ := hcnImpl
  have hε0 : ε ≠ 0 := right_ne_zero_of_mul hn0Impl
  set E : 𝓞 F := Δ * ε * aevalNeIdeal j a b with hE
  have hE0 : E ≠ 0 := mul_ne_zero (mul_ne_zero hΔ hε0) hl
  have hrel : Δ * Y ^ r * ε * aevalNeIdeal j a b = Y ^ r * E := by rw [hE]; ring
  have hLogEqBy_93 : ∀ v : InfinitePlace F, Real.log (v (E : F)) ≤ 2 * θ := by
    intro v
    have h := congrArg (fun z : 𝓞 F => Real.log (v (z : F))) hrel
    rw [logIdentity_125 v hn0Impl hl, logIdentity_125 v (pow_ne_zero _ hY0Impl) hE0, logIdentity_126] at h
    have h4 := mul_le_mul_of_nonneg_left (hLogIdentity_207 v).1 (by linarith : (0 : ℝ) ≤ r)
    have := hrs v
    have := (naturalInProof_40 v).2
    linarith
  have hw : FrameTopSideSideData.expBound ((j, none) : FrameTopSideSideData r) = ![1, 2, r + 1] := rfl
  have he : FrameTopSideSideData.e ((j, none) : FrameTopSideSideData r) = r := rfl
  refine ⟨![Y, E, Δ * Y ^ r * ε], ⟨fun i => ?_, ?_⟩, fun v => ⟨?_, ?_⟩⟩
  · rw [hw]
    fin_cases i
    · exact ⟨hY0Impl, hPosLog_3, by simpa using hCBoundIdentity⟩
    · exact ⟨hE0, (show Δ ∣ E from ⟨ε * aevalNeIdeal j a b, by rw [hE]; ring⟩), by simpa using cBound_14 hE0 (by linarith) hLogEqBy_93⟩
    · refine ⟨hn0Impl, (show Δ ∣ Δ * Y ^ r * ε from ⟨Y ^ r * ε, by ring⟩), ?_⟩
      have := cBound_14 hn0Impl (by nlinarith : 0 ≤ ((r : ℝ) + 1) * θ) fun v =>
        (naturalInProof_40 v).2.trans (by nlinarith)
      simpa using this
  · show Δ * Y ^ r * ε * aevalNeIdeal j a b = Y ^ (FrameTopSideSideData.e ((j, none) : FrameTopSideSideData r)) * E
    rw [he, hrel]
  · show (r : ℝ) * Real.log (v (Y : F)) ≤ _
    have := mul_le_mul_of_nonneg_left (hLogIdentity_207 v).2 (by linarith : (0 : ℝ) ≤ r)
    linarith [hrs v]
  · show _ ≤ Real.log (v ((Δ * Y ^ r * ε : 𝓞 F) : F))
    have := (naturalInProof_40 v).1
    nlinarith [mul_le_mul_of_nonneg_left realInProof_36 (by linarith : (0 : ℝ) ≤ r + 1)]

end Arithmetic.Flat.One
