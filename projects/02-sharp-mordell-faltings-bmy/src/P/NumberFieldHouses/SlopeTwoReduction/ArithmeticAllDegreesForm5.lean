import P.NumberFieldHouses.SlopeTwoReduction.Count
import P.NumberFieldHouses.BinaryFormHouses.InfinitePlaceMax
import P.NumberFieldHouses.SlopeTwoReduction.FinrankBoundValueNonneg
import P.NumberFieldHouses.SlopeTwoReduction.FinrankFinrankPos
import P.NumberFieldHouses.BinaryFormHouses.HySumAddDistrib
import P.NumberFieldHouses.IdealNormBounds.FinrankCastPos

open scoped BigOperators nonZeroDivisors
noncomputable section
namespace Arithmetic.Flat.One
open NumberField modularFormCard Arithmetic.AllDegreesForm Module IsDedekindDomain

namespace MvPolynomialNatDegreeCondition_2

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

private theorem logBound_46 {x : 𝓞 F} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : InfinitePlace F, v (x : F) ≤ Real.exp c) : varLocalHeight x ≤ c := by
  unfold varLocalHeight
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
  exact max_le (Real.one_le_exp hc) (houseLeR h)

omit [NumberField F] in
private theorem valuePos_54 {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : 0 < v (x : F) :=
  InfinitePlace.pos_iff.2 (by exact_mod_cast hx)

omit [NumberField F] in
private theorem valueNonneg_135 (v : InfinitePlace F) (x : F) : 0 ≤ v x :=
  (norm_nonneg _).trans_eq (InfinitePlace.norm_embedding_eq v x)

omit [NumberField F] in
private theorem subLeMax (v : InfinitePlace F) (x y : F) : v (x - y) ≤ v x + v y := by
  rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq,
    map_sub]
  exact norm_sub_le _ _

omit [NumberField F] in
private theorem mulIdentity_1293 (v : InfinitePlace F) (x : F) : v (2 * x) = 2 * v x := by
  rw [map_mul]
  congr 1
  rw [← InfinitePlace.norm_embedding_eq, map_ofNat]
  norm_num

private theorem expBound_238 : (12 : ℝ) ≤ Real.exp 5 := by
  have h := Real.add_one_le_exp (5 / 2 : ℝ)
  have e : Real.exp 5 = Real.exp (5 / 2) * Real.exp (5 / 2) := by rw [← Real.exp_add]; norm_num
  nlinarith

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

end MvPolynomialNatDegreeCondition_2

open MvPolynomialNatDegreeCondition_2 in
theorem arithmeticAllDegreesForm_17 : ArithmeticCondition_30 := by
  intro hB F _ _ x Δ ν hx0 hx1 hΔ hν hFormHeightIdentity
  have hP : Arithmetic.BinaryForms.NumberFieldFinrankCondition_40 := Arithmetic.BinaryForms.hySumAddDistrib Arithmetic.F.finrankCastPos_2
  have hC := Arithmetic.AllDegreesForm.BinaryForms.DataImpl.finrankBoundValueNonneg
  have hμ : 2 ≤ finrankExp F := (hC F).2.1
  have h3μ : (0 : ℝ) < 3 * finrankExp F := by linarith
  have hmult : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h2 : (2 : 𝓞 F) ≠ 0 := fun h0 => two_ne_zero (α := F) (by exact_mod_cast congrArg (fun z : 𝓞 F => (z : F)) h0)
  have hc2Impl : ((2 : 𝓞 F) : F) = 2 := by norm_cast
  obtain ⟨p, q, hq0Impl, hx⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have hq : q ≠ 0 := nonZeroDivisors.ne_zero hq0Impl
  have hxe : x = (p : F) / q := hx.symm
  subst hxe
  have hQ : (q : F) ≠ 0 := by exact_mod_cast hq
  have hp : p ≠ 0 := by rintro rfl; apply hx0; simp
  obtain ⟨p₁, q₁, hq₁, hpq, hM, -⟩ := Arithmetic.AllDegreesForm.BinaryForms.DataImpl.infinitePlaceMax hB hP hC F p q hq
  have hMulIdentity_251 : (p₁ : F) * q = q₁ * p := by exact_mod_cast hpq
  have hQ₁ : (q₁ : F) ≠ 0 := by exact_mod_cast hq₁
  have hp₁ : p₁ ≠ 0 := by
    rintro rfl
    apply hp
    have : q₁ * p = 0 := by rw [← hpq]; ring
    exact (mul_eq_zero.1 this).resolve_left hq₁
  have hxF : (p : F) / q = (p₁ : F) / q₁ := by
    rw [div_eq_div_iff hQ hQ₁]; linear_combination -hMulIdentity_251
  have hSubDistinct_5 : q₁ - p₁ ≠ 0 := by
    intro h0
    apply hx1
    have e : (p₁ : F) = q₁ := by rw [sub_eq_zero] at h0; exact_mod_cast h0.symm
    rw [hxF, e, div_self hQ₁]
  set h := AbcStatement.ht ((p : F) / q) with hh
  have listHeightLog : 0 ≤ h := by rw [hh]; unfold AbcStatement.ht; positivity
  have hLogEqLogNonneg_77 : 0 ≤ Real.log (3 * finrankExp F) := Real.log_nonneg (by linarith)
  have hLogNonnegIdentity_2 : 0 ≤ varLocalHeight Δ := Real.log_nonneg (le_max_left _ _)
  have realInProof_32 : 0 ≤ ν := by linarith
  set θ := h + ν with hθ
  have hValuePos_26 : 0 ≤ θ := by linarith
  obtain ⟨M, hMdefImpl⟩ : ∃ M : InfinitePlace F → ℝ, M = fun w => max (w (p₁ : F)) (w (q₁ : F)) := ⟨_, rfl⟩
  have hENNRealIdentity : ∀ w, M w = max (w (p₁ : F)) (w (q₁ : F)) := fun w => by rw [hMdefImpl]
  have hM0Impl : ∀ w, 0 < M w := fun w => by rw [hENNRealIdentity]; exact lt_max_of_lt_right (valuePos_54 hq₁ w)
  have hP₁ : ∀ w, w (p₁ : F) ≤ M w := fun w => by rw [hENNRealIdentity]; exact le_max_left _ _
  have hLeMaxRightIdentity_37 : ∀ w, w (q₁ : F) ≤ M w := fun w => by rw [hENNRealIdentity]; exact le_max_right _ _
  have hM3 : ∀ w, M w ≤ 3 * finrankExp F * Real.exp h := fun w => by rw [hENNRealIdentity]; exact (hM w).2
  have hInfinitePlaceBound_2 : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (M w) ≤
      finrank ℚ F * (Real.log (3 * finrankExp F) + h) := by
    rw [← hmult, Finset.sum_mul]
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have e : Real.log (3 * finrankExp F) + h = Real.log (3 * finrankExp F * Real.exp h) := by
      rw [Real.log_mul h3μ.ne' (Real.exp_pos _).ne', Real.log_exp]
    rw [e]
    exact Real.log_le_log (hM0Impl w) (hM3 w)
  have hArithmeticIdentity_2 := Arithmetic.AllDegreesForm.BinaryForms.DataImpl.finrankFinrankPos_5 F Δ Δ hΔ hΔ
  have h4 : Real.log 4 ≤ 2 * Real.log (3 * finrankExp F) := by
    have := Real.log_le_log (by norm_num) (show (4 : ℝ) ≤ (3 * finrankExp F) ^ 2 by nlinarith)
    rw [Real.log_pow] at this; push_cast at this; linarith
  obtain ⟨u, hIsUnitEqWittVector, hu0, hubImpl⟩ := infinitePlaceDistinct_3 hB hΔ (fun w => Real.exp θ / (4 * M w))
      (fun w => div_pos (Real.exp_pos _) (by linarith [hM0Impl w])) (by
    have e : ∀ w : InfinitePlace F, (w.mult : ℝ) * Real.log (Real.exp θ / (4 * M w)) =
        (w.mult : ℝ) * (θ - Real.log 4) - (w.mult : ℝ) * Real.log (M w) := fun w => by
      rw [Real.log_div (Real.exp_pos _).ne' (by linarith [hM0Impl w]), Real.log_exp,
        Real.log_mul (by norm_num) (hM0Impl w).ne']; ring
    rw [Finset.sum_congr rfl fun w _ => e w, Finset.sum_sub_distrib, ← Finset.sum_mul, hmult]
    have hinImpl : (Real.log (3 * finrankExp F) + normFinrank Δ) + (Real.log (3 * finrankExp F) + h) ≤
        θ - Real.log 4 := by linarith [hArithmeticIdentity_2.2.1]
    nlinarith [mul_le_mul_of_nonneg_left hinImpl hd.le])
  have finsuppSingle_53 : ∀ (w : InfinitePlace F) (z : 𝓞 F), w (z : F) ≤ 4 * M w →
      w ((u * z : 𝓞 F) : F) ≤ Real.exp θ := by
    intro w z hz
    have e : ((u * z : 𝓞 F) : F) = (u : F) * z := by norm_cast
    rw [e, map_mul]
    calc w (u : F) * w (z : F) ≤ (Real.exp θ / (4 * M w)) * (4 * M w) :=
          mul_le_mul (hubImpl w).2 hz (valueNonneg_135 w _) (by have := hM0Impl w; positivity)
      _ = Real.exp θ := div_mul_cancel₀ _ (mul_pos four_pos (hM0Impl w)).ne'
  have hbq : ∀ w : InfinitePlace F, w ((q₁ : 𝓞 F) : F) ≤ 4 * M w := fun w => by linarith [hLeMaxRightIdentity_37 w, hM0Impl w]
  have hMulIdentity_268 : ∀ w : InfinitePlace F, w ((2 * p₁ : 𝓞 F) : F) ≤ 4 * M w := fun w => by
    have e : ((2 * p₁ : 𝓞 F) : F) = 2 * (p₁ : F) := by rw [← hc2Impl]; norm_cast
    rw [e, mulIdentity_1293]; linarith [hP₁ w, hM0Impl w]
  have hMulIdentity_391 : ∀ w : InfinitePlace F, w ((2 * q₁ : 𝓞 F) : F) ≤ 4 * M w := fun w => by
    have e : ((2 * q₁ : 𝓞 F) : F) = 2 * (q₁ : F) := by rw [← hc2Impl]; norm_cast
    rw [e, mulIdentity_1293]; linarith [hLeMaxRightIdentity_37 w, hM0Impl w]
  have hMulIdentity_521 : ∀ w : InfinitePlace F, w ((2 * (q₁ - p₁) : 𝓞 F) : F) ≤ 4 * M w := fun w => by
    have e : ((2 * (q₁ - p₁) : 𝓞 F) : F) = 2 * ((q₁ : F) - p₁) := by rw [← hc2Impl]; norm_cast
    rw [e, mulIdentity_1293]; linarith [hLeMaxRightIdentity_37 w, hP₁ w, subLeMax w (q₁ : F) (p₁ : F)]
  have hba : ∀ w : InfinitePlace F, w ((q₁ - 2 * p₁ : 𝓞 F) : F) ≤ 4 * M w := fun w => by
    have e : ((q₁ - 2 * p₁ : 𝓞 F) : F) = (q₁ : F) - 2 * p₁ := by rw [← hc2Impl]; norm_cast
    rw [e]
    have := subLeMax w (q₁ : F) (2 * p₁)
    rw [mulIdentity_1293] at this
    linarith [hLeMaxRightIdentity_37 w, hP₁ w, hM0Impl w]
  have hLogBound_36 : ∀ j : Fin 3, aevalNeIdeal j (u * (q₁ - 2 * p₁)) (u * q₁) =
      ![u * q₁, u * (2 * p₁), u * (2 * (q₁ - p₁))] j := by
    intro j; fin_cases j <;> simp [aevalNeIdeal, pNeNatDegree] <;> ring
  refine ⟨u * (q₁ - 2 * p₁), u * q₁, ⟨⟨?_, ?_⟩, ⟨dvd_mul_of_dvd_left hIsUnitEqWittVector _, dvd_mul_of_dvd_left hIsUnitEqWittVector _, hΔ, ?_⟩,
    ⟨logBound_46 hValuePos_26 fun w => finsuppSingle_53 w _ (hba w), ?_⟩, ?_⟩, ?_⟩
  · have e1 : ((u * q₁ - u * (q₁ - 2 * p₁) : 𝓞 F) : F) = 2 * ((u : F) * p₁) := by rw [← hc2Impl]; norm_cast; ring
    have e2 : ((u * q₁ : 𝓞 F) : F) = (u : F) * q₁ := by norm_cast
    rw [hxF, e1, e2]; field_simp
  · intro j; rw [hLogBound_36 j]; fin_cases j
    exacts [mul_ne_zero hu0 hq₁, mul_ne_zero hu0 (mul_ne_zero h2 hp₁), mul_ne_zero hu0 (mul_ne_zero h2 hSubDistinct_5)]
  · linarith
  · intro j; rw [hLogBound_36 j]; fin_cases j
    exacts [logBound_46 hValuePos_26 fun w => finsuppSingle_53 w _ (hbq w), logBound_46 hValuePos_26 fun w => finsuppSingle_53 w _ (hMulIdentity_268 w),
      logBound_46 hValuePos_26 fun w => finsuppSingle_53 w _ (hMulIdentity_521 w)]
  · intro w
    have singleIdentity : ((u * (q₁ - 2 * p₁) : 𝓞 F) : F) = (u : F) * ((q₁ : F) - 2 * p₁) := by rw [← hc2Impl]; norm_cast
    have evalIdentity : ((u * q₁ : 𝓞 F) : F) = (u : F) * q₁ := by norm_cast
    rw [singleIdentity, evalIdentity, map_mul, map_mul, ← mul_max_of_nonneg _ _ (valueNonneg_135 w _)]
    have hAevalEqZero : M w ≤ max (w ((q₁ : F) - 2 * p₁)) (w (q₁ : F)) := by
      rw [hENNRealIdentity]
      refine max_le ?_ (le_max_right _ _)
      have h1 := subLeMax w (q₁ : F) ((q₁ : F) - 2 * p₁)
      rw [sub_sub_cancel, mulIdentity_1293] at h1
      linarith [le_max_left (w ((q₁ : F) - 2 * p₁)) (w (q₁ : F)),
        le_max_right (w ((q₁ : F) - 2 * p₁)) (w (q₁ : F))]
    have hNeIdentity := (hM0Impl w).ne'
    have hlowImpl : Real.exp θ / 12 ≤ w (u : F) * M w := by
      calc Real.exp θ / 12 = Real.exp θ / (4 * M w) / 3 * M w := by field_simp; ring
        _ ≤ w (u : F) * M w := mul_le_mul_of_nonneg_right (hubImpl w).1 (hM0Impl w).le
    calc Real.exp (θ - 5) = Real.exp θ / Real.exp 5 := Real.exp_sub _ _
      _ ≤ Real.exp θ / 12 := div_le_div_of_nonneg_left (Real.exp_pos _).le (by norm_num) expBound_238
      _ ≤ w (u : F) * M w := hlowImpl
      _ ≤ _ := mul_le_mul_of_nonneg_left hAevalEqZero (valueNonneg_135 w _)
  · have hClosedBallMembership : u * (2 * q₁) ≠ 0 := mul_ne_zero hu0 (mul_ne_zero h2 hq₁)
    have hIdealEqBy_2 : Ideal.span {u * (2 * p₁), u * (2 * q₁)} ≤ Ideal.span {u * (q₁ - 2 * p₁), u * q₁} := by
      rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨Ideal.mem_span_pair.2 ⟨-1, 1, by ring⟩, Ideal.mem_span_pair.2 ⟨0, 2, by ring⟩⟩
    have hIdealEqBy : 0 < Ideal.absNorm (Ideal.span {u * (2 * p₁), u * (2 * q₁)}) := by
      exact_mod_cast Arithmetic.AllDegreesForm.BinaryForms.DataImpl.NumberFieldInfinitePlaceCondition_10.idealStrictBound_2 hClosedBallMembership
    have hNle : (Ideal.absNorm (Ideal.span {u * (q₁ - 2 * p₁), u * q₁}) : ℝ) ≤
        Ideal.absNorm (Ideal.span {u * (2 * p₁), u * (2 * q₁)}) := by
      exact_mod_cast Nat.le_of_dvd hIdealEqBy (Ideal.absNorm_dvd_absNorm_of_le hIdealEqBy_2)
    have hpos : (0 : ℝ) < Ideal.absNorm (Ideal.span {u * (q₁ - 2 * p₁), u * q₁}) :=
      Arithmetic.AllDegreesForm.BinaryForms.DataImpl.NumberFieldInfinitePlaceCondition_10.idealStrictBound_2 (mul_ne_zero hu0 hq₁)
    have key := hP F (u * (2 * p₁)) (u * (2 * q₁)) hClosedBallMembership
    have logHeightLeNum : ((u * (2 * p₁) : 𝓞 F) : F) / ((u * (2 * q₁) : 𝓞 F) : F) = (p : F) / q := by
      have e1 : ((u * (2 * p₁) : 𝓞 F) : F) = (u : F) * (2 * p₁) := by rw [← hc2Impl]; norm_cast
      have e2 : ((u * (2 * q₁) : 𝓞 F) : F) = (u : F) * (2 * q₁) := by rw [← hc2Impl]; norm_cast
      rw [div_eq_div_iff (by exact_mod_cast hClosedBallMembership) hQ, e1, e2]; linear_combination (2 * (u : F)) * hMulIdentity_251
    rw [logHeightLeNum, ← hh] at key
    have hmax : ∀ w : InfinitePlace F,
        Real.log (max (w ((u * (2 * p₁) : 𝓞 F) : F)) (w ((u * (2 * q₁) : 𝓞 F) : F))) ≤ θ := by
      intro w
      rw [Real.log_le_iff_le_exp (lt_max_of_lt_right (valuePos_54 hClosedBallMembership w))]
      exact max_le (finsuppSingle_53 w _ (hMulIdentity_268 w)) (finsuppSingle_53 w _ (hMulIdentity_391 w))
    have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) *
        Real.log (max (w ((u * (2 * p₁) : 𝓞 F) : F)) (w ((u * (2 * q₁) : 𝓞 F) : F))) ≤ finrank ℚ F * θ := by
      rw [← hmult, Finset.sum_mul]
      exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hmax w) (Nat.cast_nonneg _)
    have hFinrankIdentity_4 : finrank ℚ F * θ = finrank ℚ F * h + finrank ℚ F * ν := by rw [hθ]; ring
    calc Real.log (Ideal.absNorm (Ideal.span {u * (q₁ - 2 * p₁), u * q₁}) : ℝ)
        ≤ Real.log (Ideal.absNorm (Ideal.span {u * (2 * p₁), u * (2 * q₁)}) : ℝ) := Real.log_le_log hpos hNle
      _ ≤ finrank ℚ F * (ν + 1) := by nlinarith

end Arithmetic.Flat.One
