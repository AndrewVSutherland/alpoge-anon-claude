import P.NumberFieldHouses.SlopeTwoReduction.SlopeTwoWithCondition
import P.NumberFieldHouses.BinaryFormHouses.InfinitePlaceMax
import P.NumberFieldHouses.SlopeTwoReduction.FinrankBoundValueNonneg
import P.NumberFieldHouses.SlopeTwoReduction.ExpOneLeExp
import P.NumberFieldHouses.BinaryFormHouses.HySumAddDistrib
import P.NumberFieldHouses.IdealNormBounds.FinrankCastPos

open scoped BigOperators nonZeroDivisors
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction
open NumberField modularFormCard Arithmetic.AllDegreesForm Module IsDedekindDomain

namespace MvPolynomialNatDegreeCondition_2

variable {F : Type} [Field F] [NumberField F]

theorem botDistinct_2 : idealInProof_15 F ≠ ⊥ := by
  have hD : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hR : (differentIdeal ℤ (𝓞 F)).radical ≠ ⊥ := fun h => hD (le_bot_iff.1 (h ▸ Ideal.le_radical))
  intro h
  rcases Ideal.mul_eq_bot.1 h with h | h
  · exact hD h
  · exact hR h

theorem logLeFinrank_11 :
    Real.log (Ideal.absNorm (idealInProof_15 F)) ≤ 2 * (finrank ℚ F * cfInProof F) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hDn : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) = (discr F).natAbs :=
    NumberField.absNorm_differentIdeal (K := F) (𝒪 := 𝓞 F)
  have hNNRealIdentity : 0 < Ideal.absNorm (differentIdeal ℤ (𝓞 F)) := by
    rw [hDn]; exact Int.natAbs_pos.2 (discr_ne_zero F)
  have hR : Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical ≤ Ideal.absNorm (differentIdeal ℤ (𝓞 F)) :=
    Nat.le_of_dvd hNNRealIdentity (Ideal.absNorm_dvd_absNorm_of_le Ideal.le_radical)
  have hIdealEqPosOfNeZero : 0 < Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical :=
    Nat.pos_of_ne_zero (by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact fun h => (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 F)) (le_bot_iff.1 (h ▸ Ideal.le_radical)))
  have differentiableOnEqExp : Real.log (Ideal.absNorm (differentIdeal ℤ (𝓞 F))) = finrank ℚ F * cfInProof F := by
    rw [cfInProof, hDn, Nat.cast_natAbs, Int.cast_abs, mul_div_cancel₀ _ hd.ne']
  unfold idealInProof_15
  rw [map_mul, Nat.cast_mul, Real.log_mul (by exact_mod_cast hNNRealIdentity.ne') (by exact_mod_cast hIdealEqPosOfNeZero.ne'), differentiableOnEqExp]
  have : Real.log (Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical) ≤ finrank ℚ F * cfInProof F := by
    rw [← differentiableOnEqExp]
    exact Real.log_le_log (by exact_mod_cast hIdealEqPosOfNeZero) (by exact_mod_cast hR)
  linarith

end MvPolynomialNatDegreeCondition_2


open MvPolynomialNatDegreeCondition_2 Arithmetic.AllDegreesForm.BinaryForms.DataImpl.NumberFieldInfinitePlaceCondition_10 Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition.IdealBirationalCondition in
theorem arithmeticAllDegreesForm_17 : ArithmeticCondition_30 := by
  intro hB F _ _ x hx0 hx1
  have hP : Arithmetic.BinaryForms.NumberFieldFinrankCondition_40 := Arithmetic.BinaryForms.hySumAddDistrib Arithmetic.F.finrankCastPos_2
  obtain ⟨hByIdentity_16, coeffFinsupp_4, -⟩ := Arithmetic.AllDegreesForm.BinaryForms.DataImpl.finrankBoundValueNonneg F
  obtain ⟨p, q, hq0Impl, hx⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have hq : q ≠ 0 := nonZeroDivisors.ne_zero hq0Impl
  have hxe : x = (p : F) / q := hx.symm
  subst hxe
  have hCardIdentity_5 : (q : F) ≠ 0 := by exact_mod_cast hq
  have hpF : (p : F) ≠ 0 := by
    intro h; apply hx0; rw [h, zero_div]
  have hSubDistinct_8 : (q : F) - p ≠ 0 := by
    intro h; apply hx1; rw [sub_eq_zero] at h; rw [h, div_self hpF]
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 0 < finrankExp F := by linarith
  have hFinrankIdentity : 0 ≤ AbcStatement.ht ((p : F) / q) := by unfold AbcStatement.ht; positivity
  have hfsImpl : 0 ≤ logFinrank_4 2 F := by unfold logFinrank_4; positivity
  have hMPos : ∀ w : InfinitePlace F, 0 < max (w (p : F)) (w (q : F)) := fun w =>
    lt_max_of_lt_right (w.pos_iff.2 hCardIdentity_5)
  have pairInProof_27 := hP F p q hq
  have hm : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  obtain ⟨N, hXIdentity_2⟩ : ∃ N : InfinitePlace F → ℝ, N = fun w => Real.exp (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 2 -
      Real.log (finrankExp F) - Real.log (max (w (p : F)) (w (q : F)))) := ⟨_, rfl⟩
  have hNM : ∀ w, finrankExp F * N w * max (w (p : F)) (w (q : F)) =
      Real.exp (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 2) := by
    intro w
    rw [hXIdentity_2]; dsimp only
    rw [Real.exp_sub (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 2 - Real.log (finrankExp F)),
      Real.exp_sub (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 2), Real.exp_log hμ, Real.exp_log (hMPos w)]
    have := (hMPos w).ne'
    field_simp
  have hprodImpl : ∏ w, N w ^ w.mult = Real.exp (finrank ℚ F * (logFinrank_4 2 F - 2 - Real.log (finrankExp F))) *
      ((Ideal.absNorm (Ideal.span {p, q}) : ℕ) : ℝ)⁻¹ := by
    rw [hXIdentity_2]
    calc ∏ w : InfinitePlace F, Real.exp (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 2 -
          Real.log (finrankExp F) - Real.log (max (w (p : F)) (w (q : F)))) ^ w.mult
        = ∏ w : InfinitePlace F, Real.exp ((w.mult : ℝ) * (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 2 -
          Real.log (finrankExp F) - Real.log (max (w (p : F)) (w (q : F))))) :=
          Finset.prod_congr rfl fun w _ => (Real.exp_nat_mul _ _).symm
      _ = Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 2 -
          Real.log (finrankExp F) - Real.log (max (w (p : F)) (w (q : F))))) := (Real.exp_sum _ _).symm
      _ = Real.exp (finrank ℚ F * (logFinrank_4 2 F - 2 - Real.log (finrankExp F)) -
            Real.log ((Ideal.absNorm (Ideal.span {p, q}) : ℕ) : ℝ)) := by
          congr 1
          simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hm]
          linarith
      _ = _ := by rw [Real.exp_sub, Real.exp_log (idealStrictBound_2 hq), div_eq_mul_inv]
  have hSneImpl : (Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := idealNeZero_5 hq
  have hJne : (Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (idealInProof_15 F : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
    mul_ne_zero (inv_ne_zero hSneImpl) (FractionalIdeal.coeIdeal_ne_zero.2 botDistinct_2)
  have hnorm : ((FractionalIdeal.absNorm ((Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
      (idealInProof_15 F : FractionalIdeal (𝓞 F)⁰ F)) : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult := by
    rw [hprodImpl, map_mul, Rat.cast_mul, fractionalIdealEqIdeal, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast]
    have hpos : (0 : ℝ) < Ideal.absNorm (idealInProof_15 F) := by
      exact_mod_cast Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact botDistinct_2)
    have hLogIdentity_23 : Real.log (finrankExp F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + cfInProof F := by
      unfold finrankExp
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by norm_num) (by positivity),
        Real.log_pow, Real.log_exp]
      push_cast; ring
    have hl2Impl : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have hLdNonneg : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
    have key : 2 * cfInProof F ≤ logFinrank_4 2 F - 2 - Real.log (finrankExp F) := by
      rw [hLogIdentity_23]; unfold logFinrank_4; push_cast
      nlinarith [sq_nonneg (Real.log (finrank ℚ F))]
    have hle : ((Ideal.absNorm (idealInProof_15 F) : ℕ) : ℝ) ≤
        Real.exp (finrank ℚ F * (logFinrank_4 2 F - 2 - Real.log (finrankExp F))) := by
      rw [← Real.exp_log hpos]
      refine Real.exp_le_exp.2 (le_trans logLeFinrank_11 ?_)
      nlinarith [mul_le_mul_of_nonneg_left key hd.le]
    exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right hle (inv_nonneg.2 (Nat.cast_nonneg _)))
  obtain ⟨u, hu, hw⟩ := hB F _ N hJne (fun w => by rw [hXIdentity_2]; exact Real.exp_pos _) hnorm
  have hJSubsetIci : (Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (idealInProof_15 F : FractionalIdeal (𝓞 F)⁰ F) *
      (Ideal.span {p, q} : FractionalIdeal (𝓞 F)⁰ F) = (idealInProof_15 F : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [mul_right_comm, inv_mul_cancel₀ hSneImpl, one_mul]
  have hmemS : ∀ y : 𝓞 F, y ∈ Ideal.span {p, q} → u * y ∈ (idealInProof_15 F : FractionalIdeal (𝓞 F)⁰ F) := by
    intro y hy
    rw [← hJSubsetIci]
    exact FractionalIdeal.mul_mem_mul hu ((FractionalIdeal.mem_coeIdeal _).2 ⟨y, hy, rfl⟩)
  obtain ⟨a, hALeL, ha⟩ := (FractionalIdeal.mem_coeIdeal _).1 (hmemS p (Ideal.subset_span (by simp)))
  obtain ⟨c, hAlgebraMapLeT, hc⟩ := (FractionalIdeal.mem_coeIdeal _).1 (hmemS q (Ideal.subset_span (by simp)))
  have ha' : (a : F) = u * p := ha
  have hc' : (c : F) = u * q := hc
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hNpos : ∀ w, 0 < N w := fun w => by rw [hXIdentity_2]; exact Real.exp_pos _
  have hu0 : u ≠ 0 := by
    intro h0
    have := (hw w₀).1
    rw [h0, map_zero] at this
    nlinarith [hNpos w₀]
  have hU : ∀ w : InfinitePlace F, Real.exp (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 2) ≤
      w u * max (w (p : F)) (w (q : F)) ∧ w u * max (w (p : F)) (w (q : F)) ≤
      3 * Real.exp (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 2) := by
    intro w
    rw [← hNM w]
    exact ⟨mul_le_mul_of_nonneg_right (hw w).1 (hMPos w).le,
      by nlinarith [mul_le_mul_of_nonneg_right (hw w).2 (hMPos w).le]⟩
  have hwa : ∀ w : InfinitePlace F, w (a : F) = w u * w (p : F) := fun w => by rw [ha', map_mul]
  have hwc : ∀ w : InfinitePlace F, w (c : F) = w u * w (q : F) := fun w => by rw [hc', map_mul]
  have hMaxIdentity_52 : ∀ w : InfinitePlace F, max (w (a : F)) (w (c : F)) = w u * max (w (p : F)) (w (q : F)) :=
    fun w => by rw [hwa, hwc, mul_max_of_nonneg _ _ (apply_nonneg w u)]
  have hExpIdentity_97 : ∀ w : InfinitePlace F, w (a : F) ≤ 3 * Real.exp (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 2) :=
    fun w => le_trans (by rw [← hMaxIdentity_52]; exact le_max_left _ _) (hU w).2
  have hExpIdentity_90 : ∀ w : InfinitePlace F, w (c : F) ≤ 3 * Real.exp (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 2) :=
    fun w => le_trans (by rw [← hMaxIdentity_52]; exact le_max_right _ _) (hU w).2
  have hSubIdentity_27 : ((c - a : 𝓞 F) : F) = (c : F) - a := by push_cast; ring
  have hwb : ∀ w : InfinitePlace F, w ((c - a : 𝓞 F) : F) ≤ w (c : F) + w (a : F) := by
    intro w
    rw [hSubIdentity_27, sub_eq_add_neg]
    calc w ((c : F) + -(a : F)) ≤ w (c : F) + w (-(a : F)) := AbsoluteValue.add_le _ _ _
      _ = w (c : F) + w (a : F) := congrArg (w (c : F) + ·) (AbsoluteValue.map_neg w.1 (a : F))
  have hca : ∀ w : InfinitePlace F, w (c : F) ≤ w (a : F) + w ((c - a : 𝓞 F) : F) := by
    intro w
    have : (c : F) = (a : F) + ((c - a : 𝓞 F) : F) := by rw [hSubIdentity_27]; ring
    calc w (c : F) = w ((a : F) + ((c - a : 𝓞 F) : F)) := by rw [← this]
      _ ≤ _ := AbsoluteValue.add_le _ _ _
  have hValuePos_26 : 0 ≤ AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F := by linarith
  have he : Real.exp (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F) =
      Real.exp (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 2) * (Real.exp 1 * Real.exp 1) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have he1 := Real.exp_one_gt_d9
  have hE0 := Real.exp_pos (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 2)
  have h6Impl : 6 * Real.exp (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 2) ≤
      Real.exp (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F) := by
    have memComplSingletonIff_3 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) he1
    have hExpIdentity_16 : (6 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith [memComplSingletonIff_3]
    rw [he, mul_comm 6]; exact mul_le_mul_of_nonneg_left hExpIdentity_16 hE0.le
  have hlh : ∀ z : 𝓞 F, (∀ w : InfinitePlace F, w (z : F) ≤ 6 * Real.exp (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 2)) →
      varLocalHeight z ≤ AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F := by
    intro z hz
    have := logBound_21 (Real.one_le_exp hValuePos_26) (houseLeB fun w => (hz w).trans h6Impl)
    rwa [Real.log_exp] at this
  have hac : a + (c - a) = c := add_sub_cancel a c
  refine ⟨a, c - a, ⟨?_, ?_⟩, ⟨hALeL, Ideal.sub_mem _ hAlgebraMapLeT hALeL⟩, ⟨?_, ?_, ?_, ?_⟩, fun w => ?_⟩
  · rw [hac, hc', ha']
    field_simp
  · rw [hac]
    intro h
    have h' : ((a * (c - a) * c : 𝓞 F) : F) = 0 := by rw [h]; rfl
    have hNeInProof : u * p * (u * (q - p)) * (u * q) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hu0 hpF) (mul_ne_zero hu0 hSubDistinct_8)) (mul_ne_zero hu0 hCardIdentity_5)
    apply hNeInProof
    rw [← h']
    push_cast
    simp only [ha, hc, ha', hc']
    ring
  · exact hlh a fun w => by linarith [hExpIdentity_97 w]
  · exact hlh (c - a) fun w => by linarith [hwb w, hExpIdentity_97 w, hExpIdentity_90 w]
  · rw [hac]; exact hlh c fun w => by linarith [hExpIdentity_90 w]
  · linarith
  · have hE : Real.exp (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 3) * 2 ≤
        Real.exp (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 2) := by
      have : Real.exp (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 2) =
          Real.exp (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 3) * Real.exp 1 := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      nlinarith [Real.exp_pos (AbcStatement.ht ((p : F) / q) + logFinrank_4 2 F - 3)]
    by_contra hlt
    push_neg at hlt
    have h1 := (max_lt_iff.1 hlt).1
    have h2 := (max_lt_iff.1 hlt).2
    have h3 := hca w
    have h4 := (hU w).1
    rw [← hMaxIdentity_52] at h4
    rcases le_max_iff.1 h4 with h5 | h5 <;> linarith

end Arithmetic.Flat.SlopeTwoReduction
