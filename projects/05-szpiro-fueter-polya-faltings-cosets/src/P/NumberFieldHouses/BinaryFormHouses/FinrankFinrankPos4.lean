import P.NumberFieldHouses.BinaryFormHouses.ArithmeticCondition

noncomputable section
namespace Arithmetic.BinaryForms
open NumberField Module Arithmetic.modularFormCard Arithmetic.F

namespace ArithmeticCondition_390

variable {F : Type} [Field F] [NumberField F]

theorem oneLeLogDiscr_5 : 1 ≤ logDiscr F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold logDiscr
  linarith

theorem houseBound (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  have h := norm_le_pi_norm (canonicalEmbedding F x) w.embedding
  simpa [house] using h

theorem lBound_3 {x : 𝓞 F} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L) : varLocalHeight x ≤ L := by
  have h1 : house (x : F) ≤ Real.exp L := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos L).le).2 fun φ => ?_
    have := h (InfinitePlace.mk φ)
    simpa using this
  have h2 : max 1 (house (x : F)) ≤ Real.exp L := max_le (Real.one_le_exp hL) h1
  unfold varLocalHeight
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp L) :=
        Real.log_le_log (by positivity) h2
    _ = L := Real.log_exp L

theorem logBound_485 (x : 𝓞 F) (hx : x ≠ 0) (w : InfinitePlace F) :
    Real.log (w (x : F)) ≤ varLocalHeight x := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have hpos : 0 < w (x : F) := InfinitePlace.pos_iff.2 hx'
  unfold varLocalHeight
  exact Real.log_le_log hpos ((houseBound w _).trans (le_max_right _ _))

theorem infinitePlaceEqZero_6 (x : 𝓞 F) (hx : x ≠ 0) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) = normFinrank x := by
  have hx' : (x : F) ≠ 0 := by exact_mod_cast hx
  have h1 := InfinitePlace.prod_eq_abs_norm (x : F)
  have h2 : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  rw [← h2] at h1
  push_cast at h1
  unfold normFinrank
  rw [← h1, Real.log_prod (fun w _ => pow_ne_zero _ (InfinitePlace.pos_iff.2 hx').ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]

theorem infinitePlaceEqFinrank_17 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq

omit [NumberField F] in
theorem multBound_4 (w : InfinitePlace F) : (1 : ℝ) ≤ w.mult := by
  unfold InfinitePlace.mult
  split_ifs <;> norm_num

omit [NumberField F] in
theorem kIdentity_4 (w : InfinitePlace F) (k : ℕ) : w (k : F) = k := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

end ArithmeticCondition_390

open ArithmeticCondition_390 in
theorem finrankFinrankPos_36 : ArithmeticCondition_390 := by
  classical
  intro matrixCondition_93 cardFinset_4 F _ _ r hr y hy
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hy' : (y : F) ≠ 0 := by exact_mod_cast hy
  have valuationCondition_92 := (cardFinset_4 F y y).2.2.2.2.2.1 hy
  have inlInr : 0 ≤ normFinrank y := valuationCondition_92.1
  have hOneLeLogDiscr : 1 ≤ logDiscr F := oneLeLogDiscr_5
  set g : InfinitePlace F → ℝ := fun w => (normFinrank y / finrank ℚ F - Real.log (w (y : F))) / r with finitePlaceLog_9
  have hrgImpl : ∀ w : InfinitePlace F, (r : ℝ) * g w = normFinrank y / finrank ℚ F - Real.log (w (y : F)) := by
    intro w
    simp only [finitePlaceLog_9]
    field_simp
  have hg : ∑ w : InfinitePlace F, (w.mult : ℝ) * g w = 0 := by
    have e1 : ∀ w : InfinitePlace F, (w.mult : ℝ) * g w =
        ((w.mult : ℝ) * (normFinrank y / finrank ℚ F) - (w.mult : ℝ) * Real.log (w (y : F))) / r := by
      intro w; simp only [finitePlaceLog_9]; ring
    rw [Finset.sum_congr rfl (fun w _ => e1 w), ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.sum_mul, infinitePlaceEqFinrank_17, infinitePlaceEqZero_6 y hy]
    have : (finrank ℚ F : ℝ) * (normFinrank y / finrank ℚ F) = normFinrank y := by field_simp
    rw [this, sub_self, zero_div]
  have hbase : ∑ w : InfinitePlace F, (w.mult : ℝ) * (logDiscr F + g w) = finrank ℚ F * logDiscr F := by
    have : ∑ w : InfinitePlace F, (w.mult : ℝ) * (logDiscr F + g w) =
        (∑ w : InfinitePlace F, (w.mult : ℝ)) * logDiscr F + ∑ w : InfinitePlace F, (w.mult : ℝ) * g w := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      ring
    rw [this, infinitePlaceEqFinrank_17, hg, add_zero]
  have hprodImpl : (Ideal.absNorm (⊤ : Ideal (𝓞 F)) : ℝ) ≤ ∏ w : InfinitePlace F, Real.exp (g w) ^ w.mult := by
    have : ∏ w : InfinitePlace F, Real.exp (g w) ^ w.mult =
        Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * g w) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [← Real.exp_nat_mul]
    rw [this, hg, Real.exp_zero, Ideal.absNorm_top]
    simp
  obtain ⟨ζ, -, hValueNonneg_2, hζ⟩ := matrixCondition_93 F ⊤ top_ne_bot (fun w => Real.exp (g w)) (fun w => Real.exp_pos _) hprodImpl
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast hValueNonneg_2
  have hLogEqBy_94 : ∀ w : InfinitePlace F, Real.log (w (ζ : F)) ≤ logDiscr F + g w := by
    intro w
    have := hζ w
    rw [← Real.exp_add] at this
    exact (Real.log_le_iff_le_exp (InfinitePlace.pos_iff.2 hζ')).2 this
  have hρ : ∀ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (w (ζ : F)) - (logDiscr F + g w)) ≤ 0 :=
    fun w => mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hLogEqBy_94 w])
  have hsplit : normFinrank ζ = finrank ℚ F * logDiscr F +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (Real.log (w (ζ : F)) - (logDiscr F + g w)) := by
    rw [← infinitePlaceEqZero_6 ζ hValueNonneg_2, ← hbase, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  have logInProof_155 : normFinrank ζ ≤ finrank ℚ F * logDiscr F := by
    have := Finset.sum_nonpos (s := Finset.univ) fun w _ => hρ w
    linarith
  have hInfinitePlace_12 : ∀ w : InfinitePlace F,
      ∑ w' : InfinitePlace F, (w'.mult : ℝ) * (Real.log (w' (ζ : F)) - (logDiscr F + g w')) ≤
        Real.log (w (ζ : F)) - (logDiscr F + g w) := by
    intro w
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    have h1 : ∑ w' ∈ Finset.univ.erase w, (w'.mult : ℝ) * (Real.log (w' (ζ : F)) - (logDiscr F + g w')) ≤ 0 :=
      Finset.sum_nonpos fun w' _ => hρ w'
    have hm := multBound_4 w
    have hneg : Real.log (w (ζ : F)) - (logDiscr F + g w) ≤ 0 := by linarith [hLogEqBy_94 w]
    have h2 : (w.mult : ℝ) * (Real.log (w (ζ : F)) - (logDiscr F + g w)) ≤ Real.log (w (ζ : F)) - (logDiscr F + g w) := by
      nlinarith
    linarith
  have hn0Impl : Algebra.norm ℤ ζ ≠ 0 := Algebra.norm_ne_zero_iff.2 hValueNonneg_2
  obtain ⟨α, hα⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {ζ}))
  rw [Ideal.absNorm_span_singleton] at hα
  have hk : (((Algebra.norm ℤ ζ).natAbs : ℕ) : ℝ) = |((Algebra.norm ℤ ζ : ℤ) : ℝ)| := by
    simp [Nat.cast_natAbs, Int.cast_abs]
  have hInstFintypeNeZero : (((Algebra.norm ℤ ζ).natAbs : ℕ) : 𝓞 F) ≠ 0 := by
    exact_mod_cast Int.natAbs_ne_zero.2 hn0Impl
  have hα0 : α ≠ 0 := left_ne_zero_of_mul (hα ▸ hInstFintypeNeZero)
  have hα' : (α : F) ≠ 0 := by exact_mod_cast hα0
  have hMatrixBound : 0 ≤ varLocalHeight y - normFinrank y / finrank ℚ F := by
    have : normFinrank y / finrank ℚ F ≤ varLocalHeight y := by
      rw [div_le_iff₀ hd, mul_comm]
      exact valuationCondition_92.2
    linarith
  refine ⟨ζ, α, ((Algebra.norm ℤ ζ).natAbs : ℤ), ?_, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast Int.natAbs_ne_zero.2 hn0Impl
  · rw [mul_comm, hα, Int.cast_natCast]
  · have hs : |((((Algebra.norm ℤ ζ).natAbs : ℤ)) : ℝ)| = |((Algebra.norm ℤ ζ : ℤ) : ℝ)| := by
      rw [Int.natCast_natAbs, Int.cast_abs, abs_abs]
    rw [hs]
    exact logInProof_155
  · refine lBound_3 (add_nonneg (div_nonneg inlInr hd.le) (mul_nonneg hr'.le (by linarith))) fun w => ?_
    have hwy : 0 < w (y : F) := InfinitePlace.pos_iff.2 hy'
    have hInfinitePlaceIdentity_3 : 0 < w (ζ : F) := InfinitePlace.pos_iff.2 hζ'
    have e : w (((y * ζ ^ r : 𝓞 F)) : F) =
        Real.exp (Real.log (w (y : F)) + r * Real.log (w (ζ : F))) := by
      rw [Real.exp_add, Real.exp_log hwy, Real.exp_nat_mul, Real.exp_log hInfinitePlaceIdentity_3]
      push_cast
      rw [map_mul, map_pow]
    rw [e]
    apply Real.exp_le_exp.2
    have h1 := mul_le_mul_of_nonneg_left (hLogEqBy_94 w) hr'.le
    rw [mul_add, hrgImpl w] at h1
    linarith
  · refine lBound_3 (add_nonneg (div_nonneg hMatrixBound hr'.le) (mul_nonneg hd.le (by linarith)))
      fun w => ?_
    have hFinsuppIdentity_2 : 0 < w (α : F) := InfinitePlace.pos_iff.2 hα'
    have hInfinitePlaceIdentity_3 : 0 < w (ζ : F) := InfinitePlace.pos_iff.2 hζ'
    have e1 : ((α * ζ : 𝓞 F) : F) = (((Algebra.norm ℤ ζ).natAbs : ℕ) : F) := by
      rw [hα]
      simp
    have hMulEqNorm_2 : w (α : F) * w (ζ : F) = |((Algebra.norm ℤ ζ : ℤ) : ℝ)| := by
      calc w (α : F) * w (ζ : F) = w ((α : F) * (ζ : F)) := (map_mul w _ _).symm
        _ = w ((α * ζ : 𝓞 F) : F) := by norm_cast
        _ = w (((Algebra.norm ℤ ζ).natAbs : ℕ) : F) := by rw [e1]
        _ = _ := by rw [kIdentity_4, hk]
    have hLogIdentity_40 : Real.log (w (α : F)) = normFinrank ζ - Real.log (w (ζ : F)) := by
      unfold normFinrank
      rw [← hMulEqNorm_2, Real.log_mul hFinsuppIdentity_2.ne' hInfinitePlaceIdentity_3.ne']
      ring
    have hEvalEqZero : -g w ≤ (varLocalHeight y - normFinrank y / finrank ℚ F) / r := by
      have h1 : Real.log (w (y : F)) ≤ varLocalHeight y := logBound_485 y hy w
      have h3 : -g w = (Real.log (w (y : F)) - normFinrank y / finrank ℚ F) / r := by
        simp only [finitePlaceLog_9]
        ring
      rw [h3]
      gcongr
    refine (Real.log_le_iff_le_exp hFinsuppIdentity_2).1 ?_
    have := hInfinitePlace_12 w
    rw [hLogIdentity_40, hsplit]
    linarith

end Arithmetic.BinaryForms
