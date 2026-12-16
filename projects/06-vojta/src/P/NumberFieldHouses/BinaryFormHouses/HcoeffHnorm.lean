import P.NumberFieldHouses.BinaryFormHouses.NumberFieldMvPolynomialCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.DataImpl
open NumberField Module MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm

variable {F : Type} [Field F] [NumberField F]

private theorem mvPolynomialIdentity_5 {R : Type} [CommRing R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) (c : R) (v : Fin 2 → R) : eval (c • v) G = c ^ q * eval v G := by
  simp only [eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdegImpl : ∑ i, e i = q := by
    rw [← Finsupp.degree_eq_sum]
    by_contra hNeInProof
    exact (mem_support_iff.mp he) (hG.coeff_eq_zero hNeInProof)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

private theorem evalNeZero_23 {R : Type} [CommRing R] [IsDomain R] {q : ℕ} {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) {a b a₁ b₁ : R} (hb₁ : b₁ ≠ 0) (hab : a₁ * b = b₁ * a) (hvImpl : eval ![a, b] G ≠ 0) :
    eval ![a₁, b₁] G ≠ 0 := by
  intro h0
  have periodPair : b • ![a₁, b₁] = b₁ • ![a, b] := by
    simp only [Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul]
    rw [mul_comm b a₁, hab, mul_comm b b₁]
  have h1 : eval (b • ![a₁, b₁]) G = eval (b₁ • ![a, b]) G := by rw [periodPair]
  rw [mvPolynomialIdentity_5 hG, mvPolynomialIdentity_5 hG, h0, mul_zero] at h1
  exact mul_ne_zero (pow_ne_zero _ hb₁) hvImpl h1.symm

private theorem logBound_46 {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (hx : ∀ w : InfinitePlace F, w (x : F) ≤ B) :
    varLocalHeight x ≤ Real.log B := by
  unfold varLocalHeight
  refine Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB ?_)
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun φ => ?_
  have := hx (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this

private theorem hBoundInProof_4 {x : 𝓞 F} {H : ℝ} (hH : 0 ≤ H) (hx : house (x : F) ≤ Real.exp H) : varLocalHeight x ≤ H := by
  unfold varLocalHeight
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp H) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) (max_le (Real.one_le_exp hH) hx)
    _ = H := Real.log_exp H

theorem hcoeffHnorm_2 (hB : NumberFieldInfinitePlaceCondition_10) (hC : NumberFieldLogCondition_3) (hSC : Arithmetic.BinaryForms.NumberFieldMvPolynomialCondition_26)
    (hSA : Arithmetic.BinaryForms.MvPolynomialIsHomogeneousCondition_17) (hSK : Arithmetic.BinaryForms.NumberFieldMvPolynomialCondition_27) (hV : Arithmetic.BinaryForms.NumberFieldMvPolynomialCondition_17)
    (hR : Arithmetic.BinaryForms.NumberFieldMvPolynomialCondition_23) (hTS : Arithmetic.BinaryForms.NumberFieldMvPolynomialCondition_19)
    (hTsubH : Arithmetic.BinaryForms.NumberFieldMvPolynomialCondition_28) : NumberFieldMvPolynomialCondition_66 := by
  intro F _ _ q G H a b hG hH hcoeff hb hvImpl hL
  obtain ⟨-, hμ, -, -, -⟩ := hC F
  obtain ⟨a₁, b₁, hb₁, hab, hOverBound, hnorm⟩ := hB F a b hb
  set h := AbcStatement.ht ((a : F) / b)
  set μ := finrankExp F
  set L := Real.log (2 * (finrank ℚ F + q + 1))
  have hG0Impl : G ≠ 0 := by rintro rfl; simp at hvImpl
  have hMinpolyIdentity_3 : 0 < μ := by linarith
  have hLogIdentity_3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogIdentity_23 : Real.log 2 ≤ Real.log μ := Real.log_le_log (by norm_num) hμ
  have hL0Impl : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by nlinarith)
  have listHeightLog : 0 ≤ h := by linarith
  have hLogBound_43 : Real.log (3 * μ * Real.exp h) = logInProof_25 F + h := by
    rw [Real.log_mul (by positivity) (Real.exp_pos h).ne', Real.log_exp]; rfl
  have hB1 : 1 ≤ 3 * μ * Real.exp h := by nlinarith [Real.one_le_exp listHeightLog]
  have hLogEqBy_182 : ∀ w : InfinitePlace F, h + Real.log μ ≤ Real.log (max (w (a₁ : F)) (w (b₁ : F))) := by
    intro w
    calc h + Real.log μ = Real.log (μ * Real.exp h) := by
          rw [Real.log_mul hMinpolyIdentity_3.ne' (Real.exp_pos h).ne', Real.log_exp]; ring
      _ ≤ _ := Real.log_le_log (by positivity) (hOverBound w).1
  obtain ⟨j, hj, hGj, hwx⟩ := hSC F q G hG0Impl hG a₁ b₁ _ hLogEqBy_182
  obtain ⟨-, hInfinitePlace_24, hInfinitePlace_23, -, -⟩ := hSA (𝓞 F) (j : 𝓞 F) G
  have hvalImpl : eval ![a₁ + j * b₁, b₁] (mvPolynomialInProof_46 j G) = eval ![a₁, b₁] G := hInfinitePlace_24 a₁ b₁
  have hv₁ : eval ![a₁, b₁] G ≠ 0 := evalNeZero_23 hG hb₁ hab hvImpl
  have hxc : ((a₁ + j * b₁ : 𝓞 F) : F) = (a₁ : F) + j * b₁ := by push_cast; rfl
  have hspanImpl : Ideal.span {a₁ + (j : 𝓞 F) * b₁, b₁} = Ideal.span {a₁, b₁} :=
    Ideal.span_pair_add_mul_right a₁ b₁ _
  have hjR : ((j : ℝ) + 1) ≤ finrank ℚ F + q + 1 := by exact_mod_cast Nat.succ_le_succ hj
  have hDPos : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hCoeffEqHBound : ∀ i, varLocalHeight (G.coeff i) ≤ H := fun i => hBoundInProof_4 hH (hcoeff i)
  have finsuppSingle_53 : ∀ c : 𝓞 F, (∀ w : InfinitePlace F, w (c : F) ≤ 3 * μ * Real.exp h) → varLocalHeight c ≤ h + logInProof_25 F :=
    fun c hc => (logBound_46 hB1 hc).trans hLogBound_43.le |>.trans (by linarith)
  have ha₁ : varLocalHeight a₁ ≤ h + logInProof_25 F := finsuppSingle_53 a₁ fun w => (le_max_left _ _).trans (hOverBound w).2
  have hAddEqLeMaxRight : varLocalHeight b₁ ≤ h + logInProof_25 F := finsuppSingle_53 b₁ fun w => (le_max_right _ _).trans (hOverBound w).2
  refine ⟨j, a₁ + j * b₁, b₁, hj, by linear_combination hab, hb₁, ?_, ?_, ?_, ?_, hAddEqLeMaxRight, ?_, ?_, ?_, ?_⟩
  · show Arithmetic.BinaryForms.rangeCoeff (Arithmetic.BinaryForms.mvPolynomialDvdAeval (j : 𝓞 F) G) 0 1 ≠ 0
    rw [hInfinitePlace_23]
    exact hGj
  · rw [hvalImpl]; exact hv₁
  · intro w
    have h1 := hwx w
    rw [← hxc] at h1
    have h2 : h - L ≤ Real.log (w ((a₁ + j * b₁ : 𝓞 F) : F)) := by linarith
    refine ⟨?_, h2⟩
    by_contra hlt
    have := Real.log_nonpos (apply_nonneg w _) (le_of_lt (not_le.mp hlt))
    linarith
  · have hx : ∀ w : InfinitePlace F, w ((a₁ + j * b₁ : 𝓞 F) : F) ≤ ((j : ℝ) + 1) * (3 * μ * Real.exp h) := by
      intro w
      have hA := (le_max_left _ _).trans (hOverBound w).2
      have hBBound_6 := (le_max_right _ _).trans (hOverBound w).2
      rw [hxc, ← InfinitePlace.norm_embedding_eq w, map_add, map_mul, map_natCast]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast, InfinitePlace.norm_embedding_eq, InfinitePlace.norm_embedding_eq]
      nlinarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    refine (logBound_46 (one_le_mul_of_one_le_of_one_le hj1 hB1) hx).trans ?_
    rw [Real.log_mul (by positivity) (by positivity), hLogBound_43]
    linarith [Real.log_le_log (by positivity) hjR]
  · rw [hspanImpl]; exact hnorm
  · rw [hvalImpl]
    refine (hV F q G H a₁ b₁ hG hH hCoeffEqHBound).trans ?_
    have hq : (0 : ℝ) ≤ q := q.cast_nonneg
    nlinarith [max_le ha₁ hAddEqLeMaxRight]
  · have hradImpl := hR F q (Arithmetic.BinaryForms.mvPolynomialDvdAeval (j : 𝓞 F) G) _ _ hb₁
      (show Arithmetic.BinaryForms.rangeCoeff _ _ _ ≠ 0 by rw [hInfinitePlace_24]; exact hv₁)
    rw [hTsubH, hTS F q G a b a₁ b₁ hG hb hb₁ hab, hspanImpl] at hradImpl
    rw [div_le_iff₀ hDPos]
    have : heightOneSpectrumIntValuation_2 q G a b = Arithmetic.BinaryForms.heightOneSpectrumIntValuation q G a b := rfl
    rw [this]
    exact hradImpl.trans (by linarith)
  · intro i
    refine (hSK F q G H j hG hH hCoeffEqHBound i).trans ?_
    have hq : (0 : ℝ) ≤ q := q.cast_nonneg
    have := Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hjR (by norm_num : (0 : ℝ) ≤ 2))
    nlinarith

end Arithmetic.AllDegreesForm.BinaryForms.DataImpl
