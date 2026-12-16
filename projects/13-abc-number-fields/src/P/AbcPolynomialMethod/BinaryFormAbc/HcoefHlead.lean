import P.AbcPolynomialMethod.BinaryFormAbc.NumberFieldMvPolynomialCondition
import P.NumberFieldHouses.IdealNormBounds.FinrankBoundFinrankNonneg
import P.NumberFieldHouses.IdealNormBounds.Split

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.DataImpl
open NumberField Module Arithmetic.modularFormCard Arithmetic.AllDegreesForm
open scoped nonZeroDivisors

namespace NumberFieldInfinitePlaceCondition_14
variable {F : Type} [Field F] [NumberField F]

theorem houseLeR (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply, ← NumberField.canonicalEmbedding.apply_at] at this

theorem houseBound (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  unfold house
  rw [← NumberField.canonicalEmbedding.apply_at]
  exact norm_le_pi_norm _ _

theorem mulLeAdd_45 (w : InfinitePlace F) (a b c : F) : w (a - b * c) ≤ w a + w b * w c := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub, map_mul]
  exact (norm_sub_le _ _).trans (by rw [norm_mul])

theorem logBound_76 (x : 𝓞 F) {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B) : varLocalHeight x ≤ Real.log B :=
  Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hB h)

theorem logBound_375 (x y : 𝓞 F) {B : ℝ} (hB : 1 ≤ B)
    (h : house (x : F) ≤ B * max 1 (house (y : F))) :
    varLocalHeight x ≤ Real.log B + varLocalHeight y := by
  have hy : (1 : ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
  calc varLocalHeight x ≤ Real.log (B * max 1 (house (y : F))) :=
        logBound_76 x (one_le_mul_of_one_le_of_one_le hB hy) h
    _ = Real.log B + varLocalHeight y := Real.log_mul (by linarith) (by linarith)

theorem idealNeFractionalIdeal (x y : 𝓞 F) (hx : x ≠ 0) (hμ : 0 < finrankExp F)
    (hN : Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * logInProof_25 F) :
    ((Ideal.span {x, y} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 ∧
      ((FractionalIdeal.absNorm ((Ideal.span {x, y} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) :
          ℚ) : ℝ) ≤
        ∏ w : InfinitePlace F, (3 * finrankExp F) ^ w.mult := by
  refine ⟨?_, ?_⟩
  · rw [Ne, FractionalIdeal.coeIdeal_eq_zero]
    intro h
    have hmem : x ∈ (Ideal.span {x, y} : Ideal (𝓞 F)) := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at hmem
    exact hx hmem
  · rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    push_cast
    rcases (Nat.cast_nonneg (α := ℝ) (Ideal.absNorm (Ideal.span {x, y}))).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · calc ((Ideal.absNorm (Ideal.span {x, y}) : ℕ) : ℝ) ≤ Real.exp (finrank ℚ F * logInProof_25 F) :=
            (Real.log_le_iff_le_exp hpos).1 hN
        _ = (3 * finrankExp F) ^ finrank ℚ F := by
            rw [logInProof_25, ← Real.log_pow, Real.exp_log (by positivity)]

end NumberFieldInfinitePlaceCondition_14

open NumberFieldInfinitePlaceCondition_14 in
theorem hnormFractionalIdeal (hB : NumberFieldFractionalIdealCondition) (hR : NumberFieldInfinitePlaceCondition) (hC : NumberFieldLogCondition_3) :
    NumberFieldInfinitePlaceCondition_14 := by
  intro F _ _ x y hx hx1 hN
  have hμ : 2 ≤ finrankExp F := (hC F).2.1
  obtain ⟨hI0, hnorm⟩ := idealNeFractionalIdeal x y hx (by linarith) hN
  obtain ⟨u, hIntegerIdentity_2, hu⟩ := hB F _ (fun _ => 3 * finrankExp F) hI0 (fun _ => by positivity) hnorm
  obtain ⟨M, hMI, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hIntegerIdentity_2
  obtain ⟨s, t, hst⟩ := Ideal.mem_span_pair.1 hMI
  obtain ⟨c, hc⟩ := hR F t x hx
  set μ := finrankExp F with fractionalIdeal_5
  have hM : ∀ w : InfinitePlace F, 3 * μ ^ 2 ≤ w (M : F) ∧ w (M : F) ≤ 9 * μ ^ 2 := fun w => by
    have := hu w
    exact ⟨by nlinarith [this.1], by nlinarith [this.2]⟩
  have hℓ : logInProof_25 F = Real.log (3 * μ) := rfl
  refine ⟨s + c * y, t - c * x, M, by rw [← hst]; ring, ?_, ?_, ?_, ?_⟩
  · obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
    rintro rfl
    have := (hM w₀).1
    simp only [map_zero] at this
    nlinarith
  · have h9Impl : house (M : F) ≤ (3 * μ) ^ 2 :=
      houseLeR _ (by positivity) fun w => (hM w).2.trans (by nlinarith)
    calc varLocalHeight M ≤ Real.log ((3 * μ) ^ 2) := logBound_76 M (one_le_pow₀ (by linarith)) h9Impl
      _ = 2 * logInProof_25 F := by rw [Real.log_pow, hℓ]; norm_num
  · have ht : house (((t - c * x : 𝓞 F)) : F) ≤ (3 * μ) * max 1 (house (x : F)) :=
      houseLeR _ (by positivity) fun w => (hc w).trans (by
        have h1 : w (x : F) ≤ max 1 (house (x : F)) := (houseBound w _).trans (le_max_right _ _)
        have h2 : (1 : ℝ) ≤ max 1 (house (x : F)) := le_max_left _ _
        nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ μ)])
    have := logBound_375 (t - c * x) x (by linarith) ht
    rw [hℓ]; linarith
  · have key : ∀ w : InfinitePlace F, w ((s + c * y : 𝓞 F) : F) ≤ 9 * μ ^ 2 + μ * w (y : F) :=
        fun w => by
      have e : ((s + c * y : 𝓞 F) : F) * (x : F) = (M : F) - ((t - c * x : 𝓞 F) : F) * (y : F) := by
        rw [← hst]; push_cast; ring
      have hmul : w (((s + c * y : 𝓞 F) : F) * (x : F)) =
          w ((s + c * y : 𝓞 F) : F) * w (x : F) := by
        simp only [← InfinitePlace.norm_embedding_eq, map_mul]
      have hy0 : 0 ≤ w (y : F) := (norm_nonneg _).trans_eq (InfinitePlace.norm_embedding_eq w _)
      have h1 : w ((s + c * y : 𝓞 F) : F) * w (x : F) ≤ 9 * μ ^ 2 + μ * w (x : F) * w (y : F) := by
        rw [← hmul, e]
        refine (mulLeAdd_45 w _ _ _).trans ?_
        nlinarith [(hM w).2, mul_le_mul_of_nonneg_right (hc w) hy0]
      have hHouse_8 := hx1 w
      rcases le_or_gt (w ((s + c * y : 𝓞 F) : F) - μ * w (y : F)) 0 with h | h
      · nlinarith
      · nlinarith [mul_le_mul_of_nonneg_left hHouse_8 h.le]
    have hs : house (((s + c * y : 𝓞 F)) : F) ≤ (3 * μ) ^ 3 * max 1 (house (y : F)) := by
      refine houseLeR _ (by positivity) fun w => (key w).trans ?_
      have h1 : w (y : F) ≤ max 1 (house (y : F)) := (houseBound w _).trans (le_max_right _ _)
      have h2 : (1 : ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
      calc 9 * μ ^ 2 + μ * w (y : F) ≤ (9 * μ ^ 2 + μ) * max 1 (house (y : F)) := by
            nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ μ)]
        _ ≤ (3 * μ) ^ 3 * max 1 (house (y : F)) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have := logBound_375 (s + c * y) y (one_le_pow₀ (by linarith)) hs
    rw [Real.log_pow, ← hℓ] at this
    push_cast at this
    linarith

end Arithmetic.AllDegreesForm.BinaryForms.DataImpl

end

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.DataImpl
open NumberField Module MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm

variable {F : Type} [Field F] [NumberField F]

private theorem mvPolynomialIdentity_5 {R : Type} [CommRing R] {q : ℕ}
    {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) (c : R) (v : Fin 2 → R) : eval (c • v) G = c ^ q * eval v G := by
  simp only [eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdegImpl : ∑ i, e i = q := by
    rw [← Finsupp.degree_eq_sum]
    by_contra hNeInProof
    exact (mem_support_iff.mp he) (hG.coeff_eq_zero hNeInProof)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

private theorem evalNeZero_23 {R : Type} [CommRing R] [IsDomain R] {q : ℕ}
    {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q) {a b a₁ b₁ : R} (hb₁ : b₁ ≠ 0) (hab : a₁ * b = b₁ * a)
    (hvImpl : eval ![a, b] G ≠ 0) :
    eval ![a₁, b₁] G ≠ 0 := by
  intro h0
  have periodPair : b • ![a₁, b₁] = b₁ • ![a, b] := by
    simp only [Matrix.smul_cons, Matrix.smul_empty, smul_eq_mul]
    rw [mul_comm b a₁, hab, mul_comm b b₁]
  have h1 : eval (b • ![a₁, b₁]) G = eval (b₁ • ![a, b]) G := by rw [periodPair]
  rw [mvPolynomialIdentity_5 hG, mvPolynomialIdentity_5 hG, h0, mul_zero] at h1
  exact mul_ne_zero (pow_ne_zero _ hb₁) hvImpl h1.symm

private theorem logBound_46 {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B)
    (hx : ∀ w : InfinitePlace F, w (x : F) ≤ B) :
    varLocalHeight x ≤ Real.log B := by
  unfold varLocalHeight
  refine Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB ?_)
  refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun φ => ?_
  have := hx (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply] at this

private theorem hBoundInProof_4 {x : 𝓞 F} {H : ℝ} (hH : 0 ≤ H) (hx : house (x : F) ≤ Real.exp H) :
    varLocalHeight x ≤ H := by
  unfold varLocalHeight
  calc Real.log (max 1 (house (x : F))) ≤ Real.log (Real.exp H) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) (max_le (Real.one_le_exp hH) hx)
    _ = H := Real.log_exp H

theorem hcoeffHnorm_2 (hB : NumberFieldInfinitePlaceCondition_10) (hC : NumberFieldLogCondition_3) (hSC : Arithmetic.BinaryForms.NumberFieldMvPolynomialCondition_26)
    (hSA : Arithmetic.BinaryForms.MvPolynomialIsHomogeneousCondition_17) (hSK : Arithmetic.BinaryForms.NumberFieldMvPolynomialCondition_27)
    (hV : Arithmetic.BinaryForms.NumberFieldMvPolynomialCondition_17)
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
  have finsuppSingle_53 : ∀ c : 𝓞 F, (∀ w : InfinitePlace F, w (c : F) ≤ 3 * μ * Real.exp h) → varLocalHeight c ≤
      h + logInProof_25 F :=
    fun c hc => (logBound_46 hB1 hc).trans hLogBound_43.le |>.trans (by linarith)
  have ha₁ : varLocalHeight a₁ ≤ h + logInProof_25 F := finsuppSingle_53 a₁ fun w => (le_max_left _ _).trans (hOverBound w).2
  have hAddEqLeMaxRight : varLocalHeight b₁ ≤ h + logInProof_25 F := finsuppSingle_53 b₁ fun w => (le_max_right _ _).trans (hOverBound w).2
  refine ⟨j, a₁ + j * b₁, b₁, hj, by linear_combination hab, hb₁, ?_, ?_, ?_, ?_, hAddEqLeMaxRight, ?_,
      ?_, ?_, ?_⟩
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
  · have hx : ∀ w : InfinitePlace F, w ((a₁ + j * b₁ : 𝓞 F) : F) ≤
        ((j : ℝ) + 1) * (3 * μ * Real.exp h) := by
      intro w
      have hA := (le_max_left _ _).trans (hOverBound w).2
      have hBBound_6 := (le_max_right _ _).trans (hOverBound w).2
      rw [hxc, ← InfinitePlace.norm_embedding_eq w, map_add, map_mul, map_natCast]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast, InfinitePlace.norm_embedding_eq,
          InfinitePlace.norm_embedding_eq]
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
    have := Real.log_le_log (by positivity)
        (mul_le_mul_of_nonneg_left hjR (by norm_num : (0 : ℝ) ≤ 2))
    nlinarith

end Arithmetic.AllDegreesForm.BinaryForms.DataImpl

end

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.DataImpl
open NumberField Module MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm
open ArithmeticProofFramework.PrimePowerModules.RadicalEqProdPrimeFactorsRadicalTheory (ex)

private theorem evalIdentity_286 {R : Type} [CommRing R] {r : ℕ} (z : ArithmeticAllDegreesFormCarrier r → R)
    (P : MvPolynomial (Fin 2) R) :
    eval z (rename ![(.inl 0 : ArithmeticAllDegreesFormCarrier r), .inl 1] P) = eval ![z (.inl 0), z (.inl 1)] P := by
  have hz : z ∘ ![(.inl 0 : ArithmeticAllDegreesFormCarrier r), .inl 1] = ![z (.inl 0), z (.inl 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [eval_rename, hz]

private theorem oneLeProd_5 {F : Type} [Field F] [NumberField F] {n : ℕ} (x : 𝓞 F)
    (u : Fin n → 𝓞 F)
    (K : ℕ) (e : Fin n → ℕ) (w : InfinitePlace F) (hx : 1 ≤ w (x : F)) (hu : ∀ i, 1 ≤ w (u i : F)) :
    1 ≤ w ((x ^ K * ∏ i, u i ^ e i : 𝓞 F) : F) := by
  push_cast
  rw [map_mul, map_pow, map_prod]
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx)
    (Finset.one_le_prod₀ fun i _ => by rw [map_pow]; exact one_le_pow₀ (hu i))

private theorem cLeNormFinrank (hL : NumberFieldNormFinrankCondition) {F : Type} [Field F] [NumberField F]
    (x : 𝓞 F)
    (hx : x ≠ 0) (c : ℝ) (hc : ∀ w : InfinitePlace F, c ≤ Real.log (w (x : F))) : c ≤
        normFinrank x := by
  have hxF : (x : F) ≠ 0 := by exact_mod_cast hx
  have hpos : ∀ w : InfinitePlace F, 0 < w (x : F) := fun w => w.pos_iff.mpr hxF
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hnorm : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
    rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
    push_cast
    rfl
  have differentiableOnEqExp : Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∑ w : InfinitePlace F,
      w.mult * Real.log (w (x : F)) := by
    rw [hnorm, Real.log_prod (fun w _ => (pow_pos (hpos w) _).ne')]
    simp [Real.log_pow]
  have hsum : finrank ℚ F * c ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (x : F)) := by
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hc w) (Nat.cast_nonneg _)
  have key := (hL F x x hx hx).2.2.2.2
  rw [differentiableOnEqExp] at key
  nlinarith

theorem hcoefHlead : ∀ (_ : NumberFieldLogCondition_3) (_ : NumberFieldNormFinrankCondition) (_ : NumberFieldMvPolynomialCondition_66) (_ : NumberFieldLogCondition_6)
    (_ : NumberFieldLogCondition_4) (_ : NumberFieldInfinitePlaceCondition_15) (_ : NumberFieldInfinitePlaceCondition_14), NumberFieldMvPolynomialCondition_75 := by
  intro _ hL hP hN hU hS hB F _ _ q r K G H a b hr hG hH hcoefImpl hb hab hh
  obtain ⟨j, x, y, hj, -, -, hlead, hY, hw, hLogLeLx, hLogBound_51, hnorm, hLLeY, hradImpl, hSubringClosure⟩ :=
    hP F q G H a b hG hH hcoefImpl hb hab hh
  set Y := eval ![x, y] (mvPolynomialInProof_46 j G) with hAlgebraMapEqAeval
  obtain ⟨β, ζ, s₀, hMulIdentity_44, hs₀, hInfinitePlace_25, hPowEqMulBound, hInfinitePlace_26⟩ := hN F r (by omega) Y hY
  obtain ⟨u, n₀, y', hn₀, hu0, hfac, hInfinitePlace_27, hLiouville, hlu, hInfinitePlace_22, hSphereMembership, hwu⟩ := hU F r hr Y hY
  set ψ := ∏ i, u i ^ (ex r i - 1)
  have hx0 : x ≠ 0 := by
    obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
    have hxF : (x : F) ≠ 0 := w.pos_iff.mp (lt_of_lt_of_le one_pos (hw w).1)
    exact fun h => hxF (by rw [h]; exact_mod_cast rfl)
  have finsuppSingle_54 : ψ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hu0 i)
  have hConstantCoeffEqZero : x ^ K * ψ ≠ 0 := mul_ne_zero (pow_ne_zero _ hx0) finsuppSingle_54
  have hPowIdentity_44 : ∀ w : InfinitePlace F, 1 ≤ w ((x ^ K * ψ : 𝓞 F) : F) := fun w =>
    oneLeProd_5 x u K _ w (hw w).1 fun i => hwu w i
  obtain ⟨ζ', ρ', hsplit, hHsplit, hHsplit_2⟩ := hS F β ζ s₀ (x ^ K * ψ) hMulIdentity_44 hConstantCoeffEqZero hPowIdentity_44
  obtain ⟨s', t', M, hrootsInProof_8, hM0Impl, hMDivisibility_2, hlt', hAddIdentity_26⟩ := hB F x y hx0 (fun w => (hw w).1) hnorm
  have hLogIdentity_8 : AbcStatement.ht ((a : F) / b) - Real.log (2 * (finrank ℚ F + q + 1)) ≤ normFinrank x :=
    cLeNormFinrank hL x hx0 _ fun w => (hw w).2
  have hlφ : normFinrank (x ^ K * ψ) = K * normFinrank x + normFinrank ψ := by
    rw [(hL F (x ^ K) ψ (pow_ne_zero _ hx0) finsuppSingle_54).2.2.1, (hL F x x hx0 hx0).2.2.2.1 K]
  have hPowEqBy_193 : varLocalHeight (x ^ K * ψ) ≤ K * varLocalHeight x + varLocalHeight ψ := by
    linarith [(Arithmetic.F.finrankBoundFinrankNonneg F (x ^ K) ψ).1, Arithmetic.F.powLeMul_21 Arithmetic.F.finrankBoundFinrankNonneg x K]
  refine ⟨j, Sum.elim ![x, y, β, Y * ζ ^ r, ζ', ρ', y', x ^ K * ψ, s', t'] u, s₀, n₀, M, ?_⟩
  refine
    { rel := ?_
      shift := hj
      lead := hlead
      iffBasicOpen := hY
      ne := ⟨hs₀, hn₀, hM0Impl, hx0, hConstantCoeffEqZero⟩
      coeff := hSubringClosure
      const := ⟨hInfinitePlace_25, hInfinitePlace_27, hMDivisibility_2⟩
      value := hLLeY
      point := ⟨hLogLeLx, hLogBound_51, hLogIdentity_8⟩
      unit := ⟨hPowEqMulBound, hInfinitePlace_26⟩
      mvPolynomialInProof_4 := ?_
      hInlBound := ?_
      sizes := ⟨hHsplit, (by linarith : varLocalHeight ρ' ≤ varLocalHeight β + 3 * logInProof_25 F), hLiouville, hAddIdentity_26, hlt', hlu⟩ }
  · intro i
    fin_cases i <;>
      simp only [mvPolynomialInProof_33, evalIdentity_286, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul,
          map_add,
        map_pow, map_prod, eval_C, eval_X, Matrix.cons_val, Fin.reduceFinMk, Fin.isValue] <;>
      try simp only [← hAlgebraMapEqAeval]
    · rw [← hMulIdentity_44]; ring
    · exact sub_eq_zero.mpr hfac
    · exact sub_eq_zero.mpr hsplit
    · exact sub_self _
    · exact sub_eq_zero.mpr hrootsInProof_8
  · show K * normFinrank x + ((1 - 2 / (r : ℝ)) * normFinrank Y - heightOneSpectrumIntValuation_2 q G a b - logInProof_25 F) ≤
      normFinrank (x ^ K * ψ)
    rw [hlφ]
    linarith
  · show varLocalHeight (x ^ K * ψ) ≤ K * varLocalHeight x + normFinrank Y + r ^ 4 * logInProof_25 F
    linarith

end Arithmetic.AllDegreesForm.BinaryForms.DataImpl

end
