import Mathlib
import P.EllipticTranscendence.AuxiliaryFunctionBounds.DegreeOfLattice
import P.EllipticTranscendence.AuxiliaryFunctionBounds.NormPosIffLattice
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.TwoCosTwoSinTheory

open IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.A Complex

lemma sinLeExp_3 (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  have h2 : ‖(2 : ℂ) * Complex.sin w‖ = ‖(cexp (-w * I) - cexp (w * I)) * I‖ := by rw [Complex.two_sin]
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one] at h2
  have e1 : ‖cexp (-w * I)‖ = Real.exp w.im := by rw [Complex.norm_exp]; simp
  have e2 : ‖cexp (w * I)‖ = Real.exp (-w.im) := by rw [Complex.norm_exp]; simp
  have ht := norm_sub_le (cexp (-w * I)) (cexp (w * I))
  rw [e1, e2] at ht
  have a1 : Real.exp w.im ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (le_abs_self _)
  have a2 : Real.exp (-w.im) ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (neg_le_abs _)
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this] at h2
  linarith

lemma cosLeExp_2 (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  have h2 : ‖(2 : ℂ) * Complex.cos w‖ = ‖cexp (w * I) + cexp (-w * I)‖ := by rw [Complex.two_cos]
  rw [norm_mul] at h2
  have e1 : ‖cexp (-w * I)‖ = Real.exp w.im := by rw [Complex.norm_exp]; simp
  have e2 : ‖cexp (w * I)‖ = Real.exp (-w.im) := by rw [Complex.norm_exp]; simp
  have ht := norm_add_le (cexp (w * I)) (cexp (-w * I))
  rw [e1, e2] at ht
  have a1 : Real.exp w.im ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (le_abs_self _)
  have a2 : Real.exp (-w.im) ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (neg_le_abs _)
  have : ‖(2 : ℂ)‖ = 2 := by simp
  rw [this] at h2
  linarith

lemma normSqEqSin (a b : ℝ) :
    Complex.normSq (Complex.sin ((a : ℂ) + (b : ℂ) * I)) = Real.sin a ^ 2 + Real.sinh b ^ 2 := by
  rw [Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  have h1 := Real.cosh_sq b
  have h2 := Real.sin_sq_add_cos_sq a
  nlinarith [h1, h2]

lemma normLeSin (w : ℂ) (hw : |w.re| ≤ 1 / 2) :
    2 * ‖w‖ ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
  have hAevalEqPow : (Real.pi : ℂ) * w = ((Real.pi * w.re : ℝ) : ℂ) + ((Real.pi * w.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  have hsq := normSqEqSin (Real.pi * w.re) (Real.pi * w.im)
  rw [← hAevalEqPow] at hsq
  have hpi := Real.pi_pos
  have hPiGtThreeIdentity : 3 < Real.pi := Real.pi_gt_three
  have hs : 2 * |w.re| ≤ |Real.sin (Real.pi * w.re)| := by
    have h0 : 0 ≤ Real.pi * |w.re| := by positivity
    have h1 : Real.pi * |w.re| ≤ Real.pi / 2 := by nlinarith [abs_nonneg w.re]
    have := Real.mul_le_sin h0 h1
    have e : |Real.sin (Real.pi * w.re)| = Real.sin (Real.pi * |w.re|) := by
      have hnn : 0 ≤ Real.sin (Real.pi * |w.re|) :=
        Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
      rcases abs_cases w.re with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h] at hnn ⊢; exact abs_of_nonneg hnn
      · have hx : w.re = -|w.re| := by linarith
        conv_lhs => rw [hx]
        rw [mul_neg, Real.sin_neg, abs_neg, abs_of_nonneg hnn]
    rw [e]
    calc 2 * |w.re| = 2 / Real.pi * (Real.pi * |w.re|) := by field_simp
      _ ≤ _ := this
  have hsh : 2 * |w.im| ≤ |Real.sinh (Real.pi * w.im)| := by
    have : |Real.pi * w.im| ≤ |Real.sinh (Real.pi * w.im)| := by
      rcases le_total 0 (Real.pi * w.im) with h | h
      · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.mpr h)]
        exact Real.self_le_sinh_iff.mpr h
      · rw [abs_of_nonpos h, abs_of_nonpos (Real.sinh_nonpos_iff.mpr h)]
        have := Real.self_le_sinh_iff.mpr (neg_nonneg.mpr h)
        rw [Real.sinh_neg] at this
        linarith
    rw [abs_mul, abs_of_pos hpi] at this
    nlinarith [abs_nonneg w.im]
  have hn : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hn2 : ‖Complex.sin ((Real.pi : ℂ) * w)‖ ^ 2 =
      Real.sin (Real.pi * w.re) ^ 2 + Real.sinh (Real.pi * w.im) ^ 2 := by
    rw [Complex.sq_norm, hsq]
  have q1Impl : (2 * |w.re|) ^ 2 ≤ Real.sin (Real.pi * w.re) ^ 2 := by
    rw [← sq_abs (Real.sin _)]; exact pow_le_pow_left₀ (by positivity) hs 2
  have q2Impl : (2 * |w.im|) ^ 2 ≤ Real.sinh (Real.pi * w.im) ^ 2 := by
    rw [← sq_abs (Real.sinh _)]; exact pow_le_pow_left₀ (by positivity) hsh 2
  have : (2 * ‖w‖) ^ 2 ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ ^ 2 := by
    rw [hn2, mul_pow, hn]
    have := sq_abs w.re; have := sq_abs w.im
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp this

lemma mulLeSin (w : ℂ) (δ : ℝ) (h : ∀ n : ℤ, δ ≤ ‖w - n‖) :
    2 * δ ≤ ‖Complex.sin ((Real.pi : ℂ) * w)‖ := by
  set m := round w.re
  have hr : |(w - m).re| ≤ 1 / 2 := by simpa using abs_sub_round w.re
  have h1 := normLeSin (w - m) hr
  have e : Complex.sin ((Real.pi : ℂ) * (w - m)) =
      Complex.sin ((Real.pi : ℂ) * w) * Complex.cos ((m : ℂ) * Real.pi) := by
    rw [mul_sub, Complex.sin_sub, mul_comm (Real.pi : ℂ) (m : ℂ), Complex.sin_int_mul_pi]; ring
  have hc : ‖Complex.cos ((m : ℂ) * Real.pi)‖ = 1 := by
    have := Complex.sin_sq_add_cos_sq ((m : ℂ) * Real.pi)
    rw [Complex.sin_int_mul_pi] at this
    have h2 : Complex.cos ((m : ℂ) * Real.pi) ^ 2 = 1 := by simpa using this
    have := congrArg norm h2
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  rw [e, norm_mul, hc, mul_one] at h1
  linarith [h m]

lemma sinLeExp_5 (u : ℂ) (R : ℝ) (hu : ‖u‖ ≤ R) :
    ‖Complex.sin ((Real.pi : ℂ) * u)‖ ≤ Real.pi * Real.exp (Real.pi * R) * ‖u‖ := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hu
  have key := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
    (f := fun v : ℂ => Complex.sin ((Real.pi : ℂ) * v)) (s := Metric.closedBall (0 : ℂ) R)
    (x := 0) (y := u) (C := Real.pi * Real.exp (Real.pi * R))
    (fun x _ => by fun_prop)
    (fun x hx => by
      have hd : deriv (fun v : ℂ => Complex.sin ((Real.pi : ℂ) * v)) x =
          Complex.cos ((Real.pi : ℂ) * x) * Real.pi := by
        have := ((hasDerivAt_id x).const_mul (Real.pi : ℂ)).csin
        simp only [id, mul_one] at this
        exact this.deriv
      rw [hd, norm_mul]
      have hx' : ‖x‖ ≤ R := by simpa using hx
      have h1 := cosLeExp_2 ((Real.pi : ℂ) * x)
      have h2 : |((Real.pi : ℂ) * x).im| ≤ Real.pi * R := by
        have : ((Real.pi : ℂ) * x).im = Real.pi * x.im := by simp
        rw [this, abs_mul, abs_of_pos Real.pi_pos]
        exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm x).trans hx') Real.pi_pos.le
      have h3 := h1.trans (Real.exp_le_exp.mpr h2)
      have : ‖(Real.pi : ℂ)‖ = Real.pi := by simp [abs_of_pos Real.pi_pos]
      rw [this]
      nlinarith [Real.pi_pos, norm_nonneg (Complex.cos ((Real.pi : ℂ) * x))])
    (convex_closedBall 0 R) (by simp [hR]) (by simpa using hu)
  simpa using key

section EvalIdentityCastNeZeroCondition

variable (L : PeriodPair)

lemma zeroDivNormZeroNe (hL : MatrixIsSymmHermiteHermiteData L) : L.ω₁ ≠ 0 ∧ L.ω₂ ≠ 0 := by
  obtain ⟨h1, -, h3⟩ := hL
  exact ⟨fun h => by simp [h] at h1, fun h => by rw [h, zero_div, norm_zero] at h3; linarith⟩

lemma normSqApplySqNormLe (hL : MatrixIsSymmHermiteHermiteData L) : 1 / 2 ≤ (L.ω₂ / L.ω₁).im := by
  obtain ⟨h1, h2, h3⟩ := hL
  set τ := L.ω₂ / L.ω₁
  have hn : 1 ≤ τ.re * τ.re + τ.im * τ.im := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]; nlinarith
  have : τ.re * τ.re ≤ 1 / 4 := by
    have := abs_le.mp h2; nlinarith
  nlinarith

lemma powBoundInProof_819 (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
    (1 : ℝ) ≤ (a : ℝ) ^ 2 - |(a : ℝ) * b| + (b : ℝ) ^ 2 := by
  have key : (1 : ℤ) ≤ a ^ 2 - |a * b| + b ^ 2 := by
    rcases eq_or_ne a 0 with ha | ha
    · have hb : b ≠ 0 := h.resolve_left (not_not.mpr ha)
      subst ha; simp; exact Int.one_le_abs hb |>.trans (by nlinarith [abs_nonneg b, sq_abs b])
    rcases eq_or_ne b 0 with hb | hb
    · subst hb; simp; nlinarith [Int.one_le_abs ha, sq_abs a, abs_nonneg a]
    have h1 := Int.one_le_abs ha
    have h2 := Int.one_le_abs hb
    rw [abs_mul, ← sq_abs a, ← sq_abs b]
    nlinarith
  exact_mod_cast key

lemma oneLeNorm_17 (hL : MatrixIsSymmHermiteHermiteData L) (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) :
    1 ≤ ‖(a : ℂ) + b * (L.ω₂ / L.ω₁)‖ := by
  obtain ⟨h1, h2, h3⟩ := hL
  set τ := L.ω₂ / L.ω₁
  have hn : 1 ≤ τ.re * τ.re + τ.im * τ.im := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]; nlinarith
  have hr : |2 * (a * b * τ.re)| ≤ |(a : ℝ) * b| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [abs_nonneg ((a : ℝ) * b)]
  have hq : ‖(a : ℂ) + b * τ‖ ^ 2 = (a + b * τ.re) ^ 2 + (b * τ.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hi := powBoundInProof_819 a b h
  have hb2 : (b : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 * (τ.re * τ.re + τ.im * τ.im) := by nlinarith [sq_nonneg (b : ℝ)]
  have : 1 ≤ ‖(a : ℂ) + b * τ‖ ^ 2 := by
    rw [hq]; nlinarith [neg_abs_le (2 * (a * b * τ.re))]
  nlinarith [norm_nonneg ((a : ℂ) + b * τ)]

def ValuationCondition (ℓ : ℝ) (σ : ℂ) : Prop :=
  1 / (2 * ℓ) ≤ |σ.im| ∧ ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) → 1 / ℓ ≤ ‖(a : ℂ) + b * σ‖

lemma valuationCondition_66 (hL : MatrixIsSymmHermiteHermiteData L) (ℓ : ℝ) (hℓ : 1 ≤ ℓ) : ValuationCondition ℓ (L.ω₂ / L.ω₁) := by
  have hi := normSqApplySqNormLe L hL
  refine ⟨?_, fun a b h => ?_⟩
  · rw [abs_of_pos (by linarith)]
    calc 1 / (2 * ℓ) ≤ 1 / 2 := by gcongr; linarith
      _ ≤ _ := hi
  · calc 1 / ℓ ≤ 1 := by rw [div_le_one (by linarith)]; exact hℓ
      _ ≤ _ := oneLeNorm_17 L hL a b h

lemma valuationCondition_91 (hL : MatrixIsSymmHermiteHermiteData L) (ℓ : ℝ) (hℓ : 1 ≤ ℓ) (hτ : ‖L.ω₂ / L.ω₁‖ ≤ ℓ) :
    ValuationCondition ℓ (L.ω₁ / L.ω₂) := by
  obtain ⟨n1, n2Impl⟩ := zeroDivNormZeroNe L hL
  have hi := normSqApplySqNormLe L hL
  set τ := L.ω₂ / L.ω₁ with matrixInProof_982
  have inlInProof_57 : τ ≠ 0 := div_ne_zero n2Impl n1
  have hinv : L.ω₁ / L.ω₂ = τ⁻¹ := by rw [matrixInProof_982, inv_div]
  rw [hinv]
  have hns : 0 < Complex.normSq τ := Complex.normSq_pos.mpr inlInProof_57
  have hreImpl : τ.re * τ.re ≤ 1 / 4 := by have := abs_le.mp hL.2.1; nlinarith
  have himImpl : τ.im ≤ ℓ := (Complex.im_le_norm τ).trans hτ
  refine ⟨?_, fun a b h => ?_⟩
  · rw [Complex.inv_im, abs_div, abs_neg, abs_of_pos (by linarith), abs_of_pos hns,
      le_div_iff₀ hns, Complex.normSq_apply]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by linarith)]
    nlinarith
  · have e : (a : ℂ) + b * τ⁻¹ = ((b : ℂ) + a * τ) / τ := by field_simp; ring
    rw [e, norm_div]
    have hm := oneLeNorm_17 L hL b a h.symm
    have hCoreEqBy : 0 < ‖τ‖ := norm_pos_iff.mpr inlInProof_57
    rw [div_le_div_iff₀ (by linarith) hCoreEqBy]
    nlinarith

lemma latticeIffAdd_4 (h1 : L.ω₁ ≠ 0) (z : ℂ) :
    z ∈ L.lattice ↔ ∃ a b : ℤ, z = L.ω₁ * (a + b * (L.ω₂ / L.ω₁)) := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by field_simp⟩
  · rintro ⟨m, n, rfl⟩; exact ⟨m, n, by field_simp⟩

lemma latticeIffAdd_3 (h2 : L.ω₂ ≠ 0) (z : ℂ) :
    z ∈ L.lattice ↔ ∃ a b : ℤ, z = L.ω₂ * (a + b * (L.ω₁ / L.ω₂)) := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩; exact ⟨n, m, by field_simp; ring⟩
  · rintro ⟨m, n, rfl⟩; exact ⟨n, m, by field_simp; ring⟩

end EvalIdentityCastNeZeroCondition

section Blocks

variable {l : ℂ} (Λ : PeriodPairMatrixPrimData l)

lemma latticeDistinct (i : Fin 4) :
    Λ.periodPair_14 i ≠ 0 ∧
    (∀ z, z ∈ (Λ.detEqFromCols i).lattice ↔ ∃ a b : ℤ, z = Λ.periodPair_14 i * (a + b * degreeOfInProof Λ i)) ∧
    ‖(Λ.detEqFromCols i).ω₁‖ ≤ ‖Λ.periodPair_14 i‖ ∧ MatrixIsSymmHermiteHermiteData (Λ.detEqFromCols i) := by
  have r1 := Λ.yEqZero_4
  have r2 := Λ.yEqZero_3
  obtain ⟨a1, a2⟩ := zeroDivNormZeroNe _ r1
  obtain ⟨b1Impl, b2Impl⟩ := zeroDivNormZeroNe _ r2
  have m1 : ‖Λ.L1.ω₁‖ ≤ ‖Λ.L1.ω₂‖ := by
    have := r1.2.2; rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr a1), one_mul] at this; exact this
  have prodEqMul : ‖Λ.L2.ω₁‖ ≤ ‖Λ.L2.ω₂‖ := by
    have := r2.2.2; rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr b1Impl), one_mul] at this; exact this
  fin_cases i <;> simp only [PeriodPairMatrixPrimData.periodPair_14, PeriodPairMatrixPrimData.detEqFromCols, degreeOfInProof] <;> norm_num
  · exact ⟨a1, latticeIffAdd_4 _ a1, r1⟩
  · exact ⟨a2, latticeIffAdd_3 _ a2, m1, r1⟩
  · exact ⟨b1Impl, latticeIffAdd_4 _ b1Impl, r2⟩
  · exact ⟨b2Impl, latticeIffAdd_3 _ b2Impl, prodEqMul, r2⟩

lemma valuationCondition_2 (ℓ : ℝ) (hℓ : 1 ≤ ℓ) (h1 : ‖Λ.L1.ω₂ / Λ.L1.ω₁‖ ≤ ℓ)
    (h2 : ‖Λ.L2.ω₂ / Λ.L2.ω₁‖ ≤ ℓ) (i : Fin 4) : ValuationCondition ℓ (degreeOfInProof Λ i) := by
  fin_cases i <;> simp only [degreeOfInProof] <;> norm_num
  · exact valuationCondition_66 _ Λ.yEqZero_4 ℓ hℓ
  · exact valuationCondition_91 _ Λ.yEqZero_4 ℓ hℓ h1
  · exact valuationCondition_66 _ Λ.yEqZero_3 ℓ hℓ
  · exact valuationCondition_91 _ Λ.yEqZero_3 ℓ hℓ h2

lemma valueNeZero_208 (i : Fin 4) : (degreeOfInProof Λ i).im ≠ 0 := by
  have := valuationCondition_2 Λ (max 1 (max ‖Λ.L1.ω₂ / Λ.L1.ω₁‖ ‖Λ.L2.ω₂ / Λ.L2.ω₁‖)) (le_max_left _ _)
    (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)) i
  have h := this.1
  intro h0
  rw [h0, abs_zero] at h
  have : 0 < 1 / (2 * max 1 (max ‖Λ.L1.ω₂ / Λ.L1.ω₁‖ ‖Λ.L2.ω₂ / Λ.L2.ω₁‖)) := by positivity
  linarith

end Blocks

section Factors

variable {l : ℂ} (Λ : PeriodPairMatrixPrimData l)

lemma iccEqAdd_5 (K : ℕ) : (Finset.Icc (-(K : ℤ)) K).card = 2 * K + 1 := by
  rw [Int.card_Icc]; omega

lemma absPosUnfold (ℓ : ℕ) (i : Fin 4) (k : ℤ) (hk : k ∈ Finset.Icc (-(A.CutOutInWeightContainsSpecial Λ ℓ i : ℤ)) (A.CutOutInWeightContainsSpecial Λ ℓ i)) :
    |(k : ℝ) * (degreeOfInProof Λ i).im| ≤ A.charpolyCarrier ℓ + 2 := by
  have hI : 0 < |(degreeOfInProof Λ i).im| := abs_pos.mpr (valueNeZero_208 Λ i)
  have hY : 0 ≤ A.charpolyCarrier ℓ + 2 := by unfold A.charpolyCarrier; positivity
  have hK : ((A.CutOutInWeightContainsSpecial Λ ℓ i : ℕ) : ℝ) ≤ (A.charpolyCarrier ℓ + 2) / |(degreeOfInProof Λ i).im| := Nat.floor_le (by positivity)
  have hk' : |(k : ℝ)| ≤ (A.CutOutInWeightContainsSpecial Λ ℓ i : ℝ) := by
    rw [Finset.mem_Icc] at hk
    rw [abs_le]; constructor <;> [have := hk.1; have := hk.2] <;> exact_mod_cast (by omega)
  rw [abs_mul]
  calc |(k : ℝ)| * |(degreeOfInProof Λ i).im| ≤ (A.charpolyCarrier ℓ + 2) / |(degreeOfInProof Λ i).im| * |(degreeOfInProof Λ i).im| := by
        gcongr; exact hk'.trans hK
    _ = A.charpolyCarrier ℓ + 2 := by field_simp

lemma bMemIcc (ℓ : ℕ) (i : Fin 4) (b : ℤ) (h : |(b : ℝ) * (degreeOfInProof Λ i).im| < A.charpolyCarrier ℓ + 2) :
    b ∈ Finset.Icc (-(A.CutOutInWeightContainsSpecial Λ ℓ i : ℤ)) (A.CutOutInWeightContainsSpecial Λ ℓ i) := by
  have hI : 0 < |(degreeOfInProof Λ i).im| := abs_pos.mpr (valueNeZero_208 Λ i)
  rw [abs_mul, ← lt_div_iff₀ hI] at h
  have h1 : b.natAbs ≤ A.CutOutInWeightContainsSpecial Λ ℓ i := by
    apply Nat.le_floor
    rw [Nat.cast_natAbs, Int.cast_abs]; exact h.le
  rw [Finset.mem_Icc]; constructor <;> omega

lemma finsuppLeCard (ℓ : ℕ) (hℓ : 46000 ≤ ℓ) (i : Fin 4) (hg : ValuationCondition ℓ (degreeOfInProof Λ i)) :
    (2 * A.CutOutInWeightContainsSpecial Λ ℓ i + 1 : ℝ) ≤ 5 * ℓ * A.charpolyCarrier ℓ := by
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hI : 0 < |(degreeOfInProof Λ i).im| := abs_pos.mpr (valueNeZero_208 Λ i)
  have hY : 0 ≤ A.charpolyCarrier ℓ + 2 := by unfold A.charpolyCarrier; positivity
  have hK : ((A.CutOutInWeightContainsSpecial Λ ℓ i : ℕ) : ℝ) ≤ (A.charpolyCarrier ℓ + 2) / |(degreeOfInProof Λ i).im| := Nat.floor_le (by positivity)
  have h2 : (A.charpolyCarrier ℓ + 2) / |(degreeOfInProof Λ i).im| ≤ (A.charpolyCarrier ℓ + 2) * (2 * ℓ) := by
    rw [div_le_iff₀ hI]
    have := hg.1
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith
  have hCharpolyCarrierEqBy : 9 ≤ A.charpolyCarrier ℓ := by
    unfold A.charpolyCarrier; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 46000) hl 7]
  nlinarith

lemma addEqIcc (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) :
    iccSin Λ ℓ i (ζ + 1) = (-1) ^ (Finset.Icc (-(A.CutOutInWeightContainsSpecial Λ ℓ i : ℤ)) (A.CutOutInWeightContainsSpecial Λ ℓ i)).card * iccSin Λ ℓ i ζ := by
  unfold iccSin
  rw [← Finset.prod_neg]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [show (Real.pi : ℂ) * (ζ + 1 - k * degreeOfInProof Λ i) = (Real.pi : ℂ) * (ζ - k * degreeOfInProof Λ i) + Real.pi by ring,
    Complex.sin_add_pi]

lemma iccSinIdentity_2 (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) :
    iccSin Λ ℓ i (ζ + 1) ^ 2 = iccSin Λ ℓ i ζ ^ 2 := by
  rw [addEqIcc, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]; simp

lemma latticeMembership_2 (i : Fin 4) : Λ.periodPair_14 i ∈ (Λ.detEqFromCols i).lattice :=
  ((latticeDistinct Λ i).2.1 _).mpr ⟨1, 0, by simp⟩

lemma addIdentity_682 (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) : toRingHomInProof Λ ℓ i (ζ + 1) = toRingHomInProof Λ ℓ i ζ := by
  have hvImpl := latticeMembership_2 Λ i
  have e : Λ.periodPair_14 i * (ζ + 1) = Λ.periodPair_14 i * ζ + Λ.periodPair_14 i := by ring
  have hiff : Λ.periodPair_14 i * (ζ + 1) ∈ (Λ.detEqFromCols i).lattice ↔ Λ.periodPair_14 i * ζ ∈ (Λ.detEqFromCols i).lattice := by
    rw [e]; exact ⟨fun h => by simpa using Submodule.sub_mem _ h hvImpl, fun h => Submodule.add_mem _ h hvImpl⟩
  unfold toRingHomInProof
  by_cases h : Λ.periodPair_14 i * ζ ∈ (Λ.detEqFromCols i).lattice
  · rw [if_pos (hiff.mpr h), if_pos h]
    have hf : (fun z => iccSin Λ ℓ i (z + 1)) =
        fun z => (-1 : ℂ) ^ (Finset.Icc (-(A.CutOutInWeightContainsSpecial Λ ℓ i : ℤ)) (A.CutOutInWeightContainsSpecial Λ ℓ i)).card * iccSin Λ ℓ i z :=
      funext fun z => addEqIcc Λ ℓ i z
    have hd := congrArg (fun g => deriv g ζ) hf
    simp only [deriv_comp_add_const, deriv_const_mul_field'] at hd
    rw [hd, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul]; simp
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, iccSinIdentity_2]
    unfold PeriodPairMatrixPrimData.inlEqValueNonpos
    rw [e, PeriodPair.weierstrassP_add_coe (Λ.detEqFromCols i) (Λ.periodPair_14 i * ζ) ⟨_, hvImpl⟩]

end Factors

end IsogenyEstimates.TranscendenceMethod.TwoCosTwoSinTheory

namespace IsogenyEstimates.TranscendenceMethod

open IsogenyEstimates.TranscendenceMethod.A IsogenyEstimates.TranscendenceMethod.TwoCosTwoSinTheory

theorem addIdentity_631 : IsogenyEstimates.TranscendenceMethod.A.IccSinCondition := fun l Λ ℓ i ζ =>
  ⟨iccSinIdentity_2 Λ ℓ i ζ, addIdentity_682 Λ ℓ i ζ⟩

theorem TwoCosTwoSinTheory.valuationCondition_39 (h2f : IsogenyEstimates.TranscendenceMethod.A.NumberFieldOrderReductionCondition_4) : IsogenyEstimates.TranscendenceMethod.A.NumberFieldOrderReductionCondition_9 := by
  intro l Λ ℓ K1 _ _ ι l1 r H i
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.hLe_16
  obtain ⟨t1, t2⟩ := h2f l Λ ℓ K1 ι l1 r H
  have hg := valuationCondition_2 Λ ℓ (by linarith) t1 t2 i
  exact ⟨hg.1, finsuppLeCard Λ ℓ H.hLe_16 i hg⟩

theorem TwoCosTwoSinTheory.valuationConditionIcc (h2f : IsogenyEstimates.TranscendenceMethod.A.NumberFieldOrderReductionCondition_4) : IsogenyEstimates.TranscendenceMethod.A.NumberFieldOrderReductionCondition_7 := by
  intro l Λ ℓ K1 _ _ ι l1 r H i ζ hζ
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.hLe_16
  obtain ⟨t1, t2⟩ := h2f l Λ ℓ K1 ι l1 r H
  have hg := valuationCondition_2 Λ ℓ (by linarith) t1 t2 i
  have hc := finsuppLeCard Λ ℓ H.hLe_16 i hg
  have hAlgebraMapNeZero : (0 : ℝ) < ℓ := by linarith
  have hf : ∀ k ∈ Finset.Icc (-(A.CutOutInWeightContainsSpecial Λ ℓ i : ℤ)) (A.CutOutInWeightContainsSpecial Λ ℓ i),
      1 / (4 * (ℓ : ℝ)) ≤ ‖Complex.sin ((Real.pi : ℂ) * (ζ - k * degreeOfInProof Λ i))‖ := by
    intro k _
    have h2 := mulLeSin (ζ - k * degreeOfInProof Λ i) (1 / (4 * ℓ)) (fun n => by
      have hm := hg.2 (1 - 2 * n) (-2 * k) (Or.inl (by omega))
      have e : ((1 - 2 * n : ℤ) : ℂ) + ((-2 * k : ℤ) : ℂ) * degreeOfInProof Λ i =
          2 * (1 / 2 - (n + k * degreeOfInProof Λ i)) := by push_cast; ring
      rw [e, norm_mul, Complex.norm_two] at hm
      have t := norm_sub_le (ζ - k * degreeOfInProof Λ i - n) (ζ - 1 / 2)
      have e2 : (ζ - k * degreeOfInProof Λ i - n) - (ζ - 1 / 2) = 1 / 2 - ((n : ℂ) + k * degreeOfInProof Λ i) := by ring
      rw [e2] at t
      have : 1 / (4 * (ℓ : ℝ)) = 1 / (2 * ℓ) - 1 / (4 * ℓ) := by field_simp; norm_num
      have : 1 / (2 * (ℓ : ℝ)) = 1 / ℓ / 2 := by field_simp
      linarith)
    have : 1 / (4 * (ℓ : ℝ)) ≤ 2 * (1 / (4 * ℓ)) := by
      have : 0 ≤ 1 / (4 * (ℓ : ℝ)) := by positivity
      linarith
    linarith
  unfold iccSin
  rw [norm_prod]
  have hp : (1 / (4 * (ℓ : ℝ))) ^ (Finset.Icc (-(A.CutOutInWeightContainsSpecial Λ ℓ i : ℤ)) (A.CutOutInWeightContainsSpecial Λ ℓ i)).card ≤
      ∏ k ∈ Finset.Icc (-(A.CutOutInWeightContainsSpecial Λ ℓ i : ℤ)) (A.CutOutInWeightContainsSpecial Λ ℓ i),
        ‖Complex.sin ((Real.pi : ℂ) * (ζ - k * degreeOfInProof Λ i))‖ := by
    rw [← Finset.prod_const]; exact Finset.prod_le_prod₀ (fun _ _ => by positivity) hf
  rw [iccEqAdd_5] at hp
  refine le_trans ?_ hp
  rw [Real.rpow_neg (by positivity), one_div, inv_pow]
  apply inv_anti₀ (by positivity)
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  exact_mod_cast hc

end IsogenyEstimates.TranscendenceMethod

namespace IsogenyEstimates.TranscendenceMethod.TwoCosTwoSinTheory

open IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.A

lemma mvPolynomialEqSupport_21 {l : ℂ} (Λ : PeriodPairMatrixPrimData l) (z : Fin 4 → ℂ) (F : MvPolynomial (Fin 4) ℤ) :
    MvPolynomial.aeval (Λ.maxLeRange z) (mvPolynomialAddSubmonoid (MvPolynomial.map (Int.castRingHom ℂ) F)) =
      ∑ m ∈ F.support, ((F.coeff m : ℤ) : ℂ) * ∏ i, Λ.inlEqValueNonpos i (z i) ^ (m i) := by
  rw [mvPolynomialAddSubmonoid, MvPolynomial.aeval_rename, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
    MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1

end IsogenyEstimates.TranscendenceMethod.TwoCosTwoSinTheory

namespace IsogenyEstimates.TranscendenceMethod

open IsogenyEstimates.TranscendenceMethod.A IsogenyEstimates.TranscendenceMethod.TwoCosTwoSinTheory

theorem mulSumSupportCoeff : IsogenyEstimates.TranscendenceMethod.A.MvPolynomialDegreeOfCondition_2 := by
  intro l Λ ℓ F t s hdegImpl valuationWithZero_4
  rw [mvPolynomialEqSupport_21, Finset.mul_sum, supportCoeff_13]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hmi : m i ≤ IsogenyEstimates.TranscendenceMethod.endInProof_3 ℓ := (MvPolynomial.monomial_le_degreeOf i hm).trans (hdegImpl i).le
  rw [toRingHomInProof, if_neg (valuationWithZero_4 i), mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
  congr 2
  omega

end IsogenyEstimates.TranscendenceMethod

namespace IsogenyEstimates.TranscendenceMethod.TwoCosTwoSinTheory

open IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.A Filter Topology

section AnalyticOnNhdCoeffCondition

variable {l : ℂ} (Λ : PeriodPairMatrixPrimData l) (ℓ : ℕ) (i : Fin 4)

lemma differentiableIccSin_2 : Differentiable ℂ (iccSin Λ ℓ i) := by
  unfold iccSin; fun_prop

lemma zIdentity_44 (naturalInProof_46 : ℂ) (h : Λ.periodPair_14 i * naturalInProof_46 ∈ (Λ.detEqFromCols i).lattice) (hI : |naturalInProof_46.im| < A.charpolyCarrier ℓ + 2) :
    iccSin Λ ℓ i naturalInProof_46 = 0 := by
  obtain ⟨a, b, hab⟩ := ((latticeDistinct Λ i).2.1 _).mp h
  have hz : naturalInProof_46 = a + b * degreeOfInProof Λ i := mul_left_cancel₀ (latticeDistinct Λ i).1 hab
  have hb := bMemIcc Λ ℓ i b (by rw [hz] at hI; simpa using hI)
  unfold iccSin
  apply Finset.prod_eq_zero hb
  rw [hz, show (Real.pi : ℂ) * (a + b * degreeOfInProof Λ i - b * degreeOfInProof Λ i) = a * Real.pi by ring]
  exact Complex.sin_int_mul_pi a

lemma mulNotMemLattice_3 (naturalInProof_46 : ℂ) : ∀ᶠ ζ in 𝓝 naturalInProof_46,
    Λ.periodPair_14 i * ζ ∉ ((Λ.detEqFromCols i).lattice : Set ℂ) \ {Λ.periodPair_14 i * naturalInProof_46} :=
  (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
    ((Λ.detEqFromCols i).compl_lattice_sdiff_singleton_mem_nhds (Λ.periodPair_14 i * naturalInProof_46))

lemma differentiableAtInProof_23 (naturalInProof_46 : ℂ) (hI : |naturalInProof_46.im| < A.charpolyCarrier ℓ + 2) : DifferentiableAt ℂ (toRingHomInProof Λ ℓ i) naturalInProof_46 := by
  have hϖ := (latticeDistinct Λ i).1
  by_cases h : Λ.periodPair_14 i * naturalInProof_46 ∈ (Λ.detEqFromCols i).lattice
  · have hS0 := zIdentity_44 Λ ℓ i naturalInProof_46 h hI
    have heq : toRingHomInProof Λ ℓ i =ᶠ[𝓝 naturalInProof_46] fun ζ => (dslope (iccSin Λ ℓ i) naturalInProof_46 ζ) ^ 2 / Λ.periodPair_14 i ^ 2 *
        ((Λ.periodPair_14 i * ζ - Λ.periodPair_14 i * naturalInProof_46) ^ 2 *
          PeriodPair.weierstrassPExcept (Λ.detEqFromCols i) (Λ.periodPair_14 i * naturalInProof_46) (Λ.periodPair_14 i * ζ) + 1 -
          (Λ.periodPair_14 i * ζ - Λ.periodPair_14 i * naturalInProof_46) ^ 2 / (Λ.periodPair_14 i * naturalInProof_46) ^ 2) -
        iccSin Λ ℓ i ζ ^ 2 * (IsogenyEstimates.arrIdentity l / 3) := by
      filter_upwards [mulNotMemLattice_3 Λ i naturalInProof_46] with ζ hζ
      by_cases hz : ζ = naturalInProof_46
      · subst hz
        rw [toRingHomInProof, if_pos h, dslope_same, hS0]
        simp
      · have hNeInProof : Λ.periodPair_14 i * ζ ≠ Λ.periodPair_14 i * naturalInProof_46 := fun he => hz (mul_left_cancel₀ hϖ he)
        have hn : Λ.periodPair_14 i * ζ ∉ (Λ.detEqFromCols i).lattice := fun hm => hζ ⟨hm, hNeInProof⟩
        rw [toRingHomInProof, if_neg hn]
        have hAevalIdentity_34 := (Λ.detEqFromCols i).ite_eq_one_sub_sq_mul_weierstrassP (Λ.periodPair_14 i * naturalInProof_46) h (Λ.periodPair_14 i * ζ)
        rw [if_neg hNeInProof] at hAevalIdentity_34
        have hsdImpl := sub_smul_dslope (iccSin Λ ℓ i) naturalInProof_46 ζ
        rw [hS0, sub_zero, smul_eq_mul] at hsdImpl
        simp only [PeriodPairMatrixPrimData.inlEqValueNonpos]
        rw [← hAevalIdentity_34, ← hsdImpl]
        field_simp
    rw [heq.differentiableAt_iff]
    have hdSImpl : DifferentiableAt ℂ (dslope (iccSin Λ ℓ i) naturalInProof_46) naturalInProof_46 :=
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr
        (differentiableIccSin_2 Λ ℓ i).differentiableOn).differentiableAt Filter.univ_mem
    have hP : DifferentiableAt ℂ (PeriodPair.weierstrassPExcept (Λ.detEqFromCols i) (Λ.periodPair_14 i * naturalInProof_46))
        (Λ.periodPair_14 i * naturalInProof_46) := ((Λ.detEqFromCols i).analyticAt_weierstrassPExcept _).differentiableAt
    have hlinImpl : DifferentiableAt ℂ (fun ζ : ℂ => Λ.periodPair_14 i * ζ) naturalInProof_46 := differentiableAt_id.const_mul _
    have hP' : DifferentiableAt ℂ (fun ζ : ℂ =>
        PeriodPair.weierstrassPExcept (Λ.detEqFromCols i) (Λ.periodPair_14 i * naturalInProof_46) (Λ.periodPair_14 i * ζ)) naturalInProof_46 :=
      hP.comp naturalInProof_46 hlinImpl
    have hq : DifferentiableAt ℂ (fun ζ : ℂ => (Λ.periodPair_14 i * ζ - Λ.periodPair_14 i * naturalInProof_46) ^ 2) naturalInProof_46 :=
      (hlinImpl.sub_const _).pow 2
    exact (((hdSImpl.pow 2).div_const _).mul (((hq.mul hP').add_const 1).sub (hq.div_const _))).sub
      (((differentiableIccSin_2 Λ ℓ i naturalInProof_46).pow 2).mul_const _)
  · have hopen : ∀ᶠ ζ in 𝓝 naturalInProof_46, Λ.periodPair_14 i * ζ ∉ ((Λ.detEqFromCols i).lattice : Set ℂ) :=
      (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
        ((Λ.detEqFromCols i).isClosed_lattice.isOpen_compl.mem_nhds h)
    have heq : toRingHomInProof Λ ℓ i =ᶠ[𝓝 naturalInProof_46] fun ζ => iccSin Λ ℓ i ζ ^ 2 * Λ.inlEqValueNonpos i (Λ.periodPair_14 i * ζ) := by
      filter_upwards [hopen] with ζ hζ
      unfold toRingHomInProof; exact if_neg (fun hm => hζ hm)
    rw [heq.differentiableAt_iff]
    have hP : DifferentiableAt ℂ (PeriodPair.weierstrassP (Λ.detEqFromCols i)) (Λ.periodPair_14 i * naturalInProof_46) :=
      (Λ.detEqFromCols i).differentiableOn_weierstrassP.differentiableAt
        ((Λ.detEqFromCols i).isClosed_lattice.isOpen_compl.mem_nhds h)
    simp only [PeriodPairMatrixPrimData.inlEqValueNonpos]
    exact ((differentiableIccSin_2 Λ ℓ i naturalInProof_46).pow 2).mul
      ((hP.comp naturalInProof_46 (differentiableAt_id.const_mul _)).sub_const _)

end AnalyticOnNhdCoeffCondition

lemma arrIdentityLeNorm {l : ℂ} (Λ : PeriodPairMatrixPrimData l) : ‖IsogenyEstimates.arrIdentity l‖ ≤ 3 + 1260 * ‖Λ.L1.ω₁‖⁻¹ ^ 4 := by
  have hc : (IsogenyEstimates.arrIdentity l) ^ 2 / 3 - Λ.L1.g₂ / 4 = l := by
    have h := congrArg (fun p => p.coeff 1) Λ.sInfExp
    have hf : IsogenyEstimates.f l = Polynomial.X ^ 3 - Polynomial.C (1 + l) * Polynomial.X ^ 2 +
        Polynomial.C l * Polynomial.X := by
      simp only [IsogenyEstimates.f, Polynomial.C_add, Polynomial.C_1]; ring
    rw [hf] at h
    simp only [lIdentity] at h
    simp [Polynomial.coeff_X, Polynomial.coeff_C, pow_succ, mul_add, add_mul,
      Polynomial.coeff_mul_X, Polynomial.coeff_C_mul] at h
    linear_combination h
  set W := ‖Λ.L1.ω₁‖⁻¹ with hW
  have hPolynomialGtAlgebraMap : 0 ≤ W := by positivity
  obtain ⟨hsum, hle⟩ := IsogenyEstimates.TranscendenceMethod.hiiInProof_2 Λ.L1 Λ.yEqZero_4
  have hminImpl := (IsogenyEstimates.TranscendenceMethod.hiiInProof Λ.L1 Λ.yEqZero_4).2
  have hptImpl : ∀ w : Λ.L1.lattice, ‖(((w : ℂ) ^ 4)⁻¹ : ℂ)‖ ≤ W * ‖(w : ℂ)‖⁻¹ ^ 3 := by
    intro w
    rw [norm_inv, norm_pow, ← inv_pow]
    by_cases hw : (w : ℂ) = 0
    · simp [hw]
    · have h1 : ‖(w : ℂ)‖⁻¹ ≤ W := by
        rw [hW]; exact inv_anti₀ (norm_pos_iff.mpr (zeroDivNormZeroNe _ Λ.yEqZero_4).1) (hminImpl w w.2 hw)
      rw [pow_succ]
      nlinarith [pow_nonneg (inv_nonneg.mpr (norm_nonneg (w : ℂ))) 3]
  have hs2Impl : Summable fun w : Λ.L1.lattice => W * ‖(w : ℂ)‖⁻¹ ^ 3 := hsum.mul_left W
  have hs1 : Summable fun w : Λ.L1.lattice => ‖(((w : ℂ) ^ 4)⁻¹ : ℂ)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hptImpl hs2Impl
  have hG : ‖Λ.L1.G 4‖ ≤ 21 * W ^ 4 := by
    calc ‖Λ.L1.G 4‖ ≤ ∑' w : Λ.L1.lattice, ‖(((w : ℂ) ^ 4)⁻¹ : ℂ)‖ := norm_tsum_le_tsum_norm hs1
      _ ≤ ∑' w : Λ.L1.lattice, W * ‖(w : ℂ)‖⁻¹ ^ 3 := Summable.tsum_le_tsum hptImpl hs1 hs2Impl
      _ = W * ∑' w : Λ.L1.lattice, ‖(w : ℂ)‖⁻¹ ^ 3 := tsum_mul_left
      _ ≤ W * (21 * W ^ 3) := by gcongr
      _ = 21 * W ^ 4 := by ring
  have hg2 : ‖Λ.L1.g₂‖ ≤ 1260 * W ^ 4 := by
    rw [PeriodPair.g₂, norm_mul]; norm_num; linarith
  have hq : l ^ 2 = l - 1 + 3 * Λ.L1.g₂ / 4 := by
    have : IsogenyEstimates.arrIdentity l = -(1 + l) := rfl
    rw [this] at hc; linear_combination (3 : ℂ) * hc
  have hx : ‖l‖ ^ 2 ≤ ‖l‖ + 1 + 3 / 4 * ‖Λ.L1.g₂‖ := by
    rw [← norm_pow, hq]
    calc ‖l - 1 + 3 * Λ.L1.g₂ / 4‖ ≤ ‖l - 1‖ + ‖3 * Λ.L1.g₂ / 4‖ := norm_add_le _ _
      _ ≤ ‖l‖ + 1 + 3 / 4 * ‖Λ.L1.g₂‖ := by
        have := norm_sub_le l 1
        rw [norm_div, norm_mul]; norm_num at this ⊢; linarith
  have hPowEqPowBound_12 : 0 ≤ W ^ 4 := by positivity
  have hl : ‖l‖ ≤ 2 + 945 * W ^ 4 := by
    by_contra hcon
    have hcon := not_le.mp hcon
    nlinarith [norm_nonneg l]
  have : IsogenyEstimates.arrIdentity l = -(1 + l) := rfl
  rw [this, norm_neg]
  calc ‖1 + l‖ ≤ ‖(1 : ℂ)‖ + ‖l‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_one]; linarith

end IsogenyEstimates.TranscendenceMethod.TwoCosTwoSinTheory

namespace IsogenyEstimates.TranscendenceMethod.TwoCosTwoSinTheory

open IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.A Filter Topology

section Bounds

variable {l : ℂ} (Λ : PeriodPairMatrixPrimData l) (ℓ : ℕ) (i : Fin 4)

lemma sinIdentity_5 (u : ℂ) (a : ℤ) :
    ‖Complex.sin ((Real.pi : ℂ) * (u + a))‖ = ‖Complex.sin ((Real.pi : ℂ) * u)‖ := by
  rw [mul_add, Complex.sin_add, mul_comm (Real.pi : ℂ) (a : ℂ), Complex.sin_int_mul_pi, mul_zero,
    add_zero, norm_mul]
  have := Complex.sin_sq_add_cos_sq ((a : ℂ) * Real.pi)
  rw [Complex.sin_int_mul_pi] at this
  have h2 : Complex.cos ((a : ℂ) * Real.pi) ^ 2 = 1 := by simpa using this
  have h3 := congrArg norm h2
  rw [norm_pow, norm_one] at h3
  rw [(pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h3, mul_one]

lemma sizeLeTower (ζ : ℂ) (k : ℤ) (hk : k ∈ Finset.Icc (-(A.CutOutInWeightContainsSpecial Λ ℓ i : ℤ)) (A.CutOutInWeightContainsSpecial Λ ℓ i)) :
    ‖Complex.sin ((Real.pi : ℂ) * (ζ - k * degreeOfInProof Λ i))‖ ≤
      Real.exp (Real.pi * (|ζ.im| + A.charpolyCarrier ℓ + 2)) := by
  refine (sinLeExp_3 _).trans (Real.exp_le_exp.mpr ?_)
  have e : ((Real.pi : ℂ) * (ζ - k * degreeOfInProof Λ i)).im = Real.pi * (ζ.im - k * (degreeOfInProof Λ i).im) := by simp
  rw [e, abs_mul, abs_of_pos Real.pi_pos]
  have := absPosUnfold Λ ℓ i k hk
  have := abs_sub ζ.im (k * (degreeOfInProof Λ i).im)
  nlinarith [Real.pi_pos]

lemma iccSinLeExp_3 (ζ : ℂ) :
    ‖iccSin Λ ℓ i ζ‖ ≤ Real.exp ((2 * A.CutOutInWeightContainsSpecial Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.charpolyCarrier ℓ + 2))) := by
  unfold iccSin
  rw [norm_prod]
  calc _ ≤ ∏ _k ∈ Finset.Icc (-(A.CutOutInWeightContainsSpecial Λ ℓ i : ℤ)) (A.CutOutInWeightContainsSpecial Λ ℓ i),
        Real.exp (Real.pi * (|ζ.im| + A.charpolyCarrier ℓ + 2)) :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k hk => sizeLeTower Λ ℓ i ζ k hk)
    _ = _ := by rw [Finset.prod_const, iccEqAdd_5, ← Real.exp_nat_mul]; push_cast; ring_nf

lemma iccSinLeExp_4 (ζ naturalInProof_46 : ℂ) (h0 : Λ.periodPair_14 i * naturalInProof_46 ∈ (Λ.detEqFromCols i).lattice)
    (hI0 : |naturalInProof_46.im| < A.charpolyCarrier ℓ + 2) (hd : ‖ζ - naturalInProof_46‖ ≤ 1 / 2) :
    ‖iccSin Λ ℓ i ζ‖ ≤
      30 * ‖ζ - naturalInProof_46‖ * Real.exp ((2 * A.CutOutInWeightContainsSpecial Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.charpolyCarrier ℓ + 2))) := by
  obtain ⟨a, b, hab⟩ := ((latticeDistinct Λ i).2.1 _).mp h0
  have hz : naturalInProof_46 = a + b * degreeOfInProof Λ i := mul_left_cancel₀ (latticeDistinct Λ i).1 hab
  have hb := bMemIcc Λ ℓ i b (by rw [hz] at hI0; simpa using hI0)
  set B := Real.exp (Real.pi * (|ζ.im| + A.charpolyCarrier ℓ + 2))
  have hB1 : 1 ≤ B := Real.one_le_exp (by have := Real.pi_pos; unfold A.charpolyCarrier; positivity)
  unfold iccSin
  rw [← Finset.mul_prod_erase _ _ hb, norm_mul, norm_prod]
  have h1 : ‖Complex.sin ((Real.pi : ℂ) * (ζ - b * degreeOfInProof Λ i))‖ ≤ 30 * ‖ζ - naturalInProof_46‖ := by
    have e : ζ - b * degreeOfInProof Λ i = (ζ - naturalInProof_46) + a := by rw [hz]; ring
    rw [e, sinIdentity_5]
    refine (sinLeExp_5 _ (1 / 2) hd).trans ?_
    have hp := Real.pi_lt_d2
    have he : Real.exp (Real.pi * (1 / 2)) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
    have he2Impl : Real.exp 2 ≤ 7.39 := by
      have := Real.exp_one_lt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
    have : Real.pi * Real.exp (Real.pi * (1 / 2)) ≤ 30 := by nlinarith [Real.pi_pos, Real.exp_pos (Real.pi * (1 / 2))]
    nlinarith [norm_nonneg (ζ - naturalInProof_46)]
  have h2 : ∏ k ∈ (Finset.Icc (-(A.CutOutInWeightContainsSpecial Λ ℓ i : ℤ)) (A.CutOutInWeightContainsSpecial Λ ℓ i)).erase b,
      ‖Complex.sin ((Real.pi : ℂ) * (ζ - k * degreeOfInProof Λ i))‖ ≤
        Real.exp ((2 * A.CutOutInWeightContainsSpecial Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.charpolyCarrier ℓ + 2))) := by
    calc _ ≤ ∏ _k ∈ (Finset.Icc (-(A.CutOutInWeightContainsSpecial Λ ℓ i : ℤ)) (A.CutOutInWeightContainsSpecial Λ ℓ i)).erase b, B :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
            (fun k hk => sizeLeTower Λ ℓ i ζ k (Finset.mem_of_mem_erase hk))
      _ = B ^ (2 * A.CutOutInWeightContainsSpecial Λ ℓ i) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem hb, iccEqAdd_5]; rfl
      _ ≤ B ^ (2 * A.CutOutInWeightContainsSpecial Λ ℓ i + 1) := pow_le_pow_right₀ hB1 (by omega)
      _ = _ := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  calc _ ≤ 30 * ‖ζ - naturalInProof_46‖ * Real.exp ((2 * A.CutOutInWeightContainsSpecial Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.charpolyCarrier ℓ + 2))) :=
        mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = _ := rfl

lemma normLeExp_37 (ζ : ℂ) (hI : |ζ.im| ≤ A.charpolyCarrier ℓ + 3 / 2) (hn : Λ.periodPair_14 i * ζ ∉ (Λ.detEqFromCols i).lattice)
    (hℓ : 1 ≤ (ℓ : ℝ)) (hτ : ‖(Λ.detEqFromCols i).ω₂ / (Λ.detEqFromCols i).ω₁‖ ≤ ℓ) :
    ‖toRingHomInProof Λ ℓ i ζ‖ ≤ Real.exp (2 * ((2 * A.CutOutInWeightContainsSpecial Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.charpolyCarrier ℓ + 2)))) *
      (900 * ‖(Λ.detEqFromCols i).ω₁‖⁻¹ ^ 2 + 252 * (ℓ : ℝ) ^ 2 * ‖(Λ.detEqFromCols i).ω₁‖⁻¹ ^ 2 +
        ‖IsogenyEstimates.arrIdentity l‖ / 3) := by
  obtain ⟨hϖ, submoduleSpanInProof_52, hOneStrictBound_5, hred⟩ := latticeDistinct Λ i
  set L := Λ.detEqFromCols i with hL
  set ϖ := Λ.periodPair_14 i with periodPair_41
  set P := (2 * A.CutOutInWeightContainsSpecial Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.charpolyCarrier ℓ + 2)) with hPdef
  set W := ‖L.ω₁‖⁻¹ with hW
  have hOneDistinct_2 : 0 < ‖L.ω₁‖ := norm_pos_iff.mpr (zeroDivNormZeroNe L hred).1
  have hPolynomialGtAlgebraMap : 0 ≤ W := by positivity
  have hNormEqInvAnti : ‖ϖ‖⁻¹ ≤ W := inv_anti₀ hOneDistinct_2 hOneStrictBound_5
  have hNormEqNormPosIff_4 : 0 < ‖ϖ‖ := norm_pos_iff.mpr hϖ
  obtain ⟨y, hy, distInProof_13⟩ := L.isClosed_lattice.exists_infDist_eq_dist ⟨0, L.lattice.zero_mem⟩ (ϖ * ζ)
  set z := ϖ * ζ - y with ratFunc_83
  have hz0Impl : z ≠ 0 := fun h => hn (by rw [sub_eq_zero] at h; rw [h]; exact hy)
  have valuationAlgebraMap_5 : ∀ w ∈ L.lattice, ‖z‖ ≤ ‖z - w‖ := by
    intro w hw
    have h1 := Metric.infDist_le_dist_of_mem (x := ϖ * ζ) (Submodule.add_mem _ (show y ∈ L.lattice from hy) hw)
    rw [distInProof_13, dist_eq_norm, dist_eq_norm] at h1
    rw [ratFunc_83, show ϖ * ζ - y - w = ϖ * ζ - (y + w) by ring]; exact h1
  obtain ⟨-, ha, hP⟩ := IsogenyEstimates.TranscendenceMethod.normPosIffLattice L hred z hz0Impl valuationAlgebraMap_5
  have hwp : PeriodPair.weierstrassP L (ϖ * ζ) = PeriodPair.weierstrassP L z := by
    rw [ratFunc_83]; exact ((L.weierstrassP_sub_coe (ϖ * ζ) ⟨y, hy⟩)).symm
  have hmax : max ‖z / L.ω₁‖ (‖z / L.ω₁‖ ^ 2) ≤ (ℓ : ℝ) ^ 2 := by
    have h1 := ha.trans hτ
    apply max_le <;> nlinarith [norm_nonneg (z / L.ω₁)]
  have hx : ‖Λ.inlEqValueNonpos i (ϖ * ζ)‖ ≤ ‖z‖⁻¹ ^ 2 + (252 * (ℓ : ℝ) ^ 2 * W ^ 2 + ‖IsogenyEstimates.arrIdentity l‖ / 3) := by
    unfold PeriodPairMatrixPrimData.inlEqValueNonpos
    rw [← hL, hwp]
    have t1 := norm_sub_le (PeriodPair.weierstrassP L z - 1 / z ^ 2) (-(1 / z ^ 2))
    have t2 : ‖PeriodPair.weierstrassP L z - IsogenyEstimates.arrIdentity l / 3‖ ≤
        ‖PeriodPair.weierstrassP L z‖ + ‖IsogenyEstimates.arrIdentity l‖ / 3 := by
      refine (norm_sub_le _ _).trans ?_; rw [norm_div]; norm_num
    have t3Impl : ‖PeriodPair.weierstrassP L z‖ ≤ ‖PeriodPair.weierstrassP L z - 1 / z ^ 2‖ + ‖z‖⁻¹ ^ 2 := by
      have := norm_add_le (PeriodPair.weierstrassP L z - 1 / z ^ 2) (1 / z ^ 2)
      rw [sub_add_cancel] at this
      calc _ ≤ _ := this
        _ = _ := by rw [one_div, norm_inv, norm_pow, inv_pow]
    have univPiFinset : 252 * max ‖z / L.ω₁‖ (‖z / L.ω₁‖ ^ 2) * W ^ 2 ≤ 252 * (ℓ : ℝ) ^ 2 * W ^ 2 := by
      gcongr
    linarith
  have hS := iccSinLeExp_3 Λ ℓ i ζ
  rw [← hPdef] at hS
  have hS2 : ‖iccSin Λ ℓ i ζ‖ ^ 2 ≤ Real.exp (2 * P) := by
    rw [show 2 * P = P + P by ring, Real.exp_add, sq]
    exact mul_le_mul hS hS (norm_nonneg _) (Real.exp_pos _).le
  have hLogLeZ : ‖iccSin Λ ℓ i ζ‖ ^ 2 * ‖z‖⁻¹ ^ 2 ≤ 900 * Real.exp (2 * P) * W ^ 2 := by
    by_cases hc : ‖ϖ‖ / 2 ≤ ‖z‖
    · have : ‖z‖⁻¹ ≤ 2 * W := by
        rw [inv_le_comm₀ (norm_pos_iff.mpr hz0Impl) (by positivity)]
        have : (2 * W)⁻¹ = ‖L.ω₁‖ / 2 := by rw [hW]; field_simp
        rw [this]; linarith
      have h4 : ‖z‖⁻¹ ^ 2 ≤ 4 * W ^ 2 := by nlinarith [inv_nonneg.mpr (norm_nonneg z)]
      nlinarith [Real.exp_pos (2 * P), sq_nonneg ‖iccSin Λ ℓ i ζ‖, sq_nonneg W]
    · have hc' : ‖z‖ < ‖ϖ‖ / 2 := not_le.mp hc
      set naturalInProof_46 := y / ϖ with hValueNonneg_2
      have hy0 : ϖ * naturalInProof_46 = y := by rw [hValueNonneg_2]; field_simp
      have hd : ‖ζ - naturalInProof_46‖ = ‖z‖ / ‖ϖ‖ := by
        rw [ratFunc_83, ← hy0, ← mul_sub, norm_mul]; field_simp
      have hd2Impl : ‖ζ - naturalInProof_46‖ < 1 / 2 := by rw [hd, div_lt_iff₀ hNormEqNormPosIff_4]; linarith
      have hI0 : |naturalInProof_46.im| < A.charpolyCarrier ℓ + 2 := by
        have h1 := Complex.abs_im_le_norm (ζ - naturalInProof_46)
        rw [Complex.sub_im] at h1
        have := abs_sub_abs_le_abs_sub naturalInProof_46.im ζ.im
        rw [abs_sub_comm] at h1
        linarith
      have hSin_4 := iccSinLeExp_4 Λ ℓ i ζ naturalInProof_46 (by rw [hy0]; exact hy) hI0 hd2Impl.le
      rw [← hPdef] at hSin_4
      have hz2 : ‖z‖ = ‖ϖ‖ * ‖ζ - naturalInProof_46‖ := by rw [hd]; field_simp
      have hpos : 0 < ‖ζ - naturalInProof_46‖ := by
        rw [hd]; exact div_pos (norm_pos_iff.mpr hz0Impl) hNormEqNormPosIff_4
      have : ‖iccSin Λ ℓ i ζ‖ * ‖z‖⁻¹ ≤ 30 * Real.exp P * W := by
        rw [hz2, mul_inv, ← mul_assoc]
        calc ‖iccSin Λ ℓ i ζ‖ * ‖ϖ‖⁻¹ * ‖ζ - naturalInProof_46‖⁻¹ = ‖iccSin Λ ℓ i ζ‖ * ‖ζ - naturalInProof_46‖⁻¹ * ‖ϖ‖⁻¹ := by ring
          _ ≤ 30 * Real.exp P * ‖ϖ‖⁻¹ := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [← div_eq_mul_inv, div_le_iff₀ hpos]
            have : 30 * ‖ζ - naturalInProof_46‖ * Real.exp P = 30 * Real.exp P * ‖ζ - naturalInProof_46‖ := by ring
            linarith
          _ ≤ 30 * Real.exp P * W := by gcongr
      have h5 := mul_le_mul this this (by positivity) (by positivity)
      rw [show 2 * P = P + P by ring, Real.exp_add]
      nlinarith
  unfold toRingHomInProof
  rw [if_neg hn, norm_mul, norm_pow]
  calc ‖iccSin Λ ℓ i ζ‖ ^ 2 * ‖Λ.inlEqValueNonpos i (ϖ * ζ)‖
      ≤ ‖iccSin Λ ℓ i ζ‖ ^ 2 * (‖z‖⁻¹ ^ 2 + (252 * (ℓ : ℝ) ^ 2 * W ^ 2 + ‖IsogenyEstimates.arrIdentity l‖ / 3)) := by gcongr
    _ = ‖iccSin Λ ℓ i ζ‖ ^ 2 * ‖z‖⁻¹ ^ 2 +
          ‖iccSin Λ ℓ i ζ‖ ^ 2 * (252 * (ℓ : ℝ) ^ 2 * W ^ 2 + ‖IsogenyEstimates.arrIdentity l‖ / 3) := by ring
    _ ≤ 900 * Real.exp (2 * P) * W ^ 2 +
          Real.exp (2 * P) * (252 * (ℓ : ℝ) ^ 2 * W ^ 2 + ‖IsogenyEstimates.arrIdentity l‖ / 3) := by
        gcongr
    _ = _ := by ring

end Bounds

end IsogenyEstimates.TranscendenceMethod.TwoCosTwoSinTheory

namespace IsogenyEstimates.TranscendenceMethod.TwoCosTwoSinTheory

open IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.A Filter Topology

lemma addLePow_185 (ℓ Y K x : ℝ) (hl : 46000 ≤ ℓ) (hY : 100 ≤ Y) (hK : 2 * K + 1 ≤ 5 * ℓ * Y)
    (hx : 0 ≤ x) (hx' : x ≤ Y + 3 / 2) :
    2 * ((2 * K + 1) * (Real.pi * (x + Y + 2))) + 3 * ℓ ≤ 71 * ℓ * Y ^ 2 := by
  have hp := Real.pi_lt_d2
  have hp0 := Real.pi_pos
  have h0 : Real.pi * (x + Y + 2) ≤ 3.15 * (2 * Y + 3.5) := by nlinarith
  have h1 : (2 * K + 1) * (Real.pi * (x + Y + 2)) ≤ (5 * ℓ * Y) * (3.15 * (2 * Y + 3.5)) :=
    mul_le_mul hK h0 (by positivity) (by positivity)
  have h2 : 110.25 * Y + 3 ≤ 8 * Y ^ 2 := by nlinarith
  have h3 : ℓ * (110.25 * Y + 3) ≤ ℓ * (8 * Y ^ 2) := mul_le_mul_of_nonneg_left h2 (by linarith)
  nlinarith

lemma powLeExp_43 (ℓ W uniformPointsIffValuationSubring A : ℝ) (hl : 46000 ≤ ℓ) (hW : 0 ≤ W) (hW' : W ≤ Real.exp (ℓ / 100))
    (hW1Impl : 0 ≤ uniformPointsIffValuationSubring) (hExpBound_20 : uniformPointsIffValuationSubring ≤ Real.exp (ℓ / 100)) (hA : A ≤ 3 + 1260 * uniformPointsIffValuationSubring ^ 4) :
    900 * W ^ 2 + 252 * ℓ ^ 2 * W ^ 2 + A / 3 ≤ Real.exp (3 * ℓ) := by
  set Q := Real.exp ℓ with hQ
  have hQ1Impl : 46001 ≤ Q := by have := Real.add_one_le_exp ℓ; linarith
  have hW2Impl : W ^ 2 ≤ Q := by
    calc W ^ 2 ≤ Real.exp (ℓ / 100) ^ 2 := pow_le_pow_left₀ hW hW' 2
      _ = Real.exp (ℓ / 50) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Q := Real.exp_le_exp.mpr (by linarith)
  have hPowEqPowBound_12 : uniformPointsIffValuationSubring ^ 4 ≤ Q := by
    calc uniformPointsIffValuationSubring ^ 4 ≤ Real.exp (ℓ / 100) ^ 4 := pow_le_pow_left₀ hW1Impl hExpBound_20 4
      _ = Real.exp (ℓ / 25) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Q := Real.exp_le_exp.mpr (by linarith)
  have hl2Impl : ℓ ^ 2 ≤ 4 * Q := by
    have h1 := Real.add_one_le_exp (ℓ / 2)
    have h2 : Real.exp (ℓ / 2) ^ 2 = Q := by rw [hQ, ← Real.exp_nat_mul]; ring_nf
    nlinarith [Real.exp_pos (ℓ / 2)]
  have h3 : Real.exp (3 * ℓ) = Q ^ 3 := by rw [hQ, ← Real.exp_nat_mul]; ring_nf
  rw [h3]
  have hSqrtBound_8 : 0 ≤ W ^ 2 := sq_nonneg W
  have h4 : 252 * ℓ ^ 2 * W ^ 2 ≤ 252 * (4 * Q) * Q := by gcongr
  have hA3 : A / 3 ≤ 1 + 420 * Q := by linarith
  have hsum : 900 * W ^ 2 + 252 * ℓ ^ 2 * W ^ 2 + A / 3 ≤ 1008 * Q ^ 2 + 1320 * Q + 1 := by nlinarith
  have h5 : 46001 * Q ^ 2 ≤ Q ^ 3 := by
    rw [pow_succ Q 2]; nlinarith [sq_nonneg Q]
  nlinarith

end IsogenyEstimates.TranscendenceMethod.TwoCosTwoSinTheory

namespace IsogenyEstimates.TranscendenceMethod

open IsogenyEstimates.TranscendenceMethod.A IsogenyEstimates.TranscendenceMethod.TwoCosTwoSinTheory Filter Topology

theorem TwoCosTwoSinTheory.valuationCondition_38 (h2InProof_5 : IsogenyEstimates.TranscendenceMethod.A.NumberFieldOrderReductionCondition_6) (h2f : IsogenyEstimates.TranscendenceMethod.A.NumberFieldOrderReductionCondition_4) : IsogenyEstimates.TranscendenceMethod.A.NumberFieldOrderReductionCondition_13 := by
  intro l Λ ℓ K1 _ _ ι l1 r H i
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.hLe_16
  obtain ⟨t1, t2⟩ := h2f l Λ ℓ K1 ι l1 r H
  obtain ⟨e1, e2⟩ := h2InProof_5 l Λ ℓ K1 ι l1 r H
  have hg := valuationCondition_2 Λ ℓ (by linarith) t1 t2 i
  have hc := finsuppLeCard Λ ℓ H.hLe_16 i hg
  have hInjectiveEqRingHom : ‖(Λ.detEqFromCols i).ω₂ / (Λ.detEqFromCols i).ω₁‖ ≤ ℓ := by
    fin_cases i <;> first | simpa [PeriodPairMatrixPrimData.detEqFromCols] using t1 | simpa [PeriodPairMatrixPrimData.detEqFromCols] using t2
  have hsizeInProof_2 : ‖(Λ.detEqFromCols i).ω₁‖⁻¹ ≤ Real.exp (ℓ / 100) := by
    fin_cases i <;> first | simpa [PeriodPairMatrixPrimData.detEqFromCols] using e1 | simpa [PeriodPairMatrixPrimData.detEqFromCols] using e2
  have hY : 100 ≤ A.charpolyCarrier ℓ := by
    unfold A.charpolyCarrier; nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 46000) hl 7]
  have hC := powLeExp_43 ℓ _ _ _ hl (by positivity) hsizeInProof_2 (by positivity) e1 (arrIdentityLeNorm Λ)
  have hϖ := (latticeDistinct Λ i).1
  refine ⟨fun ζ hζ => (differentiableAtInProof_23 Λ ℓ i ζ (by have : |ζ.im| ≤ A.charpolyCarrier ℓ + 1 := hζ; linarith)).differentiableWithinAt,
    fun ζ hζ => ⟨?_, ?_⟩⟩
  · have hS := iccSinLeExp_3 Λ ℓ i ζ
    have hN := addLePow_185 ℓ (A.charpolyCarrier ℓ) (A.CutOutInWeightContainsSpecial Λ ℓ i) |ζ.im| hl hY hc (abs_nonneg _) (by linarith)
    calc ‖iccSin Λ ℓ i ζ‖ ^ 2 ≤ Real.exp ((2 * A.CutOutInWeightContainsSpecial Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.charpolyCarrier ℓ + 2))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hS 2
      _ = Real.exp (2 * ((2 * A.CutOutInWeightContainsSpecial Λ ℓ i + 1) * (Real.pi * (|ζ.im| + A.charpolyCarrier ℓ + 2)))) := by
          rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · have hcont := (differentiableAtInProof_23 Λ ℓ i ζ (by linarith)).continuousAt
    have htend : Tendsto (fun z => ‖toRingHomInProof Λ ℓ i z‖) (𝓝[≠] ζ) (𝓝 ‖toRingHomInProof Λ ℓ i ζ‖) :=
      hcont.norm.tendsto.mono_left nhdsWithin_le_nhds
    have h1 : ∀ᶠ z in 𝓝[≠] ζ, z ≠ ζ := self_mem_nhdsWithin
    have h2 : ∀ᶠ z in 𝓝[≠] ζ, Λ.periodPair_14 i * z ∉ ((Λ.detEqFromCols i).lattice : Set ℂ) \ {Λ.periodPair_14 i * ζ} :=
      nhdsWithin_le_nhds (mulNotMemLattice_3 Λ i ζ)
    have h3 : ∀ᶠ z in 𝓝[≠] ζ, |z.im| < A.charpolyCarrier ℓ + 3 / 2 :=
      nhdsWithin_le_nhds ((continuous_abs.comp Complex.continuous_im).continuousAt.eventually_lt
        continuousAt_const (by have : |ζ.im| ≤ A.charpolyCarrier ℓ + 1 := hζ; show |ζ.im| < _; linarith))
    refine le_of_tendsto htend ?_
    filter_upwards [h1, h2, h3] with z hNeInProof hnl himImpl
    have hn : Λ.periodPair_14 i * z ∉ (Λ.detEqFromCols i).lattice :=
      fun hm => hnl ⟨hm, fun he => hNeInProof (mul_left_cancel₀ hϖ he)⟩
    have hb := normLeExp_37 Λ ℓ i z himImpl.le hn (by linarith) hInjectiveEqRingHom
    have hN := addLePow_185 ℓ (A.charpolyCarrier ℓ) (A.CutOutInWeightContainsSpecial Λ ℓ i) |z.im| hl hY hc (abs_nonneg _) himImpl.le
    refine hb.trans ?_
    calc _ ≤ Real.exp (2 * ((2 * A.CutOutInWeightContainsSpecial Λ ℓ i + 1) * (Real.pi * (|z.im| + A.charpolyCarrier ℓ + 2)))) *
          Real.exp (3 * ℓ) := by gcongr
      _ = Real.exp (2 * ((2 * A.CutOutInWeightContainsSpecial Λ ℓ i + 1) * (Real.pi * (|z.im| + A.charpolyCarrier ℓ + 2))) + 3 * ℓ) := by
          rw [Real.exp_add]
      _ ≤ _ := Real.exp_le_exp.mpr hN

end IsogenyEstimates.TranscendenceMethod

namespace IsogenyEstimates.TranscendenceMethod.TwoCosTwoSinTheory

open IsogenyEstimates.TranscendenceMethod IsogenyEstimates.TranscendenceMethod.A Filter Topology

section polynomialInProof_2

variable {l : ℂ} (Λ : PeriodPairMatrixPrimData l) (ℓ : ℕ)

lemma evalLeUniv_2 (hM : ∀ i j : Fin 2, |(Λ.M i j : ℝ)| ≤ 2 * Λ.N * ℓ) (hℓ : 1 ≤ (ℓ : ℝ)) (i : Fin 4) :
    ‖ev Λ ℓ i / Λ.periodPair_14 i‖ ≤ 1 := by
  obtain ⟨a1, a2⟩ := zeroDivNormZeroNe _ Λ.yEqZero_4
  obtain ⟨b1Impl, b2Impl⟩ := zeroDivNormZeroNe _ Λ.yEqZero_3
  have m1 : ‖Λ.L1.ω₁‖ ≤ ‖Λ.L1.ω₂‖ := by
    have := Λ.yEqZero_4.2.2; rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr a1), one_mul] at this; exact this
  have prodEqMul : ‖Λ.L2.ω₁‖ ≤ ‖Λ.L2.ω₂‖ := by
    have := Λ.yEqZero_3.2.2; rw [norm_div, le_div_iff₀ (norm_pos_iff.mpr b1Impl), one_mul] at this; exact this
  have maxLeMaxRightMap : ‖Λ.L2.ω₁‖ ≤ ‖Λ.L1.ω₁‖ :=
    (IsogenyEstimates.TranscendenceMethod.hiiInProof Λ.L2 Λ.yEqZero_3).2 _ (PeriodPair.mem_lattice.mpr ⟨Λ.M 0 0, Λ.M 0 1, Λ.hM0Impl.symm⟩) a1
  set D := 2 * (Λ.N : ℝ) * ℓ with hD
  have hη : subringMembership Λ ℓ = ‖Λ.L2.ω₁‖ / D := rfl
  by_cases hD0 : D = 0
  · have : ev Λ ℓ i = 0 := by simp [ev, hη, hD0]
    simp [this]
  have hAdjoinMembership : 0 < D := lt_of_le_of_ne (by positivity) (Ne.symm hD0)
  have hN1 : 1 ≤ (Λ.N : ℝ) := by
    rcases Nat.eq_zero_or_pos Λ.N with h | h
    · exact absurd (by rw [hD, h]; simp) hD0
    · exact_mod_cast h
  have hD1 : 1 ≤ D := by rw [hD]; nlinarith
  have key : ∀ (x p : ℝ), 0 < p → ‖Λ.L2.ω₁‖ * x ≤ D * p → |subringMembership Λ ℓ| * x / p ≤ 1 := by
    intro x p hp h
    rw [hη, abs_of_nonneg (by positivity), div_le_one hp, div_mul_eq_mul_div, div_le_iff₀ hAdjoinMembership]
    linarith
  have hSin_2 := hM 0 1
  have hSin := hM 1 1
  fin_cases i <;> simp only [ev, PeriodPairMatrixPrimData.periodPair_14, PeriodPairMatrixPrimData.w2Impl, PeriodPairMatrixPrimData.continuousMultilinearMap] <;> norm_num
  · refine key _ _ (norm_pos_iff.mpr a1) ?_
    nlinarith [norm_nonneg Λ.L2.ω₁, abs_nonneg (Λ.M 0 1 : ℝ)]
  · refine key _ _ (norm_pos_iff.mpr a2) ?_
    nlinarith [norm_nonneg Λ.L2.ω₁, abs_nonneg (Λ.M 1 1 : ℝ)]
  · have hp : 0 < ‖Λ.L2.ω₂‖ := norm_pos_iff.mpr b2Impl
    rw [hη, abs_of_nonneg (by positivity), div_div, div_le_one (by positivity)]
    nlinarith

lemma mvPolynomialLeAdd_13 (hM : ∀ i j : Fin 2, |(Λ.M i j : ℝ)| ≤ 2 * Λ.N * ℓ) (hℓ : 1 ≤ (ℓ : ℝ)) (i : Fin 4)
    (t s : ℂ) (hs : ‖s‖ ≤ 1) : |(mvPolynomialInProof_7 Λ ℓ i t s).im| ≤ |t.im| + 1 := by
  have h1 := evalLeUniv_2 Λ ℓ hM hℓ i
  have e : (mvPolynomialInProof_7 Λ ℓ i t s).im = t.im + (s * (ev Λ ℓ i / Λ.periodPair_14 i)).im := by
    simp only [mvPolynomialInProof_7]; rw [mul_div_assoc]; simp
  rw [e]
  have h2 := Complex.abs_im_le_norm (s * (ev Λ ℓ i / Λ.periodPair_14 i))
  rw [norm_mul] at h2
  have h3 : ‖s‖ * ‖ev Λ ℓ i / Λ.periodPair_14 i‖ ≤ 1 := by nlinarith [norm_nonneg s, norm_nonneg (ev Λ ℓ i / Λ.periodPair_14 i)]
  have := abs_add_le t.im (s * (ev Λ ℓ i / Λ.periodPair_14 i)).im
  linarith

lemma differentiableAtGtSupportCoeff (F : MvPolynomial (Fin 4) ℤ) (g : ℂ → ℂ) (h : ℂ → ℂ) (x : ℂ)
    (hg : DifferentiableAt ℂ g x) (hh : DifferentiableAt ℂ h x)
    (hX : ∀ i, DifferentiableAt ℂ (toRingHomInProof Λ ℓ i) (mvPolynomialInProof_7 Λ ℓ i (g x) (h x))) :
    DifferentiableAt ℂ (fun y => supportCoeff_13 Λ ℓ F (g y) (h y)) x := by
  have hz : ∀ i, DifferentiableAt ℂ (fun y => mvPolynomialInProof_7 Λ ℓ i (g y) (h y)) x := fun i => by
    unfold mvPolynomialInProof_7; fun_prop
  have hS : ∀ i, DifferentiableAt ℂ (fun y => iccSin Λ ℓ i (mvPolynomialInProof_7 Λ ℓ i (g y) (h y))) x :=
    fun i => (differentiableIccSin_2 Λ ℓ i _).comp x (hz i)
  have hX' : ∀ i, DifferentiableAt ℂ (fun y => toRingHomInProof Λ ℓ i (mvPolynomialInProof_7 Λ ℓ i (g y) (h y))) x :=
    fun i => by have := (hX i).comp x (hz i); exact this
  unfold supportCoeff_13
  refine DifferentiableAt.fun_sum fun m _ => ?_
  refine DifferentiableAt.const_mul ?_ _
  exact DifferentiableAt.fun_finsetProd fun i _ => ((hS i).pow _).mul ((hX' i).pow _)

lemma supportLeTotalDegree (F : MvPolynomial (Fin 4) ℤ) (hdegImpl : ∀ i, F.degreeOf i < endInProof_3 ℓ) :
    F.support.card ≤ endInProof_3 ℓ ^ 4 := by
  have h := Finset.card_le_card_of_injOn (s := F.support)
    (t := Fintype.piFinset fun _ : Fin 4 => Finset.range (endInProof_3 ℓ)) (fun m => (m : Fin 4 → ℕ))
    (fun m hm => by
      simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
      exact fun i => (MvPolynomial.monomial_le_degreeOf i hm).trans_lt (hdegImpl i))
    (fun a _ b _ hab => DFunLike.coe_injective hab)
  rw [Fintype.card_piFinset] at h
  simpa using h

lemma expBound_209 (ℓ : ℕ) (hl : 46000 ≤ ℓ) :
    (endInProof_3 ℓ ^ 4 : ℝ) * 2 ^ periodPair_4 ℓ * Real.exp (71 * ℓ * A.charpolyCarrier ℓ ^ 2) ^ (4 * endInProof_3 ℓ) ≤ M1Impl ℓ := by
  have hl' : (46000 : ℝ) ≤ ℓ := by exact_mod_cast hl
  have hDBound_2 : endInProof_3 ℓ ^ 4 ≤ 2 ^ periodPair_4 ℓ := by
    calc endInProof_3 ℓ ^ 4 = ℓ ^ 56 := by unfold endInProof_3; ring
      _ ≤ (2 ^ ℓ) ^ 56 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 56
      _ = 2 ^ (56 * ℓ) := by rw [←     pow_mul, mul_comm]
      _ ≤ 2 ^ periodPair_4 ℓ := by
        apply Nat.pow_le_pow_right     (by norm_num)
        unfold periodPair_4 endInProof_3
        have : 1 ≤ ℓ ^ 27 := Nat.one_le_pow _ _ (by omega)
        calc 56 * ℓ ≤ 56 * ℓ * ℓ ^     27 := Nat.le_mul_of_pos_right _ (by omega)
          _ ≤ 2 * 10 ^ 5 * (ℓ ^ 14)    ^ 2 := by ring_nf; omega
  have hPeriodPairIdentity_8 : (endInProof_3 ℓ ^ 4 : ℝ) ≤ 2 ^ periodPair_4 ℓ := by exact_mod_cast hDBound_2
  have h2 : (2 : ℝ) ^ periodPair_4 ℓ ≤ Real.exp (periodPair_4 ℓ) := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) (by have := Real.add_one_le_exp 1; linarith) _
  have hE : Real.exp (71 * ℓ * A.charpolyCarrier ℓ ^ 2) ^ (4 * endInProof_3 ℓ) =
      Real.exp ((4 * endInProof_3 ℓ : ℕ) * (71 * ℓ * A.charpolyCarrier ℓ ^ 2)) := by rw [Real.exp_nat_mul]
  rw [hE, M1Impl]
  calc (endInProof_3 ℓ ^ 4 : ℝ) * 2 ^ periodPair_4 ℓ * Real.exp ((4 * endInProof_3 ℓ : ℕ) * (71 * ℓ * A.charpolyCarrier ℓ ^ 2))
      ≤ Real.exp (periodPair_4 ℓ) * Real.exp (periodPair_4 ℓ) * Real.exp ((4 * endInProof_3 ℓ : ℕ) * (71 * ℓ * A.charpolyCarrier ℓ ^ 2)) := by
        have hA : (endInProof_3 ℓ ^ 4 : ℝ) * 2 ^ periodPair_4 ℓ ≤ Real.exp (periodPair_4 ℓ) * Real.exp (periodPair_4 ℓ) :=
          mul_le_mul (hPeriodPairIdentity_8.trans h2) h2 (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right hA (by positivity)
    _ = Real.exp (2 * periodPair_4 ℓ + (4 * endInProof_3 ℓ : ℕ) * (71 * ℓ * A.charpolyCarrier ℓ ^ 2)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ ≤ Real.exp (matrixZMod ℓ * periodPair_4 ℓ / 2) := by
        apply Real.exp_le_exp.mpr
        unfold matrixZMod A.charpolyCarrier periodPair_4 endInProof_3
        push_cast
        have hd : (0 : ℝ) ≤ (ℓ : ℝ) ^ 28 := by positivity
        have : (4 * (ℓ : ℝ) ^ 14) * (71 * ℓ * ((ℓ : ℝ) ^ 7) ^ 2) = 284 * ℓ * (ℓ : ℝ) ^ 28 := by ring
        rw [this]
        have hu : ((ℓ : ℝ) ^ 14) ^ 2 = (ℓ : ℝ) ^ 28 := by ring
        rw [hu]
        have h5 : 4 * 10 ^ 5 + 284 * (ℓ : ℝ) ≤ 10 ^ 5 * ℓ ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right h5 hd]

end polynomialInProof_2

end IsogenyEstimates.TranscendenceMethod.TwoCosTwoSinTheory

namespace IsogenyEstimates.TranscendenceMethod

open IsogenyEstimates.TranscendenceMethod.A IsogenyEstimates.TranscendenceMethod.TwoCosTwoSinTheory Filter Topology

theorem TwoCosTwoSinTheory.hcoefValuationCondition (h2InProof_5 : IsogenyEstimates.TranscendenceMethod.A.NumberFieldOrderReductionCondition_6) (h2f : IsogenyEstimates.TranscendenceMethod.A.NumberFieldOrderReductionCondition_4) (h2g : IsogenyEstimates.TranscendenceMethod.A.NumberFieldOrderReductionCondition_3) :
    IsogenyEstimates.TranscendenceMethod.A.NumberFieldOrderReductionCondition_5 := by
  intro l Λ ℓ K1 _ _ ι l1 r H F hdegImpl hcoefImpl
  have hl : (46000 : ℝ) ≤ ℓ := by exact_mod_cast H.hLe_16
  have hℓ : (1 : ℝ) ≤ ℓ := by linarith
  have hM := h2g l Λ ℓ K1 ι l1 r H
  have lamInProof_81 := TwoCosTwoSinTheory.valuationCondition_38 h2InProof_5 h2f l Λ ℓ K1 ι l1 r H
  have hX : ∀ i (t s : ℂ), |t.im| ≤ A.charpolyCarrier ℓ → ‖s‖ ≤ 1 →
      DifferentiableAt ℂ (toRingHomInProof Λ ℓ i) (mvPolynomialInProof_7 Λ ℓ i t s) := fun i t s ht hs =>
    differentiableAtInProof_23 Λ ℓ i _ (by have := mvPolynomialLeAdd_13 Λ ℓ hM hℓ i t s hs; linarith)
  refine ⟨fun s hs t ht => ?_, fun t ht s hs => ?_, fun t s => ?_, fun t s ht hs => ?_⟩
  · exact (differentiableAtGtSupportCoeff Λ ℓ F (fun y => y) (fun _ => s) t differentiableAt_id (differentiableAt_const _)
      (fun i => hX i t s ht hs)).differentiableWithinAt
  · have hs' : ‖s‖ ≤ 1 := by simpa using hs
    exact (differentiableAtGtSupportCoeff Λ ℓ F (fun _ => t) (fun y => y) s (differentiableAt_const _) differentiableAt_id
      (fun i => hX i t s ht hs')).differentiableWithinAt
  · unfold supportCoeff_13
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have e : mvPolynomialInProof_7 Λ ℓ i (t + 1) s = mvPolynomialInProof_7 Λ ℓ i t s + 1 := by simp only [mvPolynomialInProof_7]; ring
    rw [e, pow_mul, pow_mul, iccSinIdentity_2, addIdentity_682]
  · set E := Real.exp (71 * ℓ * A.charpolyCarrier ℓ ^ 2)
    have hE1 : 1 ≤ E := Real.one_le_exp (by unfold A.charpolyCarrier; positivity)
    have hb : ∀ i, ‖iccSin Λ ℓ i (mvPolynomialInProof_7 Λ ℓ i t s)‖ ^ 2 ≤ E ∧ ‖toRingHomInProof Λ ℓ i (mvPolynomialInProof_7 Λ ℓ i t s)‖ ≤ E :=
      fun i => (lamInProof_81 i).2 _ (by have := mvPolynomialLeAdd_13 Λ ℓ hM hℓ i t s hs; linarith)
    unfold supportCoeff_13
    refine (norm_sum_le _ _).trans ?_
    have htermImpl : ∀ m ∈ F.support, ‖((F.coeff m : ℤ) : ℂ) *
        ∏ i, iccSin Λ ℓ i (mvPolynomialInProof_7 Λ ℓ i t s) ^ (2 * (endInProof_3 ℓ - m i)) * toRingHomInProof Λ ℓ i (mvPolynomialInProof_7 Λ ℓ i t s) ^ m i‖ ≤
        2 ^ periodPair_4 ℓ * E ^ (4 * endInProof_3 ℓ) := by
      intro m hm
      rw [norm_mul, norm_prod]
      have hc : ‖((F.coeff m : ℤ) : ℂ)‖ ≤ 2 ^ periodPair_4 ℓ := by
        rw [Complex.norm_intCast]; exact_mod_cast hcoefImpl m
      have hp : ∏ i, ‖iccSin Λ ℓ i (mvPolynomialInProof_7 Λ ℓ i t s) ^ (2 * (endInProof_3 ℓ - m i)) *
          toRingHomInProof Λ ℓ i (mvPolynomialInProof_7 Λ ℓ i t s) ^ m i‖ ≤ ∏ _i : Fin 4, E ^ endInProof_3 ℓ := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
        have hmi : m i ≤ endInProof_3 ℓ := (MvPolynomial.monomial_le_degreeOf i hm).trans (hdegImpl i).le
        rw [norm_mul, norm_pow, norm_pow, pow_mul]
        calc (‖iccSin Λ ℓ i (mvPolynomialInProof_7 Λ ℓ i t s)‖ ^ 2) ^ (endInProof_3 ℓ - m i) * ‖toRingHomInProof Λ ℓ i (mvPolynomialInProof_7 Λ ℓ i t s)‖ ^ m i
            ≤ E ^ (endInProof_3 ℓ - m i) * E ^ m i := by
              gcongr
              · exact (hb i).1
              · exact (hb i).2
          _ = E ^ endInProof_3 ℓ := by rw [← pow_add, Nat.sub_add_cancel hmi]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm (endInProof_3 ℓ) 4] at hp
      exact mul_le_mul hc hp (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    calc _ ≤ ∑ _m ∈ F.support, (2 : ℝ) ^ periodPair_4 ℓ * E ^ (4 * endInProof_3 ℓ) := Finset.sum_le_sum htermImpl
      _ = F.support.card * (2 ^ periodPair_4 ℓ * E ^ (4 * endInProof_3 ℓ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (endInProof_3 ℓ ^ 4 : ℕ) * (2 ^ periodPair_4 ℓ * E ^ (4 * endInProof_3 ℓ)) := by
          gcongr; exact_mod_cast supportLeTotalDegree ℓ F hdegImpl
      _ ≤ M1Impl ℓ := by push_cast; rw [← mul_assoc]; exact expBound_209 ℓ H.hLe_16

end IsogenyEstimates.TranscendenceMethod
