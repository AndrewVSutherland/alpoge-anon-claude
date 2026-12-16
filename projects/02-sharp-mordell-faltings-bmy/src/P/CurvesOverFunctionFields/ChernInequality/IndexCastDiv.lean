import P.CurvesOverFunctionFields.ChernInequality.ASubmodule

noncomputable section

namespace Arithmetic.Parshin.PowBoundAddBoundLamSqLeData

open Module

namespace index

variable {N : Type} [AddCommGroup N] [Module ℚ N]

lemma stepCondition (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (r : ℚ) (x y : N) :
    B (r • x) y = (r : ℝ) * B x y := by
  rw [map_smul, LinearMap.smul_apply, Rat.smul_def]

lemma mulIdentity_363 (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (r : ℚ) (x y : N) :
    B x (r • y) = (r : ℝ) * B x y := by
  rw [map_smul, Rat.smul_def]

lemma addIdentity_182 (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (r : ℚ) (z x y : N) :
    B z (x + r • y) = B z x + (r : ℝ) * B z y := by
  rw [map_add, mulIdentity_363]

lemma addEqPow_69 (B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ) (hs : ∀ D D', B D D' = B D' D) (r : ℚ) (x y : N) :
    B (x + r • y) (x + r • y) = B x x + 2 * (r : ℝ) * B x y + (r : ℝ) ^ 2 * B y y := by
  simp only [map_add, LinearMap.add_apply, stepCondition, mulIdentity_363]
  rw [hs y x]
  ring

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] (Z : NumberFieldLogHeightCondition K W N)

lemma valuePos (hZImpl : Z.ModelCondition) : 0 < Z.B Z.f Z.H := by
  rcases hZImpl.mNePolynomial.2.lt_or_eq with h | h
  · exact h
  · have := hZImpl.mvPolynomialIdentity_30 Z.H h.symm
    linarith [hZImpl.mNePolynomial.1]

lemma elimBound_4 (hZImpl : Z.ModelCondition) (s : ℝ) (hs : 0 ≤ s) (D : N) :
    (Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H) * Z.B D D ≤ (Z.B Z.H D + s * Z.B Z.f D) ^ 2 := by
  have he := valuePos Z hZImpl
  obtain ⟨t, ht⟩ := hZImpl.rat D
  obtain ⟨p, hp⟩ := hZImpl.rat Z.H
  have hp0 : (p : ℝ) ≠ 0 := by rw [← hp]; exact he.ne'
  set r : ℚ := t / p with hr
  have htrImpl : (t : ℝ) = (r : ℝ) * p := by
    rw [hr, Rat.cast_div]; field_simp
  have hf : Z.B Z.f (D + (-r) • Z.H) = 0 := by
    rw [addIdentity_182, ht, hp, htrImpl]; push_cast; ring
  have ha := hZImpl.mvPolynomialIdentity_30 _ hf
  rw [addEqPow_69 Z.B hZImpl.symm] at ha
  have hb := addIdentity_182 Z.B (-r) Z.H D Z.H
  rw [hZImpl.symm D Z.H] at ha
  rw [ht, htrImpl, ← hp]
  push_cast at ha
  have hh : 0 ≤ Z.B Z.H Z.H + 2 * s * Z.B Z.f Z.H := by nlinarith [hZImpl.mNePolynomial.1]
  nlinarith [sq_nonneg (Z.B Z.H D - r * Z.B Z.H Z.H - r * s * Z.B Z.f Z.H),
    mul_nonneg hh (by linarith : 0 ≤ -(Z.B D D + 2 * (-(r : ℝ)) * Z.B Z.H D
      + (-(r : ℝ)) ^ 2 * Z.B Z.H Z.H))]

lemma coneImpl (hZImpl : Z.ModelCondition) (P D : N) (hP : 0 < Z.B P P) (hfP : 0 < Z.B Z.f P)
    (hD : 0 < Z.B D D) (hdInProof : 0 ≤ Z.B P D) : 0 < Z.B Z.f D := by
  obtain ⟨t, ht⟩ := hZImpl.rat D
  obtain ⟨p, hp⟩ := hZImpl.rat P
  rcases lt_trichotomy (Z.B Z.f D) 0 with h | h | h
  · have hp0 : (p : ℝ) ≠ 0 := by rw [← hp]; exact hfP.ne'
    set r : ℚ := -t / p with hr
    have hrp : (r : ℝ) * p = -t := by rw [hr, Rat.cast_div]; field_simp; push_cast; ring
    have hr0 : 0 < (r : ℝ) := by
      rw [hr, Rat.cast_div]; push_cast
      exact div_pos (by rw [← ht]; linarith) (by rw [← hp]; exact hfP)
    have hf : Z.B Z.f (D + r • P) = 0 := by
      rw [addIdentity_182, ht, hp]; linarith
    have hE := hZImpl.mvPolynomialIdentity_30 _ hf
    rw [addEqPow_69 Z.B hZImpl.symm, hZImpl.symm D P] at hE
    nlinarith [mul_pos hr0 hr0, mul_nonneg hr0.le hdInProof]
  · have := hZImpl.mvPolynomialIdentity_30 D h
    linarith
  · exact h

lemma valueNonneg_172 (hZImpl : Z.ModelCondition) (D : N) : 0 ≤ q Z D := by
  have := elimBound_4 Z hZImpl 0 le_rfl D
  unfold q
  simp only [mul_zero, zero_mul, add_zero] at this
  linarith

def mNePolynomial (x y : N) : ℝ := Z.B Z.H x * Z.B Z.H y - Z.B Z.H Z.H * Z.B x y

lemma addIdentity_46 (hZImpl : Z.ModelCondition) (r : ℚ) (x y : N) :
    q Z (x + r • y) = q Z y * ((r : ℝ) * r) + 2 * mNePolynomial Z x y * r + q Z x := by
  unfold q mNePolynomial
  rw [addEqPow_69 Z.B hZImpl.symm, addIdentity_182]
  ring

lemma integralBound (hZImpl : Z.ModelCondition) (x y : N) : mNePolynomial Z x y ^ 2 ≤ q Z x * q Z y := by
  have key : ∀ r : ℝ, 0 ≤ q Z y * (r * r) + 2 * mNePolynomial Z x y * r + q Z x := by
    intro r
    refine Rat.denseRange_cast.induction_on r ?_ ?_
    · exact isClosed_le continuous_const (by fun_prop)
    · intro a
      rw [← addIdentity_46 Z hZImpl]
      exact valueNonneg_172 Z hZImpl _
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith

lemma addLePow_188 (hZImpl : Z.ModelCondition) (x y : N) (u v : ℝ) (hu : 0 ≤ u) (hvImpl : 0 ≤ v)
    (hx : q Z x ≤ u ^ 2) (hy : q Z y ≤ v ^ 2) : q Z (x + y) ≤ (u + v) ^ 2 := by
  have e := addIdentity_46 Z hZImpl 1 x y
  simp only [one_smul, Rat.cast_one, mul_one] at e
  have hc := integralBound Z hZImpl x y
  have hxy : q Z x * q Z y ≤ u ^ 2 * v ^ 2 :=
    mul_le_mul hx hy (valueNonneg_172 Z hZImpl y) (sq_nonneg u)
  have huv : 0 ≤ u * v := mul_nonneg hu hvImpl
  have hb : mNePolynomial Z x y ≤ u * v := by
    rcases le_or_gt (mNePolynomial Z x y) (u * v) with h | h
    · exact h
    · nlinarith
  rw [e]
  nlinarith

lemma mprInProof (hZImpl : Z.ModelCondition) : ∀ (m : ℕ) (D : Fin m → N) (b : Fin m → ℝ),
    (∀ i, 0 ≤ b i ∧ q Z (D i) ≤ b i ^ 2) → q Z (∑ i, D i) ≤ (∑ i, b i) ^ 2 := by
  intro m
  induction m with
  | zero => intro D b _; simp [q]
  | succ m ih =>
    intro D b hb
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    exact addLePow_188 Z hZImpl _ _ _ _ (hb 0).1
      (Finset.sum_nonneg fun i _ => (hb i.succ).1) (hb 0).2
      (ih (fun i => D i.succ) (fun i => b i.succ) fun i => hb i.succ)

end index

theorem index : CardCarrierCondition_2 := by
  intro K W N _ _ _ _ _ Z hZImpl
  exact ⟨index.valuePos Z hZImpl, index.elimBound_4 Z hZImpl, index.coneImpl Z hZImpl, index.mprInProof Z hZImpl⟩

end Arithmetic.Parshin.PowBoundAddBoundLamSqLeData
