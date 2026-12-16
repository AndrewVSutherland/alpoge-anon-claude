module
public import P.EffectiveVojtaInequality.IteratedDerivatives.ArithmeticCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition
open NumberField Filter MvPolynomial

variable {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  (𝔸 : UltrafilterNumberFieldFieldCharData U J F)

private lemma valueEqZero_2 : ∀ᶠ i in U, 𝔸.val i 0 = 0 := by
  filter_upwards [𝔸.val_add 0 0] with i h
  rw [add_zero] at h
  linear_combination (-1 : F i) * h

private lemma mapNegNegMemEq (x : 𝔸.L) : ∀ᶠ i in U, 𝔸.val i (-x) = -𝔸.val i x := by
  filter_upwards [𝔸.val_add x (-x), valueEqZero_2 𝔸] with i h h0
  rw [add_neg_cancel, h0] at h
  linear_combination (-1 : F i) * h

private lemma valuationBound_11 (x y : 𝔸.L) : ∀ᶠ i in U, 𝔸.val i (x - y) = 𝔸.val i x - 𝔸.val i y := by
  filter_upwards [𝔸.val_add x (-y), mapNegNegMemEq 𝔸 y] with i h h1
  rw [sub_eq_add_neg, h, h1, sub_eq_add_neg]

private lemma padicValNatIdentity (n : ℕ) : ∀ᶠ i in U, 𝔸.val i (n : 𝔸.L) = n := by
  induction n with
  | zero => simpa using valueEqZero_2 𝔸
  | succ n ih =>
    filter_upwards [ih, 𝔸.val_add n 1, 𝔸.val_one] with i h1 h2 h3
    push_cast
    rw [h2, h1, h3]

private lemma padicValIntIdentity (n : ℤ) : ∀ᶠ i in U, 𝔸.val i (n : 𝔸.L) = n := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using padicValNatIdentity 𝔸 n
  · filter_upwards [padicValNatIdentity 𝔸 n, mapNegNegMemEq 𝔸 n] with i h1 h2
    push_cast
    rw [h2, h1]

private lemma cIdentity (q : ℚ) : ∀ᶠ i in U, 𝔸.val i (q : 𝔸.L) = q := by
  filter_upwards [𝔸.val_mul q q.den, padicValNatIdentity 𝔸 q.den, padicValIntIdentity 𝔸 q.num] with i h1 h2 h3
  have e := congrArg (Rat.cast : ℚ → 𝔸.L) (Rat.mul_den_eq_num q)
  push_cast at e
  rw [e, h3, h2] at h1
  have hd : (q.den : F i) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
  rw [Rat.cast_def (K := F i) q, eq_div_iff hd]
  exact h1.symm

private lemma eqOrNeInvZeroEq (x : 𝔸.L) : ∀ᶠ i in U, 𝔸.val i x⁻¹ = (𝔸.val i x)⁻¹ := by
  by_cases hx : x = 0
  · subst hx
    filter_upwards [valueEqZero_2 𝔸] with i h
    simp [h]
  · filter_upwards [𝔸.val_mul x x⁻¹, 𝔸.val_one] with i h1 h2
    rw [mul_inv_cancel₀ hx, h2] at h1
    exact eq_inv_of_mul_eq_one_right h1.symm

private lemma valuationNeZero {x : 𝔸.L} (hx : x ≠ 0) : ∀ᶠ i in U, 𝔸.val i x ≠ 0 := by
  filter_upwards [𝔸.val_mul x x⁻¹, 𝔸.val_one] with i h1 h2 h
  rw [mul_inv_cancel₀ hx, h2, h, zero_mul] at h1
  exact one_ne_zero h1

private lemma injectiveGt_10 (x y : 𝔸.L) (h : ∀ᶠ i in U, 𝔸.val i x = 𝔸.val i y) : x = y := by
  by_contra hxy
  obtain ⟨i, h1, h2, h3⟩ :=
    ((valuationBound_11 𝔸 x y).and ((valuationNeZero 𝔸 (sub_ne_zero.2 hxy)).and h)).exists
  rw [h1, h3, sub_self] at h2
  exact h2 rfl

private lemma sumIdentity_493 {τ : Type} (t : Finset τ) (v : τ → 𝔸.L) : ∀ᶠ i in U,
    𝔸.val i (∑ k ∈ t, v k) = ∑ k ∈ t, 𝔸.val i (v k) ∧ 𝔸.val i (∏ k ∈ t, v k) = ∏ k ∈ t, 𝔸.val i (v k) := by
  classical
  refine Finset.induction_on t ?_ ?_
  · filter_upwards [valueEqZero_2 𝔸, 𝔸.val_one] with i h0 h1
    simp [h0, h1]
  · intro a t ha ih
    filter_upwards [ih, 𝔸.val_add (v a) (∑ k ∈ t, v k), 𝔸.val_mul (v a) (∏ k ∈ t, v k)] with i h h1 h2
    simp only [Finset.sum_insert ha, Finset.prod_insert ha]
    rw [h1, h2, h.1, h.2]
    exact ⟨rfl, rfl⟩

private lemma mvPolynomialIdentity_3 {τ : Type} (v : τ → 𝔸.L) (f : MvPolynomial τ ℤ) :
    ∀ᶠ i in U, 𝔸.val i (aeval v f) = aeval (fun k => 𝔸.val i (v k)) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [padicValIntIdentity 𝔸 a] with i h
    simpa using h
  | add p q hp hq =>
    filter_upwards [hp, hq, 𝔸.val_add (aeval v p) (aeval v q)] with i h1 h2 h3
    simp only [map_add]
    rw [h3, h1, h2]
  | mul_X p k hp =>
    filter_upwards [hp, 𝔸.val_mul (aeval v p) (v k)] with i h1 h2
    simp only [map_mul, aeval_X]
    rw [h2, h1]

private lemma matrixEqAeval_5 {τ : Type} [Fintype τ] [DecidableEq τ] {R : Type} [CommRing R] (N : Matrix τ τ R) :
    aeval (fun p : τ × τ => N p.1 p.2) (Matrix.mvPolynomialX τ τ ℤ).det = N.det := by
  rw [AlgHom.map_det]
  congr 1
  ext a b
  simp [Matrix.mvPolynomialX_apply]

private lemma detEqMatrix {τ : Type} [Fintype τ] [DecidableEq τ] (M : Matrix τ τ 𝔸.L) :
    ∀ᶠ i in U, 𝔸.val i M.det = (M.map (𝔸.val i)).det := by
  filter_upwards [mvPolynomialIdentity_3 𝔸 (fun p : τ × τ => M p.1 p.2) (Matrix.mvPolynomialX τ τ ℤ).det] with i h
  rw [← matrixEqAeval_5 M, h, ← matrixEqAeval_5 (M.map (𝔸.val i))]
  rfl

theorem dualInProof_4 : DerivationValuationCondition := fun _ _ _ _ _ 𝔸 =>
  ⟨cIdentity 𝔸, mapNegNegMemEq 𝔸, eqOrNeInvZeroEq 𝔸, fun _ hx => valuationNeZero 𝔸 hx, injectiveGt_10 𝔸,
    fun _ t v => sumIdentity_493 𝔸 t v, fun _ v f => mvPolynomialIdentity_3 𝔸 v f, fun _ _ _ M => detEqMatrix 𝔸 M⟩

end Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition
