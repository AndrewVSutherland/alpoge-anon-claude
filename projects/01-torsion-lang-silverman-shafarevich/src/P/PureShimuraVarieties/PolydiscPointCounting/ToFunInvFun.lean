import P.PureShimuraVarieties.AdicGaloisImages.NoncommRingTwoSmul

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimura.L
variable {𝔸 : Type} [Ring 𝔸] [Algebra ℂ 𝔸] {H H' W g g' : 𝔸}

def noncommRing_2 (H : 𝔸) : 𝔸 := (2 : ℂ)⁻¹ • (H + H * H)
def noncommRing (H : 𝔸) : 𝔸 := (2 : ℂ)⁻¹ • (H * H - H)
def intermediateFieldAlgebraicClosure (H v : 𝔸) : Prop := noncommRing_2 H * v * (1 - noncommRing_2 H) = 0 ∧ (1 - noncommRing H) * v * noncommRing H = 0

theorem mulIdentity_385 (h : H * H * H = H) : H * noncommRing H = -noncommRing H := by
  linear_combination (norm := (simp only [noncommRing_2, noncommRing, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • h
theorem mulIdentity_212 (h : H * H * H = H) : H * noncommRing_2 H = noncommRing_2 H := by
  linear_combination (norm := (simp only [noncommRing_2, noncommRing, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • h
theorem finitePlaceLeInfinitePlace (h : H * H * H = H) (e : H * W - W * H = -W) : W * noncommRing H = 0 ∧ noncommRing_2 H * W = 0 ∧ W ^ 3 = 0 := by
  have k1Impl : W * noncommRing H = 0 := by
    linear_combination (norm := (simp only [noncommRing_2, noncommRing, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
      (6 : ℂ)⁻¹ • (W * h - h * W + H * H * e + H * e * (H - 1) + e * (H - 1) * (H - 1) - e)
  have k2Impl : W * W * H = W * W := by
    linear_combination (norm := (simp only [noncommRing_2, noncommRing, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
      W * k1Impl - k1Impl * W + (2 : ℂ)⁻¹ • (W * H * e + W * e * (H - 1) - W * e)
  refine ⟨k1Impl, ?_, ?_⟩
  · linear_combination (norm := (simp only [noncommRing_2, noncommRing, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module))
      (6 : ℂ)⁻¹ • (W * h - h * W + e * H * H + (H + 1) * e * H + (H + 1) * (H + 1) * e - e)
  · linear_combination (norm := noncomm_ring) W * k2Impl - k2Impl * W + W * W * e
theorem linearMapIff (h : H * H * H = H) (e : H * H' - H' * H = H - H') : noncommRing_2 H * noncommRing_2 H' = noncommRing_2 H ∧ noncommRing H' * noncommRing H = noncommRing H := by
  obtain ⟨k1Impl, k2Impl, -⟩ := finitePlaceLeInfinitePlace (W := H' - H) h (by linear_combination (norm := noncomm_ring) e)
  have a : noncommRing_2 H * H' = noncommRing_2 H := by
    linear_combination (norm := (simp only [noncommRing_2, noncommRing, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) k2Impl + (2 : ℂ)⁻¹ • h
  have b : H' * noncommRing H = -noncommRing H := by
    linear_combination (norm := (simp only [noncommRing_2, noncommRing, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) k1Impl + (2 : ℂ)⁻¹ • h
  generalize noncommRing_2 H = P at a ⊢
  generalize noncommRing H = Q at b ⊢
  constructor
  · linear_combination (norm := (simp only [noncommRing_2, noncommRing, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (a + a * H' + a)
  · linear_combination (norm := (simp only [noncommRing_2, noncommRing, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (H' * b - b - b)
theorem equivPerm (e : H * H' - H' * H = H - H') : H' * H - H * H' = H' - H := by rw [← neg_sub, e, neg_sub]
theorem intermediateFieldAlgebraicClosure.algebraicIndependentEqZero (h : H * H * H = H) (h' : H' * H' * H' = H') (e : H * H' - H' * H = H - H') {v : 𝔸} (k : intermediateFieldAlgebraicClosure H v) : intermediateFieldAlgebraicClosure H' v := by
  obtain ⟨f1, f2⟩ := linearMapIff h e
  obtain ⟨f3Impl, f4⟩ := linearMapIff h' (equivPerm e)
  constructor
  · linear_combination (norm := noncomm_ring) noncommRing_2 H' * k.1 * (1 - noncommRing_2 H') - f3Impl * v * (1 - noncommRing_2 H') - noncommRing_2 H' * noncommRing_2 H * v * f1
  · linear_combination (norm := noncomm_ring) (1 - noncommRing H') * k.2 * noncommRing H' - (1 - noncommRing H') * v * f4 - f2 * v * noncommRing H * noncommRing H'
theorem mulIdentity_499 (e : g' * g = 1) (h : H * H * H = H) : g * H * g' * (g * H * g') * (g * H * g') = g * H * g' := by
  linear_combination (norm := noncomm_ring) g * h * g' + g * H * e * H * g' * g * H * g' + g * H * H * e * H * g'
theorem mulIdentity_148 (e : g' * g = 1) : noncommRing_2 (g * H * g') = g * noncommRing_2 H * g' := by
  linear_combination (norm := (simp only [noncommRing_2, noncommRing, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (g * H * e * H * g')
theorem mulIdentity_119 (e : g' * g = 1) : noncommRing (g * H * g') = g * noncommRing H * g' := by
  linear_combination (norm := (simp only [noncommRing_2, noncommRing, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (2 : ℂ)⁻¹ • (g * H * e * H * g')
theorem mulIff_19 (e : g' * g = 1) (e' : g * g' = 1) (v : 𝔸) : intermediateFieldAlgebraicClosure (g * H * g') v ↔ intermediateFieldAlgebraicClosure H (g' * v * g) := by
  have z : ∀ X, g * X * g' = 0 ↔ X = 0 := fun X => ⟨fun h => by
    linear_combination (norm := noncomm_ring) g' * h * g - e * X * g' * g - X * e, fun h => by rw [h, mul_zero, zero_mul]⟩
  rw [intermediateFieldAlgebraicClosure, intermediateFieldAlgebraicClosure, mulIdentity_148 e, mulIdentity_119 e, ← z (noncommRing_2 H * _ * _), ← z ((1 - noncommRing H) * _ * _)]
  generalize noncommRing_2 H = P
  generalize noncommRing H = Q
  refine and_congr (Eq.congr_left ?_) (Eq.congr_left ?_)
  · linear_combination (norm := noncomm_ring) -(g * P * g' * v * e')
  · linear_combination (norm := noncomm_ring) -(e' * v * g * Q * g')

def toFunInvFun_2 (A : 𝔸) : 𝔸 := 1 + A + (2 : ℂ)⁻¹ • A ^ 2
theorem mulEqOne_20 {A : 𝔸} (h : A ^ 3 = 0) : toFunInvFun_2 A * toFunInvFun_2 (-A) = 1 := by
  simp only [toFunInvFun_2]
  linear_combination (norm := (simp only [noncommRing_2, noncommRing, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (4 : ℂ)⁻¹ • (h * A)
theorem addEqMul_5 {A B : 𝔸} (c : A * B = B * A) (t1 : A * B * B = 0) (t2 : A * A * B = 0) : toFunInvFun_2 (A + B) = toFunInvFun_2 A * toFunInvFun_2 B := by
  simp only [toFunInvFun_2]
  linear_combination (norm := (simp only [noncommRing_2, noncommRing, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) -((2 : ℂ)⁻¹ • (c + t1 + t2)) - (4 : ℂ)⁻¹ • (t2 * B)
theorem mulEqAdd_54 {A X : 𝔸} (h : A ^ 3 = 0)
    (a : A * (A * (A * X - X * A) - (A * X - X * A) * A) - (A * (A * X - X * A) - (A * X - X * A) * A) * A = 0) :
    toFunInvFun_2 A * X = (X + (A * X - X * A) + (2 : ℂ)⁻¹ • (A * (A * X - X * A) - (A * X - X * A) * A)) * toFunInvFun_2 A := by
  have r : A * A * X * A = A * X * A * A := by
    linear_combination (norm := (simp only [noncommRing_2, noncommRing, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) (3 : ℂ)⁻¹ • (h * X - X * h - a)
  simp only [toFunInvFun_2]
  linear_combination (norm := (simp only [noncommRing_2, noncommRing, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]; module)) -((2 : ℂ)⁻¹ • r) - (4 : ℂ)⁻¹ • (r * A - A * X * h + X * h * A)

end PureShimura.L
