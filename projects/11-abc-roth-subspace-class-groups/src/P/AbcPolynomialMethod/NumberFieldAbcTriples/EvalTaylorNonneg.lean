import P.AbcPolynomialMethod.NumberFieldAbcTriples.Dominates

section

noncomputable section
namespace ExplicitBounds.AbcToolkit
open _root_.NumberField Height Module AbcStatement MvPolynomial

namespace PointImpl
variable {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PointImpl K F)

theorem pointEq {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [Arithmetic.V.PointImpl.val, hx]

theorem valueEqZero_2 : z.val 0 = 0 :=
  (pointEq z z.A.zero_mem).trans (map_zero z.φ)

theorem valuationEqOne : z.val 1 = 1 :=
  (pointEq z z.A.one_mem).trans (map_one z.φ)

theorem addNePadicValRat {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y :=
    by
  rw [pointEq z (add_mem hx hy), pointEq z hx, pointEq z hy, ← map_add]
  rfl

theorem algebraMapInProof_2 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y :=
    by
  rw [pointEq z (mul_mem hx hy), pointEq z hx, pointEq z hy, ← map_mul]
  rfl

theorem eqOrNeInvZeroEq {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) : z.val x⁻¹ = (z.val x)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp [valueEqZero_2]
  · refine (inv_eq_of_mul_eq_one_right ?_).symm
    rw [← algebraMapInProof_2 z hx hx', mul_inv_cancel₀ h0, valuationEqOne]

theorem valuationNeZero {y : K} (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) : z.val y ≠ 0 := by
  intro h
  have := algebraMapInProof_2 z hy hy'
  rw [mul_inv_cancel₀ h0, valuationEqOne, h, zero_mul] at this
  exact one_ne_zero this

theorem padicValNatIdentity (n : ℕ) : z.val (n : K) = n :=
  (pointEq z (natCast_mem z.A n)).trans (map_natCast z.φ n)

theorem padicValIntIdentity (a : ℤ) : z.val (a : K) = a :=
  (pointEq z (intCast_mem z.A a)).trans (map_intCast z.φ a)

theorem cIdentity [CharZero K] [CharZero F] (r : ℚ) (hr : (r : K) ∈ z.A) :
    z.val (r : K) = (r : F) := by
  have e : (r : K) * r.den = r.num := by
    rw [Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr r.den_nz)]
  have h := algebraMapInProof_2 z hr (natCast_mem z.A r.den)
  rw [e, padicValIntIdentity, padicValNatIdentity] at h
  rw [show (r : F) = r.num / r.den from Rat.cast_def r, eq_div_iff (Nat.cast_ne_zero.mpr r.den_nz),
    ← h]

theorem mvPolynomialIdentity_3 {σ : Type} (e : σ → K) (he : ∀ i, e i ∈ z.A) (f : MvPolynomial σ ℤ) :
    aeval e f ∈ z.A ∧ z.val (aeval e f) = aeval (fun i => z.val (e i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact ⟨intCast_mem z.A a, padicValIntIdentity z a⟩
  | add p q hp hq => simpa using ⟨add_mem hp.1 hq.1, by rw [addNePadicValRat z hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp => simpa using ⟨mul_mem hp.1 (he i), by rw [algebraMapInProof_2 z hp.1 (he i), hp.2]⟩

end PointImpl

section Height
variable {F : Type} [Field F] [NumberField F]

theorem valueNonneg_2 (x : F) : 0 ≤ ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem valueEqZero_19 : ht (0 : F) = 0 := by
  rw [ht, logHeight₁_zero, zero_div]

theorem singleIdentity_7 : ht (1 : F) = 0 := by
  rw [ht, logHeight₁_one, zero_div]

theorem addLeLog_2 (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  have h := logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at h
  simp only [ht]
  rw [← mul_div_cancel_left₀ (Real.log 2) hd.ne', ← add_div, ← add_div]
  gcongr

theorem mulLeAdd_2 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  gcongr
  exact logHeight₁_mul_le x y

theorem unfoldLogHeightEq (x : F) : ht x⁻¹ = ht x := by
  rw [ht, ht, logHeight₁_inv]

theorem unfoldLogHeightEq_2 (x : F) : ht (-x) = ht x := by
  rw [ht, ht, logHeight₁_neg]

theorem logBound_10 (n : ℕ) : ht (n : F) ≤ n * Real.log 2 := by
  induction n with
  | zero => simp [valueEqZero_19]
  | succ n ih =>
    have h := addLeLog_2 (n : F) 1
    rw [singleIdentity_7] at h
    push_cast
    linarith

theorem abcStatementLeLog (a : ℤ) : ht (a : F) ≤ a.natAbs * Real.log 2 := by
  rcases Int.eq_nat_or_neg a with ⟨n, rfl | rfl⟩ <;> simpa [unfoldLogHeightEq_2] using logBound_10 n

theorem numBoundInProof_2 (r : ℚ) : ht (r : F) ≤ (r.num.natAbs + r.den) * Real.log 2 := by
  have h := mulLeAdd_2 (r.num : F) (r.den : F)⁻¹
  rw [unfoldLogHeightEq, ← div_eq_mul_inv, ← Rat.cast_def] at h
  have := abcStatementLeLog (F := F) r.num
  have := logBound_10 (F := F) r.den
  linarith

theorem logNonneg (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg <| by exact_mod_cast Int.one_le_abs (discr_ne_zero F)

theorem evalTaylorNonneg (P : Pair) (z : Arithmetic.V.PointImpl P.K F) : 0 ≤ evalTaylor P z :=
  div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)

end Height

end ExplicitBounds.AbcToolkit
