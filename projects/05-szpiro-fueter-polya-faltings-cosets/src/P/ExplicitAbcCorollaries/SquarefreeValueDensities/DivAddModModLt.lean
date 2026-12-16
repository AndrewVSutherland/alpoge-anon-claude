module
public import P.ExplicitAbcCorollaries.SquarefreeValueDensities.IccCardCondition

@[expose] public section

noncomputable section
namespace Arithmetic.PolynomialAbcCorollaries
open Polynomial

private theorem periodicGtEval (f : ℤ[X]) (n : ℕ) :
    Function.Periodic (fun m : ℕ => (n : ℤ) ∣ f.eval ((m : ℕ) : ℤ)) n := by
  intro m
  have h := Polynomial.sub_dvd_eval_sub ((m + n : ℕ) : ℤ) ((m : ℕ) : ℤ) f
  rw [show ((m + n : ℕ) : ℤ) - ((m : ℕ) : ℤ) = n by push_cast; ring] at h
  exact propext (dvd_iff_dvd_of_dvd_sub h)

private theorem icoIdentity_24 (f : ℤ[X]) (n a : ℕ) :
    {m ∈ Finset.Ico a (a + n) | (n : ℤ) ∣ f.eval ((m : ℕ) : ℤ)}.card = rootCountMod f n := by
  rw [Nat.filter_Ico_card_eq_of_periodic _ _ _ (periodicGtEval f n), rootCountMod,
    Nat.count_eq_card_filter_range]

private theorem addIdentity_1067 (f : ℤ[X]) (n X : ℕ) :
    iccEval f n (X + n) = iccEval f n X + rootCountMod f n := by
  have hI : ∀ Y : ℕ, Finset.Icc 1 Y = Finset.Ico 1 (Y + 1) := fun Y => (Finset.Ico_add_one_right_eq_Icc 1 Y).symm
  rw [iccEval, iccEval, hI, hI, ← icoIdentity_24 f n (X + 1),
    show X + n + 1 = X + 1 + n by ring,
    ← Finset.Ico_union_Ico_eq_Ico (by omega : 1 ≤ X + 1) (by omega : X + 1 ≤ X + 1 + n),
    Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)

private theorem addIdentity_1058 (f : ℤ[X]) (n Q R : ℕ) :
    iccEval f n (n * Q + R) = Q * rootCountMod f n + iccEval f n R := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [show n * (Q + 1) + R = n * Q + R + n by ring, addIdentity_1067, ih]
    ring

private theorem addIdentityMulOneLe (f : ℤ[X]) (n X : ℕ) (hX : X ≤ n) : iccEval f n X ≤ rootCountMod f n := by
  have h := addIdentity_1058 f n 1 0
  simp only [mul_one, add_zero, one_mul] at h
  have h0 : iccEval f n 0 = 0 := by simp [iccEval]
  rw [h0, add_zero] at h
  rw [← h]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl hX))

theorem divAddModModLt : IccEvalCorollariesCondition := by
  intro f n X hn
  have hX := (Nat.div_add_mod X n).symm
  set Q := X / n
  set R := X % n
  have hR : R ≤ n := (Nat.mod_lt X (by omega)).le
  have hD := addIdentityMulOneLe f n R hR
  have hc : iccEval f n X = Q * rootCountMod f n + iccEval f n R := by
    rw [hX]; exact addIdentity_1058 f n Q R
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hAlgebraMapIdentity_10 : (X : ℝ) = n * Q + R := by exact_mod_cast hX
  have hsplit : (X : ℝ) * rootCountMod f n / n = Q * rootCountMod f n + R * rootCountMod f n / n := by
    rw [hAlgebraMapIdentity_10]; field_simp
  have hρ : (0 : ℝ) ≤ rootCountMod f n := by positivity
  have idealAbsNorm_16 : (R : ℝ) * rootCountMod f n / n ≤ rootCountMod f n := by
    rw [div_le_iff₀ hn', mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hR) hρ
  have hR0Impl : (0 : ℝ) ≤ R * rootCountMod f n / n := by positivity
  have hD' : (iccEval f n R : ℝ) ≤ rootCountMod f n := by exact_mod_cast hD
  rw [hc, hsplit]
  push_cast
  rw [abs_le]
  constructor <;> nlinarith [(Nat.cast_nonneg (iccEval f n R) : (0 : ℝ) ≤ _)]

end Arithmetic.PolynomialAbcCorollaries
