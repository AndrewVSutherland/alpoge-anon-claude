module
public import P.ExplicitAbcCorollaries.IntegerCorollaries.PrimeConditionCondition

public section

namespace Corollaries

open AbcStatement

private theorem gcdDvdMul {A B C u v w : ℤ}
    (hgcd : Int.gcd (Int.gcd u v) w = 1) (heq : A * u + B * v = C * w) :
    (Int.gcd (A * u) (B * v) : ℤ) ∣ A * B * C := by
  have hu : (Int.gcd (A * u) (B * v) : ℤ) ∣ A * u := Int.gcd_dvd_left _ _
  have hvImpl : (Int.gcd (A * u) (B * v) : ℤ) ∣ B * v := Int.gcd_dvd_right _ _
  have hw : (Int.gcd (A * u) (B * v) : ℤ) ∣ C * w := heq ▸ dvd_add hu hvImpl
  obtain ⟨x, y, hxy⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
  rw [Int.gcd_eq_gcd_ab u v] at hxy
  have hMulEqGcdA : A * B * C = A * u * (B * C * x * u.gcdA v) + B * v * (A * C * x * u.gcdB v) +
      C * w * (A * B * y) := by
    linear_combination (-(A * B * C)) * hxy
  rw [hMulEqGcdA]
  exact dvd_add (dvd_add (hu.mul_right _) (hvImpl.mul_right _)) (hw.mul_right _)

private theorem mulBoundInProof_240 (h : NaturalRadicalCondition) (x y : ℤ) :
    naturalRadicalNatAbs (x * y) ≤ naturalRadicalNatAbs x * naturalRadicalNatAbs y := by
  unfold naturalRadicalNatAbs
  rw [Int.natAbs_mul]
  exact h.1 _ _

private theorem xDivisibility {x g : ℤ} (hg : g ∣ x) : x / g ∣ x :=
  ⟨g, (Int.ediv_mul_cancel hg).symm⟩

private theorem powBoundInProof_1046 (hfull : NaturalRadicalCondition_2) {k : ℕ} (hk : 1 ≤ k) {x : ℤ} {M : ℝ}
    (hx : ArithmeticAbelianHeightsCondition_11 k x.natAbs) (hM : |(x : ℝ)| ≤ M) : (naturalRadicalNatAbs x : ℝ) ≤ M ^ ((1 : ℝ) / k) := by
  have hpowImpl : ((naturalRadicalNatAbs x : ℝ)) ^ k ≤ M := by
    calc (naturalRadicalNatAbs x : ℝ) ^ k ≤ (x.natAbs : ℝ) := by exact_mod_cast hfull k _ hx
      _ = |(x : ℝ)| := by simp [Nat.cast_natAbs]
      _ ≤ M := hM
  calc (naturalRadicalNatAbs x : ℝ) = ((naturalRadicalNatAbs x : ℝ) ^ k) ^ ((1 : ℝ) / k) := by
        rw [one_div, Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by omega)]
    _ ≤ M ^ ((1 : ℝ) / k) := by gcongr

theorem hfullMulNeZeroIff : CorollariesCondition_161 := by
  intro hradImpl hfull ε K hε hK A B C u v w p q r hp hq hr h0 hgcd hu hvImpl hw heq
  have hallImpl := h0
  simp only [mul_ne_zero_iff] at hallImpl
  obtain ⟨⟨⟨⟨⟨hA, hB⟩, hC⟩, hu0⟩, hv0Impl⟩, hw0⟩ := hallImpl
  have hMulEqGcdA : A * B * C ≠ 0 := mul_ne_zero (mul_ne_zero hA hB) hC
  have key := hK (A * u) (B * v) (-(C * w)) (by linear_combination heq) (mul_ne_zero hA hu0)
    (mul_ne_zero hB hv0Impl) (neg_ne_zero.mpr (mul_ne_zero hC hw0))
  set g : ℕ := Int.gcd (A * u) (B * v)
  set M : ℝ := max |(A : ℝ) * u| (max |(B : ℝ) * v| |(C : ℝ) * w|) with hMdefImpl
  set X : ℝ := |(A : ℝ) * B * C| with hX
  set S : ℝ := (1 : ℝ) / p + 1 / q + 1 / r with hS
  have hmax : ((max |A * u| (max |B * v| |-(C * w)|) : ℤ) : ℝ) = M := by
    simp [hMdefImpl, abs_neg]
  rw [hmax] at key
  have hMulIdentity_325 : (g : ℤ) ∣ A * B * C := gcdDvdMul hgcd heq
  have hSubmoduleSubfieldIdentity_2 : (g : ℝ) ≤ X := by
    have h := Nat.le_of_dvd (Int.natAbs_pos.mpr hMulEqGcdA) (Int.natAbs_dvd_natAbs.mpr hMulIdentity_325)
    rw [Int.natAbs_natCast] at h
    calc (g : ℝ) ≤ ((A * B * C).natAbs : ℝ) := by exact_mod_cast h
      _ = X := by simp [hX, Nat.cast_natAbs]
  have hX1 : 1 ≤ X := by
    have h : (1 : ℤ) ≤ |A * B * C| := Int.one_le_abs hMulEqGcdA
    simp only [hX]
    exact_mod_cast h
  have huM : |(u : ℝ)| ≤ M := by
    have h : (1 : ℝ) ≤ |(A : ℝ)| := by exact_mod_cast Int.one_le_abs hA
    calc |(u : ℝ)| ≤ |(A : ℝ)| * |(u : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) h
      _ = |(A : ℝ) * u| := (abs_mul _ _).symm
      _ ≤ M := le_max_left _ _
  have hExpIdentity_5 : |(v : ℝ)| ≤ M := by
    have h : (1 : ℝ) ≤ |(B : ℝ)| := by exact_mod_cast Int.one_le_abs hB
    calc |(v : ℝ)| ≤ |(B : ℝ)| * |(v : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) h
      _ = |(B : ℝ) * v| := (abs_mul _ _).symm
      _ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hWMemM : |(w : ℝ)| ≤ M := by
    have h : (1 : ℝ) ≤ |(C : ℝ)| := by exact_mod_cast Int.one_le_abs hC
    calc |(w : ℝ)| ≤ |(C : ℝ)| * |(w : ℝ)| := le_mul_of_one_le_left (abs_nonneg _) h
      _ = |(C : ℝ) * w| := (abs_mul _ _).symm
      _ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM0Impl : 0 < M := lt_of_lt_of_le (by simpa using hu0) huM
  have hga : (g : ℤ) ∣ A * u := Int.gcd_dvd_left _ _
  have hgb : (g : ℤ) ∣ B * v := Int.gcd_dvd_right _ _
  have hgcImpl : (g : ℤ) ∣ -(C * w) := dvd_neg.mpr (heq ▸ dvd_add hga hgb)
  have idealAbsNorm_16 : naturalRadicalNatAbs (A * u / g * (B * v / g) * (-(C * w) / g)) ≤
      (A * B * C).natAbs * naturalRadicalNatAbs u * naturalRadicalNatAbs v * naturalRadicalNatAbs w := by
    have hdvd : A * u / g * (B * v / g) * (-(C * w) / g) ∣ A * B * C * u * v * w := by
      rw [show A * B * C * u * v * w = -(A * u * (B * v) * (-(C * w))) by ring, dvd_neg]
      exact mul_dvd_mul (mul_dvd_mul (xDivisibility hga) (xDivisibility hgb)) (xDivisibility hgcImpl)
    calc _ ≤ naturalRadicalNatAbs (A * B * C * u * v * w) :=
          hradImpl.2.2.2 _ _ (Int.natAbs_dvd_natAbs.mpr hdvd) (Int.natAbs_ne_zero.mpr h0)
      _ ≤ naturalRadicalNatAbs (A * B * C) * naturalRadicalNatAbs u * naturalRadicalNatAbs v * naturalRadicalNatAbs w :=
          (mulBoundInProof_240 hradImpl _ _).trans (Nat.mul_le_mul_right _ ((mulBoundInProof_240 hradImpl _ _).trans
            (Nat.mul_le_mul_right _ (mulBoundInProof_240 hradImpl _ _))))
      _ ≤ (A * B * C).natAbs * naturalRadicalNatAbs u * naturalRadicalNatAbs v * naturalRadicalNatAbs w := by
          gcongr
          exact hradImpl.2.2.1 _ (Int.natAbs_pos.mpr hMulEqGcdA)
  set R : ℝ := (naturalRadicalNatAbs (A * u / g * (B * v / g) * (-(C * w) / g)) : ℝ) with hSubmoduleConditionEqMaxSubmodule
  have hR : R ≤ X * M ^ S := by
    calc R ≤ ((A * B * C).natAbs : ℝ) * naturalRadicalNatAbs u * naturalRadicalNatAbs v * naturalRadicalNatAbs w := by
          rw [hSubmoduleConditionEqMaxSubmodule]
          exact_mod_cast idealAbsNorm_16
      _ ≤ X * M ^ ((1 : ℝ) / p) * M ^ ((1 : ℝ) / q) * M ^ ((1 : ℝ) / r) := by
          rw [show ((A * B * C).natAbs : ℝ) = X by simp [hX, Nat.cast_natAbs]]
          gcongr
          · exact powBoundInProof_1046 hfull hp hu huM
          · exact powBoundInProof_1046 hfull hq hvImpl hExpIdentity_5
          · exact powBoundInProof_1046 hfull hr hw hWMemM
      _ = X * M ^ S := by rw [hS, Real.rpow_add hM0Impl, Real.rpow_add hM0Impl]; ring
  have hK0 : 0 < K := by
    by_contra h
    have hneg : K * g * R ^ (1 + ε) ≤ 0 := by
      rw [mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (by positivity)
    linarith
  have arithmeticCondition_166 : R ^ (1 + ε) ≤ X ^ (1 + ε) * M ^ (S * (1 + ε)) := by
    calc R ^ (1 + ε) ≤ (X * M ^ S) ^ (1 + ε) := by gcongr
      _ = X ^ (1 + ε) * M ^ (S * (1 + ε)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hM0Impl.le]
  have hMle : M ≤ K * X ^ (2 + ε) * M ^ ((1 + ε) * S) := by
    calc M ≤ K * g * R ^ (1 + ε) := key
      _ ≤ K * X * (X ^ (1 + ε) * M ^ (S * (1 + ε))) := by gcongr
      _ = K * X ^ (2 + ε) * M ^ ((1 + ε) * S) := by
          rw [show (2 : ℝ) + ε = 1 + (1 + ε) by ring, Real.rpow_add (by linarith : 0 < X) 1 (1 + ε),
            Real.rpow_one, mul_comm S]
          ring
  rw [Real.rpow_sub hM0Impl, Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos hM0Impl _)]
  exact hMle

end Corollaries
