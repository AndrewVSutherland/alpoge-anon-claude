import P.AbcPolynomialMethod.CurveEquationsModP.PrimeIsAlgClosedCondition

noncomputable section

namespace ExplicitBounds.CurvesImpl

variable {K B : Type} [Field K] [CommRing B] [Algebra K B] (matrixMulVec : Derivation K B B)

private theorem mulEqAdd_58 (a b : B) : matrixMulVec (a * b) = a * matrixMulVec b + b * matrixMulVec a := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

private theorem addIdentity_822 (g u : B) (j : ℕ) :
    explicitBoundsCurves_13 matrixMulVec g u (j + 2) = g * matrixMulVec (explicitBoundsCurves_13 matrixMulVec g u (j + 1)) -
      ((2 * j + 1 : ℕ) : B) * (matrixMulVec g * explicitBoundsCurves_13 matrixMulVec g u (j + 1)) := rfl

private theorem mulIdentity_975 {c : B} (hc : matrixMulVec c = 0) (g u : B) :
    ∀ j, explicitBoundsCurves_13 matrixMulVec g (c * u) j = c * explicitBoundsCurves_13 matrixMulVec g u j
  | 0 => rfl
  | 1 => by simp [explicitBoundsCurves_13, hc]
  | j + 2 => by
    rw [addIdentity_822, addIdentity_822, mulIdentity_975 hc g u (j + 1),
      mulEqAdd_58, hc]
    ring

private theorem addIdentity_1065 (g u v : B) :
    ∀ j, explicitBoundsCurves_13 matrixMulVec g (u + v) j = explicitBoundsCurves_13 matrixMulVec g u j + explicitBoundsCurves_13 matrixMulVec g v j
  | 0 => rfl
  | 1 => map_add matrixMulVec u v
  | j + 2 => by
    rw [addIdentity_822, addIdentity_822, addIdentity_822,
      addIdentity_1065 g u v (j + 1), map_add]
    ring

theorem mulIdentity_682 (p : ℕ) (g finsuppStrictBound : B) {c : B} (hc : matrixMulVec c = 0) (u : B) :
    unfoldProjIdentity p matrixMulVec g finsuppStrictBound (c * u) = c * unfoldProjIdentity p matrixMulVec g finsuppStrictBound u := by
  simp only [unfoldProjIdentity, mulIdentity_975 matrixMulVec hc, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ => by ring

theorem addIdentity_494 (p : ℕ) (g finsuppStrictBound u v : B) :
    unfoldProjIdentity p matrixMulVec g finsuppStrictBound (u + v) = unfoldProjIdentity p matrixMulVec g finsuppStrictBound u + unfoldProjIdentity p matrixMulVec g finsuppStrictBound v := by
  simp only [unfoldProjIdentity, addIdentity_1065, mul_add, Finset.sum_add_distrib]
  ring

theorem powMemIdeal_5 (p : ℕ) (g finsuppStrictBound u : B) :
    unfoldProjIdentity p matrixMulVec g finsuppStrictBound u - g ^ (2 * p) * u ∈ Ideal.span {finsuppStrictBound} := by
  rw [unfoldProjIdentity, add_sub_cancel_left]
  refine Ideal.sum_mem _ fun j hj => Ideal.mem_span_singleton.mpr ?_
  have hj : j ≠ 0 := Nat.one_le_iff_ne_zero.mp (Finset.mem_Ico.mp hj).1
  exact (((dvd_pow (dvd_neg.mpr dvd_rfl) hj).mul_right _).mul_right _).mul_right _

private theorem idealMembership_12 {finsuppStrictBound x : B} (n : ℕ) (hx : x ∈ Ideal.span {finsuppStrictBound ^ n}) :
    matrixMulVec x ∈ Ideal.span {finsuppStrictBound ^ (n - 1)} := by
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [mulEqAdd_58, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_right _ _ ?_)
  · exact Ideal.mem_span_singleton.mpr ⟨(n : B) * matrixMulVec finsuppStrictBound, by ring⟩
  · exact Ideal.mem_span_singleton.mpr (pow_dvd_pow finsuppStrictBound (Nat.sub_le n 1))

private theorem mulEqAdd_161 (g finsuppStrictBound E : B) (hw0 : matrixMulVec finsuppStrictBound = g) :
    explicitBoundsCurves_13 matrixMulVec g (finsuppStrictBound * E) 1 = finsuppStrictBound * explicitBoundsCurves_13 matrixMulVec g E 1 + g * E := by
  simp only [explicitBoundsCurves_13, mulEqAdd_58, hw0]
  ring

private theorem addEqPow_30 (g finsuppStrictBound E : B) (hw0 : matrixMulVec finsuppStrictBound = g) :
    ∀ j, explicitBoundsCurves_13 matrixMulVec g (finsuppStrictBound * E) (j + 2) =
      finsuppStrictBound * explicitBoundsCurves_13 matrixMulVec g E (j + 2) + ((j + 2 : ℕ) : B) * g ^ 2 * explicitBoundsCurves_13 matrixMulVec g E (j + 1)
  | 0 => by
    rw [addIdentity_822, addIdentity_822, mulEqAdd_161 matrixMulVec g finsuppStrictBound E hw0]
    simp only [explicitBoundsCurves_13, map_add, mulEqAdd_58, hw0, sq]
    push_cast
    ring
  | j + 1 => by
    have hY := addIdentity_822 matrixMulVec g E j
    rw [addIdentity_822, addIdentity_822 matrixMulVec g E (j + 1),
      addEqPow_30 g finsuppStrictBound E hw0 j]
    simp only [map_add, mulEqAdd_58, hw0, Derivation.map_natCast, sq]
    push_cast at hY ⊢
    linear_combination (-((j : B) + 2) * (g * g)) * hY

private theorem mulMemIdeal_13 (p : ℕ) (g finsuppStrictBound w1Impl E : B)
    (hw1 : matrixMulVec w1Impl = -(finsuppStrictBound ^ (p - 1) * g)) :
    ∀ j, explicitBoundsCurves_13 matrixMulVec g (w1Impl * E) j - w1Impl * explicitBoundsCurves_13 matrixMulVec g E j ∈
      Ideal.span {finsuppStrictBound ^ (p - j)}
  | 0 => by simp [explicitBoundsCurves_13]
  | 1 => by
    rw [explicitBoundsCurves_13, explicitBoundsCurves_13, mulEqAdd_58, hw1, add_sub_cancel_left]
    exact Ideal.mem_span_singleton.mpr ⟨-(E * g), by ring⟩
  | j + 2 => by
    have ih := mulMemIdeal_13 p g finsuppStrictBound w1Impl E hw1 (j + 1)
    have hD := idealMembership_12 matrixMulVec _ ih
    rw [Nat.sub_sub] at hD
    have hle : Ideal.span {finsuppStrictBound ^ (p - (j + 1))} ≤ Ideal.span {finsuppStrictBound ^ (p - (j + 2))} :=
      Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow finsuppStrictBound (by omega))
    have hw : matrixMulVec w1Impl ∈ Ideal.span {finsuppStrictBound ^ (p - (j + 2))} := by
      rw [hw1]
      exact neg_mem (Ideal.mul_mem_right _ _
        (Ideal.mem_span_singleton.mpr (pow_dvd_pow finsuppStrictBound (by omega))))
    have heq : explicitBoundsCurves_13 matrixMulVec g (w1Impl * E) (j + 2) - w1Impl * explicitBoundsCurves_13 matrixMulVec g E (j + 2) =
        g * matrixMulVec (explicitBoundsCurves_13 matrixMulVec g (w1Impl * E) (j + 1) - w1Impl * explicitBoundsCurves_13 matrixMulVec g E (j + 1)) +
          g * explicitBoundsCurves_13 matrixMulVec g E (j + 1) * matrixMulVec w1Impl - ((2 * j + 1 : ℕ) : B) * matrixMulVec g *
          (explicitBoundsCurves_13 matrixMulVec g (w1Impl * E) (j + 1) - w1Impl * explicitBoundsCurves_13 matrixMulVec g E (j + 1)) := by
      rw [addIdentity_822, addIdentity_822, map_sub, mulEqAdd_58 matrixMulVec w1Impl]
      ring
    rw [heq]
    exact Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hD)
      (Ideal.mul_mem_left _ _ hw)) (Ideal.mul_mem_left _ _ (hle ih))

private theorem icoEqAlgebraMap (p : ℕ) [CharP K p] (g finsuppStrictBound E : B) (hw0 : matrixMulVec finsuppStrictBound = g) :
    ∀ n, n + 2 ≤ p → g ^ (2 * p) * (finsuppStrictBound * E) + ∑ j ∈ Finset.Ico 1 (n + 2),
        (-finsuppStrictBound) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) *
          explicitBoundsCurves_13 matrixMulVec g (finsuppStrictBound * E) j =
      (-finsuppStrictBound) ^ (n + 1) * finsuppStrictBound * algebraMap K B (((n + 1).factorial : K)⁻¹) *
        g ^ (2 * p + 1 - 2 * (n + 1)) * explicitBoundsCurves_13 matrixMulVec g E (n + 1)
  | 0, hn => by
    have hg : g ^ (2 * p) = g ^ (2 * p + 1 - 2 * 1) * g := by
      rw [← pow_succ]
      congr 1
      omega
    rw [show Finset.Ico 1 (0 + 2) = {1} from rfl, Finset.sum_singleton,
      mulEqAdd_161 matrixMulVec g finsuppStrictBound E hw0, hg]
    simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, map_one]
    ring
  | n + 1, hn => by
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 2), ← add_assoc,
      icoEqAlgebraMap p g finsuppStrictBound E hw0 n (by omega), addEqPow_30 matrixMulVec g finsuppStrictBound E hw0 n]
    have hn2 : ((n + 2 : ℕ) : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      exact fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
    have ha : algebraMap K B (((n + 2).factorial : K)⁻¹) * ((n + 2 : ℕ) : B) =
        algebraMap K B (((n + 1).factorial : K)⁻¹) := by
      rw [← map_natCast (algebraMap K B) (n + 2), ← map_mul, Nat.factorial_succ (n + 1),
        Nat.cast_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ hn2, one_mul]
    have hg : g ^ (2 * p + 1 - 2 * (n + 1)) = g ^ (2 * p + 1 - 2 * (n + 2)) * g ^ 2 := by
      rw [← pow_add]
      congr 1
      omega
    rw [hg, ← ha]
    ring

theorem mulMemIdeal_4 (p : ℕ) [hp : Fact p.Prime] [CharP K p] (g finsuppStrictBound E : B)
    (hw0 : matrixMulVec finsuppStrictBound = g) :
    unfoldProjIdentity p matrixMulVec g finsuppStrictBound (finsuppStrictBound * E) ∈ Ideal.span {finsuppStrictBound ^ p} := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.out.two_le; omega⟩
  rw [unfoldProjIdentity, icoEqAlgebraMap matrixMulVec (q + 2) g finsuppStrictBound E hw0 q le_rfl, neg_pow]
  exact Ideal.mem_span_singleton.mpr ⟨(-1) ^ (q + 1) * algebraMap K B (((q + 1).factorial : K)⁻¹) *
    g ^ (2 * (q + 2) + 1 - 2 * (q + 1)) * explicitBoundsCurves_13 matrixMulVec g E (q + 1), by ring⟩

theorem mulMemIdeal_5 (p : ℕ) (g finsuppStrictBound w1Impl E : B) (hw1 : matrixMulVec w1Impl = -(finsuppStrictBound ^ (p - 1) * g)) :
    unfoldProjIdentity p matrixMulVec g finsuppStrictBound (w1Impl * E) ∈ Ideal.span {finsuppStrictBound ^ p, w1Impl} := by
  have h1 : w1Impl ∈ Ideal.span ({finsuppStrictBound ^ p, w1Impl} : Set B) := Ideal.subset_span (by simp)
  have h0 : finsuppStrictBound ^ p ∈ Ideal.span ({finsuppStrictBound ^ p, w1Impl} : Set B) := Ideal.subset_span (by simp)
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ h1))
    (Ideal.sum_mem _ fun j hj => ?_)
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp
    (mulMemIdeal_13 matrixMulVec p g finsuppStrictBound w1Impl E hw1 j)
  rw [eq_add_of_sub_eq' hz.symm, mul_add]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ h1)) ?_
  have hpowImpl : finsuppStrictBound ^ p = finsuppStrictBound ^ j * finsuppStrictBound ^ (p - j) := by
    rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_Ico.mp hj).2.le]
  convert Ideal.mul_mem_left _ ((-1) ^ j * algebraMap K B ((j.factorial : K)⁻¹) *
    g ^ (2 * p + 1 - 2 * j) * z) h0 using 1
  rw [hpowImpl, neg_pow]
  ring

end ExplicitBounds.CurvesImpl
