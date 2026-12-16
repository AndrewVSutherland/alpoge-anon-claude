import P.NumberFieldHouses.HomogeneousProjections.Lift

noncomputable section

namespace Arithmetic.D

namespace PrimeCharPCondition_133

variable {K B : Type} [Field K] [CommRing B] [Algebra K B] (matrixMulVec : Derivation K B B)

theorem mulEqAdd_58 (a b : B) : matrixMulVec (a * b) = a * matrixMulVec b + b * matrixMulVec a := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

theorem projEqInProof_3 (g u : B) : inlGtInr matrixMulVec g u 1 = matrixMulVec u := rfl

theorem addIdentity_959 (g u : B) (j : ℕ) :
    inlGtInr matrixMulVec g u (j + 2) =
      g * matrixMulVec (inlGtInr matrixMulVec g u (j + 1)) - ((2 * j + 1 : ℕ) : B) * (matrixMulVec g * inlGtInr matrixMulVec g u (j + 1)) := rfl

theorem addIdentity_991 (g u : B) (j : ℕ) :
    inlGtInr matrixMulVec g u (j + 1 + 1) =
      g * matrixMulVec (inlGtInr matrixMulVec g u (j + 1)) - ((2 * j + 1 : ℕ) : B) * (matrixMulVec g * inlGtInr matrixMulVec g u (j + 1)) := rfl

theorem mulIdentity_920 {c : B} (hc : matrixMulVec c = 0) (g u : B) (j : ℕ) :
    inlGtInr matrixMulVec g (c * u) j = c * inlGtInr matrixMulVec g u j := by
  have key : ∀ j, inlGtInr matrixMulVec g (c * u) j = c * inlGtInr matrixMulVec g u j ∧
      inlGtInr matrixMulVec g (c * u) (j + 1) = c * inlGtInr matrixMulVec g u (j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨rfl, by rw [zero_add, projEqInProof_3, projEqInProof_3, mulEqAdd_58, hc, mul_zero, add_zero]⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [addIdentity_991, addIdentity_991, ih.2, mulEqAdd_58, hc]
      ring
  exact (key j).1

theorem addIdentity_880 (g u v : B) (j : ℕ) : inlGtInr matrixMulVec g (u + v) j = inlGtInr matrixMulVec g u j + inlGtInr matrixMulVec g v j := by
  have key : ∀ j, inlGtInr matrixMulVec g (u + v) j = inlGtInr matrixMulVec g u j + inlGtInr matrixMulVec g v j ∧
      inlGtInr matrixMulVec g (u + v) (j + 1) = inlGtInr matrixMulVec g u (j + 1) + inlGtInr matrixMulVec g v (j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨rfl, by rw [zero_add, projEqInProof_3, projEqInProof_3, projEqInProof_3, map_add]⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [addIdentity_991 matrixMulVec g (u + v), addIdentity_991 matrixMulVec g u, addIdentity_991 matrixMulVec g v, ih.2, map_add]
      ring
  exact (key j).1

theorem projIdentity_17 (p : ℕ) (g finsuppStrictBound : B) {c : B} (hc : matrixMulVec c = 0) (u : B) :
    proj p matrixMulVec g finsuppStrictBound (c * u) = c * proj p matrixMulVec g finsuppStrictBound u := by
  simp only [proj, mulIdentity_920 matrixMulVec hc, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ => by ring

theorem projIdentity_19 (p : ℕ) (g finsuppStrictBound u v : B) :
    proj p matrixMulVec g finsuppStrictBound (u + v) = proj p matrixMulVec g finsuppStrictBound u + proj p matrixMulVec g finsuppStrictBound v := by
  simp only [proj, addIdentity_880, mul_add, Finset.sum_add_distrib]
  ring

theorem projMemIdeal_3 (p : ℕ) (g finsuppStrictBound u : B) :
    proj p matrixMulVec g finsuppStrictBound u - g ^ (2 * p) * u ∈ Ideal.span {finsuppStrictBound} := by
  rw [proj, add_sub_cancel_left]
  refine Ideal.sum_mem _ fun j hj => Ideal.mem_span_singleton.mpr ?_
  have hj1 : j ≠ 0 := by have := (Finset.mem_Ico.mp hj).1; omega
  exact (((dvd_pow (dvd_neg.mpr dvd_rfl) hj1).mul_right _).mul_right _).mul_right _

theorem idealMembership_12 {finsuppStrictBound x : B} (n : ℕ) (hx : x ∈ Ideal.span {finsuppStrictBound ^ n}) :
    matrixMulVec x ∈ Ideal.span {finsuppStrictBound ^ (n - 1)} := by
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [mulEqAdd_58, Derivation.leibniz_pow]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_right _ _ ?_)
  · rw [smul_eq_mul, nsmul_eq_mul]
    exact Ideal.mem_span_singleton.mpr ⟨(n : B) * matrixMulVec finsuppStrictBound, by ring⟩
  · exact Ideal.mem_span_singleton.mpr (pow_dvd_pow finsuppStrictBound (Nat.sub_le n 1))

theorem mulEqAdd_129 (g finsuppStrictBound E : B) (hw0 : matrixMulVec finsuppStrictBound = g) :
    inlGtInr matrixMulVec g (finsuppStrictBound * E) 1 = finsuppStrictBound * inlGtInr matrixMulVec g E 1 + g * E := by
  rw [projEqInProof_3, projEqInProof_3, mulEqAdd_58, hw0]
  ring

theorem addIdentity_664 (g finsuppStrictBound E : B) (hw0 : matrixMulVec finsuppStrictBound = g) (i : ℕ) :
    inlGtInr matrixMulVec g (finsuppStrictBound * E) (i + 2) =
      finsuppStrictBound * inlGtInr matrixMulVec g E (i + 2) + ((i + 2 : ℕ) : B) * (g * g) * inlGtInr matrixMulVec g E (i + 1) := by
  induction i with
  | zero =>
    rw [addIdentity_959 matrixMulVec g (finsuppStrictBound * E) 0, addIdentity_959 matrixMulVec g E 0]
    simp only [zero_add, mulEqAdd_129 matrixMulVec g finsuppStrictBound E hw0, projEqInProof_3, map_add, mulEqAdd_58, hw0]
    push_cast
    ring
  | succ i ih =>
    have hY := addIdentity_959 matrixMulVec g E i
    rw [addIdentity_959 matrixMulVec g (finsuppStrictBound * E) (i + 1), addIdentity_959 matrixMulVec g E (i + 1), show i + 1 + 1 = i + 2 from rfl, ih]
    simp only [map_add, mulEqAdd_58, hw0, Derivation.map_natCast]
    push_cast at hY ⊢
    linear_combination (-((i : B) + 2) * (g * g)) * hY

theorem mulMemIdeal_10 (p : ℕ) (g finsuppStrictBound w1Impl E : B) (hw1 : matrixMulVec w1Impl = -(finsuppStrictBound ^ (p - 1) * g)) (j : ℕ) :
    inlGtInr matrixMulVec g (w1Impl * E) j - w1Impl * inlGtInr matrixMulVec g E j ∈ Ideal.span {finsuppStrictBound ^ (p - j)} := by
  have key : ∀ j, (inlGtInr matrixMulVec g (w1Impl * E) j - w1Impl * inlGtInr matrixMulVec g E j ∈ Ideal.span {finsuppStrictBound ^ (p - j)}) ∧
      (inlGtInr matrixMulVec g (w1Impl * E) (j + 1) - w1Impl * inlGtInr matrixMulVec g E (j + 1) ∈ Ideal.span {finsuppStrictBound ^ (p - (j + 1))}) := by
    intro j
    induction j with
    | zero =>
      refine ⟨?_, ?_⟩
      · show w1Impl * E - w1Impl * E ∈ _
        rw [sub_self]
        exact Ideal.zero_mem _
      · rw [zero_add, projEqInProof_3, projEqInProof_3, mulEqAdd_58, hw1, add_sub_cancel_left]
        exact Ideal.mem_span_singleton.mpr ⟨-(E * g), by ring⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      have hD := idealMembership_12 matrixMulVec _ ih.2
      rw [Nat.sub_sub] at hD
      have heq : inlGtInr matrixMulVec g (w1Impl * E) (j + 1 + 1) - w1Impl * inlGtInr matrixMulVec g E (j + 1 + 1) =
          g * matrixMulVec (inlGtInr matrixMulVec g (w1Impl * E) (j + 1) - w1Impl * inlGtInr matrixMulVec g E (j + 1)) +
            g * (inlGtInr matrixMulVec g E (j + 1) * matrixMulVec w1Impl) -
            ((2 * j + 1 : ℕ) : B) * matrixMulVec g * (inlGtInr matrixMulVec g (w1Impl * E) (j + 1) - w1Impl * inlGtInr matrixMulVec g E (j + 1)) := by
        rw [addIdentity_991 matrixMulVec g (w1Impl * E) j, addIdentity_991 matrixMulVec g E j, map_sub, mulEqAdd_58 matrixMulVec w1Impl]
        ring
      rw [heq]
      refine Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hD)
        (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ ?_)))
        (Ideal.mul_mem_left _ _
          (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow finsuppStrictBound (by omega)) ih.2))
      rw [hw1]
      exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton.mpr (pow_dvd_pow finsuppStrictBound (by omega))))
  exact (key j).1

theorem icoEqAlgebraMap_2 (p : ℕ) [CharP K p] (g finsuppStrictBound v E : B) (hw0 : matrixMulVec finsuppStrictBound = g)
    (hvImpl : v = -finsuppStrictBound) (n : ℕ) (hn : n + 2 ≤ p) :
    g ^ (2 * p) * (finsuppStrictBound * E) + ∑ j ∈ Finset.Ico 1 (n + 2),
        v ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) * inlGtInr matrixMulVec g (finsuppStrictBound * E) j =
      v ^ (n + 1) * finsuppStrictBound * algebraMap K B (((n + 1).factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * (n + 1)) *
        inlGtInr matrixMulVec g E (n + 1) := by
  induction n with
  | zero =>
    simp only [zero_add]
    rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton, mulEqAdd_129 matrixMulVec g finsuppStrictBound E hw0]
    have hA : algebraMap K B (((Nat.factorial 1 : ℕ) : K)⁻¹) = 1 := by simp
    have hg : g ^ (2 * p) = g ^ (2 * p + 1 - 2 * 1) * g := by
      rw [← pow_succ]
      congr 1
      omega
    linear_combination (finsuppStrictBound * E) * hg + (v * g ^ (2 * p + 1 - 2 * 1) * g * E) * hA +
      (g ^ (2 * p + 1 - 2 * 1) * g * E) * hvImpl
  | succ n ih =>
    rw [show n + 1 + 2 = n + 2 + 1 by omega, Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 2), ← add_assoc,
      ih (by omega), show n + 1 + 1 = n + 2 from rfl, addIdentity_664 matrixMulVec g finsuppStrictBound E hw0 n]
    have hn2 : ((n + 2 : ℕ) : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      intro hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hfac : (n + 2).factorial = (n + 2) * (n + 1).factorial := Nat.factorial_succ (n + 1)
    have ha : algebraMap K B (((n + 2).factorial : K)⁻¹) * ((n + 2 : ℕ) : B) =
        algebraMap K B (((n + 1).factorial : K)⁻¹) := by
      rw [← map_natCast (algebraMap K B) (n + 2), ← map_mul]
      congr 1
      rw [hfac, Nat.cast_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ hn2, one_mul]
    have hg1 : g ^ (2 * p + 1 - 2 * (n + 1)) = g ^ (2 * p + 1 - 2 * (n + 2)) * (g * g) := by
      rw [← sq, ← pow_add]
      congr 1
      omega
    linear_combination (v ^ (n + 2) * g ^ (2 * p + 1 - 2 * (n + 2)) * (g * g) * inlGtInr matrixMulVec g E (n + 1)) * ha -
      (v ^ (n + 1) * v * algebraMap K B (((n + 1).factorial : K)⁻¹) * inlGtInr matrixMulVec g E (n + 1)) * hg1 +
      (v ^ (n + 1) * algebraMap K B (((n + 1).factorial : K)⁻¹) * inlGtInr matrixMulVec g E (n + 1) *
        g ^ (2 * p + 1 - 2 * (n + 1))) * hvImpl

theorem projMemIdeal (p : ℕ) [hp : Fact p.Prime] [CharP K p] (g finsuppStrictBound E : B) (hw0 : matrixMulVec finsuppStrictBound = g) :
    proj p matrixMulVec g finsuppStrictBound (finsuppStrictBound * E) ∈ Ideal.span {finsuppStrictBound ^ p} := by
  have h2 := hp.out.two_le
  have key := icoEqAlgebraMap_2 matrixMulVec p g finsuppStrictBound (-finsuppStrictBound) E hw0 rfl (p - 2) (by omega)
  rw [show p - 2 + 2 = p by omega] at key
  rw [proj, key, neg_pow]
  refine Ideal.mem_span_singleton.mpr ⟨(-1) ^ (p - 2 + 1) * algebraMap K B (((p - 2 + 1).factorial : K)⁻¹) *
    g ^ (2 * p + 1 - 2 * (p - 2 + 1)) * inlGtInr matrixMulVec g E (p - 2 + 1), ?_⟩
  have hw : finsuppStrictBound ^ p = finsuppStrictBound ^ (p - 2 + 1) * finsuppStrictBound := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hw]
  ring

theorem projMemIdeal_2 (p : ℕ) (g finsuppStrictBound w1Impl E : B) (hw1 : matrixMulVec w1Impl = -(finsuppStrictBound ^ (p - 1) * g)) :
    proj p matrixMulVec g finsuppStrictBound (w1Impl * E) ∈ Ideal.span {finsuppStrictBound ^ p, w1Impl} := by
  have h1 : w1Impl ∈ Ideal.span ({finsuppStrictBound ^ p, w1Impl} : Set B) := Ideal.subset_span (by simp)
  have h0 : finsuppStrictBound ^ p ∈ Ideal.span ({finsuppStrictBound ^ p, w1Impl} : Set B) := Ideal.subset_span (by simp)
  rw [proj]
  refine Ideal.add_mem _ ?_ (Ideal.sum_mem _ fun j hj => ?_)
  · rw [mul_comm w1Impl E, ← mul_assoc]
    exact Ideal.mul_mem_left _ _ h1
  · have hjpImpl : j ≤ p := (Finset.mem_Ico.mp hj).2.le
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp (mulMemIdeal_10 matrixMulVec p g finsuppStrictBound w1Impl E hw1 j)
    have hX : inlGtInr matrixMulVec g (w1Impl * E) j = inlGtInr matrixMulVec g E j * w1Impl + z * finsuppStrictBound ^ (p - j) := by
      rw [hz]
      ring
    have hpowImpl : finsuppStrictBound ^ p = finsuppStrictBound ^ j * finsuppStrictBound ^ (p - j) := by rw [← pow_add, Nat.add_sub_cancel' hjpImpl]
    rw [hX, neg_pow]
    have hsplit : (-1) ^ j * finsuppStrictBound ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) *
        (inlGtInr matrixMulVec g E j * w1Impl + z * finsuppStrictBound ^ (p - j)) =
        ((-1) ^ j * finsuppStrictBound ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) * inlGtInr matrixMulVec g E j) * w1Impl +
        ((-1) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) * z) * finsuppStrictBound ^ p := by
      rw [hpowImpl]
      ring
    rw [hsplit]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h0)

end PrimeCharPCondition_133

theorem unfoldProjIdentity : PrimeCharPCondition_133 := by
  unfold PrimeCharPCondition_133
  intro p _ K _ _ B _ _ _ matrixMulVec g finsuppStrictBound w1Impl _ hw0 hw1
  refine ⟨fun c u hc => PrimeCharPCondition_133.projIdentity_17 matrixMulVec p g finsuppStrictBound hc u, fun u v => PrimeCharPCondition_133.projIdentity_19 matrixMulVec p g finsuppStrictBound u v,
    fun u => PrimeCharPCondition_133.projMemIdeal_3 matrixMulVec p g finsuppStrictBound u, fun E => ⟨?_, PrimeCharPCondition_133.projMemIdeal_2 matrixMulVec p g finsuppStrictBound w1Impl E hw1⟩⟩
  exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
    (PrimeCharPCondition_133.projMemIdeal matrixMulVec p g finsuppStrictBound E hw0)

end Arithmetic.D
