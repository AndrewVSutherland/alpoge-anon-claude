import P.ShafarevichVarieties.HarmonicForms.ContDiffAtPull

noncomputable section

open Polynomial Complex

namespace ProjectiveVarieties.Hodge.AddValuationCondition

section alg
variable {A : Type} [Ring A] [Algebra ℂ A]

theorem aevalIdentity_291 {T T' X : A} (h : T' * X = X * T) (p : ℂ[X]) : aeval T' p * X = X * aeval T p := by
  induction p using Polynomial.induction_on with
  | C a => simp only [aeval_C]; exact Algebra.commutes a X
  | add p q hp hq => simp only [map_add, add_mul, mul_add, hp, hq]
  | monomial m a hm =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval T), aeval_X, aeval_X, mul_assoc, h, ← mul_assoc, hm, mul_assoc]

theorem mulMemOfReal {x y : A} (h : x + x = y + y) : x = y := by
  have h2 : (2 : ℂ) • x = (2 : ℂ) • y := by rw [two_smul, two_smul, h]
  have := congrArg (fun z => (2 : ℂ)⁻¹ • z) h2
  simpa only [inv_smul_smul₀ (two_ne_zero : (2 : ℂ) ≠ 0)] using this

theorem unfoldLagrange {m : ℕ} {T t : A} (hT : AevalLagrangeCondition m T) (ht : t * t = 1) (hc : Commute T t) : AevalLagrangeCondition (m + 1) (T + t) := by
  unfold AevalLagrangeCondition at hT ⊢
  have e1 : (Lagrange.nodal (Finset.range (m + 1 + 1)) (existsIdealMvPolynomial (m + 1))).comp (X + 1) =
      Lagrange.nodal (Finset.range (m + 1)) (existsIdealMvPolynomial m) * (X - C (existsIdealMvPolynomial m (m + 1))) := by
    rw [Lagrange.nodal_eq, Lagrange.nodal_eq, ← Finset.prod_range_succ (fun i => X - C (existsIdealMvPolynomial m i)), Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun j _ => ?_
    have : existsIdealMvPolynomial (m + 1) j = existsIdealMvPolynomial m j + 1 := by simp only [existsIdealMvPolynomial]; push_cast; ring
    rw [this, sub_comp, X_comp, C_comp, map_add, map_one]
    ring
  have e2 : (Lagrange.nodal (Finset.range (m + 1 + 1)) (existsIdealMvPolynomial (m + 1))).comp (X - 1) =
      Lagrange.nodal (Finset.range (m + 1)) (existsIdealMvPolynomial m) * (X - C (existsIdealMvPolynomial (m + 1) 0)).comp (X - 1) := by
    rw [Lagrange.nodal_eq, Lagrange.nodal_eq, Finset.prod_range_succ', mul_comp, Polynomial.prod_comp]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have : existsIdealMvPolynomial (m + 1) (j + 1) = existsIdealMvPolynomial m j - 1 := by simp only [existsIdealMvPolynomial]; push_cast; ring
    rw [this, sub_comp, X_comp, C_comp, map_sub, map_one]
    ring
  have f1 := congrArg (aeval T) e1
  have f2 := congrArg (aeval T) e2
  rw [aeval_comp, map_mul, hT, zero_mul] at f1 f2
  simp only [map_add, map_sub, aeval_X, map_one] at f1 f2
  have g1 : (T + t) * (1 + t) = (1 + t) * (T + 1) := by
    linear_combination (norm := noncomm_ring) ht + hc.eq
  have g2 : (T + t) * (1 - t) = (1 - t) * (T - 1) := by
    linear_combination (norm := noncomm_ring) - ht - hc.eq
  have k1Impl := aevalIdentity_291 g1 (Lagrange.nodal (Finset.range (m + 1 + 1)) (existsIdealMvPolynomial (m + 1)))
  have k2Impl := aevalIdentity_291 g2 (Lagrange.nodal (Finset.range (m + 1 + 1)) (existsIdealMvPolynomial (m + 1)))
  rw [f1, mul_zero] at k1Impl
  rw [f2, mul_zero] at k2Impl
  apply mulMemOfReal
  linear_combination (norm := noncomm_ring) k1Impl + k2Impl

theorem cardMembership_14 {ι : Type} (t : ι → A) (ht : ∀ j, t j * t j = 1) (hc : ∀ j k, j ≠ k → Commute (t j) (t k)) (s : Finset ι) :
    AevalLagrangeCondition s.card (∑ j ∈ s, t j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AevalLagrangeCondition, Lagrange.nodal_eq, existsIdealMvPolynomial]
  | insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Finset.sum_insert hi, add_comm (t i)]
    exact unfoldLagrange ih (ht i) (Commute.sum_left _ _ _ fun j hj => hc j i fun e => hi (e ▸ hj))

theorem mulEqSub_6 (p q y : A) (α β : ℂ) (h1 : y * p + p * y = α • 1) (h2 : y * q + q * y = β • 1) :
    (p * q - 1) * y - y * (p * q - 1) = β • p - α • q := by
  have e1 : (y * p + p * y) * q = α • q := by rw [h1, smul_mul_assoc, one_mul]
  have e2 : p * (y * q + q * y) = β • p := by rw [h2, mul_smul_comm, mul_one]
  rw [← e1, ← e2]
  noncomm_ring

theorem addEqZero_16 {x₁ x₂ y₁ y₂ : A} (h11Impl : x₁ * y₁ + y₁ * x₁ = 0) (h12 : x₁ * y₂ + y₂ * x₁ = 0) (h21 : x₂ * y₁ + y₁ * x₂ = 0)
    (memComplSingletonIff_2 : x₂ * y₂ + y₂ * x₂ = 0) (r s s' : ℂ) :
    (r • (x₁ + s • x₂)) * (r • (y₁ + s' • y₂)) + (r • (y₁ + s' • y₂)) * (r • (x₁ + s • x₂)) = 0 := by
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul]
  linear_combination (norm := module) (r * r) • h11Impl + (r * r * s') • h12 + (r * r * s) • h21 + (r * r * s * s') • memComplSingletonIff_2

def matrixIdentity_10 {n : ℕ} (j k : Fin n) : ℂ := if j = k then 1 else 0

theorem matrixIdentityIdentity_29 {n : ℕ} (j k : Fin n) : matrixIdentity_10 j k = matrixIdentity_10 k j := by simp only [matrixIdentity_10, eq_comm]

structure TwoNegPosLieSubalgebraData {n : ℕ} (a b a' b' : Fin n → A) : Prop where
  aaImpl : ∀ j k, a j * a k + a k * a j = 0
  differentiableOnIdentity : ∀ j k, a j * b k + b k * a j = 0
  bbImpl : ∀ j k, b j * b k + b k * b j = 0
  hAddEqZero_9 : ∀ j k, a' j * a' k + a' k * a' j = 0
  hAddEqZero_6 : ∀ j k, a' j * b' k + b' k * a' j = 0
  hAddEqZero_4 : ∀ j k, b' j * b' k + b' k * b' j = 0
  aa' : ∀ j k, a j * a' k + a' k * a j = matrixIdentity_10 j k • 1
  mulEqZero_6 : ∀ j k, a j * b' k + b' k * a j = 0
  hAddEqZero_2 : ∀ j k, b j * a' k + a' k * b j = 0
  hAddEqMatrixIdentity : ∀ j k, b j * b' k + b' k * b j = matrixIdentity_10 j k • 1

variable {n : ℕ} {a b a' b' : Fin n → A}

theorem TwoNegPosLieSubalgebraData.oneBound_62 (h : TwoNegPosLieSubalgebraData a b a' b') (s : ℂ) (j k : Fin n) :
    (a j + s • b' j) * (a k - b' k) + (a k - b' k) * (a j + s • b' j) = (0 : ℂ) • 1 := by
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
  linear_combination (norm := module) h.aaImpl j k - h.mulEqZero_6 j k + s • h.mulEqZero_6 k j - s • h.hAddEqZero_4 j k

theorem TwoNegPosLieSubalgebraData.x2Impl (h : TwoNegPosLieSubalgebraData a b a' b') (s : ℂ) (j k : Fin n) :
    (a j + s • b' j) * (a' k - b k) + (a' k - b k) * (a j + s • b' j) = ((1 - s) * matrixIdentity_10 j k) • 1 := by
  have e := h.hAddEqMatrixIdentity k j
  rw [matrixIdentityIdentity_29] at e
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
  linear_combination (norm := module) h.aa' j k - h.differentiableOnIdentity j k + s • h.hAddEqZero_6 k j - s • e

theorem TwoNegPosLieSubalgebraData.y1Impl (h : TwoNegPosLieSubalgebraData a b a' b') (s : ℂ) (j k : Fin n) :
    (a' j + s • b j) * (a k - b' k) + (a k - b' k) * (a' j + s • b j) = ((1 - s) * matrixIdentity_10 j k) • 1 := by
  have e := h.aa' k j
  rw [matrixIdentityIdentity_29] at e
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
  linear_combination (norm := module) e - h.hAddEqZero_6 j k + s • h.differentiableOnIdentity k j - s • h.hAddEqMatrixIdentity j k

theorem TwoNegPosLieSubalgebraData.addIdentity_270 (h : TwoNegPosLieSubalgebraData a b a' b') (s : ℂ) (j k : Fin n) :
    (a' j + s • b j) * (a' k - b k) + (a' k - b k) * (a' j + s • b j) = (0 : ℂ) • 1 := by
  simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
  linear_combination (norm := module) h.hAddEqZero_9 j k - h.hAddEqZero_2 k j + s • h.hAddEqZero_2 j k - s • h.bbImpl j k

def sumIffAeval (a b a' b' : Fin n → A) (k : Fin n) : A := (a k - b' k) * (a' k - b k) - 1

theorem TwoNegPosLieSubalgebraData.matrixAddBoundGt (h : TwoNegPosLieSubalgebraData a b a' b') (s : ℂ) (j k : Fin n) :
    sumIffAeval a b a' b' k * (a j + s • b' j) - (a j + s • b' j) * sumIffAeval a b a' b' k = ((1 - s) * matrixIdentity_10 j k) • (a k - b' k) := by
  rw [sumIffAeval, mulEqSub_6 _ _ _ _ _ (h.oneBound_62 s j k) (h.x2Impl s j k), zero_smul, sub_zero]

theorem TwoNegPosLieSubalgebraData.idealSpan_4 (h : TwoNegPosLieSubalgebraData a b a' b') (s : ℂ) (j k : Fin n) :
    sumIffAeval a b a' b' k * (a' j + s • b j) - (a' j + s • b j) * sumIffAeval a b a' b' k = -(((1 - s) * matrixIdentity_10 j k) • (a' k - b k)) := by
  rw [sumIffAeval, mulEqSub_6 _ _ _ _ _ (h.y1Impl s j k) (h.addIdentity_270 s j k), zero_smul, zero_sub]

theorem TwoNegPosLieSubalgebraData.sumEqSub (h : TwoNegPosLieSubalgebraData a b a' b') (s : ℂ) (j : Fin n) :
    (∑ k, sumIffAeval a b a' b' k) * (a j + s • b' j) - (a j + s • b' j) * ∑ k, sumIffAeval a b a' b' k = (1 - s) • (a j - b' j) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ => h.matrixAddBoundGt s j k]
  simp [matrixIdentity_10]

theorem TwoNegPosLieSubalgebraData.PrimrecPrimrecRelCondition (h : TwoNegPosLieSubalgebraData a b a' b') (s : ℂ) (j : Fin n) :
    (∑ k, sumIffAeval a b a' b' k) * (a' j + s • b j) - (a' j + s • b j) * ∑ k, sumIffAeval a b a' b' k = -((1 - s) • (a' j - b j)) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ => h.idealSpan_4 s j k]
  simp [matrixIdentity_10]

theorem TwoNegPosLieSubalgebraData.grImpl (h : TwoNegPosLieSubalgebraData a b a' b') : AevalLagrangeCondition n (∑ k, sumIffAeval a b a' b' k) := by
  have := cardMembership_14 (sumIffAeval a b a' b') (fun j => ?_) (fun j k hjk => ?_) Finset.univ
  · simpa only [Finset.card_univ, Fintype.card_fin] using this
  · have e1 := h.oneBound_62 (-1) j j
    have e2 := h.x2Impl (-1) j j
    have e3Impl : ((1 - -1) * matrixIdentity_10 j j : ℂ) • (1 : A) = 1 + 1 := by
      rw [matrixIdentity_10, if_pos rfl, mul_one, sub_neg_eq_add, add_smul, one_smul]
    rw [neg_smul, one_smul, ← sub_eq_add_neg] at e1 e2
    rw [e3Impl] at e2
    rw [zero_smul] at e1
    have e4 : (a j - b' j) * (a j - b' j) = 0 := mulMemOfReal (by rw [e1, add_zero])
    unfold sumIffAeval
    generalize a j - b' j = p at *
    generalize a' j - b j = q at *
    linear_combination (norm := noncomm_ring) p * e2 * q - e4 * q * q
  · have e1 := h.matrixAddBoundGt (-1) k j
    have e2 := h.idealSpan_4 (-1) k j
    rw [neg_smul, one_smul, ← sub_eq_add_neg, matrixIdentity_10, if_neg hjk.symm, mul_zero, zero_smul] at e1 e2
    rw [neg_zero] at e2
    have c1 : Commute (sumIffAeval a b a' b' j) (a k - b' k) := sub_eq_zero.1 e1
    have c2 : Commute (sumIffAeval a b a' b' j) (a' k - b k) := sub_eq_zero.1 e2
    exact (c1.mul_right c2).sub_right (Commute.one_right _)

theorem TwoNegPosLieSubalgebraData.mulEqSubmonoid (hP : ProjectiveVarietiesCondition_7) (h : TwoNegPosLieSubalgebraData a b a' b') (j : Fin n) (σ : A) (hσ : σ = mvPolynomialPolynomial_3 n (∑ k, sumIffAeval a b a' b' k)) :
    σ * a j = b' j * σ ∧ σ * b' j = a j * σ ∧ σ * a' j = b j * σ ∧ σ * b j = a' j * σ := by
  obtain ⟨p1, -, p3Impl, -⟩ := hP A n (∑ k, sumIffAeval a b a' b' k)
  obtain ⟨-, -, -, -, -, -, q1Impl, q2Impl, -⟩ := p3Impl h.grImpl
  have e1 := h.sumEqSub 1 j
  have e2 := h.PrimrecPrimrecRelCondition 1 j
  have e3Impl := h.sumEqSub (-1) j
  have e4 := h.PrimrecPrimrecRelCondition (-1) j
  rw [one_smul, sub_self, zero_smul] at e1 e2
  rw [neg_zero] at e2
  rw [neg_smul, one_smul, ← sub_eq_add_neg, sub_neg_eq_add, one_add_one_eq_two] at e3Impl e4
  rw [← neg_smul] at e4
  have f1 := (p1 _ _ (sub_eq_zero.1 e1)).2
  have f2 := (p1 _ _ (sub_eq_zero.1 e2)).2
  have f3Impl := (q2Impl _ e3Impl).2.2
  have f4 := (q1Impl _ e4).2.2
  rw [← hσ] at f1 f2 f3Impl f4
  refine ⟨mulMemOfReal ?_, mulMemOfReal ?_, mulMemOfReal ?_, mulMemOfReal ?_⟩
  · linear_combination (norm := noncomm_ring) f1 + f3Impl
  · linear_combination (norm := noncomm_ring) f1 - f3Impl
  · linear_combination (norm := noncomm_ring) f2 + f4
  · linear_combination (norm := noncomm_ring) f2 - f4

theorem addIdentity_457 (hP : ProjectiveVarietiesCondition_7) {L Λ h N : A} (hs : SubmoduleNilIsNilpotentPeriodData L Λ h) (c1 : Commute N L) (c2 : Commute N Λ)
    (hg : AevalLagrangeCondition n (N + I • (L - Λ))) : mvPolynomialPolynomial_3 n (N + I • (L - Λ)) * Λ = -(L * mvPolynomialPolynomial_3 n (N + I • (L - Λ))) := by
  obtain ⟨p1, -, p3Impl, -⟩ := hP A n (N + I • (L - Λ))
  obtain ⟨-, -, -, -, -, -, q1Impl, q2Impl, -⟩ := p3Impl hg
  have c3Impl : Commute N h := hs.hMulEqH ▸ (c1.mul_right c2).sub_right (c2.mul_right c1)
  have r1 := hs.hMulEqH
  have r2 : h * L - L * h = (2 : ℂ) • L := hs.hL
  have addBound : h * Λ - Λ * h = (-2 : ℂ) • Λ := hs.hΛ
  have hI : (I * I) • (L + Λ) = -(L + Λ) := by rw [I_mul_I, neg_smul, one_smul]
  have e0 : (N + I • (L - Λ)) * (L - Λ) = (L - Λ) * (N + I • (L - Λ)) :=
    ((c1.sub_right c2).add_left ((Commute.refl _).smul_left I)).eq
  have e1 : submoduleInProof_3 (N + I • (L - Λ)) (L + Λ + I • h) 2 := by
    unfold submoduleInProof_3
    simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
    linear_combination (norm := module) c1.eq + c2.eq + I • c3Impl.eq + (2 * I) • r1 - (I * I) • r2 + (I * I) • addBound - (2 : ℂ) • hI
  have e2 : submoduleInProof_3 (N + I • (L - Λ)) (L + Λ - I • h) (-2) := by
    unfold submoduleInProof_3
    simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul]
    linear_combination (norm := module) c1.eq + c2.eq - I • c3Impl.eq + (2 * I) • r1 + (I * I) • r2 - (I * I) • addBound + (2 : ℂ) • hI
  have pairIdentity := (p1 _ _ e0).2
  have f1 := (q2Impl _ e1).2.2
  have f2 := (q1Impl _ e2).2.2
  generalize mvPolynomialPolynomial_3 n (N + I • (L - Λ)) = σ at *
  generalize I • h = h' at *
  refine mulMemOfReal (mulMemOfReal ?_)
  linear_combination (norm := noncomm_ring) f1 + f2 - pairIdentity - pairIdentity

end alg

theorem valuePos_134 {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [Fintype ι] (x x' : ι → V →L[ℂ] V)
    (H : V → V →L[ℂ] ℂ) (hxx : ∀ i k, x i * x k + x k * x i = 0) (hd : ∀ i, x i * x' i + x' i * x i = 1)
    (ho : ∀ i k, i ≠ k → x i * x' k + x' k * x i = 0)
    (h1 : ∀ i u v, H (x i u) v = H u (x' i v)) (h2 : ∀ i u v, H (x' i u) v = H u (x i v))
    (h0 : ∀ u, u ≠ 0 → (∀ i, x i u = 0) → 0 < (H u u).re) (u : V) (hu : u ≠ 0) : 0 < (H u u).re := by
  classical
  suffices key : ∀ s : Finset ι, ∀ u, u ≠ 0 → (∀ i, i ∉ s → x i u = 0) → 0 < (H u u).re from
    key Finset.univ u hu fun i hi => absurd (Finset.mem_univ i) hi
  have sq : ∀ i v, x i (x i v) = 0 := fun i v => by
    have : x i * x i = 0 := mulMemOfReal (by rw [hxx, add_zero])
    exact congrArg (fun f : V →L[ℂ] V => f v) this
  have dec : ∀ i v, x i (x' i v) + x' i (x i v) = v := fun i v => congrArg (fun f : V →L[ℂ] V => f v) (hd i)
  have k1Impl : ∀ i k v, x k v = 0 → x k (x i v) = 0 := fun i k v hvImpl => by
    have : x k (x i v) + x i (x k v) = 0 := congrArg (fun f : V →L[ℂ] V => f v) (hxx k i)
    rwa [hvImpl, map_zero, add_zero] at this
  have k2Impl : ∀ i k v, k ≠ i → x k v = 0 → x k (x' i v) = 0 := fun i k v hk hvImpl => by
    have : x k (x' i v) + x' i (x k v) = 0 := congrArg (fun f : V →L[ℂ] V => f v) (ho k i hk)
    rwa [hvImpl, map_zero, add_zero] at this
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun u hu h => h0 u hu fun i => h i (Finset.notMem_empty i)
  | insert i s hi ih =>
    intro u hu h
    have ih' : ∀ u, (∀ i, i ∉ s → x i u = 0) → 0 ≤ (H u u).re := fun u h => by
      by_cases e : u = 0
      · rw [e, map_zero, zero_re]
      · exact (ih u e h).le
    have m1 : ∀ k, k ∉ s → x k (x i u) = 0 := fun k hk => by
      by_cases e : k = i
      · rw [e, sq]
      · exact k1Impl _ _ _ (h k (by simp [e, hk]))
    have prodEqMul : ∀ k, k ∉ s → x k (x i (x' i u)) = 0 := fun k hk => by
      by_cases e : k = i
      · rw [e, sq]
      · exact k1Impl _ _ _ (k2Impl _ _ _ e (h k (by simp [e, hk])))
    have e : H u u = H (x i (x' i u)) (x i (x' i u)) + H (x i u) (x i u) := by
      have : x i (x' i (x i (x' i u))) = x i (x' i u) := by
        have := dec i (x i (x' i u))
        rwa [sq, map_zero, add_zero] at this
      rw [h1, h2, this, h1, ← map_add, dec]
    rw [e, add_re]
    by_cases z : x i u = 0
    · have : x i (x' i u) ≠ 0 := by
        have := dec i u
        rw [z, map_zero, add_zero] at this
        rwa [this]
      exact add_pos_of_pos_of_nonneg (ih _ this prodEqMul) (ih' _ m1)
    · exact add_pos_of_nonneg_of_pos (ih' _ prodEqMul) (ih _ z m1)

end ProjectiveVarieties.Hodge.AddValuationCondition
