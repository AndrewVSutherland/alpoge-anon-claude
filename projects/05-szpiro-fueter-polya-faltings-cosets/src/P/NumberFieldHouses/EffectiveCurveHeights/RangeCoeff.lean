import P.NumberFieldHouses.EffectiveCurveHeights.ArithmeticCondition

noncomputable section
namespace Arithmetic.D
open Polynomial

section IntermediateFieldAlgebraicCondition
variable {K : Type} [Field K]

theorem coeffEqDerivative_7 (u : K[X][X]) (n : ℕ) : (natDegreeLeIffCoeffEqZeroCoeffEq u).coeff n = derivative (u.coeff n) := by
  simp only [natDegreeLeIffCoeffEqZeroCoeffEq, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [h, derivative_zero]

theorem valueEqZero_892 : natDegreeLeIffCoeffEqZeroCoeffEq (0 : K[X][X]) = 0 :=
  Polynomial.ext fun n => by rw [coeffEqDerivative_7, coeff_zero, derivative_zero]

theorem addIdentity_352 (a b : K[X][X]) : natDegreeLeIffCoeffEqZeroCoeffEq (a + b) = natDegreeLeIffCoeffEqZeroCoeffEq a + natDegreeLeIffCoeffEqZeroCoeffEq b :=
  Polynomial.ext fun n => by simp only [coeffEqDerivative_7, coeff_add, derivative_add]

theorem mulEqAdd_33 (a b : K[X][X]) : natDegreeLeIffCoeffEqZeroCoeffEq (a * b) = natDegreeLeIffCoeffEqZeroCoeffEq a * b + a * natDegreeLeIffCoeffEqZeroCoeffEq b :=
  Polynomial.ext fun n => by
    simp only [coeffEqDerivative_7, coeff_add, coeff_mul, map_sum, derivative_mul, Finset.sum_add_distrib]

theorem derivativeIdentity_30 (q : K[X]) : natDegreeLeIffCoeffEqZeroCoeffEq (C q) = C (derivative q) :=
  Polynomial.ext fun n => by
    rw [coeffEqDerivative_7, coeff_C, coeff_C]
    split_ifs <;> simp

theorem natDegreeBound_36 (Q : K[X][X]) : (natDegreeLeIffCoeffEqZeroCoeffEq Q).natDegree ≤ Q.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
    rw [coeffEqDerivative_7, coeff_eq_zero_of_natDegree_lt hN, derivative_zero]

variable (G : K[X][X])

theorem addIdentity_1273 (a b : K[X][X]) : submoduleEqZero_4 G (a + b) = submoduleEqZero_4 G a + submoduleEqZero_4 G b := by
  simp only [submoduleEqZero_4, addIdentity_352, derivative_add]; ring

theorem sumIdentity_461 {ι : Type} (s : Finset ι) (f : ι → K[X][X]) :
    submoduleEqZero_4 G (∑ i ∈ s, f i) = ∑ i ∈ s, submoduleEqZero_4 G (f i) :=
  map_sum (AddMonoidHom.mk' (submoduleEqZero_4 G) (addIdentity_1273 G)) f s

theorem mulEqAdd_65 (a b : K[X][X]) : submoduleEqZero_4 G (a * b) = submoduleEqZero_4 G a * b + a * submoduleEqZero_4 G b := by
  simp only [submoduleEqZero_4, mulEqAdd_33, derivative_mul]; ring

theorem derivativeIdentity_50 (q : K[X]) : submoduleEqZero_4 G (C q) = derivative G * C (derivative q) := by
  simp only [submoduleEqZero_4, derivativeIdentity_30, derivative_C]; ring

theorem valueEqZero_1183 : submoduleEqZero_4 G 1 = 0 := by
  simpa using derivativeIdentity_50 G 1

theorem valueEqZero_1334 : submoduleEqZero_4 G G = 0 := by
  simp only [submoduleEqZero_4]; ring

variable {G}

theorem gDvdDerivative_2 {x y : K[X][X]} {a b : ℕ}
    (hx : G ∣ derivative G * submoduleEqZero_4 G x - (a : K[X][X]) * x * submoduleEqZero_4 G (derivative G))
    (hy : G ∣ derivative G * submoduleEqZero_4 G y - (b : K[X][X]) * y * submoduleEqZero_4 G (derivative G)) :
    G ∣ derivative G * submoduleEqZero_4 G (x * y) - ((a + b : ℕ) : K[X][X]) * (x * y) * submoduleEqZero_4 G (derivative G) := by
  have h : derivative G * submoduleEqZero_4 G (x * y) - ((a + b : ℕ) : K[X][X]) * (x * y) * submoduleEqZero_4 G (derivative G) =
      (derivative G * submoduleEqZero_4 G x - (a : K[X][X]) * x * submoduleEqZero_4 G (derivative G)) * y +
        x * (derivative G * submoduleEqZero_4 G y - (b : K[X][X]) * y * submoduleEqZero_4 G (derivative G)) := by
    rw [mulEqAdd_65]; push_cast; ring
  rw [h]
  exact dvd_add (dvd_mul_of_dvd_left hx y) (dvd_mul_of_dvd_right hy x)

theorem gDvdDerivative_3 {x : K[X][X]}
    (hx : G ∣ derivative G * submoduleEqZero_4 G x - ((1 : ℕ) : K[X][X]) * x * submoduleEqZero_4 G (derivative G)) (k : ℕ) :
    G ∣ derivative G * submoduleEqZero_4 G (x ^ k) - (k : K[X][X]) * x ^ k * submoduleEqZero_4 G (derivative G) := by
  induction k with
  | zero => simp [valueEqZero_1183]
  | succ k ih => rw [pow_succ]; exact gDvdDerivative_2 ih hx

end IntermediateFieldAlgebraicCondition

section Homogenize
variable {K : Type} [Field K]

def rangeCoeff_10 (N : ℕ) (u g Q : K[X][X]) : K[X][X] :=
  ∑ i ∈ Finset.range (N + 1), C (Q.coeff i) * (u ^ i * g ^ (N - i))

theorem gDvdRangeCoeff {G u : K[X][X]} (hP : Prime G) (hg : ¬ G ∣ derivative G)
    (hD : G ∣ derivative G * submoduleEqZero_4 G u - u * submoduleEqZero_4 G (derivative G)) (N : ℕ) (Q : K[X][X])
    (hQ : G ∣ rangeCoeff_10 N u (derivative G) Q) :
    G ∣ rangeCoeff_10 N u (derivative G) (natDegreeLeIffCoeffEqZeroCoeffEq Q) := by
  have hu : G ∣ derivative G * submoduleEqZero_4 G u - ((1 : ℕ) : K[X][X]) * u * submoduleEqZero_4 G (derivative G) := by
    simpa using hD
  have hEvalEqZero : G ∣ derivative G * submoduleEqZero_4 G (derivative G) -
      ((1 : ℕ) : K[X][X]) * derivative G * submoduleEqZero_4 G (derivative G) := by simp
  have hy : ∀ i ∈ Finset.range (N + 1), G ∣ derivative G * submoduleEqZero_4 G (u ^ i * derivative G ^ (N - i)) -
      (N : K[X][X]) * (u ^ i * derivative G ^ (N - i)) * submoduleEqZero_4 G (derivative G) := by
    intro i hi
    have h := gDvdDerivative_2 (gDvdDerivative_3 hu i) (gDvdDerivative_3 hEvalEqZero (N - i))
    rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))] at h
  have hδ : G ∣ submoduleEqZero_4 G (rangeCoeff_10 N u (derivative G) Q) := by
    obtain ⟨k, hk⟩ := hQ
    rw [hk, mulEqAdd_65, valueEqZero_1334, zero_mul, zero_add]
    exact dvd_mul_right G _
  have key : derivative G ^ 2 * rangeCoeff_10 N u (derivative G) (natDegreeLeIffCoeffEqZeroCoeffEq Q) =
      derivative G * submoduleEqZero_4 G (rangeCoeff_10 N u (derivative G) Q) -
        (N : K[X][X]) * rangeCoeff_10 N u (derivative G) Q * submoduleEqZero_4 G (derivative G) -
        ∑ i ∈ Finset.range (N + 1), C (Q.coeff i) * (derivative G * submoduleEqZero_4 G (u ^ i * derivative G ^ (N - i)) -
          (N : K[X][X]) * (u ^ i * derivative G ^ (N - i)) * submoduleEqZero_4 G (derivative G)) := by
    simp only [rangeCoeff_10, sumIdentity_461, coeffEqDerivative_7, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulEqAdd_65 G (C (Q.coeff i)), derivativeIdentity_50]
    ring
  have h2 : G ∣ derivative G ^ 2 * rangeCoeff_10 N u (derivative G) (natDegreeLeIffCoeffEqZeroCoeffEq Q) := by
    rw [key]
    refine dvd_sub (dvd_sub (dvd_mul_of_dvd_right hδ _) ?_)
      (Finset.dvd_sum fun i hi => dvd_mul_of_dvd_right (hy i hi) _)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hQ _) _
  rcases hP.dvd_or_dvd h2 with h | h
  · exact absurd (hP.dvd_of_dvd_pow h) hg
  · exact h

theorem powIdentity_256 {L : Type} [Field L] {A B : L} (hB : B ≠ 0) {i n : ℕ} (h : i ≤ n) :
    (A / B) ^ i * B ^ n = A ^ i * B ^ (n - i) := by
  have hn : B ^ n = B ^ i * B ^ (n - i) := by rw [← pow_add, Nat.add_sub_cancel' h]
  rw [hn, ← mul_assoc, ← mul_pow, div_mul_cancel₀ A hB]

theorem rangeCoeffEqEval_3 {L : Type} [Field L] (φ : K[X][X] →+* L) (u g Q : K[X][X]) (hg : φ g ≠ 0)
    (N : ℕ) (hN : Q.natDegree ≤ N) :
    φ (rangeCoeff_10 N u g Q) = φ g ^ N * Q.eval₂ (φ.comp C) (φ u / φ g) := by
  rw [rangeCoeff_10, map_sum, eval₂_eq_sum_range' (φ.comp C) (Nat.lt_succ_of_le hN), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [RingHom.comp_apply, map_mul, map_pow]
  rw [← powIdentity_256 (A := φ u) hg (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  ring

theorem evalEqZero_130 {L : Type} [Field L] (φ : K[X][X] →+* L) {G u : K[X][X]}
    (hφ : ∀ x, φ x = 0 ↔ G ∣ x) (hP : Prime G) (hg : ¬ G ∣ derivative G)
    (hD : G ∣ derivative G * submoduleEqZero_4 G u - u * submoduleEqZero_4 G (derivative G)) (Q : K[X][X])
    (hQ : Q.eval₂ (φ.comp C) (φ u / φ (derivative G)) = 0) :
    (natDegreeLeIffCoeffEqZeroCoeffEq Q).eval₂ (φ.comp C) (φ u / φ (derivative G)) = 0 := by
  have hg0 : φ (derivative G) ≠ 0 := fun h => hg ((hφ _).mp h)
  have h1 : G ∣ rangeCoeff_10 Q.natDegree u (derivative G) Q := by
    rw [← hφ, rangeCoeffEqEval_3 φ u _ Q hg0 _ le_rfl, hQ, mul_zero]
  have h2 := (hφ _).mpr (gDvdRangeCoeff hP hg hD _ Q h1)
  rw [rangeCoeffEqEval_3 φ u _ (natDegreeLeIffCoeffEqZeroCoeffEq Q) hg0 _ (natDegreeBound_36 Q)] at h2
  exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hg0)

end Homogenize

section Kernel

theorem gDvdDerivative {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {L : Type} [Field L]
    (φ : K[X][X] →+* L) {G u : K[X][X]} (hφ : ∀ x, φ x = 0 ↔ G ∣ x) (hP : Prime G)
    (hg : ¬ G ∣ derivative G) (hC : ∀ q : K[X], G ∣ C q → q = 0)
    (hD : G ∣ derivative G * submoduleEqZero_4 G u - u * submoduleEqZero_4 G (derivative G))
    (hex : ∃ Q : K[X][X], Q ≠ 0 ∧ Q.eval₂ (φ.comp C) (φ u / φ (derivative G)) = 0) :
    ∃ c : K, G ∣ u - C (C c) * derivative G := by
  classical
  set e := φ u / φ (derivative G) with he
  have hg0 : φ (derivative G) ≠ 0 := fun h => hg ((hφ _).mp h)
  have hS : ∃ m, ∃ Q : K[X][X], Q ≠ 0 ∧ Q.natDegree = m ∧ Q.eval₂ (φ.comp C) e = 0 := by
    obtain ⟨Q, hQ, hvImpl⟩ := hex
    exact ⟨_, Q, hQ, rfl, hvImpl⟩
  have hminImpl : ∀ Q : K[X][X], Q ≠ 0 → Q.eval₂ (φ.comp C) e = 0 → Nat.find hS ≤ Q.natDegree :=
    fun Q hQ hvImpl => Nat.find_min' hS ⟨Q, hQ, rfl, hvImpl⟩
  have hT : ∃ k, ∃ Q : K[X][X], Q ≠ 0 ∧ Q.natDegree = Nat.find hS ∧ Q.eval₂ (φ.comp C) e = 0 ∧
      Q.leadingCoeff.natDegree = k := by
    obtain ⟨Q, hQ, hd, hvImpl⟩ := Nat.find_spec hS
    exact ⟨_, Q, hQ, hd, hvImpl, rfl⟩
  obtain ⟨Q, hQ, hd, hvImpl, hk⟩ := Nat.find_spec hT
  have hEvalIdentity_42 : ∀ Q' : K[X][X], Q' ≠ 0 → Q'.natDegree = Nat.find hS → Q'.eval₂ (φ.comp C) e = 0 →
      Nat.find hT ≤ Q'.leadingCoeff.natDegree :=
    fun Q' h1 h2 h3 => Nat.find_min' hT ⟨Q', h1, h2, h3, rfl⟩
  have hdT : natDegreeLeIffCoeffEqZeroCoeffEq Q = 0 := by
    by_contra h
    have hv' := evalEqZero_130 φ hφ hP hg hD Q hvImpl
    have hd' : (natDegreeLeIffCoeffEqZeroCoeffEq Q).natDegree = Nat.find hS :=
      le_antisymm ((natDegreeBound_36 Q).trans hd.le) (hminImpl _ h hv')
    have hlc : (natDegreeLeIffCoeffEqZeroCoeffEq Q).leadingCoeff = derivative Q.leadingCoeff := by
      rw [leadingCoeff, leadingCoeff, hd', hd, coeffEqDerivative_7]
    have hNeInProof : derivative Q.leadingCoeff ≠ 0 := hlc ▸ leadingCoeff_ne_zero.mpr h
    have h0 : Q.leadingCoeff.natDegree ≠ 0 := fun h0 =>
      hNeInProof (by rw [eq_C_of_natDegree_eq_zero h0, derivative_C])
    have h3 := natDegree_derivative_lt h0
    have h4 := hEvalIdentity_42 _ h hd' hv'
    rw [hlc] at h4
    omega
  have hconst : ∀ i, Q.coeff i = C ((Q.coeff i).coeff 0) := fun i => by
    have h : derivative (Q.coeff i) = 0 := by rw [← coeffEqDerivative_7, hdT, coeff_zero]
    exact eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp h)
  obtain ⟨P0, hQP⟩ : ∃ P0 : K[X], Q = P0.map C :=
    ⟨Q.map constantCoeff, Polynomial.ext fun i => by
      rw [coeff_map, coeff_map, constantCoeff_apply, ← hconst]⟩
  have hP0 : P0 ≠ 0 := by
    rintro rfl
    exact hQ (by rw [hQP, Polynomial.map_zero])
  have hdegImpl : P0.natDegree = Nat.find hS := by
    rw [← hd, hQP, natDegree_map_eq_of_injective C_injective]
  have hv0Impl : P0.eval₂ ((φ.comp C).comp C) e = 0 := by
    rw [← eval₂_map, ← hQP]
    exact hvImpl
  have hpos : 0 < Nat.find hS := by
    by_contra h0
    have h00Impl : Q.natDegree = 0 := by omega
    have hc := hvImpl
    rw [eq_C_of_natDegree_eq_zero h00Impl, eval₂_C] at hc
    exact hQ (by rw [eq_C_of_natDegree_eq_zero h00Impl, hC _ ((hφ _).mp hc), map_zero])
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P0 (natDegree_pos_iff_degree_pos.mp (by omega)).ne'
  have hfac : (X - C r) * (P0 /ₘ (X - C r)) = P0 := mul_divByMonic_eq_iff_isRoot.mpr hr
  set colIdentityMemValuationSubring := P0 /ₘ (X - C r)
  rw [← hfac, eval₂_mul, eval₂_sub, eval₂_X, eval₂_C] at hv0Impl
  rcases mul_eq_zero.mp hv0Impl with h | h
  · refine ⟨r, (hφ _).mp ?_⟩
    have heImpl : e = φ (C (C r)) := sub_eq_zero.mp h
    rw [he, div_eq_iff hg0] at heImpl
    rw [map_sub, map_mul, sub_eq_zero]
    exact heImpl
  · exfalso
    have hP1 : colIdentityMemValuationSubring ≠ 0 := fun h1 => hP0 (by rw [← hfac, h1, mul_zero])
    have hQ1Impl : colIdentityMemValuationSubring.map C ≠ 0 := fun h1 =>
      hP1 (Polynomial.map_injective _ C_injective (by rw [h1, Polynomial.map_zero]))
    have hv1 : (colIdentityMemValuationSubring.map C).eval₂ (φ.comp C) e = 0 := by
      rw [eval₂_map]
      exact h
    have h5 := hminImpl _ hQ1Impl hv1
    rw [natDegree_map_eq_of_injective C_injective] at h5
    have h6Impl : P0.natDegree = colIdentityMemValuationSubring.natDegree + 1 := by
      rw [← hfac, natDegree_mul (X_sub_C_ne_zero r) hP1, natDegree_X_sub_C]
      omega
    omega

theorem qNeEval {K : Type} [Field K] {G : K[X][X]} (hmonImpl : G.Monic) {L : Type} [Field L]
    (α : AdjoinRoot G →+* L) (a b : K[X][X]) (hb : α (AdjoinRoot.mk G b) ≠ 0) :
    ∃ Q : K[X][X], Q ≠ 0 ∧ Q.eval₂ ((α.comp (AdjoinRoot.mk G)).comp C)
      ((α.comp (AdjoinRoot.mk G)) a / (α.comp (AdjoinRoot.mk G)) b) = 0 := by
  classical
  let pb := AdjoinRoot.powerBasis' hmonImpl
  have : Module.Finite K[X] (AdjoinRoot G) := pb.finite
  let v : Fin (pb.dim + 1) → AdjoinRoot G := fun i => AdjoinRoot.mk G (a ^ (i : ℕ) * b ^ (pb.dim - i))
  have hLinearIndependentIdentity : ¬ LinearIndependent K[X] v := fun h => by
    have h1 := h.fintype_card_le_finrank
    rw [Fintype.card_fin, pb.finrank] at h1
    omega
  obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hLinearIndependentIdentity
  refine ⟨∑ i : Fin (pb.dim + 1), monomial (i : ℕ) (c i), fun h => hi₀ ?_, ?_⟩
  · have h1 := congrArg (fun p : K[X][X] => p.coeff (i₀ : ℕ)) h
    simpa [finsetSum_coeff, coeff_monomial, Fin.val_inj] using h1
  · rw [eval₂_finsetSum]
    simp only [eval₂_monomial, RingHom.comp_apply]
    have htermImpl : ∀ i : Fin (pb.dim + 1), α (c i • v i) =
        α (AdjoinRoot.mk G (C (c i))) * (α (AdjoinRoot.mk G a) ^ (i : ℕ) *
          α (AdjoinRoot.mk G b) ^ (pb.dim - i)) := fun i => by
      simp only [v, Algebra.smul_def, AdjoinRoot.algebraMap_eq, map_mul, map_pow, AdjoinRoot.mk_C]
    have hsum := congrArg α hc
    rw [map_sum, map_zero] at hsum
    simp only [htermImpl] at hsum
    refine (mul_eq_zero.mp ?_).resolve_right (pow_ne_zero pb.dim hb)
    rw [Finset.sum_mul, ← hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, powIdentity_256 hb (Nat.lt_succ_iff.mp i.is_lt)]

theorem primePrime : IsAlgClosedCharZeroCondition_12 := by
  intro K _ _ _ G u hmonImpl hirr hD
  have hP : Prime G := hirr.prime
  have hdegImpl : G.natDegree ≠ 0 := fun h =>
    hirr.not_isUnit (by
      rw [eq_C_of_natDegree_eq_zero h, ← h, Polynomial.Monic.coeff_natDegree hmonImpl, C_1]
      exact isUnit_one)
  have hg : ¬ G ∣ derivative G := fun h => by
    have hNeInProof : derivative G ≠ 0 := fun h0 => hdegImpl (derivative_eq_zero.mp h0)
    have h1 := natDegree_le_of_dvd h hNeInProof
    have h2 := natDegree_derivative_lt hdegImpl
    omega
  have hC : ∀ q : K[X], G ∣ C q → q = 0 := fun q h => by
    by_contra hq
    have h1 := natDegree_le_of_dvd h (C_ne_zero.mpr hq)
    rw [natDegree_C] at h1
    omega
  have : IsDomain (AdjoinRoot G) := AdjoinRoot.isDomain_of_prime hP
  let α : AdjoinRoot G →+* FractionRing (AdjoinRoot G) := algebraMap _ _
  have hφ : ∀ x, (α.comp (AdjoinRoot.mk G)) x = 0 ↔ G ∣ x := fun x => by
    rw [RingHom.comp_apply, map_eq_zero_iff α (IsFractionRing.injective _ _), AdjoinRoot.mk_eq_zero]
  have hg0 : α (AdjoinRoot.mk G (derivative G)) ≠ 0 := fun h => hg ((hφ _).mp h)
  exact gDvdDerivative _ hφ hP hg hC hD (qNeEval hmonImpl α u _ hg0)

end Kernel

end Arithmetic.D
