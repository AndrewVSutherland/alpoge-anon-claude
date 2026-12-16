import P.DiophantineApplications.PolynomialValueRadicals.SmoothCondition

noncomputable section

namespace Arithmetic.LevelSeven.ExplicitInequalitiesImpl

open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs
open Classical MvPolynomial IntermediateField NumberField Height Module

namespace betaReduceEquiv

lemma powIdentity_581 (a : ℤ) : (a % 2 = 0 ∧ a ^ 2 % 4 = 0) ∨ (a % 2 = 1 ∧ a ^ 2 % 4 = 1) := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' a
  · left
    have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    rw [this]; omega
  · right
    have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    rw [this]; omega

lemma powEqAdd_36 (a : ℤ) (h : a % 2 = 1) : ∃ t, a ^ 2 = 8 * t + 1 := by
  obtain ⟨k, hk⟩ : ∃ k, a = 2 * k + 1 := ⟨a / 2, by omega⟩
  obtain ⟨t, ht⟩ := Int.even_mul_succ_self k
  exact ⟨t, by rw [hk]; linear_combination 4 * ht⟩

lemma isCoprimeInProof_17 (a : ℤ) (h : a % 2 = 1) : IsCoprime a 2 :=
  ⟨1, -(a / 2), by omega⟩

lemma isUnitOfDvdDvdOfEmodEqZero {a b : ℤ} (h : IsCoprime a b) (ha : a % 2 = 0) (hb : b % 2 = 0) :
    False := by
  have := h.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero ha) (Int.dvd_of_emod_eq_zero hb)
  rcases Int.isUnit_iff.mp this with h2 | h2 <;> norm_num at h2

lemma aEqPow_3 {a b c : ℤ} (h : IsCoprime a b) (hab : a * b = c ^ 2) (ha : 0 < a) :
    ∃ a0, a = a0 ^ 2 := by
  obtain ⟨a0, h0 | h0⟩ := Int.sq_of_isCoprime h hab
  · exact ⟨a0, h0⟩
  · nlinarith [sq_nonneg a0]

lemma mEqPow_2 {e M Y : ℤ} (he : e ≠ 0) (h : e ^ 2 * M = Y ^ 2) : ∃ t, M = t ^ 2 := by
  have hd : e ^ 2 ∣ Y ^ 2 := ⟨M, h.symm⟩
  obtain ⟨t, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hd
  refine ⟨t, ?_⟩
  have : e ^ 2 * (M - t ^ 2) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h1) he
  · linarith

lemma reduce (m n k : ℤ) (hmn : IsCoprime m n) (hn : n ≠ 0) (hpos : 0 < m ^ 2 - n ^ 2)
    (hk : (m ^ 2 - n ^ 2) * (m ^ 2 + 7 * n ^ 2) = k ^ 2) :
    ∃ x y d z : ℤ, IsCoprime x y ∧ y ≠ 0 ∧ y % 2 = 0 ∧ x ^ 2 ≤ m ^ 2 ∧
      x ^ 2 - y ^ 2 = d ^ 2 ∧ x ^ 2 + 7 * y ^ 2 = z ^ 2 := by
  have hIsCoprimeEqPowLeft_2 : IsCoprime (m ^ 2) n := hmn.pow_left
  have hPowEqSqNonneg_7 : 0 ≤ n ^ 2 := sq_nonneg n
  by_cases hodd : m % 2 = 1 ∧ n % 2 = 1
  · obtain ⟨t1, ht1Impl⟩ := powEqAdd_36 m hodd.1
    obtain ⟨t2, ht2Impl⟩ := powEqAdd_36 n hodd.2
    obtain ⟨κ, hκ⟩ : ∃ κ, κ = t1 - t2 := ⟨_, rfl⟩
    have h8Impl : m ^ 2 - n ^ 2 = 8 * κ := by rw [hκ]; linarith
    have hPowEqOnePow : m ^ 2 + 7 * n ^ 2 = 8 * (κ + n ^ 2) := by linarith
    have hLtOfLtOfLeIdentity_5 : 0 < κ := by linarith
    have hk2Impl : (8 : ℤ) ^ 2 ∣ k ^ 2 := ⟨κ * (κ + n ^ 2), by rw [← hk, h8Impl, hPowEqOnePow]; ring⟩
    obtain ⟨k', rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp hk2Impl
    have hprodImpl : κ * (κ + n ^ 2) = k' ^ 2 := by
      have hMDivisibility : (64 : ℤ) * (κ * (κ + n ^ 2)) = 64 * k' ^ 2 := by
        rw [h8Impl, hPowEqOnePow] at hk; linear_combination hk
      exact mul_left_cancel₀ (by norm_num) hMDivisibility
    have hcop : IsCoprime κ (κ + n ^ 2) := by
      have h1 : IsCoprime (8 * κ) n := by
        have := hIsCoprimeEqPowLeft_2.add_mul_left_left (-n)
        rwa [show m ^ 2 + n * -n = 8 * κ by linarith] at this
      have h2 : IsCoprime κ n := h1.of_isCoprime_of_dvd_left (dvd_mul_left κ 8)
      have h3 : IsCoprime κ (n ^ 2) := h2.pow_right
      have := h3.add_mul_right_right 1
      rwa [show n ^ 2 + 1 * κ = κ + n ^ 2 by ring] at this
    obtain ⟨a0, ha0⟩ := aEqPow_3 hcop hprodImpl hLtOfLtOfLeIdentity_5
    obtain ⟨b0Impl, hb0Impl⟩ := aEqPow_3 hcop.symm (by rw [mul_comm]; exact hprodImpl) (by positivity)
    refine ⟨b0Impl, a0, n, m, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have : IsCoprime (a0 ^ 2) (b0Impl ^ 2) := by rw [← ha0, ← hb0Impl]; exact hcop
      exact ((this.of_isCoprime_of_dvd_left (dvd_pow_self a0 two_ne_zero)).of_isCoprime_of_dvd_right
        (dvd_pow_self b0Impl two_ne_zero)).symm
    · rintro rfl; simp at ha0; linarith
    · have := powIdentity_581 a0; have := powIdentity_581 b0Impl; have := powIdentity_581 n
      omega
    · linarith
    · linarith
    · linarith
  · have hX : (m ^ 2 - n ^ 2) % 2 = 1 := by
      have := powIdentity_581 m; have := powIdentity_581 n
      have hNeInProof : ¬ (m % 2 = 0 ∧ n % 2 = 0) := fun h => isUnitOfDvdDvdOfEmodEqZero hmn h.1 h.2
      omega
    have hc : IsCoprime (m ^ 2 - n ^ 2) (m ^ 2 + 7 * n ^ 2) := by
      have c1 : IsCoprime (m ^ 2 - n ^ 2) n := by
        have := hIsCoprimeEqPowLeft_2.add_mul_left_left (-n)
        rwa [show m ^ 2 + n * -n = m ^ 2 - n ^ 2 by ring] at this
      have c2 : IsCoprime (m ^ 2 - n ^ 2) (2 ^ 3) := (isCoprimeInProof_17 _ hX).pow_right
      have c3Impl : IsCoprime (m ^ 2 - n ^ 2) (2 ^ 3 * n ^ 2) := c2.mul_right c1.pow_right
      have := c3Impl.add_mul_right_right 1
      rwa [show 2 ^ 3 * n ^ 2 + 1 * (m ^ 2 - n ^ 2) = m ^ 2 + 7 * n ^ 2 by ring] at this
    obtain ⟨d0, hd0Impl⟩ := aEqPow_3 hc hk hpos
    obtain ⟨z0, hz0Impl⟩ := aEqPow_3 hc.symm (by rw [mul_comm]; exact hk) (by positivity)
    refine ⟨m, n, d0, z0, hmn, hn, ?_, le_refl _, hd0Impl, hz0Impl⟩
    have := powIdentity_581 m; have := powIdentity_581 n; have := powIdentity_581 d0
    omega


lemma isCoprimeInProof_27 {X y Z : ℤ} (isCoprimeInProof_29 : IsCoprime X y) (hZImpl : Z ^ 2 = X ^ 2 + 7 * y ^ 2) :
    IsCoprime X Z := by
  rw [Int.isCoprime_iff_nat_coprime]
  apply Nat.coprime_of_dvd
  intro p hp hpX realInProof_45
  have hX : (p : ℤ) ∣ X := Int.natCast_dvd.mpr hpX
  have hZ' : (p : ℤ) ∣ Z := Int.natCast_dvd.mpr realInProof_45
  have hunit : ∀ w : ℤ, (p : ℤ) ∣ w → IsCoprime X w → False := by
    intro w hw hc
    have := hc.isUnit_of_dvd' hX hw
    rw [Int.isUnit_iff] at this
    rcases this with h | h
    · have : p = 1 := by exact_mod_cast h
      exact hp.one_lt.ne' this
    · have : (0 : ℤ) ≤ p := by positivity
      omega
  have h7 : (p : ℤ) ∣ 7 * y ^ 2 := by
    have : 7 * y ^ 2 = Z * Z - X * X := by linear_combination -hZImpl
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_left hZ' _) (dvd_mul_of_dvd_left hX _)
  rcases Int.Prime.dvd_mul hp h7 with h | h
  · have hValueNonneg_41 : p = 7 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_seven).mp (by simpa using h)
    subst hValueNonneg_41
    obtain ⟨X', rfl⟩ := hX
    obtain ⟨Z', rfl⟩ := hZ'
    have hy2 : ((7 : ℕ) : ℤ) ∣ y ^ 2 := ⟨Z' ^ 2 - X' ^ 2, by
      push_cast at hZImpl ⊢
      have h' : 7 * (y ^ 2 - 7 * (Z' ^ 2 - X' ^ 2)) = 0 := by linear_combination -hZImpl
      omega⟩
    exact hunit y (Int.Prime.dvd_pow' hp hy2) isCoprimeInProof_29
  · have hy : (p : ℤ) ∣ y := Int.Prime.dvd_pow' hp (Int.natCast_dvd.mpr h)
    exact hunit y hy isCoprimeInProof_29

theorem algebraicIndependentGtIdeal (N : ℕ) : ∀ m n k : ℤ, m.natAbs = N → IsCoprime m n → n ≠ 0 →
    (m ^ 2 - n ^ 2) * (m ^ 2 + 7 * n ^ 2) = k ^ 2 → m ^ 2 = n ^ 2 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro m n k hN hmn hn hk
  by_contra hNeInProof
  have hpos : 0 < m ^ 2 - n ^ 2 := by
    rcases lt_or_gt_of_ne hNeInProof with h | h
    · exfalso
      have h7 : 0 < m ^ 2 + 7 * n ^ 2 := by positivity
      nlinarith [sq_nonneg k]
    · linarith
  obtain ⟨x, y, d, z, hxy, hy0, complexInProof_25, hxm, hd, hz⟩ := reduce m n k hmn hn hpos hk
  obtain ⟨X, hAlgebraMapEqEval⟩ : ∃ X, X = |x| := ⟨_, rfl⟩
  have hX2 : X ^ 2 = x ^ 2 := by rw [hAlgebraMapEqEval]; exact sq_abs x
  have isCoprimeInProof_29 : IsCoprime X y := by
    rcases abs_choice x with h | h <;> rw [hAlgebraMapEqEval, h]
    exacts [hxy, hxy.neg_left]
  have hOfIsCoprimeOfDvdLeft_4 : X % 2 = 1 := by
    by_contra h
    exact isUnitOfDvdDvdOfEmodEqZero isCoprimeInProof_29 (by omega) complexInProof_25
  have hClosedBallMembership : 0 < X := by
    have : 0 ≤ X := by rw [hAlgebraMapEqEval]; exact abs_nonneg x
    omega
  have hdy : IsCoprime d y := by
    have h1 : IsCoprime (X ^ 2) y := isCoprimeInProof_29.pow_left
    rw [show X ^ 2 = d ^ 2 + y * y by linear_combination hX2 + hd] at h1
    exact (h1.of_add_mul_left_left).of_isCoprime_of_dvd_left (dvd_pow_self d two_ne_zero)
  have hOfIsCoprimeOfDvdLeft_2 : d % 2 = 1 := by
    have := powIdentity_581 d; have := powIdentity_581 X; have := powIdentity_581 y
    have : d ^ 2 + y ^ 2 = X ^ 2 := by linear_combination -hX2 - hd
    omega
  have hptImpl : PythagoreanTriple d y X := by
    unfold PythagoreanTriple; linear_combination -hX2 - hd
  obtain ⟨g, h, torsionPoints, hyg, hGDivisibility, hgh, hparImpl, -⟩ := PythagoreanTriple.coprime_classification' hptImpl
    (Int.isCoprime_iff_gcd_eq_one.mp hdy) hOfIsCoprimeOfDvdLeft_2 hClosedBallMembership
  have hg0 : g ≠ 0 := by rintro rfl; simp at hyg; exact hy0 hyg
  have listHeightLog : h ≠ 0 := by rintro rfl; simp at hyg; exact hy0 hyg
  have hMulLeMulLeftIdentity : X % 4 = 1 := by
    have := powIdentity_581 g; have := powIdentity_581 h
    omega
  obtain ⟨Z, spaceInProof_38⟩ : ∃ Z, Z = |z| := ⟨_, rfl⟩
  have hZ2 : Z ^ 2 = X ^ 2 + 7 * y ^ 2 := by
    rw [spaceInProof_38, sq_abs]; linear_combination -hz - hX2
  have hPowEqLtOfLeOfNe_2 : 0 < y ^ 2 := lt_of_le_of_ne (sq_nonneg y) (Ne.symm (pow_ne_zero 2 hy0))
  have hZ0 : 0 ≤ Z := by rw [spaceInProof_38]; exact abs_nonneg z
  have setoidInProof_19 : X < Z := by nlinarith
  have hOfIsCoprimeOfDvdLeft_3 : Z % 2 = 1 := by
    have := powIdentity_581 Z; have := powIdentity_581 X; have := powIdentity_581 y
    omega
  obtain ⟨P, hP⟩ : ∃ P, Z - X = 2 * P := ⟨(Z - X) / 2, by omega⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Z + X = 2 * Q := ⟨(Z + X) / 2, by omega⟩
  have hXe : X = Q - P := by linarith
  have hZe : Z = P + Q := by linarith
  have hP0 : 0 < P := by linarith
  have hAevalGtElim : 0 < Q := by linarith
  have hPQ : P * Q = 7 * (g * h) ^ 2 := by
    have h4 : 4 * (P * Q) = 4 * (7 * (g * h) ^ 2) := by
      have h' := hZ2
      rw [hXe, hZe, hyg] at h'; linear_combination h'
    exact mul_left_cancel₀ (by norm_num) h4
  have hIsCoprimeEqBy_7 : IsCoprime P Q := by
    obtain ⟨a, b, hab⟩ := isCoprimeInProof_27 isCoprimeInProof_29 hZ2
    exact ⟨b - a, a + b, by rw [hXe, hZe] at hab; linear_combination hab⟩
  have h7 : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have hsplit : ∃ i j : ℤ, X = i ^ 2 - 7 * j ^ 2 ∧ i * j = g * h ∧ IsCoprime i j ∧ i ≠ 0 := by
    rcases h7.dvd_or_dvd ⟨(g * h) ^ 2, hPQ⟩ with ⟨P', rfl⟩ | ⟨Q', rfl⟩
    · have h1 : P' * Q = (g * h) ^ 2 := by
        have : 7 * (P' * Q) = 7 * (g * h) ^ 2 := by linear_combination hPQ
        exact mul_left_cancel₀ (by norm_num) this
      have hc : IsCoprime P' Q := hIsCoprimeEqBy_7.of_isCoprime_of_dvd_left (dvd_mul_left P' 7)
      obtain ⟨j0Impl, hj0⟩ := aEqPow_3 hc h1 (by linarith)
      obtain ⟨i0, hi0Impl⟩ := aEqPow_3 hc.symm (by rw [mul_comm]; exact h1) hAevalGtElim
      have hsq : (i0 * j0Impl) ^ 2 = (g * h) ^ 2 := by rw [mul_pow, ← hi0Impl, ← hj0, ← h1]; ring
      have hij : IsCoprime i0 j0Impl := by
        have : IsCoprime (i0 ^ 2) (j0Impl ^ 2) := by rw [← hi0Impl, ← hj0]; exact hc.symm
        exact
          (this.of_isCoprime_of_dvd_left (dvd_pow_self i0 two_ne_zero)).of_isCoprime_of_dvd_right
          (dvd_pow_self j0Impl two_ne_zero)
      have hMvPolynomialIdentity_9 : i0 ≠ 0 := by rintro rfl; simp at hi0Impl; linarith
      rcases (Commute.all _ _).sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
      · exact ⟨i0, j0Impl, by rw [hXe, hi0Impl, hj0], he, hij, hMvPolynomialIdentity_9⟩
      · exact ⟨i0, -j0Impl, by rw [hXe, hi0Impl, hj0]; ring, by linear_combination -he, hij.neg_right, hMvPolynomialIdentity_9⟩
    · exfalso
      have h1 : P * Q' = (g * h) ^ 2 := by
        have : 7 * (P * Q') = 7 * (g * h) ^ 2 := by linear_combination hPQ
        exact mul_left_cancel₀ (by norm_num) this
      have hc : IsCoprime P Q' := hIsCoprimeEqBy_7.of_isCoprime_of_dvd_right (dvd_mul_left Q' 7)
      obtain ⟨i0, hi0Impl⟩ := aEqPow_3 hc h1 hP0
      obtain ⟨j0Impl, hj0⟩ := aEqPow_3 hc.symm (by rw [mul_comm]; exact h1) (by linarith)
      have hDir_4 : X = 7 * j0Impl ^ 2 - i0 ^ 2 := by rw [hXe, hi0Impl, hj0]
      have := powIdentity_581 i0; have := powIdentity_581 j0Impl
      omega
  obtain ⟨i, j, hDir_4, hij, -, hi0Impl⟩ := hsplit
  obtain ⟨e, k, ⟨f, rfl⟩, ⟨l, rfl⟩, rfl⟩ :=
    exists_dvd_and_dvd_of_dvd_mul (show i ∣ g * h from ⟨j, hij.symm⟩)
  have he0 : e ≠ 0 := left_ne_zero_of_mul hi0Impl
  have hj : j = f * l := by
    have : (e * k) * (j - f * l) = 0 := by linear_combination hij
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hi0Impl
    · linarith
  subst hj
  have heq : e ^ 2 * (k ^ 2 - f ^ 2) = l ^ 2 * (k ^ 2 + 7 * f ^ 2) := by
    linear_combination hGDivisibility - hDir_4
  have rEqZero : f ≠ 0 := right_ne_zero_of_mul hg0
  have hAlgebraMapNeZero : l ≠ 0 := right_ne_zero_of_mul listHeightLog
  obtain ⟨t, ht⟩ := mEqPow_2 he0 (show e ^ 2 * ((k ^ 2 - f ^ 2) * (k ^ 2 + 7 * f ^ 2)) =
    (l * (k ^ 2 + 7 * f ^ 2)) ^ 2 by linear_combination (k ^ 2 + 7 * f ^ 2) * heq)
  have hkf : IsCoprime k f := by
    have hc : IsCoprime (e * f) (k * l) := Int.isCoprime_iff_gcd_eq_one.mpr hgh
    exact ((hc.of_isCoprime_of_dvd_left (dvd_mul_left f e)).of_isCoprime_of_dvd_right
      (dvd_mul_right k l)).symm
  have hLogIdentity_7 : k ^ 2 ≤ (k * l) ^ 2 :=
    Int.natAbs_le_iff_sq_le.mp (Int.natAbs_le_of_dvd_ne_zero (dvd_mul_right k l) listHeightLog)
  have hg1 : 0 < (e * f) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hg0))
  have hAddIdentity_31 : (k * l) ^ 2 < X ^ 2 := by
    rw [hGDivisibility]; nlinarith [sq_nonneg (k * l), sq_nonneg ((k * l) ^ 2)]
  have injRingHom : k ^ 2 < m ^ 2 := by linarith
  have hlt : k.natAbs < N := by rw [← hN]; exact Int.natAbs_lt_iff_sq_lt.mpr injRingHom
  have hOfIsCoprimeOfDvdLeft := ih _ hlt k f t rfl hkf rEqZero ht
  rw [hOfIsCoprimeOfDvdLeft, sub_self, mul_zero] at heq
  have hf2 : 0 < f ^ 2 := lt_of_le_of_ne (sq_nonneg f) (Ne.symm (pow_ne_zero 2 rEqZero))
  have : l ^ 2 * (f ^ 2 + 7 * f ^ 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hAlgebraMapNeZero) (by
      have h8Impl : 0 < f ^ 2 + 7 * f ^ 2 := by linarith
      exact h8Impl.ne')
  exact this heq.symm


lemma powDistinct_24 (t : ℚ) : t ^ 2 ≠ 2 := by
  intro h
  have hs : IsSquare ((2 : ℤ) : ℚ) := ⟨t, by push_cast; rw [← h]; ring⟩
  obtain ⟨r, hr⟩ := Rat.isSquare_intCast_iff.mp hs
  have h1 : r ≤ 1 := by nlinarith
  have h2 : -1 ≤ r := by nlinarith
  interval_cases r <;> norm_num at hr

lemma powEqOne_60 (t v : ℚ) (h : (t ^ 2 - 1) * (t ^ 2 + 7) = v ^ 2) : t ^ 2 = 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = t.num := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = t.den := ⟨_, rfl⟩
  have hCoeffNeMapZero : n ≠ 0 := by rw [hn]; exact_mod_cast t.den_nz
  have hn0Impl : (n : ℚ) ≠ 0 := by exact_mod_cast hCoeffNeMapZero
  have hmt : (m : ℚ) = t * n := by rw [hm, hn]; push_cast; exact (Rat.mul_den_eq_num t).symm
  have hsq : IsSquare (((m ^ 2 - n ^ 2) * (m ^ 2 + 7 * n ^ 2) : ℤ) : ℚ) :=
    ⟨v * n ^ 2, by push_cast; rw [hmt]; linear_combination (n : ℚ) ^ 4 * h⟩
  obtain ⟨k, hk⟩ := Rat.isSquare_intCast_iff.mp hsq
  have hcop : IsCoprime m n := by
    rw [Int.isCoprime_iff_nat_coprime, hm, hn, Int.natAbs_natCast]; exact t.reduced
  have hmn := algebraicIndependentGtIdeal _ m n k rfl hcop hCoeffNeMapZero (by rw [hk]; ring)
  have h' : (m : ℚ) ^ 2 = (n : ℚ) ^ 2 := by exact_mod_cast hmn
  rw [hmt] at h'
  have h2 : (n : ℚ) ^ 2 * (t ^ 2 - 1) = 0 := by linear_combination h'
  rcases mul_eq_zero.mp h2 with h1 | h1
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h1) hn0Impl
  · linarith

lemma mulEqPow_73 (w be d n : ℚ) (hbe : be ≠ 0) (e1 : be ^ 2 = (w ^ 2 - 4 * w + 2) ^ 2 * n)
    (e2 : d ^ 2 = w * (w - 4) * (w - 2) ^ 2 * n) :
    w ≠ 1 ∧ (w ≠ 2 → ∃ r, w * (w - 4) = r ^ 2) := by
  have hPowEqLtOfLeOfNe : 0 < be ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hbe))
  refine ⟨?_, fun hw2Impl => ?_⟩
  · rintro rfl
    norm_num at e1 e2
    nlinarith [sq_nonneg d]
  · have hq : w ^ 2 - 4 * w + 2 ≠ 0 := by
      intro h0
      have : be ^ 2 = 0 := by rw [e1, h0]; ring
      exact hbe (pow_eq_zero_iff two_ne_zero |>.mp this)
    have hw2Impl_2 : (w - 2) * be ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hw2Impl) hbe
    refine ⟨d * (w ^ 2 - 4 * w + 2) / ((w - 2) * be), ?_⟩
    rw [div_pow, eq_div_iff (pow_ne_zero 2 hw2Impl_2)]
    linear_combination w * (w - 4) * (w - 2) ^ 2 * e1 - (w ^ 2 - 4 * w + 2) ^ 2 * e2

lemma h1H2_2 (w be d d' n n' : ℚ) (hbe : be ≠ 0) (hw0 : w ≠ 0)
    (e1 : be ^ 2 = (w ^ 2 - 4 * w + 2) ^ 2 * n) (e2 : d ^ 2 = w * (w - 4) * (w - 2) ^ 2 * n)
    (e1' : be ^ 2 = ((2 / w) ^ 2 - 4 * (2 / w) + 2) ^ 2 * n')
    (e2' : d' ^ 2 = (2 / w) * (2 / w - 4) * (2 / w - 2) ^ 2 * n') : False := by
  obtain ⟨h1, h2⟩ := mulEqPow_73 w be d n hbe e1 e2
  obtain ⟨h1Impl, h2'⟩ := mulEqPow_73 (2 / w) be d' n' hbe e1' e2'
  have hw2Impl : w ≠ 2 := by rintro rfl; norm_num at h1Impl
  obtain ⟨r, hr⟩ := h2 hw2Impl
  obtain ⟨s, hs⟩ := h2' (by
    intro h
    apply h1
    rw [div_eq_iff hw0] at h
    linarith)
  have ht : (s * w / 2) ^ 2 = 1 - 2 * w := by
    have : s ^ 2 * w ^ 2 = 4 - 8 * w := by
      rw [← hs]; field_simp; ring
    linear_combination this / 4
  have := powEqOne_60 (s * w / 2) (2 * r) (by rw [ht]; linear_combination 4 * hr)
  rw [ht] at this
  exact hw0 (by linarith)


lemma powIdentity_771 {R : Type*} [CommRing R] (x y W : R) (h : (x + y) ^ 2 = W * x * y) :
    (x ^ 4 + y ^ 4) ^ 2 = (W ^ 2 - 4 * W + 2) ^ 2 * (x ^ 4 * y ^ 4) ∧
    (x ^ 4 - y ^ 4) ^ 2 = W * (W - 4) * (W - 2) ^ 2 * (x ^ 4 * y ^ 4) := by
  have h1 : x ^ 4 + y ^ 4 = (W ^ 2 - 4 * W + 2) * (x ^ 2 * y ^ 2) := by
    linear_combination (x ^ 2 + y ^ 2 + (W - 2) * x * y) * h
  constructor
  · rw [h1]; ring
  · linear_combination (x ^ 4 + y ^ 4 + (W ^ 2 - 4 * W + 2) * (x ^ 2 * y ^ 2)) * h1

lemma linearCombinationPowDistinct {R : Type*} [Field R] [CharZero R] (W : R) (be d n : ℚ) (hbe : be ≠ 0)
    (e1 : (be : R) ^ 2 = (W ^ 2 - 4 * W + 2) ^ 2 * n)
    (e2 : (d : R) ^ 2 = W * (W - 4) * (W - 2) ^ 2 * n) (hW : W ^ 2 + 2 = 0) : False := by
  have h : ((8 * d ^ 2 - 9 * be ^ 2 : ℚ) : R) = 0 := by
    push_cast
    linear_combination 8 * e2 - 9 * e1 + (n : R) * (-W ^ 2 + 8 * W - 18) * hW
  have h' : (8 * d ^ 2 - 9 * be ^ 2 : ℚ) = 0 := by exact_mod_cast h
  apply powDistinct_24 (4 * d / (3 * be))
  rw [div_pow, div_eq_iff (pow_ne_zero 2 (mul_ne_zero three_ne_zero hbe))]
  linear_combination 2 * h'

lemma linearCombinationPowDistinct_2 {R : Type*} [Field R] [CharZero R] (W : R) (be d n : ℚ) (hbe : be ≠ 0)
    (e1 : (be : R) ^ 2 = (W ^ 2 - 4 * W + 2) ^ 2 * n)
    (e2 : (d : R) ^ 2 = W * (W - 4) * (W - 2) ^ 2 * n) (hW : W ^ 2 - 4 * W + 8 = 0) :
    False := by
  have h : ((9 * d ^ 2 - 8 * be ^ 2 : ℚ) : R) = 0 := by
    push_cast
    linear_combination 9 * e2 - 8 * e1 + (n : R) * (W ^ 2 - 4 * W - 4) * hW
  have h' : (9 * d ^ 2 - 8 * be ^ 2 : ℚ) = 0 := by exact_mod_cast h
  apply powDistinct_24 (3 * d / (2 * be))
  rw [div_pow, div_eq_iff (pow_ne_zero 2 (mul_ne_zero two_ne_zero hbe))]
  linear_combination h'

lemma sMemEval {R : Type*} [Field R] [CharZero R] (W W' : R) (be d d' n n' : ℚ) (hbe : be ≠ 0)
    (hMulIdentity_14 : W * W' = 2)
    (e1 : (be : R) ^ 2 = (W ^ 2 - 4 * W + 2) ^ 2 * n)
    (e2 : (d : R) ^ 2 = W * (W - 4) * (W - 2) ^ 2 * n)
    (e1' : (be : R) ^ 2 = (W' ^ 2 - 4 * W' + 2) ^ 2 * n')
    (e2' : (d' : R) ^ 2 = W' * (W' - 4) * (W' - 2) ^ 2 * n') : False := by
  have hPowNePowNeZero_16 : (be : R) ^ 2 ≠ 0 := pow_ne_zero 2 (Rat.cast_ne_zero.mpr hbe)
  have hPolynomialGtAlgebraMap : W ≠ 0 := by rintro rfl; simp at hMulIdentity_14
  have hq : W ^ 2 - 4 * W + 2 ≠ 0 := by intro h0; apply hPowNePowNeZero_16; rw [e1, h0]; ring
  have hn : (n : R) ≠ 0 := by intro h0; apply hPowNePowNeZero_16; rw [e1, h0]; ring
  have hx : (W' ^ 2 - 4 * W' + 2) * W ^ 2 = 2 * (W ^ 2 - 4 * W + 2) := by
    linear_combination (W' * W + 2 - 4 * W) * hMulIdentity_14
  have kInProof : W ^ 4 * n = 4 * n' := by
    have key : (W ^ 2 - 4 * W + 2) ^ 2 * (W ^ 4 * n - 4 * n') = 0 := by
      linear_combination (-W ^ 4) * e1 + W ^ 4 * e1' +
        (n' : R) * ((W' ^ 2 - 4 * W' + 2) * W ^ 2 + 2 * (W ^ 2 - 4 * W + 2)) * hx
    rcases mul_eq_zero.mp key with h | h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) hq
    · linear_combination h
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℚ, W ^ 4 = ρ := ⟨4 * n' / n, by
    push_cast; rw [eq_div_iff hn]; linear_combination kInProof⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℚ, (W ^ 2 - 4 * W + 2) ^ 2 = τ := ⟨be ^ 2 / n, by
    push_cast; rw [eq_div_iff hn]; linear_combination -e1⟩
  obtain ⟨c, hc⟩ : ∃ c : ℚ, 2 * W ^ 3 - 5 * W ^ 2 + 4 * W = c := ⟨(ρ + 4 - τ) / 4, by
    push_cast; linear_combination (1 / 4 : R) * hρ - (1 / 4 : R) * hτ⟩
  have hlinImpl : ((2 * c ^ 2 - 40 * c + 34 * ρ + 64 : ℚ) : R) * W +
      ((5 * c ^ 2 - 4 * c * ρ - 16 * c - 45 * ρ : ℚ) : R) = 0 := by
    push_cast
    linear_combination (4 * (c : R) + 45 - 34 * W) * hρ +
      (16 - 5 * (c : R) + (20 - 2 * (c : R)) * W + 17 * W ^ 2) * hc
  by_cases hL : (2 * c ^ 2 - 40 * c + 34 * ρ + 64 : ℚ) = 0
  · have hf : 4 * (W ^ 2 + 2) * (W ^ 2 - 4 * W + 8) * (2 * W ^ 2 - 2 * W + 1) = 0 := by
      have h0 : ((2 * c ^ 2 - 40 * c + 34 * ρ + 64 : ℚ) : R) = 0 := by rw [hL]; simp
      push_cast at h0
      linear_combination h0 + (2 * ((c : R) + (2 * W ^ 3 - 5 * W ^ 2 + 4 * W)) - 40) * hc +
        34 * hρ
    rcases mul_eq_zero.mp hf with hf | hf
    · rcases mul_eq_zero.mp hf with hf | hf
      · rcases mul_eq_zero.mp hf with hf | hf
        · norm_num at hf
        · exact linearCombinationPowDistinct W be d n hbe e1 e2 hf
      · exact linearCombinationPowDistinct_2 W be d n hbe e1 e2 hf
    · have h8Impl : (W' ^ 2 - 4 * W' + 8) * W ^ 2 = 0 := by
        linear_combination 4 * hf + (W' * W + 2 - 4 * W) * hMulIdentity_14
      rcases mul_eq_zero.mp h8Impl with h8Impl | h8Impl
      · exact linearCombinationPowDistinct_2 W' be d' n' hbe e1' e2' h8Impl
      · exact hPolynomialGtAlgebraMap (pow_eq_zero_iff two_ne_zero |>.mp h8Impl)
  · obtain ⟨w, hw⟩ : ∃ w : ℚ, W = w :=
      ⟨-(5 * c ^ 2 - 4 * c * ρ - 16 * c - 45 * ρ) / (2 * c ^ 2 - 40 * c + 34 * ρ + 64), by
        rw [Rat.cast_div, eq_div_iff (Rat.cast_ne_zero.mpr hL)]
        push_cast at hlinImpl ⊢
        linear_combination hlinImpl⟩
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw; exact hPolynomialGtAlgebraMap hw
    have hW' : W' = ((2 / w : ℚ) : R) := by
      push_cast; rw [← hw, eq_div_iff hPolynomialGtAlgebraMap]; linear_combination hMulIdentity_14
    rw [hw] at e1 e2
    rw [hW'] at e1' e2'
    exact h1H2_2 w be d d' n n' hbe hw0 (by exact_mod_cast e1) (by exact_mod_cast e2)
      (by exact_mod_cast e1') (by exact_mod_cast e2')

end betaReduceEquiv
theorem betaReduceEquiv : CharZeroBoxConditionCondition := by
  intro R _ _ u hu hY
  obtain ⟨σ, α, A, B, C, E, hα, hA, hB, hC, hE, h1, h2⟩ := hY
  obtain ⟨hsum, hNeInProof, pairInProof_27⟩ := hu
  beta_reduce at hA hB hC hE
  have hs : u (σ 0) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by
    rw [← hsum, ← Equiv.sum_comp σ u, Fin.sum_univ_four]
  have hSMemR : (u (σ 0) : R) + u (σ 1) + u (σ 2) + u (σ 3) = 0 := by exact_mod_cast hs
  have hbe : u (σ 0) + u (σ 1) ≠ 0 := pairInProof_27 _ _ (σ.injective.ne (by decide))
  have hne0 : ∀ i, (u i : R) ≠ 0 := fun i => Rat.cast_ne_zero.mpr (hNeInProof i)
  have hA0Impl : A ≠ 0 := by rintro rfl; apply hne0 (σ 0); linear_combination -hA
  have hB0 : B ≠ 0 := by rintro rfl; apply hne0 (σ 1); linear_combination -hB
  have hC0Impl : C ≠ 0 := by rintro rfl; apply hne0 (σ 2); linear_combination hC
  have hE0 : E ≠ 0 := by rintro rfl; apply hne0 (σ 3); linear_combination hE
  have hAB : A ^ 2 * B ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hA0Impl) (pow_ne_zero 2 hB0)
  have hCE : C ^ 2 * E ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hC0Impl) (pow_ne_zero 2 hE0)
  obtain ⟨W, hWdef⟩ : ∃ W : R, W = α ^ 2 * A ^ 2 * B ^ 2 / (C ^ 2 * E ^ 2) := ⟨_, rfl⟩
  obtain ⟨W', mvPolynomialRename_18⟩ : ∃ W' : R, W' = α ^ 2 * C ^ 2 * E ^ 2 / (A ^ 2 * B ^ 2) := ⟨_, rfl⟩
  have hMulIdentity_14 : W * W' = 2 := by
    rw [hWdef, mvPolynomialRename_18, div_mul_div_comm, div_eq_iff (mul_ne_zero hCE hAB)]
    linear_combination (A ^ 2 * B ^ 2 * C ^ 2 * E ^ 2) * hα
  have hxy : (C ^ 2 + E ^ 2) ^ 2 = W * C ^ 2 * E ^ 2 := by
    rw [h2, hWdef, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hCE]; ring
  have hab : (A ^ 2 + B ^ 2) ^ 2 = W' * A ^ 2 * B ^ 2 := by
    rw [h1, mvPolynomialRename_18, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hAB]; ring
  obtain ⟨q1Impl, q2Impl⟩ := betaReduceEquiv.powIdentity_771 (C ^ 2) (E ^ 2) W hxy
  obtain ⟨hIdealSpanIdentity, hMulIdentity_31⟩ := betaReduceEquiv.powIdentity_771 (A ^ 2) (B ^ 2) W' hab
  have htFinrankBound : (C ^ 2) ^ 4 = -(u (σ 2) : R) := by rw [← hC]; ring
  have e8 : (E ^ 2) ^ 4 = -(u (σ 3) : R) := by rw [← hE]; ring
  have ackBound_5 : (A ^ 2) ^ 4 = (u (σ 0) : R) := by rw [← hA]; ring
  have aclInProof : (B ^ 2) ^ 4 = (u (σ 1) : R) := by rw [← hB]; ring
  rw [htFinrankBound, e8] at q1Impl q2Impl
  rw [ackBound_5, aclInProof] at hIdealSpanIdentity hMulIdentity_31
  apply betaReduceEquiv.sMemEval W W' (u (σ 0) + u (σ 1)) (u (σ 2) - u (σ 3)) (u (σ 0) - u (σ 1))
    (u (σ 2) * u (σ 3)) (u (σ 0) * u (σ 1)) hbe hMulIdentity_14
  · push_cast
    linear_combination q1Impl + ((u (σ 0) : R) + u (σ 1) - u (σ 2) - u (σ 3)) * hSMemR
  · push_cast; linear_combination q2Impl
  · push_cast; linear_combination hIdealSpanIdentity
  · push_cast; linear_combination hMulIdentity_31

end Arithmetic.LevelSeven.ExplicitInequalitiesImpl
