import P.DiophantineApplications.DirectionalValuations.DirRatFunc

noncomputable section

namespace Arithmetic.LevelSeven

open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical

namespace charZeroCharZeroOfInjectiveAlgebra_29

theorem logLePow {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) : logLeNatAbs a ≤ logLeNatAbs b := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨n, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  simp only [logLeNatAbs, ha, hb, dite_false, WithZero.unzero_coe]
  rcases h with h | h
  · exact h.le
  · exact h.1.le

theorem xLeY_10 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ha' : primrecSucc a = 0) (hb' : primrecSucc b = 0)
    (h : logLeNatAbs a ≤ logLeNatAbs b) : a ≤ b := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨n, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  simp only [logLeNatAbs, ha, hb, dite_false, WithZero.unzero_coe] at h
  simp only [primrecSucc, ha, dite_false, WithZero.unzero_coe,
    neg_eq_zero] at ha'
  simp only [primrecSucc, hb, dite_false, WithZero.unzero_coe,
    neg_eq_zero] at hb'
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by omega⟩

section Dir
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
  (S : DualNumberInProof 2 K F D) (d : S.Dir)

theorem neZeroIffSizeLe {x y : F} (h : S.w d x ≤ S.w d y) : S.finsuppStrictBound x ≤ S.finsuppStrictBound y := by
  by_cases hx : x = 0
  · simp [hx]
  have hy : y ≠ 0 := by
    rintro rfl
    exact hx (by simpa using h)
  have h1 := logLePow ((S.w d).ne_zero_iff.mpr hx) ((S.w d).ne_zero_iff.mpr hy) h
  rw [S.size, S.size] at h1
  exact xLeY_10 ((S.finsuppStrictBound).ne_zero_iff.mpr hx) ((S.finsuppStrictBound).ne_zero_iff.mpr hy) (S.hPrimrecSuccEqZero x) (S.hPrimrecSuccEqZero y) h1

theorem maxBound_111 {x c a b : F} {n : ℕ}
    (h : S.w d x ≤ S.w d c * max (S.w d a) (S.w d b) ^ n) :
    S.finsuppStrictBound x ≤ S.finsuppStrictBound c * max (S.finsuppStrictBound a) (S.finsuppStrictBound b) ^ n := by
  rcases le_total (S.w d a) (S.w d b) with hab | hab
  · rw [max_eq_right hab] at h
    have e : S.w d c * S.w d b ^ n = S.w d (c * b ^ n) := by rw [map_mul, map_pow]
    rw [e] at h
    have h' := neZeroIffSizeLe S d h
    rw [map_mul, map_pow] at h'
    exact h'.trans (mul_le_mul' le_rfl (pow_le_pow_left' (le_max_right _ _) n))
  · rw [max_eq_left hab] at h
    have e : S.w d c * S.w d a ^ n = S.w d (c * a ^ n) := by rw [map_mul, map_pow]
    rw [e] at h
    have h' := neZeroIffSizeLe S d h
    rw [map_mul, map_pow] at h'
    exact h'.trans (mul_le_mul' le_rfl (pow_le_pow_left' (le_max_left _ _) n))

theorem boundMapPow {δ q : F → F} (h : BoundMaxOfFnData (S.w d) δ q) : BoundMaxOfFnData S.finsuppStrictBound δ q where
  bound g := by
    have h1 := h.bound g
    rw [← map_pow] at h1
    rw [← map_pow]
    exact neZeroIffSizeLe S d h1
  add g g' := maxBound_111 S d (h.add g g')
  mul g g' := by
    have h1 := h.mul g g'
    have e : S.w d 2 * (S.w d g * S.w d g') ^ 2 = S.w d (2 * (g * g') ^ 2) := by
      rw [map_mul, map_pow, map_mul]
    rw [e] at h1
    have h2 := neZeroIffSizeLe S d h1
    rwa [map_mul, map_pow, map_mul] at h2

end Dir

end charZeroCharZeroOfInjectiveAlgebra_29

namespace charZeroCharZeroOfInjectiveAlgebra_29

section Core
variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
  (v : Valuation F Γ) (δ0 naturalInProof_38 q0 q1Impl : F → F) (φ : F)

omit [CharZero F] in
theorem logHeightLeLog : v (2 : F) ≤ 1 := by
  rw [← one_add_one_eq_two]
  exact v.map_add_le (by simp) (by simp)

theorem valuePos_169 : 0 < v (2 : F) := zero_lt_iff.mpr ((v.ne_zero_iff).mpr two_ne_zero)

def r (g : F) : F := (naturalInProof_38 g - δ0 g - φ * D g) / 2

def polynomialMvPolynomial (g : F) : F := q1Impl g - q0 g - r D δ0 naturalInProof_38 φ g ^ 2

theorem relIdentity_2 (g : F) : naturalInProof_38 g = δ0 g + φ * D g + 2 * r D δ0 naturalInProof_38 φ g := by
  unfold r; ring

variable {D v δ0 naturalInProof_38 q0 q1Impl φ}
variable (hc : ∀ g, v (naturalInProof_38 g - δ0 g - φ * D g) ≤ v 2 * v g) (pairIdentity : BoundMaxOfFnData v δ0 q0)
  (f1 : BoundMaxOfFnData v naturalInProof_38 q1Impl) (a0 : IsHomogeneousSubalgebraCondition 2 v δ0)
include hc

theorem heightBound_7 (g : F) : v (r D δ0 naturalInProof_38 φ g) ≤ v g := by
  have e : naturalInProof_38 g - δ0 g - φ * D g = 2 * r D δ0 naturalInProof_38 φ g := by unfold r; ring
  have h := hc g
  rw [e, map_mul] at h
  exact (mul_le_mul_iff_right₀ (valuePos_169 v)).mp h

include pairIdentity f1

theorem lamBound_18 (x : F) : v (polynomialMvPolynomial D δ0 naturalInProof_38 q0 q1Impl φ x) ≤ v x ^ 2 := by
  unfold polynomialMvPolynomial
  refine v.map_sub_le (v.map_sub_le (f1.bound x) (pairIdentity.bound x)) ?_
  rw [map_pow]
  exact pow_le_pow_left' (heightBound_7 hc x) 2

include a0

theorem addLeMax_51 (x y : F) :
    v (polynomialMvPolynomial D δ0 naturalInProof_38 q0 q1Impl φ (x + y) - polynomialMvPolynomial D δ0 naturalInProof_38 q0 q1Impl φ x - polynomialMvPolynomial D δ0 naturalInProof_38 q0 q1Impl φ y) ≤
      v 2 * max (v x) (v y) ^ 2 := by
  have hA1 := f1.add x y
  have hA0Impl := pairIdentity.add x y
  have hΔ := a0.add x y
  simp only [Nat.cast_ofNat] at hΔ
  have e : polynomialMvPolynomial D δ0 naturalInProof_38 q0 q1Impl φ (x + y) - polynomialMvPolynomial D δ0 naturalInProof_38 q0 q1Impl φ x - polynomialMvPolynomial D δ0 naturalInProof_38 q0 q1Impl φ y =
      (q1Impl (x + y) - q1Impl x - q1Impl y - x * y - ((naturalInProof_38 (x + y) - naturalInProof_38 x - naturalInProof_38 y) / 2) ^ 2) -
      (q0 (x + y) - q0 x - q0 y - x * y - ((δ0 (x + y) - δ0 x - δ0 y) / 2) ^ 2) +
      (δ0 (x + y) - δ0 x - δ0 y) *
        (r D δ0 naturalInProof_38 φ (x + y) - r D δ0 naturalInProof_38 φ x - r D δ0 naturalInProof_38 φ y) -
      2 * (r D δ0 naturalInProof_38 φ x * r D δ0 naturalInProof_38 φ y) -
      2 * ((r D δ0 naturalInProof_38 φ (x + y) - r D δ0 naturalInProof_38 φ x - r D δ0 naturalInProof_38 φ y) * r D δ0 naturalInProof_38 φ x) -
      2 * ((r D δ0 naturalInProof_38 φ (x + y) - r D δ0 naturalInProof_38 φ x - r D δ0 naturalInProof_38 φ y) * r D δ0 naturalInProof_38 φ y) := by
    rw [relIdentity_2 D δ0 naturalInProof_38 φ (x + y), relIdentity_2 D δ0 naturalInProof_38 φ x, relIdentity_2 D δ0 naturalInProof_38 φ y, map_add D x y]
    unfold polynomialMvPolynomial; ring
  rw [e]
  have hx : v x ≤ max (v x) (v y) := le_max_left _ _
  have hy : v y ≤ max (v x) (v y) := le_max_right _ _
  have castAddInProof_7 := (heightBound_7 hc x).trans hx
  have natAddInProof_5 := (heightBound_7 hc y).trans hy
  have hRs := (heightBound_7 hc (x + y)).trans (v.map_add x y)
  have hX : v (r D δ0 naturalInProof_38 φ (x + y) - r D δ0 naturalInProof_38 φ x - r D δ0 naturalInProof_38 φ y) ≤ max (v x) (v y) :=
    v.map_sub_le (v.map_sub_le hRs castAddInProof_7) natAddInProof_5
  have sq' : max (v x) (v y) ^ 2 = max (v x) (v y) * max (v x) (v y) := sq _
  have h3 : v ((δ0 (x + y) - δ0 x - δ0 y) *
      (r D δ0 naturalInProof_38 φ (x + y) - r D δ0 naturalInProof_38 φ x - r D δ0 naturalInProof_38 φ y)) ≤ v 2 * max (v x) (v y) ^ 2 := by
    rw [map_mul, sq', ← mul_assoc]; exact mul_le_mul' hΔ hX
  have h4 : v (2 * (r D δ0 naturalInProof_38 φ x * r D δ0 naturalInProof_38 φ y)) ≤ v 2 * max (v x) (v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' castAddInProof_7 natAddInProof_5)
  have h5 : v (2 * ((r D δ0 naturalInProof_38 φ (x + y) - r D δ0 naturalInProof_38 φ x - r D δ0 naturalInProof_38 φ y) * r D δ0 naturalInProof_38 φ x)) ≤
      v 2 * max (v x) (v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' hX castAddInProof_7)
  have h6Impl : v (2 * ((r D δ0 naturalInProof_38 φ (x + y) - r D δ0 naturalInProof_38 φ x - r D δ0 naturalInProof_38 φ y) * r D δ0 naturalInProof_38 φ y)) ≤
      v 2 * max (v x) (v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' hX natAddInProof_5)
  exact v.map_sub_le (v.map_sub_le (v.map_sub_le (v.map_add_le (v.map_sub_le hA1 hA0Impl) h3) h4) h5) h6Impl

theorem mulEqAdd_24 (x y : F) :
    v (polynomialMvPolynomial D δ0 naturalInProof_38 q0 q1Impl φ (x * y) - x ^ 2 * polynomialMvPolynomial D δ0 naturalInProof_38 q0 q1Impl φ y -
      y ^ 2 * polynomialMvPolynomial D δ0 naturalInProof_38 q0 q1Impl φ x) ≤ v 2 * (v x * v y) ^ 2 := by
  have hA1 := f1.mul x y
  have hA0Impl := pairIdentity.mul x y
  have hΔ := a0.mul x y
  simp only [Nat.cast_ofNat] at hΔ
  have e : polynomialMvPolynomial D δ0 naturalInProof_38 q0 q1Impl φ (x * y) - x ^ 2 * polynomialMvPolynomial D δ0 naturalInProof_38 q0 q1Impl φ y -
      y ^ 2 * polynomialMvPolynomial D δ0 naturalInProof_38 q0 q1Impl φ x =
      (q1Impl (x * y) - x ^ 2 * q1Impl y - y ^ 2 * q1Impl x - ((naturalInProof_38 (x * y) - x * naturalInProof_38 y - y * naturalInProof_38 x) / 2) ^ 2) -
      (q0 (x * y) - x ^ 2 * q0 y - y ^ 2 * q0 x - ((δ0 (x * y) - x * δ0 y - y * δ0 x) / 2) ^ 2) +
      (δ0 (x * y) - x * δ0 y - y * δ0 x) *
        (r D δ0 naturalInProof_38 φ (x * y) - x * r D δ0 naturalInProof_38 φ y - y * r D δ0 naturalInProof_38 φ x) -
      2 * ((x * y) * (r D δ0 naturalInProof_38 φ x * r D δ0 naturalInProof_38 φ y)) -
      2 * ((r D δ0 naturalInProof_38 φ (x * y) - x * r D δ0 naturalInProof_38 φ y - y * r D δ0 naturalInProof_38 φ x) *
        (x * r D δ0 naturalInProof_38 φ y)) -
      2 * ((r D δ0 naturalInProof_38 φ (x * y) - x * r D δ0 naturalInProof_38 φ y - y * r D δ0 naturalInProof_38 φ x) *
        (y * r D δ0 naturalInProof_38 φ x)) := by
    rw [relIdentity_2 D δ0 naturalInProof_38 φ (x * y), relIdentity_2 D δ0 naturalInProof_38 φ x, relIdentity_2 D δ0 naturalInProof_38 φ y, D.leibniz x y,
      smul_eq_mul, smul_eq_mul]
    unfold polynomialMvPolynomial; ring
  rw [e]
  have castAddInProof_7 := heightBound_7 hc x
  have natAddInProof_5 := heightBound_7 hc y
  have hxy : v (x * r D δ0 naturalInProof_38 φ y) ≤ v x * v y := by rw [map_mul]; exact mul_le_mul' le_rfl natAddInProof_5
  have hyx : v (y * r D δ0 naturalInProof_38 φ x) ≤ v x * v y := by
    rw [map_mul, mul_comm (v x)]; exact mul_le_mul' le_rfl castAddInProof_7
  have hRs : v (r D δ0 naturalInProof_38 φ (x * y)) ≤ v x * v y := (heightBound_7 hc (x * y)).trans (map_mul v x y).le
  have hY : v (r D δ0 naturalInProof_38 φ (x * y) - x * r D δ0 naturalInProof_38 φ y - y * r D δ0 naturalInProof_38 φ x) ≤ v x * v y :=
    v.map_sub_le (v.map_sub_le hRs hxy) hyx
  have sq' : (v x * v y) ^ 2 = (v x * v y) * (v x * v y) := sq _
  have h3 : v ((δ0 (x * y) - x * δ0 y - y * δ0 x) *
      (r D δ0 naturalInProof_38 φ (x * y) - x * r D δ0 naturalInProof_38 φ y - y * r D δ0 naturalInProof_38 φ x)) ≤
        v 2 * (v x * v y) ^ 2 := by
    rw [map_mul, sq', ← mul_assoc]; exact mul_le_mul' hΔ hY
  have h4 : v (2 * ((x * y) * (r D δ0 naturalInProof_38 φ x * r D δ0 naturalInProof_38 φ y))) ≤ v 2 * (v x * v y) ^ 2 := by
    rw [map_mul, map_mul, map_mul, map_mul, sq']
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' castAddInProof_7 natAddInProof_5))
  have h5 : v (2 * ((r D δ0 naturalInProof_38 φ (x * y) - x * r D δ0 naturalInProof_38 φ y - y * r D δ0 naturalInProof_38 φ x) *
      (x * r D δ0 naturalInProof_38 φ y))) ≤ v 2 * (v x * v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' hY hxy)
  have h6Impl : v (2 * ((r D δ0 naturalInProof_38 φ (x * y) - x * r D δ0 naturalInProof_38 φ y - y * r D δ0 naturalInProof_38 φ x) *
      (y * r D δ0 naturalInProof_38 φ x))) ≤ v 2 * (v x * v y) ^ 2 := by
    rw [map_mul, map_mul, sq']; exact mul_le_mul' le_rfl (mul_le_mul' hY hyx)
  exact v.map_sub_le (v.map_sub_le (v.map_sub_le (v.map_add_le (v.map_sub_le hA1 hA0Impl) h3) h4) h5) h6Impl

end Core

end charZeroCharZeroOfInjectiveAlgebra_29

namespace charZeroCharZeroOfInjectiveAlgebra_29

section Key
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
  {v : Valuation F Γ}

omit [Algebra K F] in
theorem valuationLtOne_18 {x y x' y' : F} (hx : v x ≤ v x') (hy : v y ≤ v y') : v (x * y) ≤ v (x' * y') := by
  rw [map_mul, map_mul]; exact mul_le_mul' hx hy

omit [Algebra K F] in
theorem valuationLePow_10 {x y : F} (n : ℕ) (h : v x ≤ v y) : v (x ^ n) ≤ v (y ^ n) := by
  rw [map_pow, map_pow]; exact pow_le_pow_left' h n

omit [Algebra K F] in
theorem mulBoundInProof_507 (x : F) : v (2 * x) ≤ v x := by
  rw [map_mul]
  refine mul_le_of_le_one_left' ?_
  rw [← one_add_one_eq_two]
  exact v.map_add_le (by simp) (by simp)

omit [Algebra K F] in
theorem logHeightBound (c : Γ) {P Q : F} (hP : v P ≤ c) (hQ : v Q ≤ c) : v (2 * (P * Q)) ≤ v 2 * c ^ 2 := by
  rw [map_mul, map_mul, sq]; exact mul_le_mul' le_rfl (mul_le_mul' hP hQ)

variable (T : F → F)
  (haddImpl : ∀ x y, v (T (x + y) - T x - T y) ≤ v 2 * max (v x) (v y) ^ 2)
  (hmul : ∀ x y, v (T (x * y) - x ^ 2 * T y - y ^ 2 * T x) ≤ v 2 * (v x * v y) ^ 2)
  (hle : ∀ x, v (T x) ≤ v x ^ 2) {t : F} (ht : MaxCondition_4 v t)
  (hB : ∀ g, v (D g * t) ≤ v g * v (D t))
include haddImpl hmul hle ht hB

theorem centerInvariant (g : F) : v (D t ^ 2 * T g - D g ^ 2 * T t) ≤ v (2 * g ^ 2 * D t ^ 2) := by
  obtain ⟨a, b, he⟩ := ht.2.2 g
  obtain ⟨e, measurableEquivPiFinSuccAbove⟩ : ∃ e, e = g - a ^ 2 - t * b ^ 2 := ⟨_, rfl⟩
  have hg : g = a ^ 2 + t * b ^ 2 + e := by rw [measurableEquivPiFinSuccAbove]; ring
  rw [← measurableEquivPiFinSuccAbove] at he
  have h2 : v (2 : F) ≤ 1 := by
    rw [← one_add_one_eq_two]; exact v.map_add_le (by simp) (by simp)
  have he2Impl : v e ≤ v g := he.trans (mul_le_of_le_one_left' h2)
  have hS : v (a ^ 2 + t * b ^ 2) ≤ v g := by
    rw [show a ^ 2 + t * b ^ 2 = g - e by rw [hg]; ring]
    exact (v.map_sub g e).trans (max_le le_rfl he2Impl)
  have hvImpl := ht.2.1 a b
  rw [hvImpl] at hS
  have ha : v a ^ 2 ≤ v g := (le_max_left _ _).trans hS
  have htbImpl : v t * v b ^ 2 ≤ v g := (le_max_right _ _).trans hS
  have ha2Impl : v (a ^ 2) ≤ v g := by rw [map_pow]; exact ha
  have hPowEqMapMul_2 : v (t * b ^ 2) ≤ v g := by rw [map_mul, map_pow]; exact htbImpl
  have hS2 : v (a ^ 2 + t * b ^ 2) ≤ v g := by rw [hvImpl]; exact max_le ha htbImpl
  have E1Impl : v (T e) ≤ v 2 * v g ^ 2 := by
    refine (hle e).trans ?_
    rw [sq, sq, ← mul_assoc]; exact mul_le_mul' he he2Impl
  have E2 := (haddImpl (a ^ 2 + t * b ^ 2) e).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' (max_le hS2 he2Impl) 2))
  have E3 := (haddImpl (a ^ 2) (t * b ^ 2)).trans
    (mul_le_mul' le_rfl (pow_le_pow_left' (max_le ha2Impl hPowEqMapMul_2) 2))
  have SubPairwiseCondition : v (2 * (a ^ 2 * T a)) ≤ v 2 * v g ^ 2 :=
    logHeightBound _ ha2Impl ((hle a).trans ha)
  have FullCondition := hmul a a
  rw [← sq a, ← sq (v a)] at FullCondition
  have hFullConditionIdentity_4 := FullCondition.trans (mul_le_mul' le_rfl (pow_le_pow_left' ha 2))
  have E6 : v (2 * ((t * b ^ 2) * (t * T b))) ≤ v 2 * v g ^ 2 := by
    refine logHeightBound _ hPowEqMapMul_2 ((valuationLtOne_18 le_rfl ((hle b).trans_eq (map_pow v b 2).symm)).trans hPowEqMapMul_2)
  have E7 : v (t ^ 2 * (T (b ^ 2) - b ^ 2 * T b - b ^ 2 * T b)) ≤ v 2 * v g ^ 2 := by
    have h7 := hmul b b
    rw [← sq b, ← sq (v b)] at h7
    rw [map_mul, map_pow]
    calc v t ^ 2 * v (T (b ^ 2) - b ^ 2 * T b - b ^ 2 * T b)
        ≤ v t ^ 2 * (v 2 * (v b ^ 2) ^ 2) := mul_le_mul' le_rfl h7
      _ = v 2 * (v t * v b ^ 2) ^ 2 := by rw [mul_pow, mul_left_comm]
      _ ≤ v 2 * v g ^ 2 := mul_le_mul' le_rfl (pow_le_pow_left' htbImpl 2)
  have E8 := hmul t (b ^ 2)
  rw [map_pow] at E8
  have hMulLeMulIdentity_10 := E8.trans (mul_le_mul' le_rfl (pow_le_pow_left' htbImpl 2))
  have hA : v (T g - (b ^ 2) ^ 2 * T t) ≤ v (2 * g ^ 2) := by
    rw [map_mul, map_pow]
    have eq : T g - (b ^ 2) ^ 2 * T t =
        T e + (T (a ^ 2 + t * b ^ 2 + e) - T (a ^ 2 + t * b ^ 2) - T e) +
        (T (a ^ 2 + t * b ^ 2) - T (a ^ 2) - T (t * b ^ 2)) + 2 * (a ^ 2 * T a) +
        (T (a ^ 2) - a ^ 2 * T a - a ^ 2 * T a) + 2 * ((t * b ^ 2) * (t * T b)) +
        t ^ 2 * (T (b ^ 2) - b ^ 2 * T b - b ^ 2 * T b) +
        (T (t * b ^ 2) - t ^ 2 * T (b ^ 2) - (b ^ 2) ^ 2 * T t) := by
      rw [← hg]; ring
    rw [eq]
    exact v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le
      (v.map_add_le E1Impl E2) E3) SubPairwiseCondition) hFullConditionIdentity_4) E6) E7) hMulLeMulIdentity_10
  obtain ⟨Z, powerSeries_62⟩ : ∃ Z, Z = 2 * a * D a + 2 * t * b * D b + D e := ⟨_, rfl⟩
  have hCastSuccIdentity : D g = b ^ 2 * D t + Z := by
    rw [powerSeries_62, hg, map_add, map_add, sq, sq, D.leibniz, D.leibniz, D.leibniz]
    simp only [smul_eq_mul]; ring
  have uniformPoints_4 : ∀ x, v (D x * t) ≤ v (x * D t) := fun x => (hB x).trans_eq (map_mul v x (D t)).symm
  have hZImpl : v (t * Z) ≤ v (2 * (g * D t)) := by
    rw [show t * Z = 2 * (a * (D a * t)) + 2 * ((t * b) * (D b * t)) + D e * t by
      rw [powerSeries_62]; ring]
    refine v.map_add_le (v.map_add_le ?_ ?_) ?_
    · refine (valuationLtOne_18 le_rfl (valuationLtOne_18 le_rfl (uniformPoints_4 a))).trans ?_
      rw [show a * (a * D t) = a ^ 2 * D t by ring]
      exact valuationLtOne_18 le_rfl (valuationLtOne_18 ha2Impl le_rfl)
    · refine (valuationLtOne_18 le_rfl (valuationLtOne_18 le_rfl (uniformPoints_4 b))).trans ?_
      rw [show t * b * (b * D t) = (t * b ^ 2) * D t by ring]
      exact valuationLtOne_18 le_rfl (valuationLtOne_18 hPowEqMapMul_2 le_rfl)
    · refine (uniformPoints_4 e).trans ?_
      rw [map_mul, map_mul, map_mul, ← mul_assoc]
      exact mul_le_mul' he le_rfl
  have tendstoFilter_6 : v (T t) ≤ v (t ^ 2) := (hle t).trans_eq (map_pow v t 2).symm
  rw [hCastSuccIdentity]
  rw [show D t ^ 2 * T g - (b ^ 2 * D t + Z) ^ 2 * T t =
      D t ^ 2 * (T g - (b ^ 2) ^ 2 * T t) - T t * (2 * (b ^ 2 * D t * Z)) - T t * Z ^ 2 by ring]
  refine v.map_sub_le (v.map_sub_le ?_ ?_) ?_
  · refine (valuationLtOne_18 le_rfl hA).trans (le_of_eq ?_)
    congr 1; ring
  · refine (valuationLtOne_18 tendstoFilter_6 le_rfl).trans ?_
    rw [show t ^ 2 * (2 * (b ^ 2 * D t * Z)) = (t * b ^ 2) * (t * Z) * (2 * D t) by ring]
    refine (valuationLtOne_18 (valuationLtOne_18 hPowEqMapMul_2 hZImpl) le_rfl).trans ?_
    rw [show g * (2 * (g * D t)) * (2 * D t) = 2 * (2 * (g ^ 2 * D t ^ 2)) by ring]
    refine (mulBoundInProof_507 _).trans (le_of_eq ?_)
    congr 1; ring
  · refine (valuationLtOne_18 tendstoFilter_6 le_rfl).trans ?_
    rw [show t ^ 2 * Z ^ 2 = (t * Z) ^ 2 by ring]
    refine (valuationLePow_10 2 hZImpl).trans ?_
    rw [show (2 * (g * D t)) ^ 2 = 2 * (2 * (g ^ 2 * D t ^ 2)) by ring]
    refine (mulBoundInProof_507 _).trans (le_of_eq ?_)
    congr 1; ring

end Key

end charZeroCharZeroOfInjectiveAlgebra_29

namespace charZeroCharZeroOfInjectiveAlgebra_29

section SubfieldWittVectorCondition
variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D : Derivation K F F}
  {v : Valuation F Γ} {δ0 naturalInProof_38 q0 q1Impl : F → F} {φ : F}
  (hc : ∀ g, v (naturalInProof_38 g - δ0 g - φ * D g) ≤ v 2 * v g) (pairIdentity : BoundMaxOfFnData v δ0 q0)
  (f1 : BoundMaxOfFnData v naturalInProof_38 q1Impl) (a0 : IsHomogeneousSubalgebraCondition 2 v δ0) {t : F} (ht : MaxCondition_4 v t)
  (hB : ∀ g, v (D g * t) ≤ v g * v (D t)) (hDt : D t ≠ 0)
include hc pairIdentity f1 a0 ht hB hDt

theorem subLeSize_2 {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    v (natDegreeIdentity D naturalInProof_38 q1Impl g h - natDegreeIdentity D δ0 q0 g h) ≤ v 2 * size D v δ0 g h ^ 2 := by
  have keyImpl := centerInvariant (polynomialMvPolynomial D δ0 naturalInProof_38 q0 q1Impl φ) (addLeMax_51 hc pairIdentity f1 a0) (mulEqAdd_24 hc pairIdentity f1 a0)
    (lamBound_18 hc pairIdentity f1) ht hB
  have hq1Impl : ∀ z, q1Impl z = q0 z + polynomialMvPolynomial D δ0 naturalInProof_38 q0 q1Impl φ z + r D δ0 naturalInProof_38 φ z ^ 2 := fun z => by
    unfold polynomialMvPolynomial; ring
  have hd1Impl : ∀ z, naturalInProof_38 z = δ0 z + φ * D z + 2 * r D δ0 naturalInProof_38 φ z := relIdentity_2 D δ0 naturalInProof_38 φ
  have hSubmoduleLeH := lamBound_18 hc pairIdentity f1
  have hR := heightBound_7 hc
  generalize polynomialMvPolynomial D δ0 naturalInProof_38 q0 q1Impl φ = T at keyImpl hq1Impl hSubmoduleLeH
  generalize r D δ0 naturalInProof_38 φ = R at hq1Impl hd1Impl hR
  have hκ : ∀ z, v (T z - D z ^ 2 * (T t / D t ^ 2)) ≤ v (2 * z ^ 2) := by
    intro z
    have hpos : 0 < v (D t ^ 2) := zero_lt_iff.mpr ((v.ne_zero_iff).mpr (pow_ne_zero 2 hDt))
    have e : D t ^ 2 * (T z - D z ^ 2 * (T t / D t ^ 2)) = D t ^ 2 * T z - D z ^ 2 * T t := by
      field_simp
    have k := keyImpl z
    rw [← e, show 2 * z ^ 2 * D t ^ 2 = D t ^ 2 * (2 * z ^ 2) by ring, map_mul, map_mul] at k
    exact (mul_le_mul_iff_right₀ hpos).mp k
  have hj : v (jjImpl D δ0 g h) ≤ size D v δ0 g h := le_max_left _ _
  have subringIdentity_58 : v (subringIdentity D g) ≤ size D v δ0 g h := (le_max_left _ _).trans (le_max_right _ _)
  have hOLeH : v (subringIdentity D h) ≤ size D v δ0 g h := (le_max_right _ _).trans (le_max_right _ _)
  have hρ : ∀ z, z ≠ 0 → v (R z / z) ≤ 1 := fun z hz => by
    rw [Valuation.map_div]
    exact (div_le_one₀ (zero_lt_iff.mpr ((v.ne_zero_iff).mpr hz))).mpr (hR z)
  have eq : natDegreeIdentity D naturalInProof_38 q1Impl g h - natDegreeIdentity D δ0 q0 g h =
      2 * (jjImpl D δ0 g h * (R g / g * subringIdentity D h - R h / h * subringIdentity D g)) +
      2 * ((R g / g) ^ 2 * subringIdentity D h ^ 2 + (R h / h) ^ 2 * subringIdentity D g ^ 2 -
        (R g / g * (R h / h)) * (subringIdentity D g * subringIdentity D h)) +
      2 * ((T t / D t ^ 2 * subringIdentity D h ^ 2) * subringIdentity D g ^ 2) +
      (T g - D g ^ 2 * (T t / D t ^ 2)) / g ^ 2 * subringIdentity D h ^ 2 +
      (T h - D h ^ 2 * (T t / D t ^ 2)) / h ^ 2 * subringIdentity D g ^ 2 := by
    simp only [natDegreeIdentity, jjImpl, symbol, subringIdentity]
    rw [hd1Impl g, hd1Impl h, hq1Impl g, hq1Impl h]
    ring
  rw [eq]
  have hL : v (R g / g * subringIdentity D h - R h / h * subringIdentity D g) ≤ size D v δ0 g h :=
    v.map_sub_le (by rw [map_mul]; exact (mul_le_of_le_one_left' (hρ g hg)).trans hOLeH)
      (by rw [map_mul]; exact (mul_le_of_le_one_left' (hρ h hh)).trans subringIdentity_58)
  have T1 := logHeightBound _ hj hL
  have T2Impl : v (2 * ((R g / g) ^ 2 * subringIdentity D h ^ 2 + (R h / h) ^ 2 * subringIdentity D g ^ 2 -
      (R g / g * (R h / h)) * (subringIdentity D g * subringIdentity D h))) ≤ v 2 * size D v δ0 g h ^ 2 := by
    rw [map_mul]
    refine mul_le_mul' le_rfl (v.map_sub_le (v.map_add_le ?_ ?_) ?_)
    · rw [map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_left' (pow_le_one' (hρ g hg) 2)).trans (pow_le_pow_left' hOLeH 2)
    · rw [map_mul, map_pow, map_pow]
      exact (mul_le_of_le_one_left' (pow_le_one' (hρ h hh) 2)).trans (pow_le_pow_left' subringIdentity_58 2)
    · rw [map_mul, map_mul, map_mul]
      refine (mul_le_of_le_one_left' (mul_le_one' (hρ g hg) (hρ h hh))).trans ?_
      rw [sq]; exact mul_le_mul' subringIdentity_58 hOLeH
  have hC : v (T t / D t ^ 2 * subringIdentity D h ^ 2) ≤ 1 := by
    rw [subringIdentity, div_pow, div_mul_div_comm, Valuation.map_div]
    refine (div_le_one₀ (zero_lt_iff.mpr ((v.ne_zero_iff).mpr
      (mul_ne_zero (pow_ne_zero 2 hDt) (pow_ne_zero 2 hh))))).mpr ?_
    calc v (T t * D h ^ 2) ≤ v (t ^ 2 * D h ^ 2) :=
          valuationLtOne_18 ((hSubmoduleLeH t).trans_eq (map_pow v t 2).symm) le_rfl
      _ = v ((D h * t) ^ 2) := by rw [show t ^ 2 * D h ^ 2 = (D h * t) ^ 2 by ring]
      _ ≤ v ((h * D t) ^ 2) := valuationLePow_10 2 ((hB h).trans_eq (map_mul v h (D t)).symm)
      _ = v (D t ^ 2 * h ^ 2) := by rw [show (h * D t) ^ 2 = D t ^ 2 * h ^ 2 by ring]
  have SpanBoundArithmeticActionCondition : v (2 * ((T t / D t ^ 2 * subringIdentity D h ^ 2) * subringIdentity D g ^ 2)) ≤ v 2 * size D v δ0 g h ^ 2 := by
    rw [map_mul, map_mul]
    refine mul_le_mul' le_rfl ((mul_le_of_le_one_left' hC).trans ?_)
    rw [map_pow]; exact pow_le_pow_left' subringIdentity_58 2
  have hk : ∀ z, z ≠ 0 → v ((T z - D z ^ 2 * (T t / D t ^ 2)) / z ^ 2) ≤ v 2 := fun z hz => by
    rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.mpr ((v.ne_zero_iff).mpr (pow_ne_zero 2 hz)))]
    exact (hκ z).trans_eq (map_mul v 2 (z ^ 2))
  have ArithmeticActionSpanBoundCondition : v ((T g - D g ^ 2 * (T t / D t ^ 2)) / g ^ 2 * subringIdentity D h ^ 2) ≤
      v 2 * size D v δ0 g h ^ 2 := by
    rw [map_mul, map_pow]; exact mul_le_mul' (hk g hg) (pow_le_pow_left' hOLeH 2)
  have T5 : v ((T h - D h ^ 2 * (T t / D t ^ 2)) / h ^ 2 * subringIdentity D g ^ 2) ≤
      v 2 * size D v δ0 g h ^ 2 := by
    rw [map_mul, map_pow]; exact mul_le_mul' (hk h hh) (pow_le_pow_left' subringIdentity_58 2)
  exact v.map_add_le (v.map_add_le (v.map_add_le (v.map_add_le T1 T2Impl) SpanBoundArithmeticActionCondition) ArithmeticActionSpanBoundCondition) T5

end SubfieldWittVectorCondition

end charZeroCharZeroOfInjectiveAlgebra_29

theorem charZeroCharZeroOfInjectiveAlgebra_29 : ForAllDataSizeCondition := by
  intro K F _ _ _ _ _ D u hu S q0 q hb rEqZero hf d g h hg hh
  obtain ⟨t, ht⟩ := hb
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  have hDt : D t ≠ 0 := by
    intro h0
    obtain ⟨i, j, hij⟩ := hu.atTopAlgebraMap
    have h1 := ht.2 (u i / u j)
    rw [h0, map_zero, mul_zero] at h1
    have h2 : D (u i / u j) * t = 0 := (S.finsuppStrictBound).zero_iff.mp (le_antisymm h1 zero_le)
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact hij h3
    · exact ht.1.1 h3
  exact Arithmetic.LevelSeven.charZeroCharZeroOfInjectiveAlgebra_29.subLeSize_2 hφ rEqZero (Arithmetic.LevelSeven.charZeroCharZeroOfInjectiveAlgebra_29.boundMapPow S d (hf d)) S.subgroupEquivIdentity
    ht.1 ht.2 hDt hg hh

end Arithmetic.LevelSeven
