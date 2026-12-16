import Mathlib
import P.EllipticTranscendence.DifferentialElimination.PowerSeriesDerivation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.M.AddValuationWithTopTheory

open Matrix

section Val

variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℤ))

def idealMvPowerSeries : Subring K where
  carrier := {x | 0 ≤ v x}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, AddValuation.map_mul] at *
    exact add_nonneg ha hb
  one_mem' := by simp
  add_mem' {a b} ha hb := le_trans (le_min ha hb) (v.map_add a b)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [Set.mem_ofPred_eq, AddValuation.map_neg] using ha

def I : Ideal (idealMvPowerSeries v) where
  carrier := {x | 1 ≤ v (x : K)}
  add_mem' {a b} ha hb := le_trans (le_min ha hb) (v.map_add _ _)
  zero_mem' := by simp
  smul_mem' c x hx := by
    show 1 ≤ v ((c : K) * x)
    rw [AddValuation.map_mul]
    calc (1 : WithTop ℤ) = 0 + 1 := by simp
      _ ≤ v c + v x := add_le_add c.2 hx

noncomputable def polynomialIdentity (x : K) : idealMvPowerSeries v ⧸ I v :=
  if h : 0 ≤ v x then Ideal.Quotient.mk _ ⟨x, h⟩ else 0

variable {v}

theorem polynomialIdentityEqIdeal {x : K} (h : 0 ≤ v x) : polynomialIdentity v x = Ideal.Quotient.mk _ ⟨x, h⟩ := dif_pos h

theorem addNonneg_2 {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) : 0 ≤ v (x + y) :=
  le_trans (le_min hx hy) (v.map_add x y)

theorem integrableGtMeasure {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) : 0 ≤ v (x * y) := by
  rw [AddValuation.map_mul]; exact add_nonneg hx hy

theorem valueNonneg_307 {x : K} (hx : 0 ≤ v x) : 0 ≤ v (-x) := by rwa [AddValuation.map_neg]

theorem polynomialIdentityIdentity_2 {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) :
    polynomialIdentity v (x + y) = polynomialIdentity v x + polynomialIdentity v y := by
  rw [polynomialIdentityEqIdeal hx, polynomialIdentityEqIdeal hy, polynomialIdentityEqIdeal (addNonneg_2 hx hy), ← map_add]; rfl

theorem polynomialIdentityIdentity {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) :
    polynomialIdentity v (x * y) = polynomialIdentity v x * polynomialIdentity v y := by
  rw [polynomialIdentityEqIdeal hx, polynomialIdentityEqIdeal hy, polynomialIdentityEqIdeal (integrableGtMeasure hx hy), ← map_mul]; rfl

theorem redIdentity_7 {x : K} (hx : 0 ≤ v x) : polynomialIdentity v (-x) = -polynomialIdentity v x := by
  rw [polynomialIdentityEqIdeal hx, polynomialIdentityEqIdeal (valueNonneg_307 hx), ← map_neg]; rfl

theorem redEqOne : polynomialIdentity v (1 : K) = 1 := by
  rw [polynomialIdentityEqIdeal (by simp), ← map_one (Ideal.Quotient.mk (I v))]; rfl

theorem polynomialIdentityIff_7 {x : K} (hx : 0 ≤ v x) : polynomialIdentity v x = 0 ↔ 1 ≤ v x := by
  rw [polynomialIdentityEqIdeal hx, Ideal.Quotient.eq_zero_iff_mem]; rfl

theorem polynomialIdentityEqZero_11 {x : K} (hx : 1 ≤ v x) : polynomialIdentity v x = 0 :=
  (polynomialIdentityIff_7 (le_trans zero_le_one hx)).2 hx

theorem polynomialIdentityIdentity_46 {x y : K} (hx : 0 ≤ v x) (hy : 0 ≤ v y) (h : 1 ≤ v (x - y)) :
    polynomialIdentity v x = polynomialIdentity v y := by
  have : polynomialIdentity v (x - y) = 0 := polynomialIdentityEqZero_11 h
  rw [sub_eq_add_neg, polynomialIdentityIdentity_2 hx (valueNonneg_307 hy), redIdentity_7 hy] at this
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact this)

def AddValuationCondition_3 (A : Matrix (Fin 3) (Fin 3) K) : Prop := ∀ i j, 0 ≤ v (A i j)

theorem polynomialIdentityMapApply_4 {A B : Matrix (Fin 3) (Fin 3) K} (hA : AddValuationCondition_3 (v := v) A) (hB : AddValuationCondition_3 (v := v) B) :
    (A * B).map (polynomialIdentity v) = A.map (polynomialIdentity v) * B.map (polynomialIdentity v) := by
  ext i j
  simp only [map_apply, mul_apply, Fin.sum_univ_three]
  have h0 := integrableGtMeasure (hA i 0) (hB 0 j)
  have h1 := integrableGtMeasure (hA i 1) (hB 1 j)
  have h2 := integrableGtMeasure (hA i 2) (hB 2 j)
  rw [polynomialIdentityIdentity_2 (addNonneg_2 h0 h1) h2, polynomialIdentityIdentity_2 h0 h1, polynomialIdentityIdentity (hA i 0) (hB 0 j),
    polynomialIdentityIdentity (hA i 1) (hB 1 j), polynomialIdentityIdentity (hA i 2) (hB 2 j)]

theorem mulApplySumUnivThree {A B : Matrix (Fin 3) (Fin 3) K} (hA : AddValuationCondition_3 (v := v) A) (hB : AddValuationCondition_3 (v := v) B) :
    AddValuationCondition_3 (v := v) (A * B) := by
  intro i j
  simp only [mul_apply, Fin.sum_univ_three]
  exact addNonneg_2 (addNonneg_2 (integrableGtMeasure (hA i 0) (hB 0 j)) (integrableGtMeasure (hA i 1) (hB 1 j)))
    (integrableGtMeasure (hA i 2) (hB 2 j))

end Val

theorem zEqZero_12 {R : Type*} [CommRing R] (A B Z : Matrix (Fin 3) (Fin 3) R)
    (c : R) (hc : IsUnit c) (hA : A ^ 3 = 0) (hB : B ^ 3 = 0)
    (h : c • Z = A * Z - Z * B) : Z = 0 := by
  obtain ⟨u, rfl⟩ := hc
  open Polynomial in
  set p : R[X] := X + C (u : R)
  set q : R[X] := C (↑u⁻¹ : R) - C (↑u⁻¹ : R) ^ 2 * X + C (↑u⁻¹ : R) ^ 3 * X ^ 2
  have hp : aeval B p = B + (u : R) • 1 := by
    simp [p, Algebra.algebraMap_eq_smul_one]
  have h1 : A * Z = Z * aeval B p := by
    rw [hp, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, h]; abel
  have h3 : A ^ 3 * Z = Z * aeval B (p ^ 3) := by
    rw [map_pow, pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one]
    simp only [Matrix.mul_assoc, h1]
    rw [← Matrix.mul_assoc A Z, h1, Matrix.mul_assoc, ← Matrix.mul_assoc A Z, h1, Matrix.mul_assoc]
  have huv : C (u : R) * C (↑u⁻¹ : R) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  have hpq : p * q = 1 + C (↑u⁻¹ : R) ^ 3 * X ^ 3 := by
    simp only [p, q]
    linear_combination (1 - X * C (↑u⁻¹ : R) + X ^ 2 * C (↑u⁻¹ : R) ^ 2) * huv
  have honeImpl : aeval B ((p * q) ^ 3) = 1 := by
    rw [hpq]; simp only [map_pow, map_add, map_mul, map_one, aeval_X, hB, mul_zero, add_zero, one_pow]
  calc Z = Z * aeval B ((p * q) ^ 3) := by rw [honeImpl, Matrix.mul_one]
    _ = (A ^ 3 * Z) * aeval B (q ^ 3) := by
      rw [h3, mul_pow, map_mul, Matrix.mul_assoc]
    _ = 0 := by rw [hA, Matrix.zero_mul, Matrix.zero_mul]

end IsogenyEstimates.M.AddValuationWithTopTheory

namespace IsogenyEstimates.M.AddValuationWithTopTheory

open Matrix

section PolynomialIdentityCondition

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {v : AddValuation K (WithTop ℤ)}

theorem polynomialIdentityMapApply_2 {A B : Matrix (Fin 3) (Fin 3) K} (hA : AddValuationCondition_3 (v := v) A) (hB : AddValuationCondition_3 (v := v) B) :
    (A + B).map (polynomialIdentity v) = A.map (polynomialIdentity v) + B.map (polynomialIdentity v) := by
  ext i j; simp only [map_apply, Matrix.add_apply]; exact polynomialIdentityIdentity_2 (hA i j) (hB i j)

theorem polynomialIdentityMapApply_3 {A B : Matrix (Fin 3) (Fin 3) K} (hA : AddValuationCondition_3 (v := v) A) (hB : AddValuationCondition_3 (v := v) B) :
    (A - B).map (polynomialIdentity v) = A.map (polynomialIdentity v) - B.map (polynomialIdentity v) := by
  ext i j; simp only [map_apply, Matrix.sub_apply]
  rw [sub_eq_add_neg, polynomialIdentityIdentity_2 (hA i j) (valueNonneg_307 (hB i j)), redIdentity_7 (hB i j), ← sub_eq_add_neg]

theorem polynomialIdentityMapApply {c : K} (hc : 0 ≤ v c) {A : Matrix (Fin 3) (Fin 3) K} (hA : AddValuationCondition_3 (v := v) A) :
    (c • A).map (polynomialIdentity v) = polynomialIdentity v c • A.map (polynomialIdentity v) := by
  ext i j; simp only [map_apply, Matrix.smul_apply, smul_eq_mul]; exact polynomialIdentityIdentity hc (hA i j)

theorem addNonneg_9 {A B : Matrix (Fin 3) (Fin 3) K} (hA : AddValuationCondition_3 (v := v) A) (hB : AddValuationCondition_3 (v := v) B) :
    AddValuationCondition_3 (v := v) (A + B) := fun i j => addNonneg_2 (hA i j) (hB i j)

theorem matrixSubApply {A B : Matrix (Fin 3) (Fin 3) K} (hA : AddValuationCondition_3 (v := v) A) (hB : AddValuationCondition_3 (v := v) B) :
    AddValuationCondition_3 (v := v) (A - B) := fun i j => by
  simp only [Matrix.sub_apply, sub_eq_add_neg]; exact addNonneg_2 (hA i j) (valueNonneg_307 (hB i j))

theorem addValuationInProof_4 {c : K} (hc : 0 ≤ v c) {A : Matrix (Fin 3) (Fin 3) K} (hA : AddValuationCondition_3 (v := v) A) :
    AddValuationCondition_3 (v := v) (c • A) := fun i j => integrableGtMeasure hc (hA i j)

variable (θ : Derivation R K K)

theorem mulEqAdd_50 (A B : Matrix (Fin 3) (Fin 3) K) :
    (A * B).map θ = A.map θ * B + A * B.map θ := by
  ext i j
  simp only [map_apply, mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz, smul_eq_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

variable {π : K}

theorem productSubmodulesNeZero (hValuationLtOne : v π = 1) : π ≠ 0 := by
  rintro rfl; simp at hValuationLtOne

theorem contDiffAtEqDeriv (hπ : θ π = π) (hValuationLtOne : v π = 1) (hO : ∀ g, 0 ≤ v g → 1 ≤ v (θ g)) {y : K}
    (hy : y ≠ 0) : 0 ≤ v (θ y / y) := by
  have hValueNeZero := productSubmodulesNeZero hValuationLtOne
  have key : ∀ m : ℕ, ∀ y : K, v y = ((m : ℤ) : WithTop ℤ) → 0 ≤ v (θ y / y) := by
    intro m
    induction m with
    | zero =>
      intro y hy
      rw [AddValuation.map_div, hy]
      simp only [Nat.cast_zero, WithTop.coe_zero, sub_zero]
      exact le_trans zero_le_one (hO y (by rw [hy]; simp))
    | succ m ih =>
      intro y hy
      have hy0 : y ≠ 0 := by
        rintro rfl; rw [AddValuation.map_zero] at hy; exact WithTop.top_ne_coe hy
      have h1 : v (y / π) = ((m : ℤ) : WithTop ℤ) := by
        rw [AddValuation.map_div, hy, hValuationLtOne, ← WithTop.coe_one, ← WithTop.LinearOrderedAddCommGroup.coe_sub]
        congr 1; push_cast; ring
      have h2 := ih (y / π) h1
      have : θ y / y = θ (y / π) / (y / π) + 1 := by
        rw [Derivation.leibniz_div, hπ]
        simp only [smul_eq_mul]
        field_simp
        ring
      rw [this]
      exact addNonneg_2 h2 (by simp)
  have hNeInProof : v y ≠ ⊤ := fun h => hy ((AddValuation.top_iff v).1 h)
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 hNeInProof
  rcases le_or_gt 0 n with h | h
  · exact key n.toNat y (by rw [← hn]; congr 1; omega)
  · have hi : v y⁻¹ = (((-n).toNat : ℤ) : WithTop ℤ) := by
      rw [AddValuation.map_inv, ← hn, ← WithTop.LinearOrderedAddCommGroup.coe_neg]
      congr 1; omega
    have := key _ _ hi
    have e : θ y⁻¹ / y⁻¹ = -(θ y / y) := by
      rw [Derivation.leibniz_inv]; simp only [smul_eq_mul]; field_simp
    rwa [e, AddValuation.map_neg] at this

theorem polynomialIdentityWithTop (hπ : θ π = π) (hValuationLtOne : v π = 1) (hO : ∀ g, 0 ≤ v g → 1 ≤ v (θ g))
    (hn : ∀ n : ℕ, n ≠ 0 → v (n : K) = 0)
    (A B Y : Matrix (Fin 3) (Fin 3) K) (hA : AddValuationCondition_3 (v := v) A) (hB : AddValuationCondition_3 (v := v) B)
    (hA3 : (A.map (polynomialIdentity v)) ^ 3 = 0) (frameInProof_3 : (B.map (polynomialIdentity v)) ^ 3 = 0)
    (hY : Y.map θ = A * Y - Y * B) : AddValuationCondition_3 (v := v) Y := by
  have hValueNeZero := productSubmodulesNeZero hValuationLtOne
  have hPowEqWithTop : ∀ k : ℕ, v (π ^ k) = ((k : ℤ) : WithTop ℤ) := by
    intro k; rw [AddValuation.map_pow, hValuationLtOne]; simp
  have step : ∀ k : ℕ, AddValuationCondition_3 (v := v) (π ^ (k + 1) • Y) → AddValuationCondition_3 (v := v) (π ^ k • Y) := by
    intro k hZImpl
    set Z := π ^ (k + 1) • Y with spaceInProof_38
    have hc : v ((k + 1 : ℕ) : K) = 0 := hn _ (by omega)
    have hc' : v ((k + 1 : ℕ) : K)⁻¹ = 0 := by rw [AddValuation.map_inv, hc]; simp
    have hAZ : A * Z - Z * B = π ^ (k + 1) • Y.map θ := by
      rw [hY, spaceInProof_38, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    have hLogBound_81 : Z.map θ = ((k + 1 : ℕ) : K) • Z + (A * Z - Z * B) := by
      rw [hAZ]
      ext i j
      simp only [spaceInProof_38, map_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Derivation.leibniz,
        Derivation.leibniz_pow, hπ]
      simp only [smul_eq_mul, nsmul_eq_mul]
      push_cast
      ring
    have hc0 : (0 : WithTop ℤ) ≤ v ((k + 1 : ℕ) : K) := hc.symm.le
    have hred : ((Z.map θ).map (polynomialIdentity v)) = 0 := by
      ext i j; exact polynomialIdentityEqZero_11 (hO _ (hZImpl i j))
    rw [hLogBound_81, polynomialIdentityMapApply_2 (addValuationInProof_4 hc0 hZImpl) (matrixSubApply (mulApplySumUnivThree hA hZImpl) (mulApplySumUnivThree hZImpl hB)),
      polynomialIdentityMapApply_3 (mulApplySumUnivThree hA hZImpl) (mulApplySumUnivThree hZImpl hB), polynomialIdentityMapApply_4 hA hZImpl, polynomialIdentityMapApply_4 hZImpl hB,
      polynomialIdentityMapApply hc0 hZImpl] at hred
    have hu : IsUnit (polynomialIdentity v ((k + 1 : ℕ) : K)) := by
      refine IsUnit.of_mul_eq_one (polynomialIdentity v ((k + 1 : ℕ) : K)⁻¹) ?_
      rw [← polynomialIdentityIdentity hc0 hc'.symm.le, mul_inv_cancel₀ (by intro h; rw [h, AddValuation.map_zero] at hc; exact absurd hc WithTop.top_ne_zero),
        redEqOne]
    have h0 := zEqZero_12 (A.map (polynomialIdentity v)) (B.map (polynomialIdentity v)) (Z.map (polynomialIdentity v))
      (-polynomialIdentity v ((k + 1 : ℕ) : K)) hu.neg hA3 frameInProof_3 (by rw [neg_smul]; exact (neg_eq_of_add_eq_zero_left hred).symm ▸ by abel)
    intro i j
    have h1 : 1 ≤ v (Z i j) := by
      have := congrFun (congrFun h0 i) j
      simp only [map_apply, Matrix.zero_apply] at this
      exact (polynomialIdentityIff_7 (hZImpl i j)).1 this
    have h2 : Z i j = π * (π ^ k • Y) i j := by simp [spaceInProof_38, pow_succ]; ring
    rw [h2, AddValuation.map_mul, hValuationLtOne] at h1
    have : (1 : WithTop ℤ) + 0 ≤ 1 + v ((π ^ k • Y) i j) := by simpa using h1
    exact (WithTop.add_le_add_iff_left WithTop.one_ne_top).1 this
  have desc : ∀ j k : ℕ, AddValuationCondition_3 (v := v) (π ^ (k + j) • Y) → AddValuationCondition_3 (v := v) (π ^ k • Y) := by
    intro j
    induction j with
    | zero => intro k h; simpa using h
    | succ j ih => intro k h; exact ih k (step (k + j) (by rwa [← add_assoc] at h))
  have existsNeZeroInjective : ∀ i j, ∀ᶠ k in Filter.atTop, 0 ≤ v ((π ^ k • Y) i j) := by
    intro i j
    by_cases hy : Y i j = 0
    · exact Filter.Eventually.of_forall fun k => by simp [hy]
    · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 fun h => hy ((AddValuation.top_iff v).1 h)
      refine Filter.eventually_atTop.2 ⟨n.natAbs, fun k hk => ?_⟩
      rw [Matrix.smul_apply, smul_eq_mul, AddValuation.map_mul, hPowEqWithTop, ← hn, ← WithTop.coe_add]
      exact WithTop.coe_nonneg.2 (by omega)
  have ev : ∀ᶠ k in Filter.atTop, AddValuationCondition_3 (v := v) (π ^ k • Y) := by
    simp only [AddValuationCondition_3]
    rw [Filter.eventually_all]; intro i; rw [Filter.eventually_all]; exact existsNeZeroInjective i
  obtain ⟨k, hk⟩ := ev.exists
  have := desc k 0 (by simpa using hk)
  simpa using this

end PolynomialIdentityCondition

end IsogenyEstimates.M.AddValuationWithTopTheory

namespace IsogenyEstimates.M.AddValuationWithTopTheory

open Matrix

section Conj

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] (v : AddValuation K (WithTop ℤ))
  (θ : Derivation R K K)

noncomputable def gam (x : K) : Fin 3 → K := if v x < 0 then ![x, 1, x⁻¹] else ![1, 1, 1]

noncomputable def matrixInProof_904 (x : K) : Matrix (Fin 3) (Fin 3) K :=
  θ x • (diagonal (gam v x) * matrixInProof_135 x * diagonal (fun i => (gam v x i)⁻¹)) +
    diagonal (fun i => θ (gam v x i) / gam v x i)

variable {v}

theorem gamNeTop_2 {x : K} (hx : x ≠ 0) (i : Fin 3) : gam v x i ≠ 0 := by
  unfold gam; split_ifs <;> fin_cases i <;> simp [hx]

theorem conjEqLam (g' g : Fin 3 → K) (hg' : ∀ i, g' i ≠ 0) (hg : ∀ i, g i ≠ 0)
    (Ψ B' B : Matrix (Fin 3) (Fin 3) K) (c' c : K)
    (hΨ : Ψ.map θ = c' • (B' * Ψ) - c • (Ψ * B)) :
    (diagonal g' * Ψ * diagonal (fun i => (g i)⁻¹)).map θ =
      (c' • (diagonal g' * B' * diagonal (fun i => (g' i)⁻¹)) +
          diagonal (fun i => θ (g' i) / g' i)) * (diagonal g' * Ψ * diagonal (fun i => (g i)⁻¹)) -
        (diagonal g' * Ψ * diagonal (fun i => (g i)⁻¹)) *
          (c • (diagonal g * B * diagonal (fun i => (g i)⁻¹)) +
            diagonal (fun i => θ (g i) / g i)) := by
  have e : ∀ i j, θ (Ψ i j) = c' * ∑ k, B' i k * Ψ k j - c * ∑ k, Ψ i k * B k j := by
    intro i j
    have := congrFun (congrFun hΨ i) j
    simpa [Matrix.mul_apply] using this
  have hHgIdentity := hg' 0
  have hDetEqOne := hg' 1
  have hHgIdentity_2 := hg' 2
  have hg0 := hg 0
  have hg1 := hg 1
  have hg2 := hg 2
  ext i j
  simp only [map_apply, diagonal_mul, mul_diagonal, Matrix.sub_apply, Matrix.mul_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three, diagonal_apply,
    Derivation.leibniz, Derivation.leibniz_inv, e]
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, e, Derivation.leibniz_inv] <;> field_simp <;> ring

end Conj

end IsogenyEstimates.M.AddValuationWithTopTheory

namespace IsogenyEstimates.M.AddValuationWithTopTheory

open Matrix

section IsPrimeMvPolynomialCondition

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {v : AddValuation K (WithTop ℤ)}
  (θ : Derivation R K K) {π : K}

theorem polynomialIdentityEqZero : polynomialIdentity v (0 : K) = 0 := polynomialIdentityEqZero_11 (by simp)

theorem polynomialIdentityIdentity_64 : polynomialIdentity v (2 : K) = 2 := by
  rw [show (2 : K) = 1 + 1 by norm_num, polynomialIdentityIdentity_2 (by simp) (by simp), redEqOne]; norm_num

theorem matrixPolynomialIdentity_2 (hπ : θ π = π) (hValuationLtOne : v π = 1) (hO : ∀ g, 0 ≤ v g → 1 ≤ v (θ g))
    (h2 : v (2 : K) = 0) {x : K} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    AddValuationCondition_3 (v := v) (matrixInProof_904 v θ x) ∧ ((matrixInProof_904 v θ x).map (polynomialIdentity v)) ^ 3 = 0 := by
  have hx1Impl : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  have h2' : (0 : WithTop ℤ) ≤ v (2 : K) := h2.symm.le
  have memComplSingletonIff : (2 : K) ≠ 0 := by
    intro h; rw [h, AddValuation.map_zero] at h2; exact WithTop.top_ne_zero h2
  have hi2Impl : 0 ≤ v (2 : K)⁻¹ := by rw [AddValuation.map_inv, h2]; simp
  have hsub : θ (x - 1) = θ x := by simp
  have lx := contDiffAtEqDeriv θ hπ hValuationLtOne hO hx0
  have hHx1Identity := contDiffAtEqDeriv θ hπ hValuationLtOne hO hx1Impl
  by_cases hx : v x < 0
  · set lm := θ x / x with hlm
    set mu := θ x / (x - 1) with hmuImpl
    have hN : matrixInProof_904 v θ x = !![lm, mu, 0; -(lm * 2⁻¹), 0, mu * 2⁻¹; 0, -lm, -lm] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [matrixInProof_904, gam, hx, matrixInProof_135, matrixInProof_162, IsogenyEstimates.a, Matrix.mul_apply, Fin.sum_univ_three,
          Derivation.leibniz_inv, hlm, hmuImpl] <;> field_simp <;> ring
    have hLmNonneg : 0 ≤ v lm := lx
    have hMuNeZero : 0 ≤ v mu := by rw [hmuImpl, ← hsub]; exact hHx1Identity
    have hinv : 1 ≤ v (x - 1)⁻¹ := by
      rw [AddValuation.map_inv, v.map_sub_eq_of_lt_left (by rw [v.map_one]; exact hx)]
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hx)
      rw [← hn] at hx ⊢
      rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_one, WithTop.coe_le_coe]
      have : n < 0 := by exact_mod_cast hx
      omega
    have hdiff : 1 ≤ v (lm - mu) := by
      have e : lm - mu = -(lm * (x - 1)⁻¹) := by
        rw [hlm, hmuImpl]; field_simp; ring
      rw [e, AddValuation.map_neg, AddValuation.map_mul]
      calc (1 : WithTop ℤ) = 0 + 1 := by simp
        _ ≤ _ := add_le_add hLmNonneg hinv
    set h := polynomialIdentity v (lm * 2⁻¹) with hh
    have hl : polynomialIdentity v lm = 2 * h := by
      rw [hh, show lm = 2 * (lm * 2⁻¹) by field_simp, polynomialIdentityIdentity h2' (integrableGtMeasure hLmNonneg hi2Impl), polynomialIdentityIdentity_64]
      congr 1
      rw [show 2 * (lm * 2⁻¹) * 2⁻¹ = lm * 2⁻¹ by field_simp]
    have hPolynomialIdentityIdentity_19 : polynomialIdentity v lm = polynomialIdentity v mu := polynomialIdentityIdentity_46 hLmNonneg hMuNeZero hdiff
    have hm : polynomialIdentity v mu = 2 * h := hPolynomialIdentityIdentity_19 ▸ hl
    have houseInProof_8 : polynomialIdentity v (mu * 2⁻¹) = h := by
      rw [polynomialIdentityIdentity hMuNeZero hi2Impl, hh, polynomialIdentityIdentity hLmNonneg hi2Impl, hPolynomialIdentityIdentity_19]
    have e1 : polynomialIdentity v (-(lm * 2⁻¹)) = -h := redIdentity_7 (integrableGtMeasure hLmNonneg hi2Impl)
    have e2 : polynomialIdentity v (-lm) = -(2 * h) := by rw [redIdentity_7 hLmNonneg, hl]
    have hR : (matrixInProof_904 v θ x).map (polynomialIdentity v) = !![2 * h, 2 * h, 0; -h, 0, h; 0, -(2 * h), -(2 * h)] := by
      rw [hN]; ext i j
      fin_cases i <;> fin_cases j <;> simp [hl, hm, houseInProof_8, e1, e2, polynomialIdentityEqZero]
    refine ⟨?_, ?_⟩
    · intro i j
      rw [hN]
      fin_cases i <;> fin_cases j <;>
        first | exact hLmNonneg | exact hMuNeZero | exact valueNonneg_307 (integrableGtMeasure hLmNonneg hi2Impl) | exact integrableGtMeasure hMuNeZero hi2Impl | exact valueNonneg_307 hLmNonneg | simp
    · rw [hR]; ext i j
      fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  · set nu := θ x * IsogenyEstimates.a x with hnuImpl
    have hN : matrixInProof_904 v θ x = !![0, 2 * nu, 0; -(θ x * 2⁻¹), 0, nu; 0, -θ x, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [matrixInProof_904, gam, hx, matrixInProof_135, matrixInProof_162, Matrix.mul_apply, Fin.sum_univ_three, hnuImpl] <;>
        first | ring1 | simp [memComplSingletonIff]
    have hAevalIdentity_30 : 1 ≤ v (θ x) := hO x (not_lt.1 hx)
    have hLeTransIdentity_132 : 0 ≤ v (θ x) := le_trans zero_le_one hAevalIdentity_30
    have hDerivativeLeMul : 0 ≤ v nu := by
      have e : nu = 2⁻¹ * (θ (x - 1) / (x - 1) - θ x / x) := by
        rw [hsub, hnuImpl]; unfold IsogenyEstimates.a; field_simp; ring
      rw [e, sub_eq_add_neg]
      exact integrableGtMeasure hi2Impl (addNonneg_2 hHx1Identity (valueNonneg_307 lx))
    have e1 : polynomialIdentity v (-(θ x * 2⁻¹)) = 0 := by
      refine polynomialIdentityEqZero_11 ?_
      rw [AddValuation.map_neg, AddValuation.map_mul]
      calc (1 : WithTop ℤ) = 1 + 0 := by simp
        _ ≤ _ := add_le_add hAevalIdentity_30 hi2Impl
    have e2 : polynomialIdentity v (-θ x) = 0 := polynomialIdentityEqZero_11 (by rwa [AddValuation.map_neg])
    have e3Impl : polynomialIdentity v (2 * nu) = 2 * polynomialIdentity v nu := by rw [polynomialIdentityIdentity h2' hDerivativeLeMul, polynomialIdentityIdentity_64]
    have hR : (matrixInProof_904 v θ x).map (polynomialIdentity v) = !![0, 2 * polynomialIdentity v nu, 0; 0, 0, polynomialIdentity v nu; 0, 0, 0] := by
      rw [hN]; ext i j
      fin_cases i <;> fin_cases j <;> simp [e1, e2, e3Impl, polynomialIdentityEqZero]
    refine ⟨?_, ?_⟩
    · intro i j
      rw [hN]
      fin_cases i <;> fin_cases j <;>
        first | exact hDerivativeLeMul | exact integrableGtMeasure h2' hDerivativeLeMul | exact valueNonneg_307 hLeTransIdentity_132 | exact valueNonneg_307 (integrableGtMeasure hLeTransIdentity_132 hi2Impl) | simp
    · rw [hR]; ext i j
      fin_cases i <;> fin_cases j <;> simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

end IsPrimeMvPolynomialCondition

end IsogenyEstimates.M.AddValuationWithTopTheory

namespace IsogenyEstimates.M.AddValuationWithTopTheory

open Matrix

section Loc

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {v : AddValuation K (WithTop ℤ)}
  (θ : Derivation R K K) {π : K}

theorem gamNonneg (hπ : θ π = π) (hValuationLtOne : v π = 1) (hO : ∀ g, 0 ≤ v g → 1 ≤ v (θ g))
    (hn : ∀ n : ℕ, n ≠ 0 → v (n : K) = 0) {l l' : K} (hAlgebraMapNeZero : l ≠ 0) (hl1Impl : l ≠ 1)
    (hValueNeZero_41 : l' ≠ 0) (hOneDistinct_3 : l' ≠ 1) (Ψ : Matrix (Fin 3) (Fin 3) K)
    (hΨ : Ψ.map θ = θ l' • (matrixInProof_135 l' * Ψ) - θ l • (Ψ * matrixInProof_135 l)) :
    0 ≤ v (gam v l' 0 * Ψ 0 2 * (gam v l 2)⁻¹) := by
  have h2 : v (2 : K) = 0 := by simpa using hn 2 (by norm_num)
  obtain ⟨hA, hA3⟩ := matrixPolynomialIdentity_2 θ hπ hValuationLtOne hO h2 hValueNeZero_41 hOneDistinct_3
  obtain ⟨hB, frameInProof_3⟩ := matrixPolynomialIdentity_2 θ hπ hValuationLtOne hO h2 hAlgebraMapNeZero hl1Impl
  have heq := conjEqLam θ (gam v l') (gam v l) (gamNeTop_2 hValueNeZero_41) (gamNeTop_2 hAlgebraMapNeZero) Ψ (matrixInProof_135 l') (matrixInProof_135 l)
    (θ l') (θ l) hΨ
  have hY := polynomialIdentityWithTop θ hπ hValuationLtOne hO hn _ _ _ hA hB hA3 frameInProof_3
    (show _ = matrixInProof_904 v θ l' * _ - _ * matrixInProof_904 v θ l from heq) 0 2
  simpa [diagonal_mul, mul_diagonal] using hY

end Loc

end IsogenyEstimates.M.AddValuationWithTopTheory
