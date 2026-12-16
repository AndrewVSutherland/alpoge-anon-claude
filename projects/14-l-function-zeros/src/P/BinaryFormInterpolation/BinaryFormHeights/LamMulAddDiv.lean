module
public import P.BinaryFormInterpolation.BinaryFormHeights.ToFSub2

@[expose] public section

noncomputable section
open Polynomial Finset
open scoped BigOperators NumberField

namespace ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights.SuccDivMulAddDivTheory

variable {L : Type} [Field L] [NumberField L]

def mvPowerSeriesDvdDiagonal (x : 𝓞 L) : ℝ := NumberField.house (x : L)

theorem valueNonneg_158 (x : 𝓞 L) : 0 ≤ mvPowerSeriesDvdDiagonal x := NumberField.house_nonneg _

theorem valueEqZero_1237 : mvPowerSeriesDvdDiagonal (0 : 𝓞 L) = 0 := by
  simp [mvPowerSeriesDvdDiagonal, NumberField.house]

theorem oneIdentity_449 : mvPowerSeriesDvdDiagonal (1 : 𝓞 L) = 1 := by
  simpa [mvPowerSeriesDvdDiagonal] using NumberField.house_pow (0 : L) 0

theorem hasSumGtMul (x y : 𝓞 L) : mvPowerSeriesDvdDiagonal (x * y) ≤ mvPowerSeriesDvdDiagonal x * mvPowerSeriesDvdDiagonal y := by
  simpa [mvPowerSeriesDvdDiagonal] using NumberField.house_mul_le (x : L) (y : L)

theorem addBound_622 (x y : 𝓞 L) : mvPowerSeriesDvdDiagonal (x + y) ≤ mvPowerSeriesDvdDiagonal x + mvPowerSeriesDvdDiagonal y := by
  simpa [mvPowerSeriesDvdDiagonal] using NumberField.house_add_le (x : L) (y : L)

theorem numberFieldHouseEq (x : 𝓞 L) : mvPowerSeriesDvdDiagonal (-x) = mvPowerSeriesDvdDiagonal x := by
  simp [mvPowerSeriesDvdDiagonal, NumberField.house]

def linearIndependentMemSubmodule (P : (𝓞 L)[X]) (k D m : ℕ) : (𝓞 L)[X] := P ^ ((D - m) / k) * X ^ m

def OfEquivEquivCondition (P : (𝓞 L)[X]) (k D : ℕ) (B : ℝ) (G : (𝓞 L)[X]) : Prop :=
  ∃ q : ℕ → 𝓞 L, G = ∑ m ∈ range (D + 1), C (q m) * linearIndependentMemSubmodule P k D m ∧ ∑ m ∈ range (D + 1), mvPowerSeriesDvdDiagonal (q m) ≤ B

variable {P : (𝓞 L)[X]} {k D : ℕ}

theorem OfEquivEquivCondition.mono {B B' : ℝ} {G : (𝓞 L)[X]} (h : OfEquivEquivCondition P k D B G) (hB : B ≤ B') : OfEquivEquivCondition P k D B' G := by
  obtain ⟨q, hq, hb⟩ := h
  exact ⟨q, hq, hb.trans hB⟩

theorem wittVector_12 : OfEquivEquivCondition P k D 0 0 :=
  ⟨fun _ => 0, by simp, by simp [valueEqZero_1237]⟩

theorem OfEquivEquivCondition.add {B₁ B₂ : ℝ} {G₁ G₂ : (𝓞 L)[X]} (h₁ : OfEquivEquivCondition P k D B₁ G₁) (h₂ : OfEquivEquivCondition P k D B₂ G₂) :
    OfEquivEquivCondition P k D (B₁ + B₂) (G₁ + G₂) := by
  obtain ⟨q₁, e₁, b₁⟩ := h₁
  obtain ⟨q₂, e₂, b₂⟩ := h₂
  refine ⟨fun m => q₁ m + q₂ m, ?_, ?_⟩
  · rw [e₁, e₂, ← sum_add_distrib]
    exact sum_congr rfl fun m _ => by rw [C_add, add_mul]
  · calc ∑ m ∈ range (D + 1), mvPowerSeriesDvdDiagonal (q₁ m + q₂ m) ≤ ∑ m ∈ range (D + 1), (mvPowerSeriesDvdDiagonal (q₁ m) + mvPowerSeriesDvdDiagonal (q₂ m)) :=
          sum_le_sum fun m _ => addBound_622 _ _
      _ = ∑ m ∈ range (D + 1), mvPowerSeriesDvdDiagonal (q₁ m) + ∑ m ∈ range (D + 1), mvPowerSeriesDvdDiagonal (q₂ m) := sum_add_distrib
      _ ≤ B₁ + B₂ := add_le_add b₁ b₂

theorem OfEquivEquivCondition.smul {B : ℝ} {G : (𝓞 L)[X]} (c : 𝓞 L) (h : OfEquivEquivCondition P k D B G) :
    OfEquivEquivCondition P k D (mvPowerSeriesDvdDiagonal c * B) (C c * G) := by
  obtain ⟨q, e, b⟩ := h
  refine ⟨fun m => c * q m, ?_, ?_⟩
  · rw [e, mul_sum]
    exact sum_congr rfl fun m _ => by rw [C_mul, mul_assoc]
  · calc ∑ m ∈ range (D + 1), mvPowerSeriesDvdDiagonal (c * q m) ≤ ∑ m ∈ range (D + 1), mvPowerSeriesDvdDiagonal c * mvPowerSeriesDvdDiagonal (q m) :=
          sum_le_sum fun m _ => hasSumGtMul _ _
      _ = mvPowerSeriesDvdDiagonal c * ∑ m ∈ range (D + 1), mvPowerSeriesDvdDiagonal (q m) := (mul_sum _ _ _).symm
      _ ≤ mvPowerSeriesDvdDiagonal c * B := mul_le_mul_of_nonneg_left b (valueNonneg_158 c)

theorem sumEqSingleHm {m : ℕ} (hm : m ≤ D) : OfEquivEquivCondition P k D 1 (linearIndependentMemSubmodule P k D m) := by
  refine ⟨fun m' => if m' = m then 1 else 0, ?_, ?_⟩
  · rw [sum_eq_single m]
    · simp
    · intro m' _ hm'
      simp [hm']
    · intro h
      exact absurd (mem_range.2 (by omega)) h
  · rw [sum_eq_single m]
    · simp [oneIdentity_449]
    · intro m' _ hm'
      simp [hm', valueEqZero_1237]
    · intro h
      exact absurd (mem_range.2 (by omega)) h

theorem OfEquivEquivCondition.mprInProof {ι : Type*} (s : Finset ι) {B : ι → ℝ} {G : ι → (𝓞 L)[X]}
    (h : ∀ i ∈ s, OfEquivEquivCondition P k D (B i) (G i)) : OfEquivEquivCondition P k D (∑ i ∈ s, B i) (∑ i ∈ s, G i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using (wittVector_12 : OfEquivEquivCondition P k D 0 0)
  · intro a s ha ih h
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem addIdentity_848 {k t : ℕ} (hk : 0 < k) (h : (t + 1) / k ≠ t / k) :
    (t + 1) / k = t / k + 1 ∧ ∀ l < k, (t - l) / k = t / k := by
  have hd : k ∣ t + 1 := by
    by_contra hd
    exact h (by rw [Nat.succ_div]; simp [hd])
  obtain ⟨c, hc⟩ := hd
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
  obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc0
  rw [Nat.mul_succ] at hc
  have e : t = k * c' + (k - 1) := by omega
  have hq : t / k = c' := by
    rw [e, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega), add_zero]
  refine ⟨?_, fun l hl => ?_⟩
  · rw [hc, hq, show k * c' + k = k * (c' + 1) by ring, Nat.mul_div_cancel_left _ hk]
  · rw [show t - l = k * c' + (k - 1 - l) by omega, Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega), hq,
      add_zero]

theorem sumMemRange_14 (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {m : ℕ} (hm : m ≤ D) (a b : 𝓞 L) :
    OfEquivEquivCondition P k (D + 1) (mvPowerSeriesDvdDiagonal π₀ * mvPowerSeriesDvdDiagonal a + mvPowerSeriesDvdDiagonal b * (mvPowerSeriesDvdDiagonal π₀ + 1 + ∑ l ∈ range k, mvPowerSeriesDvdDiagonal (lam l)))
      (C π₀ * linearIndependentMemSubmodule P k D m * (C a * X + C b)) := by
  have e1 : linearIndependentMemSubmodule P k (D + 1) (m + 1) = P ^ ((D - m) / k) * X ^ (m + 1) := by
    simp only [linearIndependentMemSubmodule, show D + 1 - (m + 1) = D - m by omega]
  have split : C π₀ * linearIndependentMemSubmodule P k D m * (C a * X + C b) =
      C (π₀ * a) * linearIndependentMemSubmodule P k (D + 1) (m + 1) + C b * (C π₀ * linearIndependentMemSubmodule P k D m) := by
    rw [e1]
    simp only [linearIndependentMemSubmodule, C_mul, pow_succ]
    ring
  rw [split]
  have h1 : OfEquivEquivCondition P k (D + 1) (mvPowerSeriesDvdDiagonal (π₀ * a) * 1) (C (π₀ * a) * linearIndependentMemSubmodule P k (D + 1) (m + 1)) :=
    (sumEqSingleHm (by omega)).smul _
  have hS : 0 ≤ ∑ l ∈ range k, mvPowerSeriesDvdDiagonal (lam l) := sum_nonneg fun l _ => valueNonneg_158 (lam l)
  have etaleLam : D + 1 - m = D - m + 1 := by omega
  by_cases hj : (D - m + 1) / k = (D - m) / k
  · have e2 : C b * (C π₀ * linearIndependentMemSubmodule P k D m) = C (b * π₀) * linearIndependentMemSubmodule P k (D + 1) m := by
      simp only [linearIndependentMemSubmodule, etaleLam, hj, C_mul]
      ring
    rw [e2]
    refine (h1.add ((sumEqSingleHm (by omega)).smul (b * π₀))).mono ?_
    have := hasSumGtMul π₀ a
    have := hasSumGtMul b π₀
    have := valueNonneg_158 b
    have := valueNonneg_158 π₀
    nlinarith
  · obtain ⟨hupImpl, hlowImpl⟩ := addIdentity_848 (by omega) hj
    have hgeImpl : k ≤ D - m + 1 := by
      by_contra hlt
      have h0 : (D - m + 1) / k = 0 := Nat.div_eq_of_lt (by omega)
      rw [h0] at hupImpl
      exact absurd hupImpl.symm (Nat.succ_ne_zero _)
    have hπ : C π₀ = P - X * ∑ l ∈ range k, C (lam l) * X ^ l := by
      rw [hP]
      ring
    have hsum : ∑ l ∈ range k, C (-lam l) * linearIndependentMemSubmodule P k (D + 1) (m + 1 + l) =
        -((X * ∑ l ∈ range k, C (lam l) * X ^ l) * (P ^ ((D - m) / k) * X ^ m)) := by
      rw [mul_sum, sum_mul, ← sum_neg_distrib]
      refine sum_congr rfl fun l hl => ?_
      have hl' : l < k := mem_range.1 hl
      simp only [linearIndependentMemSubmodule, show D + 1 - (m + 1 + l) = D - m - l by omega, hlowImpl l hl', C_neg]
      ring
    have e3Impl : C π₀ * linearIndependentMemSubmodule P k D m =
        linearIndependentMemSubmodule P k (D + 1) m + ∑ l ∈ range k, C (-lam l) * linearIndependentMemSubmodule P k (D + 1) (m + 1 + l) := by
      rw [hsum]
      simp only [linearIndependentMemSubmodule, etaleLam, hupImpl]
      rw [hπ]
      ring
    rw [e3Impl]
    have h2 : OfEquivEquivCondition P k (D + 1) (1 + ∑ l ∈ range k, mvPowerSeriesDvdDiagonal (-lam l) * 1)
        (linearIndependentMemSubmodule P k (D + 1) m + ∑ l ∈ range k, C (-lam l) * linearIndependentMemSubmodule P k (D + 1) (m + 1 + l)) :=
      (sumEqSingleHm (by omega)).add (OfEquivEquivCondition.mprInProof _ fun l hl =>
        (sumEqSingleHm (by have := mem_range.1 hl; omega)).smul _)
    refine (h1.add (h2.smul b)).mono ?_
    simp only [mul_one, numberFieldHouseEq]
    have := hasSumGtMul π₀ a
    have := valueNonneg_158 b
    have := valueNonneg_158 π₀
    nlinarith

theorem OfEquivEquivCondition.polynomialIdentity_2 (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {B K : ℝ} {G : (𝓞 L)[X]}
    (h : OfEquivEquivCondition P k D B G) (a b : 𝓞 L)
    (hK : mvPowerSeriesDvdDiagonal π₀ * mvPowerSeriesDvdDiagonal a + mvPowerSeriesDvdDiagonal b * (mvPowerSeriesDvdDiagonal π₀ + 1 + ∑ l ∈ range k, mvPowerSeriesDvdDiagonal (lam l)) ≤ K) :
    OfEquivEquivCondition P k (D + 1) (B * K) (C π₀ * G * (C a * X + C b)) := by
  obtain ⟨q, e, hb⟩ := h
  have hK0 : 0 ≤ K := le_trans (add_nonneg (mul_nonneg (valueNonneg_158 _) (valueNonneg_158 _))
    (mul_nonneg (valueNonneg_158 _) (add_nonneg (add_nonneg (valueNonneg_158 _) zero_le_one)
      (sum_nonneg fun l _ => valueNonneg_158 (lam l))))) hK
  have e' : C π₀ * G * (C a * X + C b) =
      ∑ m ∈ range (D + 1), C (q m) * (C π₀ * linearIndependentMemSubmodule P k D m * (C a * X + C b)) := by
    rw [e, mul_sum, sum_mul]
    exact sum_congr rfl fun m _ => by ring
  rw [e']
  refine (OfEquivEquivCondition.mprInProof _ fun m hm =>
    ((sumMemRange_14 hk hP (Nat.lt_succ_iff.mp (mem_range.mp hm)) a b).mono hK).smul (q m)).mono ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right hb hK0

def InlCondition (P : (𝓞 L)[X]) (k D : ℕ) (π₀ : 𝓞 L) (B : ℝ) (F : (𝓞 L)[X]) : Prop :=
  OfEquivEquivCondition P k D B (C π₀ ^ D * F)

theorem repEqOne (π₀ : 𝓞 L) : InlCondition P k 0 π₀ 1 1 := by
  have := sumEqSingleHm (P := P) (k := k) (D := 0) (m := 0) le_rfl
  simpa [InlCondition, linearIndependentMemSubmodule] using this

theorem InlCondition.mulIdentity_280 (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {B K : ℝ} {F : (𝓞 L)[X]}
    (h : InlCondition P k D π₀ B F) (a b : 𝓞 L)
    (hK : mvPowerSeriesDvdDiagonal π₀ * mvPowerSeriesDvdDiagonal a + mvPowerSeriesDvdDiagonal b * (mvPowerSeriesDvdDiagonal π₀ + 1 + ∑ l ∈ range k, mvPowerSeriesDvdDiagonal (lam l)) ≤ K) :
    InlCondition P k (D + 1) π₀ (B * K) (F * (C a * X + C b)) := by
  have := OfEquivEquivCondition.polynomialIdentity_2 hk hP h a b hK
  unfold InlCondition
  convert this using 1
  rw [pow_succ]
  ring

theorem InlCondition.zeroMulPowZero (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {B K : ℝ} {F : (𝓞 L)[X]}
    (h : InlCondition P k D π₀ B F) (a b : 𝓞 L)
    (hK : mvPowerSeriesDvdDiagonal π₀ * mvPowerSeriesDvdDiagonal a + mvPowerSeriesDvdDiagonal b * (mvPowerSeriesDvdDiagonal π₀ + 1 + ∑ l ∈ range k, mvPowerSeriesDvdDiagonal (lam l)) ≤ K) (n : ℕ) :
    InlCondition P k (D + n) π₀ (B * K ^ n) (F * (C a * X + C b) ^ n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have := ih.mulIdentity_280 hk hP a b hK
    rw [← add_assoc, pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    exact this

theorem InlCondition.inlConditionMemPow (hk : 1 ≤ k) {π₀ : 𝓞 L} {lam : ℕ → 𝓞 L}
    (hP : P = C π₀ + X * ∑ l ∈ range k, C (lam l) * X ^ l) {K : ℝ} {ι : Type*} (s : Finset ι)
    (a b : ι → 𝓞 L)
    (hK : ∀ i ∈ s, mvPowerSeriesDvdDiagonal π₀ * mvPowerSeriesDvdDiagonal (a i) + mvPowerSeriesDvdDiagonal (b i) * (mvPowerSeriesDvdDiagonal π₀ + 1 + ∑ l ∈ range k, mvPowerSeriesDvdDiagonal (lam l)) ≤ K)
    (n : ℕ) {B : ℝ} {F : (𝓞 L)[X]} (h : InlCondition P k D π₀ B F) :
    InlCondition P k (D + s.card * n) π₀ (B * K ^ (s.card * n)) (F * ∏ i ∈ s, (C (a i) * X + C (b i)) ^ n) := by
  classical
  revert hK
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using h
  · intro i s hi ih hK
    have h' := (ih fun j hj => hK j (mem_insert_of_mem hj)).zeroMulPowZero hk hP (a i) (b i)
      (hK i (mem_insert_self i s)) n
    have e1 : D + (s.card + 1) * n = D + s.card * n + n := by ring
    have e2 : B * K ^ ((s.card + 1) * n) = B * K ^ (s.card * n) * K ^ n := by ring
    have e3Impl : F * ((C (a i) * X + C (b i)) ^ n * ∏ j ∈ s, (C (a j) * X + C (b j)) ^ n) =
        F * (∏ j ∈ s, (C (a j) * X + C (b j)) ^ n) * (C (a i) * X + C (b i)) ^ n := by ring
    rw [Finset.card_insert_of_notMem hi, prod_insert hi, e1, e2, e3Impl]
    exact h'

theorem coeffLeCard_3 {ι : Type*} (s : Finset ι) (a b : ι → 𝓞 L) {H : ℝ} (hH : 0 ≤ H)
    (ha : ∀ i ∈ s, mvPowerSeriesDvdDiagonal (a i) ≤ H) (hb : ∀ i ∈ s, mvPowerSeriesDvdDiagonal (b i) ≤ H) (l : ℕ) :
    mvPowerSeriesDvdDiagonal ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff l) ≤ (2 * H) ^ s.card := by
  classical
  revert ha hb l
  refine Finset.induction_on s ?_ ?_
  · intro _ _ l
    rcases l with _ | l
    · simp [oneIdentity_449]
    · simp [coeff_one, valueEqZero_1237]
  · intro i s hi ih ha hb l
    have hG := ih (fun j hj => ha j (mem_insert_of_mem hj)) (fun j hj => hb j (mem_insert_of_mem hj))
    rw [prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
    have hM : 0 ≤ (2 * H) ^ s.card := pow_nonneg (by linarith) _
    have e : ((C (a i) * X + C (b i)) * ∏ j ∈ s, (C (a j) * X + C (b j))).coeff l =
        a i * (X * ∏ j ∈ s, (C (a j) * X + C (b j))).coeff l +
          b i * (∏ j ∈ s, (C (a j) * X + C (b j))).coeff l := by
      rw [add_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_C_mul]
    have hX : mvPowerSeriesDvdDiagonal ((X * ∏ j ∈ s, (C (a j) * X + C (b j))).coeff l) ≤ (2 * H) ^ s.card := by
      rcases l with _ | l
      · rw [coeff_X_mul_zero, valueEqZero_1237]
        exact hM
      · rw [coeff_X_mul]
        exact hG l
    rw [e]
    have hvImpl := hG l
    generalize (X * ∏ j ∈ s, (C (a j) * X + C (b j))).coeff l = u at hX ⊢
    generalize (∏ j ∈ s, (C (a j) * X + C (b j))).coeff l = v at hvImpl ⊢
    calc mvPowerSeriesDvdDiagonal (a i * u + b i * v) ≤ mvPowerSeriesDvdDiagonal (a i * u) + mvPowerSeriesDvdDiagonal (b i * v) := addBound_622 _ _
      _ ≤ mvPowerSeriesDvdDiagonal (a i) * mvPowerSeriesDvdDiagonal u + mvPowerSeriesDvdDiagonal (b i) * mvPowerSeriesDvdDiagonal v := add_le_add (hasSumGtMul _ _) (hasSumGtMul _ _)
      _ ≤ H * (2 * H) ^ s.card + H * (2 * H) ^ s.card :=
          add_le_add (mul_le_mul (ha i (mem_insert_self i s)) hX (valueNonneg_158 _) hH)
            (mul_le_mul (hb i (mem_insert_self i s)) hvImpl (valueNonneg_158 _) hH)
      _ = (2 * H) ^ s.card * (2 * H) := by ring

theorem natDegreeLeCard_3 {ι : Type*} (s : Finset ι) (a b : ι → 𝓞 L) :
    (∏ i ∈ s, (C (a i) * X + C (b i))).natDegree ≤ s.card := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro i s hi ih
  rw [prod_insert hi, Finset.card_insert_of_notMem hi]
  have h1 := natDegree_linear_le (a := a i) (b := b i)
  exact natDegree_mul_le.trans (by omega)

theorem pEqCoeff {p : (𝓞 L)[X]} (hp : p.natDegree ≤ k) :
    p = C (p.coeff 0) + X * ∑ l ∈ range k, C (p.coeff (l + 1)) * X ^ l := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)]
  rw [sum_range_succ', pow_zero, mul_one, add_comm, mul_sum]
  congr 1
  exact sum_congr rfl fun l _ => by ring

def arithmeticInProof_113 (H : ℝ) (k : ℕ) : ℝ := H * (2 * (2 * H) ^ k + 1 + k * (2 * H) ^ k)

theorem coeffLeCard {ι : Type*} (s : Finset ι) (a b : ι → 𝓞 L) {H : ℝ} (hH : 0 ≤ H)
    (ha : ∀ i ∈ s, mvPowerSeriesDvdDiagonal (a i) ≤ H) (hb : ∀ i ∈ s, mvPowerSeriesDvdDiagonal (b i) ≤ H) {a' b' : 𝓞 L} (ha' : mvPowerSeriesDvdDiagonal a' ≤ H)
    (hb' : mvPowerSeriesDvdDiagonal b' ≤ H) :
    mvPowerSeriesDvdDiagonal ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff 0) * mvPowerSeriesDvdDiagonal a' + mvPowerSeriesDvdDiagonal b' *
             (mvPowerSeriesDvdDiagonal ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff 0) + 1 +
               ∑ l ∈ range s.card, mvPowerSeriesDvdDiagonal ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff (l + 1))) ≤
      arithmeticInProof_113 H s.card := by
  have hc := coeffLeCard_3 s a b hH ha hb
  have hsum : ∑ l ∈ range s.card, mvPowerSeriesDvdDiagonal ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff (l + 1)) ≤
      s.card * (2 * H) ^ s.card := by
    calc _ ≤ ∑ _l ∈ range s.card, (2 * H) ^ s.card := sum_le_sum fun l _ => hc (l + 1)
      _ = s.card * (2 * H) ^ s.card := by simp
  have h0 := hc 0
  have hM : 0 ≤ (2 * H) ^ s.card := pow_nonneg (by linarith) _
  have hnn : 0 ≤ mvPowerSeriesDvdDiagonal ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff 0) + 1 +
      ∑ l ∈ range s.card, mvPowerSeriesDvdDiagonal ((∏ i ∈ s, (C (a i) * X + C (b i))).coeff (l + 1)) :=
    add_nonneg (add_nonneg (valueNonneg_158 _) zero_le_one) (sum_nonneg fun l _ => valueNonneg_158 _)
  calc _ ≤ (2 * H) ^ s.card * H + H * ((2 * H) ^ s.card + 1 + s.card * (2 * H) ^ s.card) :=
        add_le_add (mul_le_mul h0 ha' (valueNonneg_158 _) hM)
          (mul_le_mul hb' (by linarith) hnn hH)
    _ = arithmeticInProof_113 H s.card := by unfold arithmeticInProof_113; ring

end ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights.SuccDivMulAddDivTheory
