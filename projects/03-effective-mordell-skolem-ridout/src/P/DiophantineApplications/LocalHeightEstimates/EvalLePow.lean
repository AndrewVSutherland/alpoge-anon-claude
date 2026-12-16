module
public import P.DiophantineApplications.LocalHeightEstimates.MatrixDerivative
public import P.DiophantineApplications.SuperellipticHeights.HeightOneSpectrum

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement

section SubmoduleUnivCondition_2
variable {F : Type} [Field F] [NumberField F]

private theorem logLeOne_6 : Real.log 2 ≤ 1 := by
  have := Real.log_two_lt_d9
  norm_num at this
  linarith

private theorem sumLeLog_3 {ι : Type} (s : Finset ι) (f : ι → F) :
    ht (∑ i ∈ s, f i) ≤ ∑ i ∈ s, (ht (f i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [addLeLog_2 (f a) (∑ i ∈ s, f i)]

private theorem logBound_77 (n : ℕ) : ht (n : F) ≤ n := by
  have h := natAbsBound (F := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  rw [h]
  have h1 : (0 : ℝ) < max |((n : ℤ) : ℝ)| 1 := lt_max_of_lt_right one_pos
  refine (Real.log_le_sub_one_of_pos h1).trans ?_
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg n)]
  rcases le_total (n : ℝ) 1 with h2 | h2
  · rw [max_eq_right h2]; simp
  · rw [max_eq_left h2]; linarith

private def SizePolyCentreClassesData (H : ℝ) (p : F[X]) (s : ℕ) : Prop :=
  p.natDegree ≤ s ∧ ∀ j, ht (p.coeff j) ≤ s * (1 + H)

private theorem SizePolyCentreClassesData.mono {H : ℝ} (hH : 0 ≤ H) {p : F[X]} {s s' : ℕ} (h : SizePolyCentreClassesData H p s)
    (hs : s ≤ s') : SizePolyCentreClassesData H p s' :=
  ⟨h.1.trans hs, fun j => (h.2 j).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by linarith))⟩

private theorem SizePolyCentreClassesData.C {H : ℝ} {x : F} {s : ℕ} (hx : ht x ≤ s * (1 + H)) :
    SizePolyCentreClassesData H (Polynomial.C x) s := by
  refine ⟨by simp, fun j => ?_⟩
  rw [coeff_C]
  split_ifs
  · exact hx
  · rw [valueEqZero_19]; exact (valueNonneg_2 x).trans hx

private theorem SizePolyCentreClassesData.existsCharZeroIsAlgClosed {H : ℝ} {p : F[X]} {s : ℕ} (h : SizePolyCentreClassesData H p s) : SizePolyCentreClassesData H (-p) s :=
  ⟨by rw [natDegree_neg]; exact h.1, fun j => by rw [coeff_neg, unfoldLogHeightEq_2]; exact h.2 j⟩

private theorem SizePolyCentreClassesData.add {H : ℝ} (hH : 0 ≤ H) {p q : F[X]} {a b : ℕ} (hp : SizePolyCentreClassesData H p a)
    (hq : SizePolyCentreClassesData H q b) : SizePolyCentreClassesData H (p + q) (a + b + 1) := by
  refine ⟨(natDegree_add_le _ _).trans (max_le (by have := hp.1; omega) (by have := hq.1; omega)),
    fun j => ?_⟩
  rw [coeff_add]
  have h1 := addLeLog_2 (p.coeff j) (q.coeff j)
  have h2 := logLeOne_6
  have h3 := hp.2 j
  have h4 := hq.2 j
  push_cast
  nlinarith

private theorem SizePolyCentreClassesData.intermediateFieldGt {H : ℝ} (hH : 0 ≤ H) {p q : F[X]} {a b : ℕ} (hp : SizePolyCentreClassesData H p a)
    (hq : SizePolyCentreClassesData H q b) : SizePolyCentreClassesData H (p - q) (a + b + 1) := by
  rw [sub_eq_add_neg]
  exact hp.add hH hq.existsCharZeroIsAlgClosed

private theorem SizePolyCentreClassesData.mul {H : ℝ} (hH : 0 ≤ H) {p q : F[X]} {a b : ℕ} (hp : SizePolyCentreClassesData H p a)
    (hq : SizePolyCentreClassesData H q b) : SizePolyCentreClassesData H (p * q) ((a + b + 1) ^ 2) := by
  have hpd := hp.1
  have hNatDegreeStrictBound := hq.1
  refine ⟨?_, fun j => ?_⟩
  · calc (p * q).natDegree ≤ p.natDegree + q.natDegree := natDegree_mul_le
      _ ≤ a + b := by omega
      _ ≤ (a + b + 1) ^ 2 := by nlinarith
  · rcases le_or_gt j (a + b) with hj | hj
    · rw [coeff_mul]
      refine (sumLeLog_3 _ _).trans ?_
      have hcard : ((Finset.HasAntidiagonal.antidiagonal j).card : ℝ) ≤ a + b + 1 := by
        rw [Finset.Nat.card_antidiagonal]
        exact_mod_cast (by omega : j + 1 ≤ a + b + 1)
      have htermImpl : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal j,
          ht (p.coeff x.1 * q.coeff x.2) + Real.log 2 ≤ (a + b + 1 : ℝ) * (1 + H) := by
        intro x _
        have h1 := mulLeAdd_2 (p.coeff x.1) (q.coeff x.2)
        have h2 := hp.2 x.1
        have h3 := hq.2 x.2
        have h4 := logLeOne_6
        nlinarith
      have hpos : (0 : ℝ) ≤ (a + b + 1 : ℝ) * (1 + H) := by positivity
      calc _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal j, ((a + b + 1 : ℝ) * (1 + H)) :=
            Finset.sum_le_sum htermImpl
        _ = (Finset.HasAntidiagonal.antidiagonal j).card * ((a + b + 1 : ℝ) * (1 + H)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (a + b + 1 : ℝ) * ((a + b + 1 : ℝ) * (1 + H)) :=
          mul_le_mul_of_nonneg_right hcard hpos
        _ = (((a + b + 1) ^ 2 : ℕ) : ℝ) * (1 + H) := by push_cast; ring
    · rw [coeff_eq_zero_of_natDegree_lt (by
        calc (p * q).natDegree ≤ p.natDegree + q.natDegree := natDegree_mul_le
          _ < j := by omega), valueEqZero_19]
      positivity

private theorem SizePolyCentreClassesData.derivPowerSeries {H : ℝ} (hH : 0 ≤ H) {p : F[X]} {a : ℕ} (hp : SizePolyCentreClassesData H p a) :
    SizePolyCentreClassesData H (Polynomial.derivative p) (2 * a) := by
  have hpd := hp.1
  refine ⟨(natDegree_derivative_le p).trans (by omega), fun j => ?_⟩
  rw [coeff_derivative]
  rcases le_or_gt (j + 1) a with hj | hj
  · have h1 := mulLeAdd_2 (p.coeff (j + 1)) ((j : F) + 1)
    have h2 : ht ((j : F) + 1) ≤ a := by
      have := logBound_77 (F := F) (j + 1)
      push_cast at this
      exact this.trans (by exact_mod_cast hj)
    have h3 := hp.2 (j + 1)
    have h4 : (a : ℝ) ≤ a * (1 + H) := by nlinarith
    push_cast
    linarith
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, valueEqZero_19]
    positivity

private theorem SizePolyCentreClassesData.mprInProof {H : ℝ} (hH : 0 ≤ H) {ι : Type} (s : Finset ι) (f : ι → F[X]) {a : ℕ}
    (hf : ∀ i ∈ s, SizePolyCentreClassesData H (f i) a) : SizePolyCentreClassesData H (∑ i ∈ s, f i) (s.card * (a + 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, fun j => by simp⟩
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
    have h1 := hf x (Finset.mem_insert_self _ _)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact (h1.add hH h2).mono hH (by nlinarith)

private theorem SizePolyCentreClassesData.inlMemInr {H : ℝ} (hH : 0 ≤ H) {ι : Type} (s : Finset ι) (f : ι → F[X]) {a : ℕ}
    (hf : ∀ i ∈ s, SizePolyCentreClassesData H (f i) a) : SizePolyCentreClassesData H (∏ i ∈ s, f i) ((a + 4) ^ (3 ^ s.card)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero, pow_one]
    rw [← Polynomial.C_1]
    exact SizePolyCentreClassesData.C (by rw [singleIdentity_7]; positivity)
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    have h1 := hf x (Finset.mem_insert_self _ _)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine (h1.mul hH h2).mono hH ?_
    set X := (a + 4) ^ (3 ^ s.card) with hAlgebraMapEqEval
    have hX : a + 4 ≤ X := Nat.le_self_pow (by positivity) _
    have varsX : (a + 4) ^ (3 ^ (s.card + 1)) = X ^ 3 := by
      rw [hAlgebraMapEqEval, ← pow_mul, pow_succ]
    rw [varsX]
    have h5 : a + X + 1 ≤ 2 * X := by omega
    calc (a + X + 1) ^ 2 ≤ (2 * X) ^ 2 := Nat.pow_le_pow_left h5 2
      _ = 4 * X ^ 2 := by ring
      _ ≤ X * X ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = X ^ 3 := by ring

private theorem SizePolyCentreClassesData.det {H : ℝ} (hH : 0 ≤ H) {n : ℕ} (M : Matrix (Fin n) (Fin n) F[X]) {a : ℕ}
    (hM : ∀ i j, SizePolyCentreClassesData H (M i j) a) :
    SizePolyCentreClassesData H M.det (n.factorial * ((a + 4) ^ (3 ^ n) + 1)) := by
  rw [Matrix.det_apply]
  have h := SizePolyCentreClassesData.mprInProof hH Finset.univ
    (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ • ∏ i, M (σ i) i) (a := (a + 4) ^ (3 ^ n))
    (fun σ _ => by
      have hp := SizePolyCentreClassesData.inlMemInr hH Finset.univ (fun i => M (σ i) i) (fun i _ => hM _ _)
      rw [Finset.card_univ, Fintype.card_fin] at hp
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · rw [h, one_smul]; exact hp
      · rw [h, Units.neg_smul, one_smul]; exact hp.existsCharZeroIsAlgClosed)
  rwa [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h

private theorem SizePolyCentreClassesData.adjugateFactorial {H : ℝ} (hH : 0 ≤ H) {n : ℕ} (M : Matrix (Fin n) (Fin n) F[X])
    {a : ℕ} (hM : ∀ i j, SizePolyCentreClassesData H (M i j) a) (i j : Fin n) :
    SizePolyCentreClassesData H (M.adjugate i j) (n.factorial * ((a + 4) ^ (3 ^ n) + 1)) := by
  classical
  rw [Matrix.adjugate_apply]
  refine SizePolyCentreClassesData.det hH _ (fun i' j' => ?_)
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · rw [← Polynomial.C_1]; exact SizePolyCentreClassesData.C (by rw [singleIdentity_7]; positivity)
    · rw [← Polynomial.C_0]; exact SizePolyCentreClassesData.C (by rw [valueEqZero_19]; positivity)
  · exact hM i' j'

private theorem SizePolyCentreClassesData.evalLeAdd_8 {H : ℝ} (hH : 0 ≤ H) {p : F[X]} {s : ℕ} (hp : SizePolyCentreClassesData H p s) {c : F}
    (hc : ht c ≤ H) : ht (p.eval c) ≤ (((s + 1) * (2 * s + 1) : ℕ) : ℝ) * (1 + H) := by
  rw [eval_eq_sum_range' (n := s + 1) (by have := hp.1; omega)]
  refine (sumLeLog_3 _ _).trans ?_
  have htermImpl : ∀ i ∈ Finset.range (s + 1),
      ht (p.coeff i * c ^ i) + Real.log 2 ≤ (2 * s + 1 : ℝ) * (1 + H) := by
    intro i hi
    have hi' : (i : ℝ) ≤ s := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h1 := mulLeAdd_2 (p.coeff i) (c ^ i)
    rw [powEqMul_3] at h1
    have h2 := hp.2 i
    have h0 := valueNonneg_2 c
    have h3 : (i : ℝ) * ht c ≤ s * (1 + H) := by nlinarith
    have := logLeOne_6
    nlinarith
  calc _ ≤ ∑ i ∈ Finset.range (s + 1), ((2 * s + 1 : ℝ) * (1 + H)) := Finset.sum_le_sum htermImpl
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

end SubmoduleUnivCondition_2

section antidiagonalInProof_2
variable {F : Type} [Field F] [NumberField F]

private def corollariesCurves_10 (A n s₀ : ℕ) : ℕ → ℕ
  | 0 => s₀
  | k + 1 => ((2 * corollariesCurves_10 A n s₀ k + A + 1) ^ 2 +
      ((k + 1 + corollariesCurves_10 A n s₀ k + 1) ^ 2 + 2 * A + 1) ^ 2 + 1) +
      n * ((corollariesCurves_10 A n s₀ k + A + 1) ^ 2 + 1) + 1

private theorem succHcast {H : ℝ} (hH : 0 ≤ H) (m : ℕ)
    (T : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → F[X]) (A s₀ : ℕ) (l : Fin (m + 1))
    (hΔ : SizePolyCentreClassesData H (matrixDet_12 m T) A) (hQ : ∀ b a, SizePolyCentreClassesData H (matrixInProof_440 m T b a) A)
    (h0 : ∀ a, SizePolyCentreClassesData H (matrixInProof_443 m T l a) s₀) (k : ℕ) :
    ∀ a, SizePolyCentreClassesData H (matrixDerivative_2 m T l k a) (corollariesCurves_10 A (m + 1) s₀ k) := by
  induction k with
  | zero => intro a; simpa [matrixDerivative_2, corollariesCurves_10] using h0 a
  | succ k ih =>
    intro a
    simp only [matrixDerivative_2, corollariesCurves_10]
    have hcast : ((k + 1 : ℕ) : F[X]) = Polynomial.C ((k + 1 : ℕ) : F) :=
      (map_natCast Polynomial.C (k + 1)).symm
    have hk : SizePolyCentreClassesData H (((k + 1 : ℕ) : F[X])) (k + 1) := by
      rw [hcast]
      refine SizePolyCentreClassesData.C ((logBound_77 _).trans ?_)
      have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
      nlinarith
    have t1 := ((ih a).derivPowerSeries hH).mul hH hΔ
    have t2 := (hk.mul hH (ih a)).mul hH (hΔ.derivPowerSeries hH)
    have t3Impl := SizePolyCentreClassesData.mprInProof hH Finset.univ
      (fun b => matrixDerivative_2 m T l k b * matrixInProof_440 m T b a)
      (fun b _ => (ih b).mul hH (hQ b a))
    rw [Finset.card_univ, Fintype.card_fin] at t3Impl
    exact (t1.intermediateFieldGt hH t2).add hH t3Impl

private theorem powBoundInProof_761 (A n s₀ K W : ℕ) (hn : n ≤ A) (hA : A + K + 2 ≤ W) (hs : s₀ ≤ W)
    (hW : 32768 ≤ W) : ∀ k ≤ K, corollariesCurves_10 A n s₀ k ≤ W ^ (6 ^ k) := by
  intro k
  induction k with
  | zero => intro _; simpa [corollariesCurves_10] using hs
  | succ k ih =>
    intro hk
    have hs' := ih (by omega)
    have hX : W ≤ W ^ (6 ^ k) := Nat.le_self_pow (by positivity) _
    have hPowEqPowMul : W ^ (6 ^ (k + 1)) = (W ^ (6 ^ k)) ^ 6 := by rw [← pow_mul, pow_succ]
    rw [corollariesCurves_10, hPowEqPowMul]
    generalize W ^ (6 ^ k) = X at hs' hX
    generalize corollariesCurves_10 A n s₀ k = s at hs'
    have e1 : 2 * s + A + 1 ≤ 8 * X := by omega
    have e2 : k + 1 + s + 1 ≤ 8 * X := by omega
    have e3Impl : 2 * A ≤ 8 * X := by omega
    have e4 : n ≤ 8 * X := by omega
    have e5 : s + A + 1 ≤ 8 * X := by omega
    have e6 : 1 ≤ 8 * X := by omega
    have hU : 32768 ≤ 8 * X := by omega
    generalize hUdImpl : 8 * X = U at e1 e2 e3Impl e4 e5 e6 hU
    have step : ((2 * s + A + 1) ^ 2 + ((k + 1 + s + 1) ^ 2 + 2 * A + 1) ^ 2 + 1) +
        n * ((s + A + 1) ^ 2 + 1) + 1 ≤
          (U ^ 2 + (U ^ 2 + U + U) ^ 2 + 1) + U * (U ^ 2 + 1) + 1 := by
      gcongr
    have a1 : U ≤ U ^ 2 := Nat.le_self_pow (by norm_num) U
    have a2 : U ^ 2 ≤ U ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have a3 : U ^ 3 ≤ U ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have a4Impl : 32 * U ^ 4 ≤ U ^ 5 := by
      calc 32 * U ^ 4 ≤ U * U ^ 4 := Nat.mul_le_mul_right _ (by omega)
        _ = U ^ 5 := by ring
    have p1 : (U ^ 2 + U + U) ^ 2 ≤ 4 * U ^ 4 := by
      have h : U ^ 2 + U + U ≤ 2 * U ^ 2 := by
        have : 2 * U ≤ U ^ 2 := by
          calc 2 * U ≤ U * U := Nat.mul_le_mul_right _ (by omega)
            _ = U ^ 2 := by ring
        omega
      calc (U ^ 2 + U + U) ^ 2 ≤ (2 * U ^ 2) ^ 2 := Nat.pow_le_pow_left h 2
        _ = 4 * U ^ 4 := by ring
    have p2 : U * (U ^ 2 + 1) = U ^ 3 + U := by ring
    have aevalEqEvalEval : (U ^ 2 + (U ^ 2 + U + U) ^ 2 + 1) + U * (U ^ 2 + 1) + 1 ≤ U ^ 5 := by
      rw [p2]
      have : 1 ≤ U ^ 4 := le_trans (by omega) (a1.trans (a2.trans a3))
      linarith
    have hfin : U ^ 5 ≤ X ^ 6 := by
      rw [← hUdImpl]
      have : 8 ^ 5 * X ^ 5 ≤ X * X ^ 5 := Nat.mul_le_mul_right _ (by norm_num; omega)
      calc (8 * X) ^ 5 = 8 ^ 5 * X ^ 5 := by ring
        _ ≤ X * X ^ 5 := this
        _ = X ^ 6 := by ring
    exact le_trans step (le_trans aevalEqEvalEval hfin)

private theorem powBoundInProof_230 {G : ℕ → ℕ} (hG : ValuationCondition G) (i b : ℕ) : G^[i] b ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  set Y := G^[i] b
  calc Y ≤ Y + 2 := by omega
    _ = (Y + 2) ^ 1 := (pow_one _).symm
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem powBoundInProof_604 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · exact (ih (by omega)).trans (powBoundInProof_230 hG j b)
    · rw [le_antisymm h h']

private theorem xLePow_26 {G : ℕ → ℕ} (hG : ValuationCondition G) {x i j b : ℕ} (hx : x ≤ G^[i] b) (h : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (powBoundInProof_604 hG h b)

private theorem powLeMax_16 {G : ℕ → ℕ} (hG : ValuationCondition G) {x y i j b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x ^ y ≤ G^[max i j + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  have hx' := xLePow_26 hG hx (le_max_left i j)
  have hy' := xLePow_26 hG hy (le_max_right i j)
  set Y := G^[max i j] b
  calc x ^ y ≤ (Y + 2) ^ y := Nat.pow_le_pow_left (by omega) _
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem mulLeMax_8 {G : ℕ → ℕ} (hG : ValuationCondition G) {x y i j b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  have hx' := xLePow_26 hG hx (le_max_left i j)
  have hy' := xLePow_26 hG hy (le_max_right i j)
  set Y := G^[max i j] b
  calc x * y ≤ (Y + 2) * (Y + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = (Y + 2) ^ 2 := by ring
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem addLeMax_17 {G : ℕ → ℕ} (hG : ValuationCondition G) {x y i j b : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b := by
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  have hx' := xLePow_26 hG hx (le_max_left i j)
  have hy' := xLePow_26 hG hy (le_max_right i j)
  set Y := G^[max i j] b
  calc x + y ≤ (Y + 2) * (Y + 2) := by nlinarith
    _ = (Y + 2) ^ 2 := by ring
    _ ≤ (Y + 2) ^ (Y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem cLePow_6 {G : ℕ → ℕ} (hG : ValuationCondition G) {c : ℕ} (hc : c ≤ 46656) (b : ℕ) :
    c ≤ G^[2] b := by
  have h1 : 4 ≤ G^[1] b := by
    rw [Function.iterate_one]
    refine le_trans ?_ (hG.2 b)
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Function.iterate_succ_apply']
  refine le_trans ?_ (hG.2 _)
  calc c ≤ 6 ^ 6 := hc.trans (by norm_num)
    _ ≤ (G^[1] b + 2) ^ 6 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (G^[1] b + 2) ^ (G^[1] b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

end antidiagonalInProof_2

section PairFilterLogUpdateCommData
variable {F : Type} [Field F] [NumberField F]

theorem evalLePow_6 {G : ℕ → ℕ} (hG : ValuationCondition G) (m : ℕ)
    (T : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → F[X]) (g : ℕ) (H : ℝ) (c : F)
    (w : Fin (m + 1) → F) (hm : m + 1 ≤ g) (hd : ∀ l l' a, (T l l' a).natDegree ≤ 2 * g)
    (hT : ∀ l l' a j, ht ((T l l' a).coeff j) ≤ H) (hc : ht c ≤ H) (hw : ∀ a, ht (w a) ≤ H)
    (l : Fin (m + 1)) (k : ℕ) :
    ht ((∑ a, (matrixDerivative_2 m T l k a).eval c * w a) / (matrixDet_12 m T).eval c ^ (k + 1) /
      k.factorial) ≤ (G^[99] (g + k) : ℝ) * (1 + H) := by
  classical
  have hH : 0 ≤ H := (valueNonneg_2 c).trans hc
  have hg1 : 1 ≤ g := by omega
  have hMulBound_24 : (1 : ℝ) ≤ g := by exact_mod_cast hg1
  have hTs : ∀ l l' a, SizePolyCentreClassesData H (T l l' a) (2 * g) := fun l l' a =>
    ⟨(hd l l' a), fun j => (hT l l' a j).trans (by push_cast; nlinarith)⟩
  have symplecticGroupInProof_18 : ∀ i j, SizePolyCentreClassesData H (matrixInProof_406 m T i j) (2 * g) := fun i j => hTs i j 0
  have hΔ : SizePolyCentreClassesData H (matrixDet_12 m T) ((m + 1).factorial * ((2 * g + 4) ^ (3 ^ (m + 1)) + 1)) :=
    SizePolyCentreClassesData.det hH _ symplecticGroupInProof_18
  have hadj : ∀ i j, SizePolyCentreClassesData H ((matrixInProof_406 m T).adjugate i j)
      ((m + 1).factorial * ((2 * g + 4) ^ (3 ^ (m + 1)) + 1)) := SizePolyCentreClassesData.adjugateFactorial hH _ symplecticGroupInProof_18
  generalize hDt : (m + 1).factorial * ((2 * g + 4) ^ (3 ^ (m + 1)) + 1) = Dt at hΔ hadj
  have hc0 : SizePolyCentreClassesData H (Polynomial.C ((m + 1 : F)⁻¹)) g := SizePolyCentreClassesData.C (by
    rw [unfoldLogHeightEq]
    have h1 := logBound_77 (F := F) (m + 1)
    push_cast at h1
    have h2 : ((m : ℝ) + 1) ≤ g := by exact_mod_cast hm
    nlinarith)
  have hSpanGtWithLp : ∀ a, SizePolyCentreClassesData H (matrixInProof_443 m T l a) ((g + Dt + 1) ^ 2) := fun a => by
    simp only [matrixInProof_443, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    exact hc0.mul hH (hadj a l)
  have hN : ∀ l j, SizePolyCentreClassesData H (∑ a, ∑ b, Polynomial.derivative (T l a b) * T j b a)
      ((m + 1) * ((m + 1) * ((2 * (2 * g) + 2 * g + 1) ^ 2 + 1) + 1)) := fun l j => by
    have h := SizePolyCentreClassesData.mprInProof hH Finset.univ (fun a => ∑ b, Polynomial.derivative (T l a b) * T j b a)
      (a := (m + 1) * ((2 * (2 * g) + 2 * g + 1) ^ 2 + 1)) (fun a _ => by
        have h' := SizePolyCentreClassesData.mprInProof hH Finset.univ (fun b => Polynomial.derivative (T l a b) * T j b a)
          (fun b _ => ((hTs l a b).derivPowerSeries hH).mul hH (hTs j b a))
        rwa [Finset.card_univ, Fintype.card_fin] at h')
    rwa [Finset.card_univ, Fintype.card_fin] at h
  generalize hSn : (m + 1) * ((m + 1) * ((2 * (2 * g) + 2 * g + 1) ^ 2 + 1) + 1) = submoduleInProof_106 at hN
  have hQ : ∀ b a, SizePolyCentreClassesData H (matrixInProof_440 m T b a)
      ((g + (m + 1) * ((submoduleInProof_106 + Dt + 1) ^ 2 + 1) + 1) ^ 2) :=
    fun b a => by
      simp only [matrixInProof_440, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply]
      refine hc0.mul hH ?_
      have h := SizePolyCentreClassesData.mprInProof hH Finset.univ (fun j => (∑ a', ∑ b',
        Polynomial.derivative (T b a' b') * T j b' a') * (matrixInProof_406 m T).adjugate j a)
        (fun j _ => (hN b j).mul hH (hadj j a))
      rwa [Finset.card_univ, Fintype.card_fin] at h
  generalize hSqImpl : (g + (m + 1) * ((submoduleInProof_106 + Dt + 1) ^ 2 + 1) + 1) ^ 2 = subalgebraInProof_3 at hQ
  have hiterImpl := succHcast hH m T (Dt + subalgebraInProof_3 + (m + 1) + 16) ((g + Dt + 1) ^ 2) l
    (hΔ.mono hH (by omega)) (fun b a => (hQ b a).mono hH (by omega)) hSpanGtWithLp k
  have hsWImpl := powBoundInProof_761 (Dt + subalgebraInProof_3 + (m + 1) + 16) (m + 1) ((g + Dt + 1) ^ 2) k
    ((Dt + subalgebraInProof_3 + (m + 1) + 16) + (g + Dt + 1) ^ 2 + k + 32768) (by omega) (by omega) (by omega)
    (by omega) k le_rfl
  generalize corollariesCurves_10 (Dt + subalgebraInProof_3 + (m + 1) + 16) (m + 1) ((g + Dt + 1) ^ 2) k = s at hiterImpl hsWImpl
  have hnum : ht (∑ a, (matrixDerivative_2 m T l k a).eval c * w a) ≤
      (((m + 1) * ((s + 1) * (2 * s + 1) + 2) : ℕ) : ℝ) * (1 + H) := by
    refine (sumLeLog_3 _ _).trans ?_
    calc _ ≤ ∑ _a : Fin (m + 1), ((((s + 1) * (2 * s + 1) + 2 : ℕ) : ℝ) * (1 + H)) :=
          Finset.sum_le_sum fun a _ => by
            have h1 := mulLeAdd_2 ((matrixDerivative_2 m T l k a).eval c) (w a)
            have h2 := (hiterImpl a).evalLeAdd_8 hH hc
            have h3 := hw a
            have h4 := logLeOne_6
            push_cast at h2 ⊢
            nlinarith
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
  have hden : ht ((matrixDet_12 m T).eval c ^ (k + 1)) ≤
      (((k + 1) * ((Dt + 1) * (2 * Dt + 1)) : ℕ) : ℝ) * (1 + H) := by
    rw [powEqMul_3]
    have h1 := hΔ.evalLeAdd_8 hH hc
    have h2 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    calc _ ≤ _ := h3
      _ = _ := by push_cast; ring
  have hfac : ht ((k.factorial : ℕ) : F) ≤ ((k.factorial : ℕ) : ℝ) * (1 + H) :=
    (logBound_77 _).trans (by
      have : (0 : ℝ) ≤ ((k.factorial : ℕ) : ℝ) := by positivity
      nlinarith)
  have hsum : ht ((∑ a, (matrixDerivative_2 m T l k a).eval c * w a) /
      (matrixDet_12 m T).eval c ^ (k + 1) /
      k.factorial) ≤ (((m + 1) * ((s + 1) * (2 * s + 1) + 2) + (k + 1) * ((Dt + 1) * (2 * Dt + 1)) +
        k.factorial : ℕ) : ℝ) * (1 + H) := by
    have h1 := logBound_11 ((∑ a, (matrixDerivative_2 m T l k a).eval c * w a) /
      (matrixDet_12 m T).eval c ^ (k + 1)) (k.factorial : F)
    have h2 := logBound_11 (∑ a, (matrixDerivative_2 m T l k a).eval c * w a)
      ((matrixDet_12 m T).eval c ^ (k + 1))
    push_cast at hnum hden hfac ⊢
    nlinarith
  refine hsum.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have hb : ∀ x, x ≤ g + k → x ≤ G^[0] (g + k) := fun x hx => by
    rw [Function.iterate_zero_apply]; exact hx
  have hn0Impl := hb (m + 1) (by omega)
  have hg0 := hb g (by omega)
  have hk0Impl := hb k (by omega)
  have c1 := cLePow_6 hG (c := 1) (by norm_num) (g + k)
  have c2 := cLePow_6 hG (c := 2) (by norm_num) (g + k)
  have c3Impl := cLePow_6 hG (c := 3) (by norm_num) (g + k)
  have ofNatCond := cLePow_6 hG (c := 4) (by norm_num) (g + k)
  have dvdRflAlg := cLePow_6 hG (c := 6) (by norm_num) (g + k)
  have hCardEqCardUnionLe := cLePow_6 hG (c := 16) (by norm_num) (g + k)
  have hAddIdentity_319 := cLePow_6 hG (c := 32768) (by norm_num) (g + k)
  have hfactImpl := (Nat.factorial_le_pow (m + 1)).trans (powLeMax_16 hG hn0Impl hn0Impl)
  have hHfactIdentity : Dt ≤ _ := hDt ▸ mulLeMax_8 hG hfactImpl
    (addLeMax_17 hG (powLeMax_16 hG (addLeMax_17 hG (mulLeMax_8 hG c2 hg0) ofNatCond) (powLeMax_16 hG c3Impl hn0Impl)) c1)
  have hSubmoduleIdentity_109 : submoduleInProof_106 ≤ _ := hSn ▸ mulLeMax_8 hG hn0Impl (addLeMax_17 hG (mulLeMax_8 hG hn0Impl (addLeMax_17 hG
    (powLeMax_16 hG (addLeMax_17 hG (addLeMax_17 hG (mulLeMax_8 hG c2 (mulLeMax_8 hG c2 hg0)) (mulLeMax_8 hG c2 hg0)) c1)
      c2) c1)) c1)
  have hSubalgebraIdentity_30 : subalgebraInProof_3 ≤ _ := hSqImpl ▸ powLeMax_16 hG (addLeMax_17 hG (addLeMax_17 hG hg0 (mulLeMax_8 hG hn0Impl (addLeMax_17 hG
    (powLeMax_16 hG (addLeMax_17 hG (addLeMax_17 hG hSubmoduleIdentity_109 hHfactIdentity) c1) c2) c1))) c1) c2
  have extraInProof := addLeMax_17 hG (addLeMax_17 hG (addLeMax_17 hG hHfactIdentity hSubalgebraIdentity_30) hn0Impl) hCardEqCardUnionLe
  have hAntidiagonal_3 := powLeMax_16 hG (addLeMax_17 hG (addLeMax_17 hG hg0 hHfactIdentity) c1) c2
  have hWl := addLeMax_17 hG (addLeMax_17 hG (addLeMax_17 hG extraInProof hAntidiagonal_3) hk0Impl) hAddIdentity_319
  have hslImpl := hsWImpl.trans (powLeMax_16 hG hWl (powLeMax_16 hG dvdRflAlg hk0Impl))
  have hNormLeMul := addLeMax_17 hG (addLeMax_17 hG (mulLeMax_8 hG hn0Impl (addLeMax_17 hG (mulLeMax_8 hG (addLeMax_17 hG hslImpl c1)
    (addLeMax_17 hG (mulLeMax_8 hG c2 hslImpl) c1)) c2)) (mulLeMax_8 hG (addLeMax_17 hG hk0Impl c1)
      (mulLeMax_8 hG (addLeMax_17 hG hHfactIdentity c1) (addLeMax_17 hG (mulLeMax_8 hG c2 hHfactIdentity) c1))))
    ((Nat.factorial_le_pow k).trans (powLeMax_16 hG hk0Impl hk0Impl))
  exact_mod_cast xLePow_26 hG hNormLeMul (by norm_num)

end PairFilterLogUpdateCommData

end Corollaries.Curves
