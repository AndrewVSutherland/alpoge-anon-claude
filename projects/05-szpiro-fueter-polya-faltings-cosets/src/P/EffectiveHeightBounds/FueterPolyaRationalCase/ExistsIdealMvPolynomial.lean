module
public import P.EffectiveHeightBounds.FueterPolyaRationalCase.Closed

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.RationalValues
namespace SubReadSurjReadData

open Finset

variable {ι : Type*} [DecidableEq ι]

def eraseInProof_18 (x : ι → ℝ) (S : Finset ι) (N : ℕ) : ℝ :=
  ∑ i ∈ S, x i ^ N / ∏ j ∈ S.erase i, (x i - x j)

theorem eraseIdentity_8 (x : ι → ℝ) (S : Finset ι) (hx : Set.InjOn x S) {a : ι} (ha : a ∈ S) (N : ℕ) :
    eraseInProof_18 x S (N + 1) = x a * eraseInProof_18 x S N + eraseInProof_18 x (S.erase a) N := by
  have key : ∀ i ∈ S.erase a, (x i - x a) * x i ^ N / ∏ j ∈ S.erase i, (x i - x j) =
      x i ^ N / ∏ j ∈ (S.erase a).erase i, (x i - x j) := by
    intro i hi
    have hia : i ≠ a := Finset.ne_of_mem_erase hi
    have hiS : i ∈ S := Finset.mem_of_mem_erase hi
    have haS : a ∈ S.erase i := Finset.mem_erase.2 ⟨hia.symm, ha⟩
    have hNeInProof : x i - x a ≠ 0 := sub_ne_zero.2 fun h => hia (hx hiS ha h)
    rw [← Finset.mul_prod_erase (S.erase i) (fun j => x i - x j) haS, Finset.erase_right_comm,
      mul_div_mul_left _ _ hNeInProof]
  have h1 : eraseInProof_18 x S (N + 1) - x a * eraseInProof_18 x S N =
      ∑ i ∈ S, (x i - x a) * x i ^ N / ∏ j ∈ S.erase i, (x i - x j) := by
    unfold eraseInProof_18
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [← Finset.add_sum_erase S _ ha, sub_self, zero_mul, zero_div, zero_add,
    Finset.sum_congr rfl key] at h1
  unfold eraseInProof_18 at h1 ⊢
  linarith

theorem injOnEqOne (x : ι → ℝ) : ∀ (k : ℕ) (S : Finset ι), S.card = k + 1 → Set.InjOn x S →
    (∀ N < k, eraseInProof_18 x S N = 0) ∧ eraseInProof_18 x S k = 1 := by
  intro k
  induction k with
  | zero =>
    intro S hS _
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hS
    refine ⟨fun N hN => absurd hN (Nat.not_lt_zero N), ?_⟩
    simp [eraseInProof_18]
  | succ k ih =>
    intro S hS hx
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
    have hca : (S.erase a).card = k + 1 := by rw [Finset.card_erase_of_mem ha]; omega
    have hcb : (S.erase b).card = k + 1 := by rw [Finset.card_erase_of_mem hb]; omega
    obtain ⟨ha0, ha1Impl⟩ := ih (S.erase a) hca (hx.mono (Finset.coe_subset.2
        (Finset.erase_subset _ _)))
    obtain ⟨hb0Impl, hb1⟩ := ih (S.erase b) hcb (hx.mono (Finset.coe_subset.2
        (Finset.erase_subset _ _)))
    have hNeInProof : x a - x b ≠ 0 := sub_ne_zero.2 fun h => hab (hx ha hb h)
    have low : ∀ N < k + 1, eraseInProof_18 x S N = 0 := by
      intro N hN
      have e1 := eraseIdentity_8 x S hx ha N
      have e2 := eraseIdentity_8 x S hx hb N
      have hValuationIff : eraseInProof_18 x (S.erase a) N = eraseInProof_18 x (S.erase b) N := by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hN with h | h
        · rw [ha0 N h, hb0Impl N h]
        · rw [h, ha1Impl, hb1]
      have : (x a - x b) * eraseInProof_18 x S N = 0 := by rw [sub_mul]; linarith
      exact (mul_eq_zero.1 this).resolve_left hNeInProof
    refine ⟨low, ?_⟩
    rw [eraseIdentity_8 x S hx ha k, low k (Nat.lt_succ_self k), ha1Impl, mul_zero, zero_add]

theorem powLeErase (x : ι → ℝ) {a b : ℝ} (ha : 0 < a) : ∀ (k d : ℕ) (S : Finset ι),
    S.card = k + 1 →
    Set.InjOn x S → (∀ i ∈ S, a ≤ x i ∧ x i ≤ b) →
      a ^ d ≤ eraseInProof_18 x S (k + d) ∧ eraseInProof_18 x S (k + d) ≤ ((k : ℝ) + 1) ^ d * b ^ d := by
  intro k
  induction k with
  | zero =>
    intro d S hS _ hab
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hS
    have hi := hab i (Finset.mem_singleton_self i)
    simp only [eraseInProof_18, Finset.sum_singleton, Finset.erase_singleton, Finset.prod_empty, div_one,
        zero_add,
      Nat.cast_zero, one_pow, one_mul]
    exact ⟨pow_le_pow_left₀ ha.le hi.1 d, pow_le_pow_left₀ (ha.le.trans hi.1) hi.2 d⟩
  | succ k ih =>
    intro d
    induction d with
    | zero =>
      intro S hS hx _
      simp [(injOnEqOne x (k + 1) S hS hx).2]
    | succ d succInProof_14 =>
      intro S hS hx hab
      obtain ⟨i, hi⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
      have hci : (S.erase i).card = k + 1 := by rw [Finset.card_erase_of_mem hi]; omega
      have e1 := eraseIdentity_8 x S hx hi (k + 1 + d)
      rw [show k + 1 + (d + 1) = k + 1 + d + 1 by omega, e1]
      obtain ⟨l1, u1⟩ := succInProof_14 S hS hx hab
      obtain ⟨l2Impl, primrecGtUnpair⟩ := ih (d + 1) (S.erase i) hci
        (hx.mono (Finset.coe_subset.2 (Finset.erase_subset _ _)))
        (fun j hj => hab j (Finset.mem_of_mem_erase hj))
      rw [show k + (d + 1) = k + 1 + d by omega] at l2Impl primrecGtUnpair
      have hxi := hab i hi
      have hb : 0 ≤ b := ha.le.trans (hxi.1.trans hxi.2)
      have sumBound : 0 ≤ a ^ d := pow_nonneg ha.le d
      have hbdImpl : 0 ≤ b ^ d := pow_nonneg hb d
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hpos : 0 ≤ eraseInProof_18 x S (k + 1 + d) := sumBound.trans l1
      constructor
      · have : a * a ^ d ≤ x i * eraseInProof_18 x S (k + 1 + d) :=
          mul_le_mul hxi.1 l1 sumBound (ha.le.trans hxi.1)
        have : 0 ≤ a * a ^ d := mul_nonneg ha.le sumBound
        have : 0 ≤ a ^ (d + 1) := pow_nonneg ha.le _
        rw [pow_succ']
        nlinarith
      · have h3 : x i * eraseInProof_18 x S (k + 1 + d) ≤ b * (((k + 1 : ℕ) : ℝ) + 1) ^ d * b ^ d := by
          rw [mul_assoc]; exact mul_le_mul hxi.2 u1 hpos hb
        have h4 : ((k : ℝ) + 1) ^ (d + 1) ≤ ((k : ℝ) + 1) * ((k : ℝ) + 2) ^ d := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) d)
              (by linarith)
        push_cast at h3 ⊢
        have h5 : ((k : ℝ) + 1) ^ (d + 1) * b ^ (d + 1) ≤ ((k : ℝ) + 1) *
            ((k : ℝ) + 2) ^ d * b ^ (d + 1) :=
          mul_le_mul_of_nonneg_right h4 (pow_nonneg hb _)
        have h6Impl : ((k : ℝ) + 1 + 1) ^ (d + 1) * b ^ (d + 1) =
            b * ((k : ℝ) + 1 + 1) ^ d * b ^ d + ((k : ℝ) + 1) * ((k : ℝ) + 2) ^ d * b ^
                (d + 1) := by
          ring
        rw [h6Impl]
        linarith

def existsIdealMvPolynomial (l : ℕ) : ℝ := 1 / (l : ℝ)

theorem injectiveGtOnePoint : Function.Injective existsIdealMvPolynomial := by
  intro l l' h
  simpa [existsIdealMvPolynomial] using h

theorem powLeSub_2 {n W l l' : ℕ} (hn : 1 ≤ n) (hW : W ≤ n) (hl : l ∈ Finset.Icc n (n + W))
    (hl' : l' ∈ Finset.Icc n (n + W)) (hNeInProof : l ≠ l') :
    1 / (4 * (n : ℝ) ^ 2) ≤ |existsIdealMvPolynomial l - existsIdealMvPolynomial l'| := by
  rw [Finset.mem_Icc] at hl hl'
  have hAlgebraMapNeZero : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have integerInProof_23 : (0 : ℝ) < l' := by exact_mod_cast (show 0 < l' by omega)
  have h1 : existsIdealMvPolynomial l - existsIdealMvPolynomial l' = ((l' : ℝ) - l) / ((l : ℝ) * l') := by
    unfold existsIdealMvPolynomial; field_simp
  have h2 : (1 : ℝ) ≤ |(l' : ℝ) - l| := by
    have h := Int.one_le_abs (sub_ne_zero.2 (show (l' : ℤ) ≠ l by exact_mod_cast Ne.symm hNeInProof))
    exact_mod_cast h
  have h3 : (l : ℝ) * l' ≤ 4 * (n : ℝ) ^ 2 := by
    have a1 : (l : ℝ) ≤ 2 * n := by exact_mod_cast (show l ≤ 2 * n by omega)
    have a2 : (l' : ℝ) ≤ 2 * n := by exact_mod_cast (show l' ≤ 2 * n by omega)
    nlinarith
  rw [h1, abs_div, abs_of_pos (mul_pos hAlgebraMapNeZero integerInProof_23)]
  exact div_le_div₀ (abs_nonneg _) h2 (mul_pos hAlgebraMapNeZero integerInProof_23) h3

theorem inlEqMonomial {T : Finset ℕ} {e D l : ℕ} (hT : T.card = e + 2) (h0 : ∀ l ∈ T, l ≠ 0) (hl : l ∈ T)
    (hD : 0 < D) (m : ℝ) :
    m / (D * (l : ℝ) ^ e) / ∏ l' ∈ T.erase l, (existsIdealMvPolynomial l - existsIdealMvPolynomial l') =
      (∏ l' ∈ T, (l' : ℝ)) / D * (m / ∏ l' ∈ T.erase l, ((l' : ℝ) - l)) := by
  have hAlgebraMapNeZero : (l : ℝ) ≠ 0 := by exact_mod_cast h0 l hl
  have htermImpl : ∀ l' ∈ T.erase l, existsIdealMvPolynomial l - existsIdealMvPolynomial l' = ((l' : ℝ) - l) / ((l : ℝ) * l') := by
    intro l' hl'
    have : (l' : ℝ) ≠ 0 := by exact_mod_cast h0 l' (Finset.mem_of_mem_erase hl')
    unfold existsIdealMvPolynomial; field_simp
  have hP : ∏ l' ∈ T.erase l, (existsIdealMvPolynomial l - existsIdealMvPolynomial l') =
      (∏ l' ∈ T.erase l, ((l' : ℝ) - l)) / ((l : ℝ) ^ (e + 1) * ∏ l' ∈ T.erase l, (l' : ℝ)) := by
    rw [Finset.prod_congr rfl htermImpl, Finset.prod_div_distrib, Finset.prod_mul_distrib,
        Finset.prod_const,
      Finset.card_erase_of_mem hl, hT, show e + 2 - 1 = e + 1 by omega]
  have hπ : ∏ l' ∈ T.erase l, ((l' : ℝ) - l) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro l' hl'
    exact sub_ne_zero.2 (by exact_mod_cast Finset.ne_of_mem_erase hl')
  have hQ : ∏ l' ∈ T.erase l, (l' : ℝ) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro l' hl'
    exact_mod_cast h0 l' (Finset.mem_of_mem_erase hl')
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [hP, ← Finset.mul_prod_erase T (fun l' => (l' : ℝ)) hl]
  field_simp
  ring

theorem oneLeErase {T : Finset ℕ} {n W e : ℕ} (hT : T.card = e + 2) (hTSubsetIcc : T ⊆ Finset.Icc n
    (n + W))
    (m : ℕ → ℤ) (hs : ∑ l ∈ T, (m l : ℝ) / ∏ l' ∈ T.erase l, ((l' : ℝ) - l) ≠ 0) :
    1 ≤ |∑ l ∈ T, (m l : ℝ) / ∏ l' ∈ T.erase l, ((l' : ℝ) - l)| * ((W : ℝ) + 1) ^ ((e + 1) *
        (e + 2)) := by
  set q : ℕ → ℝ := fun l => ∏ l' ∈ T.erase l, ((l' : ℝ) - l) with hq
  have hq0Impl : ∀ l ∈ T, q l ≠ 0 := by
    intro l _
    rw [hq, Finset.prod_ne_zero_iff]
    intro l' hl'
    exact sub_ne_zero.2 (by exact_mod_cast Finset.ne_of_mem_erase hl')
  have hint : (∑ l ∈ T, (m l : ℝ) / q l) * ∏ l ∈ T, q l =
      ((∑ l ∈ T, m l * ∏ l'' ∈ T.erase l, ∏ l' ∈ T.erase l'', ((l' : ℤ) - l'') : ℤ) : ℝ) := by
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [← Finset.mul_prod_erase T q hl]
    field_simp [hq0Impl l hl]
    rfl
  have hMatrixBound : ∀ l ∈ T, ∀ l' ∈ T, |(l' : ℝ) - l| ≤ (W : ℝ) + 1 := by
    intro l hl l' hl'
    have a := Finset.mem_Icc.1 (hTSubsetIcc hl)
    have b := Finset.mem_Icc.1 (hTSubsetIcc hl')
    have a1 : (n : ℝ) ≤ l := by exact_mod_cast a.1
    have a2 : (l : ℝ) ≤ n + W := by exact_mod_cast a.2
    have b1Impl : (n : ℝ) ≤ l' := by exact_mod_cast b.1
    have b2Impl : (l' : ℝ) ≤ n + W := by exact_mod_cast b.2
    rw [abs_le]
    constructor <;> linarith
  have hprodImpl : |∏ l ∈ T, q l| ≤ ((W : ℝ) + 1) ^ ((e + 1) * (e + 2)) := by
    rw [Finset.abs_prod]
    calc ∏ l ∈ T, |q l| ≤ ∏ _l ∈ T, ((W : ℝ) + 1) ^ (e + 1) := by
          refine Finset.prod_le_prod₀ (fun l _ => abs_nonneg _) fun l hl => ?_
          rw [hq, Finset.abs_prod]
          calc ∏ l' ∈ T.erase l, |(l' : ℝ) - l| ≤ ∏ _l' ∈ T.erase l, ((W : ℝ) + 1) :=
                Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
                  fun l' hl' => hMatrixBound l hl l' (Finset.mem_of_mem_erase hl')
            _ = ((W : ℝ) + 1) ^ (e + 1) := by
                rw [Finset.prod_const, Finset.card_erase_of_mem hl, hT,
                    show e + 2 - 1 = e + 1 by omega]
      _ = ((W : ℝ) + 1) ^ ((e + 1) * (e + 2)) := by rw [Finset.prod_const, hT, ← pow_mul]
  have hGenNeMulNeZero : ∏ l ∈ T, q l ≠ 0 := Finset.prod_ne_zero_iff.2 hq0Impl
  set z : ℤ := ∑ l ∈ T, m l * ∏ l'' ∈ T.erase l, ∏ l' ∈ T.erase l'', ((l' : ℤ) - l'')
  have hz : z ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hint
    exact mul_ne_zero hs hGenNeMulNeZero hint
  have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
  rw [← hint, abs_mul] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hprodImpl (abs_nonneg _))

theorem rangeBound_5 {T : Finset ℕ} {n W e : ℕ} (hn : 1 ≤ n) (hW : W ≤ n) (hT : T.card = e + 2)
    (hTSubsetIcc : T ⊆ Finset.Icc n (n + W)) (f : ℕ → ℂ) {E : ℝ} (hf : ∀ l ∈ T, ‖f l‖ ≤ E) :
    ‖∑ l ∈ T, f l / ((∏ l' ∈ T.erase l, (existsIdealMvPolynomial l - existsIdealMvPolynomial l') : ℝ) : ℂ)‖ ≤
      ((e : ℝ) + 2) * E * (4 * (n : ℝ) ^ 2) ^ (e + 1) := by
  have hn0Impl : (0 : ℝ) < n := by exact_mod_cast hn
  have hP : ∀ l ∈ T, ((4 * (n : ℝ) ^ 2) ^ (e + 1))⁻¹ ≤ |∏ l' ∈ T.erase l, (existsIdealMvPolynomial l - existsIdealMvPolynomial l')| := by
    intro l hl
    have h : ∏ _l' ∈ T.erase l, (1 / (4 * (n : ℝ) ^ 2)) ≤ ∏ l' ∈ T.erase l, |existsIdealMvPolynomial l - existsIdealMvPolynomial l'| :=
      Finset.prod_le_prod₀ (fun _ _ => by positivity) fun l' hl' =>
        powLeSub_2 hn hW (hTSubsetIcc hl) (hTSubsetIcc (Finset.mem_of_mem_erase hl'))
            (Finset.ne_of_mem_erase hl').symm
    rwa [Finset.prod_const, Finset.card_erase_of_mem hl, hT, show e + 2 - 1 = e + 1 by omega,
        one_div,
      inv_pow, ← Finset.abs_prod] at h
  have hpos : 0 < ((4 * (n : ℝ) ^ 2) ^ (e + 1))⁻¹ := by positivity
  calc ‖∑ l ∈ T, f l / ((∏ l' ∈ T.erase l, (existsIdealMvPolynomial l - existsIdealMvPolynomial l') : ℝ) : ℂ)‖
      ≤ ∑ l ∈ T, ‖f l / ((∏ l' ∈ T.erase l, (existsIdealMvPolynomial l - existsIdealMvPolynomial l') : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _l ∈ T, E * (4 * (n : ℝ) ^ 2) ^ (e + 1) := by
      refine Finset.sum_le_sum fun l hl => ?_
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, ← div_inv_eq_mul]
      exact div_le_div₀ ((norm_nonneg _).trans (hf l hl)) (hf l hl) hpos (hP l hl)
    _ = ((e : ℝ) + 2) * E * (4 * (n : ℝ) ^ 2) ^ (e + 1) := by
      rw [Finset.sum_const, hT, nsmul_eq_mul]
      push_cast
      ring

theorem powerSeriesEqRange (η : PowerSeries ℂ) {M : ℕ} (hM : 0 < M) (T : Finset ℕ) :
    ∑ l ∈ T, (PowerSeries.trunc M η).eval (1 / (l : ℂ)) /
        ((∏ l' ∈ T.erase l, (existsIdealMvPolynomial l - existsIdealMvPolynomial l') : ℝ) : ℂ) =
      ∑ j ∈ Finset.range M, PowerSeries.coeff j η * (eraseInProof_18 existsIdealMvPolynomial T j : ℂ) := by
  obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have logHeightLeFinrank : ∀ z : ℂ, (PowerSeries.trunc (M + 1) η).eval z =
      ∑ j ∈ Finset.range (M + 1), PowerSeries.coeff j η * z ^ j := by
    intro z
    rw [Polynomial.eval_eq_sum_range' (PowerSeries.natDegree_trunc_lt η M)]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [PowerSeries.coeff_trunc, Finset.mem_range.1 hj]
  simp only [logHeightLeFinrank, eraseInProof_18, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [existsIdealMvPolynomial]
  push_cast
  ring

theorem eraseInjOn {T : Finset ℕ} {n W e : ℕ} (hn : 1 ≤ n) (hW : W ≤ n) (hT : T.card = e + 2)
    (hTSubsetIcc : T ⊆ Finset.Icc n (n + W)) (j : ℕ) :
    |eraseInProof_18 existsIdealMvPolynomial T j| ≤ ((e : ℝ) + 2) ^ j * (1 / (n : ℝ)) ^ (j - (e + 1)) ∧
      (e + 1 ≤ j → (1 / (2 * (n : ℝ))) ^ (j - (e + 1)) ≤ eraseInProof_18 existsIdealMvPolynomial T j) := by
  have hinj : Set.InjOn existsIdealMvPolynomial T := injectiveGtOnePoint.injOn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0Impl : (0 : ℝ) < n := by linarith
  have hab : ∀ l ∈ T, 1 / (2 * (n : ℝ)) ≤ existsIdealMvPolynomial l ∧ existsIdealMvPolynomial l ≤ 1 / n := by
    intro l hl
    have h := Finset.mem_Icc.1 (hTSubsetIcc hl)
    have a1 : (n : ℝ) ≤ l := by exact_mod_cast h.1
    have a2 : (l : ℝ) ≤ 2 * n := by exact_mod_cast (show l ≤ 2 * n by omega)
    unfold existsIdealMvPolynomial
    exact ⟨one_div_le_one_div_of_le (by linarith) a2, one_div_le_one_div_of_le hn0Impl a1⟩
  rcases lt_or_ge j (e + 1) with hj | hj
  · rw [(injOnEqOne existsIdealMvPolynomial (e + 1) T (by omega) hinj).1 j hj, abs_zero]
    exact ⟨by positivity, fun h => absurd h (not_le.2 hj)⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    obtain ⟨lo, up⟩ := powLeErase existsIdealMvPolynomial (a := 1 / (2 * (n : ℝ))) (b := 1 / n) (by positivity)
        (e + 1) d T
      (by omega) hinj hab
    rw [show e + 1 + d - (e + 1) = d by omega]
    have h0 : 0 ≤ eraseInProof_18 existsIdealMvPolynomial T (e + 1 + d) := (pow_nonneg (by positivity) d).trans lo
    refine ⟨?_, fun _ => lo⟩
    rw [abs_of_nonneg h0]
    refine up.trans ?_
    have h2 : (((e + 1 : ℕ) : ℝ) + 1) ^ d ≤ ((e : ℝ) + 2) ^ (e + 1 + d) := by
      push_cast
      rw [show (e : ℝ) + 1 + 1 = e + 2 by ring]
      exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]) (by omega)
    exact mul_le_mul_of_nonneg_right h2 (by positivity)

end SubReadSurjReadData

open SubReadSurjReadData in
theorem logPos : SubReadSurjReadData := by
  classical
  intro η e D W hD hj
  obtain ⟨hPowIdentity_281, hc0⟩ := Nat.find_spec hj
  set j0Impl := Nat.find hj with hj0
  refine ⟨e + j0Impl + 2, fun M hM B => ?_⟩
  set d0 := j0Impl - (e + 1) with hd0Impl
  set cjImpl := ‖PowerSeries.coeff j0Impl η‖ with hcj
  have hValuationDistinct_6 : 0 < cjImpl := norm_pos_iff.2 hc0
  set C1 : ℝ := ∑ j ∈ Finset.range M, ‖PowerSeries.coeff j η‖ * ((e : ℝ) + 2) ^ j with hcomapImpl
  set fEqFinrank : ℝ := ((e : ℝ) + 2) * |B| * 4 ^ (e + 1) with hC3
  have hMulNonnegIdentity_10 : 0 ≤ C1 := Finset.sum_nonneg fun j _ => by positivity
  have hLInProof_5 : 0 ≤ fEqFinrank := by positivity
  set K := (e + 1) * (e + 2) with hK
  obtain ⟨N, hN⟩ := exists_nat_gt ((C1 + fEqFinrank) * 2 ^ d0 / cjImpl + (C1 + fEqFinrank) * D * ((W : ℝ) + 1) ^ K)
  refine ⟨max N (max W 1), fun n hn T hTSubsetIcc hT => ?_⟩
  have hnN : N ≤ n := le_of_max_le_left hn
  have hnW : W ≤ n := le_trans (le_max_left _ _) (le_of_max_le_right hn)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) (le_of_max_le_right hn)
  by_contra hcard
  obtain ⟨S, hST, hS⟩ := Finset.exists_subset_card_eq (show e + 2 ≤ T.card by omega)
  have hSW : S ⊆ Finset.Icc n (n + W) := hST.trans hTSubsetIcc
  have hS0 : ∀ l ∈ S, l ≠ 0 := fun l hl => by have := (Finset.mem_Icc.1 (hSW hl)).1; omega
  choose! m hm using hT
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0Impl : (0 : ℝ) < n := by linarith
  set u : ℝ := 1 / (n : ℝ) with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := by rw [hu, div_le_one hn0Impl]; exact hnR
  have hunImpl : u * n = 1 := by rw [hu]; field_simp
  set P : ℕ → ℝ := fun l => ∏ l' ∈ S.erase l, (existsIdealMvPolynomial l - existsIdealMvPolynomial l') with hP
  set elimCard : ℝ := ∑ l ∈ S, (m l : ℝ) / (D * (l : ℝ) ^ e) / P l with hRMembership
  set MvPolynomialDerivationCarrier : ℂ := ∑ l ∈ S, (PowerSeries.trunc M η).eval (1 / (l : ℂ)) / (P l : ℂ) with polynomialInProof_117
  set err : ℕ → ℂ := fun l =>
    (m l : ℂ) / (D * (l : ℂ) ^ e) - (PowerSeries.trunc M η).eval (1 / (l : ℂ)) with hErrBound
  set derivationInProof_136 : ℂ := ∑ l ∈ S, err l / (P l : ℂ) with hDE
  set S0 : ℝ := ∑ l ∈ S, (m l : ℝ) / ∏ l' ∈ S.erase l, ((l' : ℝ) - l) with eraseInProof_19
  have hsplit : (elimCard : ℂ) = MvPolynomialDerivationCarrier + derivationInProof_136 := by
    rw [hRMembership, polynomialInProof_117, hDE, ← Finset.sum_add_distrib]
    push_cast
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← add_div]
    simp only [hErrBound]
    ring
  have hElimCardEqProd : elimCard = (∏ l ∈ S, (l : ℝ)) / D * S0 := by
    rw [hRMembership, eraseInProof_19, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l hl => inlEqMonomial hS hS0 hl hD (m l)
  have hNormEqBy_22 : ‖derivationInProof_136‖ ≤ fEqFinrank * u ^ (d0 + 1) := by
    have hE : ∀ l ∈ S, ‖err l‖ ≤ |B| * u ^ M := by
      intro l hl
      have h1 := hm l (hST hl)
      have hl1Impl : (n : ℝ) ≤ l := by exact_mod_cast (Finset.mem_Icc.1 (hSW hl)).1
      have h2 : (1 / (l : ℝ)) ^ M ≤ u ^ M :=
        pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le hn0Impl hl1Impl) M
      calc ‖err l‖ ≤ B * (1 / (l : ℝ)) ^ M := h1
        _ ≤ |B| * (1 / (l : ℝ)) ^ M := mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)
        _ ≤ |B| * u ^ M := mul_le_mul_of_nonneg_left h2 (abs_nonneg B)
    have h3 := rangeBound_5 hn1 hnW hS hSW err hE
    have h4 : u ^ M * (n : ℝ) ^ (2 * (e + 1)) ≤ u ^ (d0 + 1) := by
      obtain ⟨R, hR⟩ : ∃ R, M = R + 2 * (e + 1) := ⟨M - 2 * (e + 1), by omega⟩
      rw [hR, pow_add, mul_assoc, ← mul_pow, hunImpl, one_pow, mul_one]
      exact pow_le_pow_of_le_one hu0.le hu1 (by omega)
    calc ‖derivationInProof_136‖ ≤ ((e : ℝ) + 2) * (|B| * u ^ M) * (4 * (n : ℝ) ^ 2) ^ (e + 1) := h3
      _ = fEqFinrank * (u ^ M * (n : ℝ) ^ (2 * (e + 1))) := by rw [hC3]; ring
      _ ≤ fEqFinrank * u ^ (d0 + 1) := mul_le_mul_of_nonneg_left h4 hLInProof_5
  have aevalEqEvalEval : MvPolynomialDerivationCarrier = ∑ j ∈ Finset.range M, PowerSeries.coeff j η * (eraseInProof_18 existsIdealMvPolynomial S j : ℂ) :=
    powerSeriesEqRange η (by omega) S
  have hNormEqBy_64 : ‖MvPolynomialDerivationCarrier‖ ≤ C1 := by
    rw [aevalEqEvalEval, hcomapImpl]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    refine (eraseInjOn hn1 hnW hS hSW j).1.trans ?_
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hu0.le hu1)
  have hNormEqBy_40 : cjImpl * (u ^ d0 * (1 / 2) ^ d0) - C1 * u ^ (d0 + 1) ≤ ‖MvPolynomialDerivationCarrier‖ := by
    have hRangeEqMemRange_3 : j0Impl ∈ Finset.range M := Finset.mem_range.2 (by omega)
    rw [aevalEqEvalEval, ← Finset.add_sum_erase _ _ hRangeEqMemRange_3]
    set a : ℂ := PowerSeries.coeff j0Impl η * (eraseInProof_18 existsIdealMvPolynomial S j0Impl : ℂ) with mvPowerSeriesSlice
    set b : ℂ := ∑ j ∈ (Finset.range M).erase j0Impl, PowerSeries.coeff j η *
        (eraseInProof_18 existsIdealMvPolynomial S j : ℂ) with hcposInProof_3
    have ha : cjImpl * (u ^ d0 * (1 / 2) ^ d0) ≤ ‖a‖ := by
      have h := (eraseInjOn hn1 hnW hS hSW j0Impl).2 (by omega)
      have hpos : 0 ≤ eraseInProof_18 existsIdealMvPolynomial S j0Impl := (pow_nonneg (by positivity) _).trans h
      rw [mvPowerSeriesSlice, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
      refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) h) (norm_nonneg _)
      rw [hu, hd0Impl]
      ring
    have hb : ‖b‖ ≤ C1 * u ^ (d0 + 1) := by
      rw [hcposInProof_3]
      refine (norm_sum_le _ _).trans ?_
      rw [hcomapImpl, Finset.sum_mul]
      refine (Finset.sum_le_sum fun j hjm => ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun j _ _ => by positivity)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hjm) with hlt | hgt
      · rcases lt_or_ge j (e + 1) with hje | hje
        · rw [(injOnEqOne existsIdealMvPolynomial (e + 1) S (by omega) injectiveGtOnePoint.injOn).1 j hje, abs_zero,
            mul_zero]
          positivity
        · have hc : PowerSeries.coeff j η = 0 := by
            have hminImpl := Nat.find_min hj hlt
            by_contra hNeInProof
            exact hminImpl ⟨by omega, hNeInProof⟩
          rw [hc, norm_zero, zero_mul]
          positivity
      · rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine (eraseInjOn hn1 hnW hS hSW j).1.trans (mul_le_mul_of_nonneg_left ?_
            (by positivity))
        exact pow_le_pow_of_le_one hu0.le hu1 (by omega)
    have hab := norm_add_le (a + b) (-b)
    rw [add_neg_cancel_right, norm_neg] at hab
    linarith
  have realInProof_33 : (C1 + fEqFinrank) * 2 ^ d0 / cjImpl + (C1 + fEqFinrank) * D * ((W : ℝ) + 1) ^ K < n :=
    hN.trans_le (by exact_mod_cast hnN)
  have hX1 : 0 ≤ (C1 + fEqFinrank) * 2 ^ d0 / cjImpl := by positivity
  have hX2 : 0 ≤ (C1 + fEqFinrank) * D * ((W : ℝ) + 1) ^ K := by positivity
  by_cases hz : S0 = 0
  · have hElimCardEqMulZero : elimCard = 0 := by rw [hElimCardEqProd, hz, mul_zero]
    rw [hElimCardEqMulZero, Complex.ofReal_zero] at hsplit
    have heq : ‖MvPolynomialDerivationCarrier‖ = ‖derivationInProof_136‖ := by rw [eq_neg_of_add_eq_zero_left hsplit.symm, norm_neg]
    have key : cjImpl * (u ^ d0 *    (1 / 2) ^ d0) ≤ (C1 + fEqFinrank) * (u ^ d0 * u) := by
      have h := hNormEqBy_40.trans (heq.le.trans hNormEqBy_22)
      rw [pow_succ] at h
      linarith
    have hw : 0 < u ^ d0 := pow_pos   hu0 _
    have k2Impl : cjImpl * (1 / 2) ^ d0 ≤ (C1 + fEqFinrank) * u := by
      have h : u ^ d0 * (cjImpl *    (1 / 2) ^ d0) ≤ u ^ d0 * ((C1 + fEqFinrank) * u) := by linarith
      exact le_of_mul_le_mul_left     h hw
    have k3 : cjImpl * (1 / 2) ^ d0 * n ≤ C1 + fEqFinrank := by
      have h := mul_le_mul_of_nonneg_right k2Impl hn0Impl.le
      rw [mul_assoc (C1 + fEqFinrank),   hunImpl, mul_one] at h
      exact h
    have k4 : cjImpl * n ≤ (C1 + fEqFinrank) * 2 ^ d0 := by
      have h := mul_le_mul_of_nonneg_right k3 (by positivity : (0 : ℝ) ≤ 2 ^ d0)
      have h2 : ((1 : ℝ) / 2)         ^ d0 * 2 ^ d0 = 1 := by rw [← mul_pow]; norm_num
      calc cjImpl * n = cjImpl * ((1 / 2) ^ d0 * 2 ^ d0) * n := by rw [h2, mul_one]
        _ = cjImpl * (1 / 2) ^ d0    * n * 2 ^ d0 := by ring
        _ ≤ _ := h
    have k5 : (n : ℝ) ≤ (C1 +    fEqFinrank) * 2 ^ d0 / cjImpl := by
      rw [le_div_iff₀ hValuationDistinct_6]
      linarith
    linarith
  · have h1 := oneLeErase hS hSW m hz
    have hL : (n : ℝ) ≤ ∏ l ∈ S, (l : ℝ) := by
      have h : ∏ _l ∈ S, (n : ℝ) ≤ ∏ l ∈ S, (l : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => hn0Impl.le) fun l hl => by exact_mod_cast (Finset.mem_Icc.1
            (hSW hl)).1
      rw [Finset.prod_const, hS] at h
      exact (le_self_pow₀ hnR (by omega)).trans h
    have hElimCardEqBy : |elimCard| ≤ C1 + fEqFinrank := by
      have h : ‖(elimCard : ℂ)‖ ≤ ‖MvPolynomialDerivationCarrier‖ + ‖derivationInProof_136‖ := by rw [hsplit]; exact norm_add_le _ _
      rw [Complex.norm_real, Real.norm_eq_abs] at h
      have h' := mul_le_mul_of_nonneg_left (pow_le_one₀ hu0.le hu1 : u ^ (d0 + 1) ≤ 1) hLInProof_5
      linarith
    have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
    have h2 : (n : ℝ) * |S0| ≤ D * |elimCard| := by
      have hL0Impl : (0 : ℝ) < ∏ l ∈ S, (l : ℝ) := hn0Impl.trans_le hL
      have h : (D : ℝ) * ((∏ l ∈ S, (l : ℝ)) / D * |S0|) = (∏ l ∈ S, (l : ℝ)) * |S0| := by
        field_simp
      rw [hElimCardEqProd, abs_mul, abs_div, abs_of_pos hL0Impl, abs_of_pos hD0, h]
      exact mul_le_mul_of_nonneg_right hL (abs_nonneg _)
    have h3 : (n : ℝ) ≤ (C1 + fEqFinrank) * D * ((W : ℝ) + 1) ^ K := by
      have hAlgebraMapNeNeEq : 0 ≤ ((W : ℝ) + 1) ^ K := by positivity
      calc (n : ℝ) ≤ n * (|S0| * ((W : ℝ) + 1) ^ K) := le_mul_of_one_le_right hn0Impl.le h1
        _ = n * |S0| * ((W : ℝ) + 1) ^ K := by ring
        _ ≤ D * |elimCard| * ((W : ℝ) + 1) ^ K := mul_le_mul_of_nonneg_right h2 hAlgebraMapNeNeEq
        _ ≤ D * (C1 + fEqFinrank) * ((W : ℝ) + 1) ^ K :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hElimCardEqBy hD0.le) hAlgebraMapNeNeEq
        _ = (C1 + fEqFinrank) * D * ((W : ℝ) + 1) ^ K := by ring
    linarith

end Arithmetic.Deduction.RationalValues
