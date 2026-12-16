import Mathlib
import P.EllipticTranscendence.HolomorphicPointCounting.AntidiagonalTupleP
import P.EllipticTranscendence.HolomorphicPointCounting.CardBound
import P.EllipticTranscendence.HolomorphicPointCounting.MaxSynthPendingDepth
import P.EllipticTranscendence.HolomorphicPointCounting.CountableIdentity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.H.AntidiagonalTupleMemAntidiagonalTheory

open MvPolynomial Finset Metric

noncomputable section





def mvPolynomialInProof_139 (B : Finset (Fin 8 → ℕ)) (w : (Fin 8 → ℕ) → ℤ) : MvPolynomial (Fin 8) ℂ :=
  ∑ β ∈ B, monomial (Finsupp.equivFunOnFinite.symm β) (w β : ℂ)

theorem mvPolynomialIdentity_429 (B : Finset (Fin 8 → ℕ)) (w : (Fin 8 → ℕ) → ℤ) (β : Fin 8 → ℕ)
    (hβ : β ∈ B) : (mvPolynomialInProof_139 B w).coeff (Finsupp.equivFunOnFinite.symm β) = (w β : ℂ) := by
  unfold mvPolynomialInProof_139
  rw [coeff_sum, Finset.sum_eq_single β]
  · simp [coeff_monomial]
  · intro b _ hb
    rw [coeff_monomial, if_neg]
    intro h; exact hb (Finsupp.equivFunOnFinite.symm.injective h)
  · intro h; exact absurd hβ h

theorem mvPolynomialNeZero_73 (B : Finset (Fin 8 → ℕ)) (w : (Fin 8 → ℕ) → ℤ) (h : ∃ β ∈ B, w β ≠ 0) :
    mvPolynomialInProof_139 B w ≠ 0 := by
  obtain ⟨β, hβ, hw⟩ := h
  intro h0
  have := mvPolynomialIdentity_429 B w β hβ
  rw [h0] at this
  exact hw (by simpa using this.symm)

theorem mvPolynomialIsHomogeneous_68 (J : Finset (Fin 8)) (D : ℕ) (w : (Fin 8 → ℕ) → ℤ) :
    (mvPolynomialInProof_139 (antidiagonalTupleFilter J D) w).IsHomogeneous D := by
  unfold mvPolynomialInProof_139
  apply IsHomogeneous.sum
  intro β hβ
  apply isHomogeneous_monomial
  simp only [antidiagonalTupleFilter, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hβ
  rw [Finsupp.degree_eq_sum]
  simpa using hβ.1

theorem mvPolynomialMemSupported_4 (J : Finset (Fin 8)) (D : ℕ) (w : (Fin 8 → ℕ) → ℤ) :
    mvPolynomialInProof_139 (antidiagonalTupleFilter J D) w ∈ supported ℂ (J : Set (Fin 8)) := by
  unfold mvPolynomialInProof_139
  refine Subalgebra.sum_mem _ fun β hβ => ?_
  simp only [antidiagonalTupleFilter, Finset.mem_filter] at hβ
  rw [monomial_eq]
  refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
  refine Subalgebra.prod_mem _ fun j hj => Subalgebra.pow_mem _ (X_mem_supported.2 ?_) _
  by_contra hJImpl
  rw [Finsupp.mem_support_iff] at hj
  exact hj (by simpa using hβ.2 j hJImpl)

theorem evalEqSum_18 (B : Finset (Fin 8 → ℕ)) (w : (Fin 8 → ℕ) → ℤ) (y : Fin 8 → ℤ) :
    eval (fun j => (y j : ℂ)) (mvPolynomialInProof_139 B w) = ((∑ β ∈ B, w β * ∏ j, y j ^ β j : ℤ) : ℂ) := by
  unfold mvPolynomialInProof_139
  rw [map_sum]
  push_cast
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype]
  · simp
  · intro i; simp

theorem oneBound_364 (ε : ℝ) (hε : 0 < ε) : 1 ≤ antidiagonalTupleInProof_2 ε := by
  unfold antidiagonalTupleInProof_2
  exact Nat.lt_ceil.mpr (by rw [Nat.cast_zero]; positivity)

theorem addEqPow_70 (δ' : ℕ) (ε : ℝ) (hδ : 1 ≤ δ') (hε : 0 < ε) :
    antidiagonalTupleInProof_3 δ' ε + 1 = 2 ^ 26 * δ' ^ 8 * antidiagonalTupleInProof_2 ε := by
  unfold antidiagonalTupleInProof_3
  have h1 := oneBound_364 ε hε
  have : 0 < 2 ^ 26 * δ' ^ 8 * antidiagonalTupleInProof_2 ε :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos (by omega) 8)) (by omega)
  omega

theorem finsuppLeCard (h1a : CardCondition_36) (h1b : CardCondition_33) (δ' : ℕ) (ε : ℝ) (hδ : 1 ≤ δ') (hε : 0 < ε) (z : ℕ)
    (hz3 : 3 ≤ z) (hZBound_5 : z ≤ 8) (J : Finset (Fin 8)) (hJImpl : J.card = z) :
    8 * (antidiagonalTupleInProof_2 ε * (antidiagonalTupleInProof_3 δ' ε + 1)) * (KillingFormToSubmoduleCondition (z - 2) δ' (antidiagonalTupleInProof δ' ε)).card ≤
      (antidiagonalTupleFilter J (antidiagonalTupleInProof δ' ε)).card := by
  have he := addEqPow_70 δ' ε hδ hε
  have hB := h1b J (antidiagonalTupleInProof_3 δ' ε) (by rw [← Finset.card_pos, hJImpl]; omega)
  have hG := h1a (z - 2) δ' (antidiagonalTupleInProof δ' ε) (by omega) (by omega) hδ
  have hD : antidiagonalTupleInProof δ' ε + 1 ≤ 8 * (antidiagonalTupleInProof_3 δ' ε + 1) := by unfold antidiagonalTupleInProof; omega
  rw [hJImpl] at hB
  obtain ⟨k, rfl⟩ : ∃ k, z = k + 3 := ⟨z - 3, by omega⟩
  have hk : k ≤ 5 := by omega
  rw [show k + 3 - 2 - 1 = k by omega] at hG
  rw [show k + 3 - 1 = k + 2 by omega] at hB
  have h8Impl : 8 ^ k ≤ 8 ^ 5 := Nat.pow_le_pow_right (by norm_num) hk
  set E := antidiagonalTupleInProof_3 δ' ε
  set h := antidiagonalTupleInProof_2 ε
  calc 8 * (h * (E + 1)) * (KillingFormToSubmoduleCondition (k + 3 - 2) δ' (antidiagonalTupleInProof δ' ε)).card
      ≤ 8 * (h * (E + 1)) * (2 ^ 8 * δ' ^ 8 * (antidiagonalTupleInProof δ' ε + 1) ^ k) := Nat.mul_le_mul_left _ hG
    _ ≤ 8 * (h * (E + 1)) * (2 ^ 8 * δ' ^ 8 * (8 * (E + 1)) ^ k) := by gcongr
    _ = 8 * 2 ^ 8 * (δ' ^ 8 * h) * 8 ^ k * (E + 1) ^ (k + 1) := by rw [mul_pow]; ring
    _ ≤ 8 * 2 ^ 8 * (δ' ^ 8 * h) * 8 ^ 5 * (E + 1) ^ (k + 1) := by gcongr
    _ = (E + 1) * (E + 1) ^ (k + 1) := by rw [he]; ring
    _ = (E + 1) ^ (k + 2) := by ring
    _ ≤ _ := by unfold antidiagonalTupleInProof; exact hB





theorem existsCountable {ι K : Type} [Fintype K] [DecidableEq ι] (B : Finset ι) (c : K → ι → ℂ)
    (realInProof_160 : ℝ) (hc : ∀ k, ∀ β ∈ B, ‖c k β‖ ≤ realInProof_160) (X : ℕ) (hX : 1 ≤ X)
    (hcard : (2 * (⌈(X : ℝ) * (B.card * X * realInProof_160)⌉₊ + 1) + 1) ^ (2 * Fintype.card K) <
      (X + 1) ^ B.card) :
    ∃ w : ι → ℤ, (∃ β ∈ B, w β ≠ 0) ∧ (∀ β, |w β| ≤ X) ∧
      ∀ k, ‖∑ β ∈ B, (w β : ℂ) * c k β‖ ≤ 2 / X := by
  classical
  set N : ℕ := ⌈(X : ℝ) * (B.card * X * realInProof_160)⌉₊ + 1 with hN
  let S : (↥B → Fin (X + 1)) → K → ℂ := fun v k => ∑ β : ↥B, (((v β : ℕ) : ℂ)) * c k β
  let part : Bool → ℂ → ℝ := fun b z => if b then z.re else z.im
  let f : (↥B → Fin (X + 1)) → K × Bool → ℤ := fun v cardFactorial => ⌊(X : ℝ) * part cardFactorial.2 (S v cardFactorial.1)⌋
  have hAlgebraMapIdentity_10 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hS : ∀ v k, ‖S v k‖ ≤ B.card * X * realInProof_160 := by
    intro v k
    calc ‖S v k‖ ≤ ∑ β : ↥B, ‖(((v β : ℕ) : ℂ)) * c k β‖ := norm_sum_le _ _
      _ ≤ ∑ _β : ↥B, (X : ℝ) * realInProof_160 := by
          refine Finset.sum_le_sum fun β _ => ?_
          rw [norm_mul, Complex.norm_natCast]
          have h1 : ((v β : ℕ) : ℝ) ≤ X := by exact_mod_cast Nat.lt_succ_iff.mp (v β).isLt
          have h2 := hc k β.1 β.2
          calc ((v β : ℕ) : ℝ) * ‖c k β‖ ≤ X * ‖c k β‖ :=
                mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
            _ ≤ X * realInProof_160 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = B.card * X * realInProof_160 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
  have nonnegativeLeMax : ∀ b z, |part b z| ≤ ‖z‖ := by
    intro b z; cases b
    · exact Complex.abs_im_le_norm z
    · exact Complex.abs_re_le_norm z
  have hmaps : Set.MapsTo f (Finset.univ : Finset (↥B → Fin (X + 1)))
      (Fintype.piFinset fun _ : K × Bool => Finset.Icc (-(N : ℤ)) N) := by
    intro v _
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro cardFactorial
    rw [Finset.mem_Icc]
    have hp := (abs_le.mp ((nonnegativeLeMax cardFactorial.2 (S v cardFactorial.1)).trans (hS v cardFactorial.1)))
    have hc1 : (X : ℝ) * (B.card * X * realInProof_160) ≤ ⌈(X : ℝ) * (B.card * X * realInProof_160)⌉₊ := Nat.le_ceil _
    have hClosedBallMembership : (0 : ℝ) ≤ X := by positivity
    constructor
    · have := Int.sub_one_lt_floor ((X : ℝ) * part cardFactorial.2 (S v cardFactorial.1))
      have h3 : (X : ℝ) * (-(B.card * X * realInProof_160)) ≤ X * part cardFactorial.2 (S v cardFactorial.1) :=
        mul_le_mul_of_nonneg_left hp.1 hClosedBallMembership
      have h4 : (-(N : ℤ) : ℝ) < ⌊(X : ℝ) * part cardFactorial.2 (S v cardFactorial.1)⌋ := by
        push_cast [hN]; linarith
      exact_mod_cast h4.le
    · have h3 : (X : ℝ) * part cardFactorial.2 (S v cardFactorial.1) ≤ X * (B.card * X * realInProof_160) :=
        mul_le_mul_of_nonneg_left hp.2 hClosedBallMembership
      have h5 : (⌊(X : ℝ) * part cardFactorial.2 (S v cardFactorial.1)⌋ : ℝ) ≤ (N : ℤ) := by
        have := Int.floor_le ((X : ℝ) * part cardFactorial.2 (S v cardFactorial.1))
        push_cast [hN]; linarith
      exact_mod_cast h5
  have hct : (Fintype.piFinset fun _ : K × Bool => Finset.Icc (-(N : ℤ)) N).card <
      (Finset.univ : Finset (↥B → Fin (X + 1))).card := by
    rw [Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      Fintype.card_prod, Fintype.card_bool]
    have : (N + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    rw [this, mul_comm (Fintype.card K) 2]
    exact hcard
  obtain ⟨v, -, v', -, hNeInProof, hfe⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hct hmaps
  let w : ι → ℤ := fun β => if h : β ∈ B then ((v ⟨β, h⟩ : ℕ) : ℤ) - ((v' ⟨β, h⟩ : ℕ) : ℤ) else 0
  refine ⟨w, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.mp hNeInProof
    refine ⟨b.1, b.2, ?_⟩
    simp only [w, dif_pos b.2]
    intro h0
    apply hb
    apply Fin.ext
    have : ((v b : ℕ) : ℤ) = ((v' b : ℕ) : ℤ) := by simpa using sub_eq_zero.mp h0
    exact_mod_cast this
  · intro β
    simp only [w]
    split_ifs with h
    · have h1 := Nat.lt_succ_iff.mp (v ⟨β, h⟩).isLt
      have h2 := Nat.lt_succ_iff.mp (v' ⟨β, h⟩).isLt
      rw [abs_le]; constructor <;> omega
    · simp
  · intro k
    have hsum : ∑ β ∈ B, (w β : ℂ) * c k β = S v k - S v' k := by
      rw [← Finset.sum_coe_sort B]
      simp only [S, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp only [w, dif_pos β.2]
      push_cast; ring
    rw [hsum]
    have hClosedBallMembership : (0 : ℝ) < X := by positivity
    have key : ∀ b, |part b (S v k - S v' k)| < 1 / X := by
      intro b
      have hf := congrFun hfe (k, b)
      simp only [f] at hf
      have := Int.abs_sub_lt_one_of_floor_eq_floor hf
      rw [← mul_sub] at this
      have hl : part b (S v k) - part b (S v' k) = part b (S v k - S v' k) := by
        cases b <;> simp [part]
      rw [hl, abs_mul, abs_of_pos hClosedBallMembership] at this
      rw [lt_div_iff₀ hClosedBallMembership]; linarith
    have h1 := key true
    have h2 := key false
    simp only [part, if_true, Bool.false_eq_true, if_false] at h1 h2
    calc ‖S v k - S v' k‖ ≤ |(S v k - S v' k).re| + |(S v k - S v' k).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 2 / X := by rw [show (2 : ℝ) / X = 1 / X + 1 / X by ring]; linarith





theorem sMemEval {ι : Type} (B Γ : Finset ι) (n : ℕ) (w : ι → ℤ) (lp eisensteinSeriesUpperHalfPlane antidiagonalTupleInProof_10 : ι → ℂ)
    (φv : ι → ι → ℂ) (a : ι → ι → ℕ → ℂ) (τ R : ℂ) (e antidiagonalTupleInProof_9 Y X realInProof_160 ε0 : ℝ)
    (he : ∀ β ∈ B, ‖antidiagonalTupleInProof_10 β - ∑ γ ∈ Γ, φv β γ * eisensteinSeriesUpperHalfPlane γ‖ ≤ e)
    (hρ : ∀ β ∈ B, ∀ γ ∈ Γ, ‖φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l‖ ≤ antidiagonalTupleInProof_9)
    (hY : ∀ γ ∈ Γ, ‖eisensteinSeriesUpperHalfPlane γ‖ ≤ Y) (hw : ∀ β ∈ B, |(w β : ℝ)| ≤ X) (hlpImpl : ∀ β ∈ B, ‖lp β‖ ≤ realInProof_160)
    (hτ : ‖τ / R‖ ≤ 1) (hR : R ≠ 0) (hΛ : 0 ≤ realInProof_160) (hY0Impl : 0 ≤ Y)
    (hL : ∀ γ ∈ Γ, ∀ l ∈ range n, ‖∑ β ∈ B, (w β : ℂ) * (lp β * a β γ l * R ^ l)‖ ≤ ε0) :
    ‖∑ β ∈ B, (w β : ℂ) * lp β * antidiagonalTupleInProof_10 β‖ ≤
      Γ.card * n * (Y * ε0) + B.card * (X * realInProof_160 * (e + Γ.card * (antidiagonalTupleInProof_9 * Y))) := by
  set Q : ℂ := ∑ γ ∈ Γ, ∑ l ∈ range n,
    eisensteinSeriesUpperHalfPlane γ * (τ / R) ^ l * ∑ β ∈ B, (w β : ℂ) * (lp β * a β γ l * R ^ l) with hQEqAdd
  have hQ : ‖Q‖ ≤ Γ.card * n * (Y * ε0) := by
    calc ‖Q‖ ≤ ∑ γ ∈ Γ, ∑ l ∈ range n, Y * ε0 := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ hγ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
          rw [norm_mul, norm_mul, norm_pow]
          have h1 := hY γ hγ
          have h2 := hL γ hγ l hl
          have h3 : ‖τ / R‖ ^ l ≤ 1 := pow_le_one₀ (norm_nonneg _) hτ
          have h4 : 0 ≤ ε0 := (norm_nonneg _).trans h2
          calc ‖eisensteinSeriesUpperHalfPlane γ‖ * ‖τ / R‖ ^ l * ‖∑ β ∈ B, (w β : ℂ) * (lp β * a β γ l * R ^ l)‖
              ≤ Y * 1 * ε0 := by gcongr
            _ = Y * ε0 := by ring
      _ = Γ.card * n * (Y * ε0) := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
          ring
  have hQ' : Q = ∑ β ∈ B, (w β : ℂ) * lp β *
      ∑ γ ∈ Γ, (∑ l ∈ range n, a β γ l * τ ^ l) * eisensteinSeriesUpperHalfPlane γ := by
    have hG : ∀ β γ l, eisensteinSeriesUpperHalfPlane γ * (τ / R) ^ l * ((w β : ℂ) * (lp β * a β γ l * R ^ l)) =
        (w β : ℂ) * lp β * (a β γ l * τ ^ l * eisensteinSeriesUpperHalfPlane γ) := by
      intro β γ l
      rw [div_pow]
      have : R ^ l ≠ 0 := pow_ne_zero _ hR
      field_simp
    calc Q = ∑ γ ∈ Γ, ∑ l ∈ range n, ∑ β ∈ B, (w β : ℂ) * lp β * (a β γ l * τ ^ l * eisensteinSeriesUpperHalfPlane γ) := by
          rw [hQEqAdd]
          refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun β _ => hG β γ l
      _ = ∑ γ ∈ Γ, ∑ β ∈ B, ∑ l ∈ range n, (w β : ℂ) * lp β * (a β γ l * τ ^ l * eisensteinSeriesUpperHalfPlane γ) :=
          Finset.sum_congr rfl fun γ _ => Finset.sum_comm
      _ = ∑ β ∈ B, ∑ γ ∈ Γ, ∑ l ∈ range n, (w β : ℂ) * lp β * (a β γ l * τ ^ l * eisensteinSeriesUpperHalfPlane γ) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
  have hdiff : ∑ β ∈ B, (w β : ℂ) * lp β * antidiagonalTupleInProof_10 β - Q = ∑ β ∈ B, (w β : ℂ) * lp β *
      ((antidiagonalTupleInProof_10 β - ∑ γ ∈ Γ, φv β γ * eisensteinSeriesUpperHalfPlane γ) +
        ∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * eisensteinSeriesUpperHalfPlane γ) := by
    rw [hQ', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  have htermImpl : ∀ β ∈ B, ‖(w β : ℂ) * lp β *
      ((antidiagonalTupleInProof_10 β - ∑ γ ∈ Γ, φv β γ * eisensteinSeriesUpperHalfPlane γ) +
        ∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * eisensteinSeriesUpperHalfPlane γ)‖ ≤
        X * realInProof_160 * (e + Γ.card * (antidiagonalTupleInProof_9 * Y)) := by
    intro β hβ
    rw [norm_mul, norm_mul, Complex.norm_intCast]
    have h2 : ‖∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * eisensteinSeriesUpperHalfPlane γ‖ ≤
        Γ.card * (antidiagonalTupleInProof_9 * Y) := by
      have h8Impl : ∑ γ ∈ Γ, ‖(φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * eisensteinSeriesUpperHalfPlane γ‖ ≤
          ∑ antidiagonalTupleInProof_6 ∈ Γ, antidiagonalTupleInProof_9 * Y := by
        refine Finset.sum_le_sum fun γ hγ => ?_
        rw [norm_mul]
        exact mul_le_mul (hρ β hβ γ hγ) (hY γ hγ) (norm_nonneg _)
          ((norm_nonneg _).trans (hρ β hβ γ hγ))
      rw [Finset.sum_const, nsmul_eq_mul] at h8Impl
      exact (norm_sum_le _ _).trans h8Impl
    have h3 := norm_add_le (antidiagonalTupleInProof_10 β - ∑ γ ∈ Γ, φv β γ * eisensteinSeriesUpperHalfPlane γ)
      (∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * eisensteinSeriesUpperHalfPlane γ)
    have h4 : ‖(antidiagonalTupleInProof_10 β - ∑ γ ∈ Γ, φv β γ * eisensteinSeriesUpperHalfPlane γ) +
        ∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * eisensteinSeriesUpperHalfPlane γ‖ ≤
          e + Γ.card * (antidiagonalTupleInProof_9 * Y) := h3.trans (add_le_add (he β hβ) h2)
    have h5 := hw β hβ
    have h6Impl := hlpImpl β hβ
    have hClosedBallMembership : 0 ≤ X := (abs_nonneg _).trans h5
    have h7 : |(w β : ℝ)| * ‖lp β‖ ≤ X * realInProof_160 :=
      mul_le_mul h5 h6Impl (norm_nonneg _) hClosedBallMembership
    exact mul_le_mul h7 h4 (norm_nonneg _) (mul_nonneg hClosedBallMembership hΛ)
  have hP : ‖∑ β ∈ B, (w β : ℂ) * lp β * antidiagonalTupleInProof_10 β - Q‖ ≤
      B.card * (X * realInProof_160 * (e + Γ.card * (antidiagonalTupleInProof_9 * Y))) := by
    rw [hdiff]
    have h9Impl := Finset.sum_le_sum htermImpl
    rw [Finset.sum_const, nsmul_eq_mul] at h9Impl
    exact (norm_sum_le _ _).trans h9Impl
  calc ‖∑ β ∈ B, (w β : ℂ) * lp β * antidiagonalTupleInProof_10 β‖
      = ‖Q + (∑ β ∈ B, (w β : ℂ) * lp β * antidiagonalTupleInProof_10 β - Q)‖ := by rw [add_sub_cancel]
    _ ≤ ‖Q‖ + ‖∑ β ∈ B, (w β : ℂ) * lp β * antidiagonalTupleInProof_10 β - Q‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hQ hP



theorem powStrictBound_17 (X addBound_13 e : ℕ) (realInProof_160 : ℝ) (hΛ : 0 ≤ realInProof_160) (hX1 : 1 ≤ X)
    (hX : 2 * (addBound_13 : ℝ) * realInProof_160 + 6 ≤ X) (hB : 4 * e ≤ addBound_13) (hB1 : 1 ≤ addBound_13) :
    (2 * (⌈(X : ℝ) * (addBound_13 * X * realInProof_160)⌉₊ + 1) + 1) ^ e < (X + 1) ^ addBound_13 := by
  rcases Nat.eq_zero_or_pos e with h0 | hpos
  · subst h0
    rw [pow_zero]
    exact Nat.one_lt_pow (by omega) (by omega)
  · have hAlgebraMapIdentity_10 : (1 : ℝ) ≤ X := by exact_mod_cast hX1
    have hc : (⌈(X : ℝ) * (addBound_13 * X * realInProof_160)⌉₊ : ℝ) < (X : ℝ) * (addBound_13 * X * realInProof_160) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h3 : (X : ℝ) ^ 3 ≤ ((X :     ℝ) + 1) ^ 4 := by
      calc (X : ℝ) ^ 3 ≤ ((X : ℝ)     + 1) ^ 3 := by gcongr; linarith
        _ ≤ ((X : ℝ) + 1) ^ 4 := pow_le_pow_right₀    (by linarith) (by norm_num)
    have h4 : (X : ℝ) ^ 2 * (2 * addBound_13 * realInProof_160 + 6) ≤ (X : ℝ) ^ 3 := by
      rw [show (X : ℝ) ^ 3 = (X :     ℝ) ^ 2 * X by ring]
      exact mul_le_mul_of_nonneg_left hX (by positivity)
    have h5 : (1 : ℝ) ≤ (X : ℝ) ^     2 := one_le_pow₀ hAlgebraMapIdentity_10
    have hlt : ((2 * (⌈(X : ℝ) * (addBound_13 * X * realInProof_160)⌉₊ + 1) + 1 : ℕ) : ℝ) < (((X + 1) ^ 4 : ℕ) : ℝ) := by
      push_cast
      nlinarith
    have hlt' : 2 * (⌈(X : ℝ) * (addBound_13 * X * realInProof_160)⌉₊ + 1) + 1 < (X + 1) ^ 4 := by exact_mod_cast hlt
    calc (2 * (⌈(X : ℝ) * (addBound_13 * X * realInProof_160)⌉₊ + 1) + 1) ^ e < ((X + 1) ^ 4) ^ e :=
          Nat.pow_lt_pow_left hlt'    (by omega)
      _ = (X + 1) ^ (4 * e) := by     rw [← pow_mul]
      _ ≤ (X + 1) ^ addBound_13 := Nat.pow_le_pow_right (by omega) hB

theorem elimEqMono (x : ℂ → Fin 8 → ℤ) (lam : Fin 8 → ℝ) (hlam : ∀ j, 1 ≤ lam j) (u : ℂ)
    (β : Fin 8 → ℕ) : mvPowerSeries_8 (x u) β = (∏ j, ((lam j : ℝ) : ℂ) ^ β j) * lamInProof_40 x lam u β := by
  unfold mvPowerSeries_8 lamInProof_40
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have : ((lam j : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; linarith [hlam j]
  rw [← mul_pow, mul_div_cancel₀ _ this]

theorem resultantLeLog (lam : Fin 8 → ℝ) (Λ : ℝ) (hlam : ∀ j, 1 ≤ lam j ∧ lam j ≤ Λ) (D : ℕ)
    (β : Fin 8 → ℕ) (hβ : β ∈ Finset.Nat.antidiagonalTuple 8 D) :
    ‖∏ j, ((lam j : ℝ) : ℂ) ^ β j‖ ≤ Λ ^ D := by
  rw [Finset.Nat.mem_antidiagonalTuple] at hβ
  rw [norm_prod, ← hβ, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [(hlam j).1])]
  exact pow_le_pow_left₀ (by linarith [(hlam j).1]) (hlam j).2 _

theorem lamLePow_7 (x : ℂ → Fin 8 → ℤ) (lam : Fin 8 → ℝ) (hlam : ∀ j, 1 ≤ lam j) (u : ℂ) (T : ℝ)
    (hx : ∀ j, |(x u j : ℝ)| ≤ T) (D : ℕ) (γ : Fin 8 → ℕ)
    (hγ : γ ∈ Finset.Nat.antidiagonalTuple 8 D) : ‖lamInProof_40 x lam u γ‖ ≤ T ^ D := by
  rw [Finset.Nat.mem_antidiagonalTuple] at hγ
  unfold lamInProof_40
  rw [norm_prod, ← hγ, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
  rw [norm_pow, norm_div, Complex.norm_real, Complex.norm_intCast,
    Real.norm_of_nonneg (by linarith [hlam j] : (0 : ℝ) ≤ lam j)]
  refine pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (by linarith [hlam j])) ?_ _
  exact (div_le_self (abs_nonneg _) (hlam j)).trans (hx j)

theorem factorialLePow_2 (subringInProof_7 EquivPermCondition_4 DifferentiableOnBallCondition_3 η realInProof_160 g b nn A mm : ℝ) (hT : 0 < subringInProof_7) (hY : DifferentiableOnBallCondition_3 * (2 / EquivPermCondition_4) = 2 / subringInProof_7)
    (hZImpl : EquivPermCondition_4 * (DifferentiableOnBallCondition_3 * η) = 1 / subringInProof_7) (hg : g ≤ A) (hb : b ≤ A) (hg0 : 0 ≤ g)
    (hn0Impl : 0 ≤ nn) (hΛ : 0 ≤ realInProof_160) (hm : 0 ≤ mm) (hA0Impl : 0 ≤ A)
    (hC : 2 * nn * A + A * realInProof_160 * (1 + 4 * mm) + 2 * A * A * realInProof_160 + 2 * A * realInProof_160 + 6 < subringInProof_7) :
    g * nn * (DifferentiableOnBallCondition_3 * (2 / EquivPermCondition_4)) + b * (EquivPermCondition_4 * realInProof_160 * ((1 + 4 * mm) * η * DifferentiableOnBallCondition_3 + g * (2 * η * DifferentiableOnBallCondition_3))) < 1 := by
  have h0 : g * nn * (DifferentiableOnBallCondition_3 * (2 / EquivPermCondition_4)) + b * (EquivPermCondition_4 * realInProof_160 * ((1 + 4 * mm) * η * DifferentiableOnBallCondition_3 + g * (2 * η * DifferentiableOnBallCondition_3))) =
      g * nn * (2 / subringInProof_7) + b * (realInProof_160 * ((1 + 4 * mm) + 2 * g) * (EquivPermCondition_4 * (DifferentiableOnBallCondition_3 * η))) := by
    rw [hY]; ring
  rw [h0, hZImpl]
  have h1 : g * nn * (2 / subringInProof_7) + b * (realInProof_160 * ((1 + 4 * mm) + 2 * g) * (1 / subringInProof_7)) =
      (2 * g * nn + b * realInProof_160 * (1 + 4 * mm) + 2 * b * g * realInProof_160) / subringInProof_7 := by
    field_simp; ring
  rw [h1, div_lt_one hT]
  have h2 : 2 * g * nn ≤ 2 * A * nn := by gcongr
  have h3 : b * realInProof_160 * (1 + 4 * mm) ≤ A * realInProof_160 * (1 + 4 * mm) := by gcongr
  have h4 : 2 * b * g * realInProof_160 ≤ 2 * A * A * realInProof_160 := by gcongr
  have h5 : 0 ≤ 2 * A * realInProof_160 := by positivity
  nlinarith


theorem antidiagonalTupleCard : CharZeroIsAlgClosedCondition_6 := by
  intro δ' m ε hδ hε
  obtain ⟨Λ, hPowEqMulLeMulOfNonnegRight_4, hΛ, hAntidiagonalTuple_3, H⟩ := maxSynthPendingDepthInProof_14 δ' m hδ
  set D := antidiagonalTupleInProof δ' ε with denInProof_12
  set n := antidiagonalTupleInProof_2 ε * (antidiagonalTupleInProof_3 δ' ε + 1) with natDegreeInProof_33
  set A : ℕ := (Finset.Nat.antidiagonalTuple 8 D).card with hAEqAdd
  set C0 : ℝ := 2 * n * A + A * Λ ^ D * (1 + 4 * m) + 2 * A * A * Λ ^ D + 2 * A * Λ ^ D + 6
    with hC0Impl
  have hPowEqPowNonneg_11 : 0 ≤ Λ ^ D := pow_nonneg (by linarith) _
  refine ⟨hPowEqMulLeMulOfNonnegRight_4 / 2, by positivity, ⌈C0⌉₊ + 1, ?_⟩
  intro z x T U c t ch hz3 hZBound_5 hm hT0Impl hxTImpl hrel hclImpl
  have hTsubC : C0 < (T : ℝ) := by
    have h1 := Nat.le_ceil C0
    have h2 : ((⌈C0⌉₊ + 1 : ℕ) : ℝ) ≤ T := by exact_mod_cast hT0Impl
    push_cast at h2; linarith
  have hA0Impl : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hPowEqBy_747 : (0 : ℝ) ≤ 2 * n * A + A * Λ ^ D * (1 + 4 * m) + 2 * A * A * Λ ^ D := by
    positivity
  have toAffineInProof_5 : 6 ≤ C0 := by
    have : (0 : ℝ) ≤ 2 * A * Λ ^ D := by positivity
    rw [hC0Impl]; linarith
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hCoefficientNormIdentity : 1 ≤ T := by exact_mod_cast coefficientNormInProof
  set R : ℝ := hPowEqMulLeMulOfNonnegRight_4 / 2 with hSubmoduleConditionEqMaxSubmodule
  have hR : 0 < R := by positivity
  have hrp : (T : ℝ) ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (by linarith)
  have hScEqRpowNonneg : 0 ≤ (T : ℝ) ^ (-ε) := Real.rpow_nonneg (by linarith) _
  set η : ℝ := (T : ℝ) ^ (-(2 * (D : ℝ) + 2)) with antidiagonalTupleInProof_5
  have hη : η = 1 / (T : ℝ) ^ (2 * D + 2) := by
    rw [antidiagonalTupleInProof_5, Real.rpow_neg (by linarith), one_div]
    congr 1
    rw [show (2 * (D : ℝ) + 2) = ((2 * D + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hLtOfLtOfLeIdentity : (0 : ℝ) < T := by linarith
  have hValueNonneg_21 : 0 ≤ η := by rw [hη]; positivity
  have sqrtCard_3 : R * (T : ℝ) ^ (-ε) ≤ R := by
    have := mul_le_mul_of_nonneg_left hrp hR.le
    rwa [mul_one] at this
  have hSqrtCard_2 : 0 ≤ R * (T : ℝ) ^ (-ε) := mul_nonneg hR.le hScEqRpowNonneg
  obtain ⟨lam, hlam, hLam_53⟩ := H z x T U c (hPowEqMulLeMulOfNonnegRight_4 / 2 * (T : ℝ) ^ (-ε) / 2) η t ch hz3 hZBound_5 hm hxTImpl hrel
    hclImpl (by rw [← hSubmoduleConditionEqMaxSubmodule]; linarith)
  have hLamLeOne : ∀ j, 1 ≤ lam j := fun j => (hlam j).1
  intro J hJImpl
  have hJz : J.card = z := by omega
  set B := antidiagonalTupleFilter J D with hBdefImpl
  set Γ := KillingFormToSubmoduleCondition (z - 2) δ' D with antidiagonalTupleInProof_8
  have hIicFilter : B ⊆ Finset.Nat.antidiagonalTuple 8 D := Finset.filter_subset _ _
  have hAntidiagonalTupleEqFilterSubset : Γ ⊆ Finset.Nat.antidiagonalTuple 8 D := Finset.filter_subset _ _
  have hBA : (B.card : ℝ) ≤ A := by exact_mod_cast Finset.card_le_card hIicFilter
  have hCardEqCardLeCard : (Γ.card : ℝ) ≤ A := by exact_mod_cast Finset.card_le_card hAntidiagonalTupleEqFilterSubset
  set n' := (2 * D + 2) * T with hn'
  have hAntidiagonalTuple : ∀ β : Fin 8 → ℕ, ∃ φ : (Fin 8 → ℕ) → ℂ → ℂ,
      β ∈ Finset.Nat.antidiagonalTuple 8 D →
        (∀ γ, DifferentiableOn ℂ (φ γ) (ball 0 hPowEqMulLeMulOfNonnegRight_4)) ∧
        (∀ w ∈ ball (0 : ℂ) hPowEqMulLeMulOfNonnegRight_4, ∑ γ ∈ Γ, ‖φ γ w‖ ≤ 1) ∧
        ∀ u ∈ U, ‖lamInProof_40 x lam u β - ∑ γ ∈ Γ, φ γ (t u) * lamInProof_40 x lam u γ‖ ≤
          ((1 / 2 : ℝ) ^ n' + 4 * m * η) * (T : ℝ) ^ D := by
    intro β
    by_cases hβ : β ∈ Finset.Nat.antidiagonalTuple 8 D
    · obtain ⟨φ, h⟩ := hLam_53 D n' β hβ
      exact ⟨φ, fun _ => h⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h hβ⟩
  choose φ hφ using hAntidiagonalTuple
  have hcoefImpl : ∀ β ∈ B, ∀ γ ∈ Γ, ∀ l : ℕ, ‖JInvariantUnlikelyIntersections.ofRealIdentity_2 l (φ β γ) 0‖ * R ^ l ≤ 1 := by
    intro β hβ γ hγ l
    obtain ⟨hd, hs, -⟩ := hφ β (hIicFilter hβ)
    refine JInvariantUnlikelyIntersections.A.diffContOnClInProof (φ β γ) 0 R 1 hR ?_ ?_ l
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball 0 hR.ne']
      exact (hd γ).mono (closedBall_subset_ball (by rw [hSubmoduleConditionEqMaxSubmodule]; linarith))
    · intro w hw
      have hw' : w ∈ ball (0 : ℂ) hPowEqMulLeMulOfNonnegRight_4 :=
        closedBall_subset_ball (by rw [hSubmoduleConditionEqMaxSubmodule]; linarith) hw
      exact (Finset.single_le_sum (fun γ' _ => norm_nonneg (φ β γ' w)) hγ).trans (hs w hw')
  set lp : (Fin 8 → ℕ) → ℂ := fun β => ∏ j, ((lam j : ℝ) : ℂ) ^ β j with lamInProof_130
  set cc : ↥Γ × Fin n → (Fin 8 → ℕ) → ℂ := fun k β =>
    lp β * JInvariantUnlikelyIntersections.ofRealIdentity_2 (k.2 : ℕ) (φ β k.1) 0 * ((R : ℂ)) ^ (k.2 : ℕ) with antidiagonalTupleInProof_7
  have hcc : ∀ k, ∀ β ∈ B, ‖cc k β‖ ≤ Λ ^ D := by
    intro k β hβ
    rw [antidiagonalTupleInProof_7]
    show ‖lp β * JInvariantUnlikelyIntersections.ofRealIdentity_2 (k.2 : ℕ) (φ β k.1) 0 * ((R : ℂ)) ^ (k.2 : ℕ)‖ ≤ Λ ^ D
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
    have h1 := resultantLeLog lam Λ hlam D β (hIicFilter hβ)
    have h2 := hcoefImpl β hβ k.1 k.1.2 k.2
    calc ‖lp β‖ * ‖JInvariantUnlikelyIntersections.ofRealIdentity_2 (k.2 : ℕ) (φ β k.1) 0‖ * R ^ (k.2 : ℕ)
        = ‖lp β‖ * (‖JInvariantUnlikelyIntersections.ofRealIdentity_2 (k.2 : ℕ) (φ β k.1) 0‖ * R ^ (k.2 : ℕ)) := by ring
      _ ≤ Λ ^ D * 1 := mul_le_mul h1 h2 (by positivity) hPowEqPowNonneg_11
      _ = Λ ^ D := mul_one _
  have hcountImpl := finsuppLeCard cardCondition_28 cardBound_128 δ' ε hδ hε z hz3 hZBound_5 J hJz
  have hB1 : 1 ≤ B.card := by
    have := singleMemFilter J (by rw [← Finset.card_pos, hJz]; omega) (antidiagonalTupleInProof_3 δ' ε)
    exact Finset.card_pos.mpr this
  set X : ℕ := T ^ (D + 1) with hAlgebraMapEqEval
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have hAlgebraMapIdentity_10 : (X : ℝ) = (T : ℝ) ^ (D + 1) := by rw [hAlgebraMapEqEval]; push_cast; rfl
  have hNormLeT : (T : ℝ) ≤ X := by rw [hAlgebraMapIdentity_10]; exact le_self_pow₀ coefficientNormInProof (by omega)
  have hcard : (2 * (⌈(X : ℝ) * (B.card * X * Λ ^ D)⌉₊ + 1) + 1) ^
      (2 * Fintype.card (↥Γ × Fin n)) < (X + 1) ^ B.card := by
    refine powStrictBound_17 X B.card _ (Λ ^ D) hPowEqPowNonneg_11 hX1 ?_ ?_ hB1
    · have : 2 * (B.card : ℝ) * Λ ^ D ≤ 2 * A * Λ ^ D := by gcongr
      have hHTsubCIdentity := hTsubC
      rw [hC0Impl] at hHTsubCIdentity
      linarith
    · rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      calc 4 * (2 * (Γ.card * n)) = 8 * n * Γ.card := by ring
        _ ≤ B.card := hcountImpl
  obtain ⟨w, hw0, hValuationIdentity_7, hValuePos_33⟩ := existsCountable B cc (Λ ^ D) hcc X hX1 hcard
  refine ⟨mvPolynomialInProof_139 B w, mvPolynomialNeZero_73 B w hw0, mvPolynomialIsHomogeneous_68 J D w, mvPolynomialMemSupported_4 J D w, ?_⟩
  intro u hu
  rw [evalEqSum_18]
  set P : ℤ := ∑ β ∈ B, w β * ∏ j, x u j ^ β j with hPdef
  have hPc : (P : ℂ) = ∑ β ∈ B, (w β : ℂ) * lp β * lamInProof_40 x lam u β := by
    rw [hPdef]; push_cast
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [mul_assoc, ← elimEqMono x lam hLamLeOne u β]
    rfl
  have htu : ‖t u‖ ≤ R * (T : ℝ) ^ (-ε) / 2 := hclImpl.1 u hu
  have normAddLe : ‖t u‖ / R ≤ (T : ℝ) ^ (-ε) := by
    rw [div_le_iff₀ hR, mul_comm]; linarith
  have isNilpotentInProof_21 : 2 * (D : ℝ) + 2 ≤ ε * n := by
    have h1 : (16 : ℝ) / ε ≤ antidiagonalTupleInProof_2 ε := Nat.le_ceil _
    have h2 : (16 : ℝ) ≤ ε * antidiagonalTupleInProof_2 ε := by rw [div_le_iff₀ hε] at h1; linarith
    rw [natDegreeInProof_33, denInProof_12]
    unfold antidiagonalTupleInProof
    push_cast
    have h3 : (0 : ℝ) ≤ antidiagonalTupleInProof_3 δ' ε := Nat.cast_nonneg _
    have h4 : 16 * ((antidiagonalTupleInProof_3 δ' ε : ℝ) + 1) ≤ ε * antidiagonalTupleInProof_2 ε * ((antidiagonalTupleInProof_3 δ' ε : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right h2 (by linarith)
    have h5 : ε * ((antidiagonalTupleInProof_2 ε : ℝ) * ((antidiagonalTupleInProof_3 δ' ε : ℝ) + 1)) = ε * antidiagonalTupleInProof_2 ε * ((antidiagonalTupleInProof_3 δ' ε : ℝ) + 1) := by ring
    rw [h5]; linarith
  have hrn : (‖t u‖ / R) ^ n ≤ η := by
    calc (‖t u‖ / R) ^ n ≤ ((T : ℝ) ^ (-ε)) ^ n :=
          pow_le_pow_left₀ (by positivity) normAddLe _
      _ = (T : ℝ) ^ (-ε * n) := (Real.rpow_mul_natCast (by linarith) _ _).symm
      _ ≤ η := by
          rw [antidiagonalTupleInProof_5]
          exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by linarith)
  have hExpBound_9 : (1 / 2 : ℝ) ^ n' ≤ η := by
    rw [hη, one_div_pow]
    apply one_div_le_one_div_of_le (by positivity)
    have h1 : T ^ (2 * D + 2) ≤ 2 ^ n' := by
      rw [hn', pow_mul']
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    exact_mod_cast h1
  have hmainImpl := sMemEval B Γ n w lp (fun γ => lamInProof_40 x lam u γ) (fun β => lamInProof_40 x lam u β)
    (fun β γ => φ β γ (t u)) (fun β γ l => JInvariantUnlikelyIntersections.ofRealIdentity_2 l (φ β γ) 0) (t u) (R : ℂ)
    ((1 + 4 * m) * η * (T : ℝ) ^ D) (2 * η) ((T : ℝ) ^ D) X (Λ ^ D) (2 / X)
    (fun β hβ => ((hφ β (hIicFilter hβ)).2.2 u hu).trans (by
      have : (0 : ℝ) ≤ (T : ℝ) ^ D := by positivity
      have depCondition_6 : (1 + 4 * (m : ℝ)) * η = η + 4 * m * η := by ring
      rw [depCondition_6]
      exact mul_le_mul_of_nonneg_right (by linarith) this))
    (fun β hβ γ hγ => by
      obtain ⟨hd, hs, -⟩ := hφ β (hIicFilter hβ)
      have hdc : DiffContOnCl ℂ (φ β γ) (ball 0 R) := by
        apply DifferentiableOn.diffContOnCl
        rw [closure_ball 0 hR.ne']
        exact (hd γ).mono (closedBall_subset_ball (by rw [hSubmoduleConditionEqMaxSubmodule]; linarith))
      have hb : ∀ w ∈ closedBall (0 : ℂ) R, ‖φ β γ w‖ ≤ 1 := by
        intro w hw
        have hw' : w ∈ ball (0 : ℂ) hPowEqMulLeMulOfNonnegRight_4 :=
          closedBall_subset_ball (by rw [hSubmoduleConditionEqMaxSubmodule]; linarith) hw
        exact (Finset.single_le_sum (fun γ' _ => norm_nonneg (φ β γ' w)) hγ).trans (hs w hw')
      have ht2Impl : ‖t u - 0‖ ≤ R / 2 := by rw [sub_zero]; linarith
      have h := JInvariantUnlikelyIntersections.A.diffContOnClInProof_3 (φ β γ) 0 R 1 hR hdc hb n (t u) ht2Impl
      simp only [sub_zero] at h
      calc _ ≤ 2 * 1 * (‖t u‖ / R) ^ n := h
        _ ≤ 2 * η := by linarith)
    (fun γ hγ => lamLePow_7 x lam hLamLeOne u T (hxTImpl u hu) D γ (hAntidiagonalTupleEqFilterSubset hγ))
    (fun β _ => by
      have := hValuationIdentity_7 β
      have h2 : |(w β : ℝ)| ≤ ((X : ℤ) : ℝ) := by exact_mod_cast this
      simpa using h2)
    (fun β hβ => resultantLeLog lam Λ hlam D β (hIicFilter hβ))
    (by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]; linarith)
    (by rw [Complex.ofReal_ne_zero]; exact hR.ne') hPowEqPowNonneg_11 (by positivity)
    (fun γ hγ l hl => by
      have := hValuePos_33 (⟨γ, hγ⟩, ⟨l, Finset.mem_range.mp hl⟩)
      simpa [antidiagonalTupleInProof_7] using this)
  have hP1 : ‖(P : ℂ)‖ < 1 := by
    rw [hPc]
    refine lt_of_le_of_lt hmainImpl ?_
    have hY : (T : ℝ) ^ D * (2 / X) = 2 / T := by
      rw [hAlgebraMapIdentity_10, pow_succ]; field_simp
    have hZImpl : (X : ℝ) * ((T : ℝ) ^ D * η) = 1 / T := by
      rw [hAlgebraMapIdentity_10, hη]; field_simp; ring
    rw [hC0Impl] at hTsubC
    exact factorialLePow_2 T X ((T : ℝ) ^ D) η (Λ ^ D) Γ.card B.card n A m hLtOfLtOfLeIdentity hY hZImpl hCardEqCardLeCard hBA
      (Nat.cast_nonneg _) hn0Impl hPowEqPowNonneg_11 hm0 hA0Impl hTsubC
  have hP0 : P = 0 := by
    rw [Complex.norm_intCast] at hP1
    have : |P| < 1 := by exact_mod_cast hP1
    exact Int.abs_lt_one_iff.mp this
  rw [hP0, Int.cast_zero]

end

end JInvariantUnlikelyIntersections.H.AntidiagonalTupleMemAntidiagonalTheory

namespace JInvariantUnlikelyIntersections.H

theorem antidiagonalTupleInProof_4 : JInvariantUnlikelyIntersections.H.CharZeroIsAlgClosedCondition_6 := AntidiagonalTupleMemAntidiagonalTheory.antidiagonalTupleCard

end JInvariantUnlikelyIntersections.H
