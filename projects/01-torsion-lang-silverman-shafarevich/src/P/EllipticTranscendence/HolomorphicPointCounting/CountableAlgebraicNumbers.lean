import Mathlib
import P.EllipticTranscendence.HolomorphicPointCounting.AntidiagonalTupleP
import P.EllipticTranscendence.HolomorphicPointCounting.BallDifferentiableOn

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.H.AntidiagonalTupleDegreeOfTheory

open Metric Finset

noncomputable section

variable {n : ℕ}

abbrev MvPolynomialCardCondition_5 (S₀ : Finset (Fin n)) (E : ℕ) : Type := S₀ → Fin (E + 1)

def modularFormCard (S₀ : Finset (Fin n)) (E : ℕ) : ℕ := Fintype.card (MvPolynomialCardCondition_5 S₀ E)

def equivFinInProof (P : cardCharZero n) (S₀ : Finset (Fin n)) (E : ℕ) (k : Fin (modularFormCard S₀ E)) (q : ℂ) : ℂ :=
  ∏ s : S₀, P.φ s q ^ (((Fintype.equivFin (MvPolynomialCardCondition_5 S₀ E)).symm k s : ℕ))

theorem differentiableOnEquivFin (P : cardCharZero n) (S₀ : Finset (Fin n)) (E : ℕ) (k : Fin (modularFormCard S₀ E)) :
    DifferentiableOn ℂ (equivFinInProof P S₀ E k) (ball 0 1) := by
  unfold equivFinInProof
  exact DifferentiableOn.fun_finsetProd (fun s _ => (P.diff s).pow _)

theorem prodEqEquivFin (P : cardCharZero n) (S₀ : Finset (Fin n)) (E : ℕ) (d : S₀ → ℕ) (hd : ∀ s, d s ≤ E) :
    (fun q => ∏ s : S₀, P.φ s q ^ d s) =
      equivFinInProof P S₀ E (Fintype.equivFin (MvPolynomialCardCondition_5 S₀ E) (fun s => ⟨d s, Nat.lt_succ_of_le (hd s)⟩)) := by
  funext q
  simp [equivFinInProof]

theorem mvPolynomialEqEquivFin (P : cardCharZero n) (S₀ : Finset (Fin n)) (E : ℕ) (Q : MvPolynomial S₀ ℂ)
    (hQ : ∀ s, Q.degreeOf s ≤ E) :
    ∃ w : Fin (modularFormCard S₀ E) → ℂ, ∀ q, MvPolynomial.eval (fun s : S₀ => P.φ s q) Q =
      ∑ k, w k * equivFinInProof P S₀ E k q := by
  have hmem : (fun q => MvPolynomial.eval (fun s : S₀ => P.φ s q) Q) ∈
      Submodule.span ℂ (Set.range (equivFinInProof P S₀ E)) := by
    have h : (fun q => MvPolynomial.eval (fun s : S₀ => P.φ s q) Q) =
        ∑ d ∈ Q.support, Q.coeff d • (fun q => ∏ s : S₀, P.φ s q ^ d s) := by
      funext q
      simp [MvPolynomial.eval_eq', Finset.sum_apply]
    rw [h]
    refine Submodule.sum_mem _ (fun d hd => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    rw [prodEqEquivFin P S₀ E (fun s => d s)
      (fun s => (MvPolynomial.monomial_le_degreeOf s hd).trans (hQ s))]
    exact Set.mem_range_self _
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
  refine ⟨c, fun q => ?_⟩
  have h := congrFun hc q
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  exact h.symm

def bindEqAlgebraMap (P : cardCharZero n) (S₀ : Finset (Fin n)) (E : ℕ) (ikImpl : Fin (n * E + 1) × Fin (modularFormCard S₀ E))
    (u : ℂ) : ℂ :=
  u ^ (ikImpl.1 : ℕ) * equivFinInProof P S₀ E ikImpl.2 (eeImpl u)

theorem addGtMonomial (P : cardCharZero n) (S₀ : Finset (Fin n)) (E : ℕ) (d : S₀ → ℕ) (hd : ∀ s, d s ≤ E) :
    (fun u => ∏ s : S₀, P.β u s ^ d s) ∈ Submodule.span ℂ (Set.range (bindEqAlgebraMap P S₀ E)) := by
  classical
  have h : (fun u => ∏ s : S₀, P.β u s ^ d s) =
      ∑ p ∈ Fintype.piFinset (fun s : S₀ => Finset.range (d s + 1)),
        (∏ s : S₀, ((P.e s : ℂ) ^ (p s) * ((d s).choose (p s) : ℂ))) •
          (fun u => u ^ (∑ s, p s) * ∏ s : S₀, P.φ s (eeImpl u) ^ (d s - p s)) := by
    funext u
    simp only [cardCharZero.β, add_pow, Finset.prod_univ_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun s _ => ?_)
    ring
  rw [h]
  refine Submodule.sum_mem _ (fun p hp => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
  have hp' : ∀ s, p s ≤ d s := fun s => by
    have := Fintype.mem_piFinset.1 hp s
    simp only [Finset.mem_range] at this
    omega
  have hsum : ∑ s, p s ≤ n * E := by
    calc ∑ s, p s ≤ ∑ _s : S₀, E := Finset.sum_le_sum (fun s _ => (hp' s).trans (hd s))
      _ = S₀.card * E := by simp
      _ ≤ n * E := by
        apply Nat.mul_le_mul_right
        simpa using S₀.card_le_univ
  refine ⟨(⟨∑ s, p s, Nat.lt_succ_of_le hsum⟩,
    Fintype.equivFin (MvPolynomialCardCondition_5 S₀ E) (fun s => ⟨d s - p s, by have := hd s; omega⟩)), ?_⟩
  funext u
  simp [bindEqAlgebraMap, equivFinInProof]

theorem mvPolynomialEqEquivFin_2 (P : cardCharZero n) (S₀ : Finset (Fin n)) (E : ℕ) (Q : MvPolynomial S₀ ℂ)
    (hQ : ∀ s, Q.degreeOf s ≤ E) :
    ∃ w : Fin (n * E + 1) → Fin (modularFormCard S₀ E) → ℂ, ∀ u,
      MvPolynomial.eval (fun s : S₀ => P.β u s) Q = JInvariantUnlikelyIntersections.A.ballInProof_5 (equivFinInProof P S₀ E) w u := by
  have hmem : (fun u => MvPolynomial.eval (fun s : S₀ => P.β u s) Q) ∈
      Submodule.span ℂ (Set.range (bindEqAlgebraMap P S₀ E)) := by
    have h : (fun u => MvPolynomial.eval (fun s : S₀ => P.β u s) Q) =
        ∑ d ∈ Q.support, Q.coeff d • (fun u => ∏ s : S₀, P.β u s ^ d s) := by
      funext u
      simp [MvPolynomial.eval_eq', Finset.sum_apply]
    rw [h]
    exact Submodule.sum_mem _ (fun d hd => Submodule.smul_mem _ _ (addGtMonomial P S₀ E (fun s => d s)
      (fun s => (MvPolynomial.monomial_le_degreeOf s hd).trans (hQ s))))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
  refine ⟨fun i k => c (i, k), fun u => ?_⟩
  have h := congrFun hc u
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [← h]
  simp only [bindEqAlgebraMap, JInvariantUnlikelyIntersections.A.ballInProof_5, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
  ring

theorem mvPolynomialNeZero_26 (P : cardCharZero n) (S₀ : Finset (Fin n)) (hI : Indep P S₀) (Q : MvPolynomial S₀ ℂ)
    (hQ : Q ≠ 0) : ∃ u ∈ HsInProof, MvPolynomial.eval (fun s : S₀ => P.β u s) Q ≠ 0 := by
  by_contra h
  push Not at h
  exact hQ (hI Q h)

theorem ballMembership_7 {u : ℂ} (hu : u ∈ HsInProof) : eeImpl u ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, normEqExp]
  have : 0 < u.im := hu
  have h : -2 * Real.pi * u.im < 0 := by nlinarith [Real.pi_pos]
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp 0 := Real.exp_lt_exp.2 h
    _ = 1 := Real.exp_zero

theorem closedBallMembership_3 {u : ℂ} (hu : u ∈ R) : eeImpl u ∈ closedBall (0 : ℂ) (1 / 4) := by
  rw [mem_closedBall_zero_iff, normEqExp]
  have h1 : 1 ≤ u.im := hu.2.2
  have h2 : Real.exp (-2 * Real.pi * u.im) ≤ Real.exp (-(2 * Real.pi)) :=
    Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
  have h3 := Real.add_one_le_exp (2 * Real.pi)
  have h4 : Real.exp (-(2 * Real.pi)) * Real.exp (2 * Real.pi) = 1 := by
    rw [← Real.exp_add]; simp
  have h5 := Real.pi_gt_three
  have h6Impl := Real.exp_pos (-(2 * Real.pi))
  nlinarith

theorem aevalIffSumAlgEquiv (P : cardCharZero n) (k : Fin n) (h : ∃ w : ℂ, ∀ u ∈ HsInProof, P.β u k = w) : P.e k = 0 := by
  obtain ⟨w, hw⟩ := h
  by_contra hNeInProof
  have he : (1 : ℝ) ≤ P.e k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hNeInProof
  have hB : 0 ≤ P.B := (norm_nonneg _).trans (P.bound k 0 (by simp))
  set t : ℝ := ‖w‖ + P.B + 1 with ht
  have htposImpl : 0 < t := by positivity
  have hu : ((t : ℂ) * Complex.I) ∈ HsInProof := by
    show 0 < ((t : ℂ) * Complex.I).im
    simpa using htposImpl
  have hb := P.bound k _ (ballMembership_7 hu)
  have hw' := hw _ hu
  simp only [cardCharZero.β] at hw'
  have h1 : ‖(P.e k : ℂ) * ((t : ℂ) * Complex.I)‖ = (P.e k : ℝ) * t := by
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
      abs_of_pos htposImpl, mul_one]
  have h2 : (P.e k : ℂ) * ((t : ℂ) * Complex.I) = w - P.φ k (eeImpl ((t : ℂ) * Complex.I)) := by
    rw [← hw']; ring
  have h3 : ‖(P.e k : ℂ) * ((t : ℂ) * Complex.I)‖ ≤ ‖w‖ + P.B := by
    rw [h2]; exact (norm_sub_le _ _).trans (by linarith)
  rw [h1] at h3
  nlinarith

theorem cardBound_197 (A : Finset ℂ) (hA : (A : Set ℂ) ⊆ R) (hs : ∀ u ∈ A, ∀ v ∈ A, eeImpl u = eeImpl v) :
    A.card ≤ 3 := by
  classical
  rcases A.eq_empty_or_nonempty with h | ⟨u0, hu0⟩
  · simp [h]
  have hsub : A ⊆ {u0 - 1, u0, u0 + 1} := by
    intro v hvImpl
    have he := hs v hvImpl u0 hu0
    unfold eeImpl at he
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
    have hI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h2 : (2 * Real.pi * Complex.I : ℂ) * (v - u0 - m) = 0 := by linear_combination hm
    have h3 : v = u0 + m := by
      have := (mul_eq_zero.1 h2).resolve_left hI
      linear_combination this
    have hreImpl : v.re = u0.re + m := by rw [h3]; simp
    have hv' := hA hvImpl
    have hu' := hA hu0
    simp only [R, Set.mem_ofPred_eq] at hv' hu'
    have hm1 : (m : ℝ) ≤ 1 := by linarith
    have hm2Impl : (-1 : ℝ) ≤ m := by linarith
    have hAStrictBound : m ≤ 1 := by exact_mod_cast hm1
    have hMulLeMulOfNonnegLeftIdentity_9 : -1 ≤ m := by exact_mod_cast hm2Impl
    have : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    rcases this with h | h | h <;> subst h <;> simp [h3] <;> ring_nf <;> simp
  exact (Finset.card_le_card hsub).trans Finset.card_le_three

theorem keySingleMem (j0Impl : Fin 8) (d : ℕ) :
    ∀ β ∈ antidiagonalTupleFilter {j0Impl} d, ∀ β' ∈ antidiagonalTupleFilter {j0Impl} d, β = β' := by
  have key : ∀ γ ∈ antidiagonalTupleFilter {j0Impl} d, γ = Pi.single j0Impl d := by
    intro γ hγ
    simp only [antidiagonalTupleFilter, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple,
      Finset.mem_singleton] at hγ
    funext j
    by_cases hj : j = j0Impl
    · subst hj
      rw [← hγ.1, Finset.sum_eq_single j (fun b _ hb => hγ.2 b hb) (by simp)]
      simp
    · rw [hγ.2 j hj]
      simp [hj]
  intro β hβ β' hβ'
  rw [key β hβ, key β' hβ']

theorem logLePow_31 (T a : ℝ) (hT : 1 ≤ T) (ha : 0 < a) : Real.log T ^ 2 ≤ (2 / a) ^ 2 * T ^ a := by
  have h := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ T) (by linarith : 0 < a / 2)
  have h0 := Real.log_nonneg hT
  have h1 : Real.log T ^ 2 ≤ (T ^ (a / 2) / (a / 2)) ^ 2 := pow_le_pow_left₀ h0 h 2
  have h2 : (T ^ (a / 2)) ^ 2 = T ^ a := by
    rw [← Real.rpow_two, ← Real.rpow_mul (by linarith)]
    ring_nf
  calc Real.log T ^ 2 ≤ (T ^ (a / 2) / (a / 2)) ^ 2 := h1
    _ = (2 / a) ^ 2 * (T ^ (a / 2)) ^ 2 := by field_simp
    _ = (2 / a) ^ 2 * T ^ a := by rw [h2]

open scoped Classical in
theorem cardLeMul_8 (subringMvPolynomial : Finset ℂ) (m : ℕ) (W : Fin m → Set ℂ) (hcov : ∀ u ∈ subringMvPolynomial, ∃ j, u ∈ W j)
    (B : ℝ) (hB : ∀ j, ((subringMvPolynomial.filter (fun u => u ∈ W j)).card : ℝ) ≤ B) : (subringMvPolynomial.card : ℝ) ≤ m * B := by
  have hsub : subringMvPolynomial ⊆ Finset.univ.biUnion (fun j => subringMvPolynomial.filter (fun u => u ∈ W j)) := by
    intro u hu
    obtain ⟨j, hj⟩ := hcov u hu
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨j, hu, hj⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2 : (subringMvPolynomial.card : ℝ) ≤ ∑ j, ((subringMvPolynomial.filter (fun u => u ∈ W j)).card : ℝ) := by exact_mod_cast h1
  calc (subringMvPolynomial.card : ℝ) ≤ ∑ j, ((subringMvPolynomial.filter (fun u => u ∈ W j)).card : ℝ) := h2
    _ ≤ ∑ _j : Fin m, B := Finset.sum_le_sum (fun j _ => hB j)
    _ = m * B := by simp

theorem ncardLeB (A : Set ℂ) (B : ℝ) (h : ∀ subringMvPolynomial : Finset ℂ, (subringMvPolynomial : Set ℂ) ⊆ A → (subringMvPolynomial.card : ℝ) ≤ B) :
    A.Finite ∧ (A.ncard : ℝ) ≤ B := by
  have hfin : A.Finite := by
    by_contra hinf
    obtain ⟨t, ht, hc⟩ := Set.Infinite.exists_subset_card_eq hinf (⌈B⌉₊ + 1)
    have h1 := h t ht
    rw [hc] at h1
    push_cast at h1
    linarith [Nat.le_ceil B]
  refine ⟨hfin, ?_⟩
  have h1 := h hfin.toFinset (by simp)
  rwa [Set.ncard_eq_toFinset_card A hfin]

def countableAlgebraicNumbers (P : cardCharZero n) {S₀ : Finset (Fin n)} {idealMvPolynomial : ℕ} (d : ℕ)
    (Q : CardCarrier_4 idealMvPolynomial → (Fin 8 → ℕ) → MvPolynomial S₀ ℂ) :
    (J' : CardCarrier_4 idealMvPolynomial) → ℂ → AntidiagonalTupleCarrier J'.1 d → ℂ :=
  fun J' u α => MvPolynomial.eval (fun s : S₀ => P.β u s) (Q J' α.1)

end

end JInvariantUnlikelyIntersections.H.AntidiagonalTupleDegreeOfTheory
