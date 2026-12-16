module
public import P.EffectiveLogDerivatives.TangentVectorBounds.DualConditionCondition
public import P.EffectiveVojtaInequality.UltrafilterFrames.HcompHspan
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.mvPolynomialMatrix
open NumberField Module Matrix Arithmetic.V.EffectiveForm Arithmetic.V.UltrafilterLogDerivatives.mvPolynomialMatrix Arithmetic.V.UltrafilterLogDerivatives.mvPolynomialMatrix.ArithmeticCondition_55

namespace NumberFieldMatrixCondition_33

theorem logBound_5 {G G' : ℕ → ℕ} (hG : Lift G G') (n N M : ℕ) (hN : 0 < N) :
    Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Real.log N ≤ G' (n + N + M) := by
  have h := hG.1
  set b := n + N + M
  have h0 : ∀ x, x ≤ b → x ≤ G^[0] b := fun x hx => by simpa using hx
  have hn := h0 n (by omega)
  have hN' := h0 N (by omega)
  have hM := h0 M (by omega)
  have h1 := h0 1 (by omega)
  have hfac : n.factorial ≤ G^[3] b := h.up (h.factorialLeExp hn) (by norm_num)
  have hMN : (M + 1) * N ≤ G^[2] b := h.mulLeMax (h.add_memInProof hM h1) (h.up hN' (by norm_num))
  have hPowIdentity_720 : n * ((M + 1) * N) ≤ G^[3] b := h.mulLeMax (h.up hn (by norm_num)) hMN
  have hnN : n * N ≤ G^[3] b := h.up (h.mulLeMax hn hN') (by norm_num)
  have h4 : n.factorial + n * ((M + 1) * N) ≤ G^[4] b := h.add_memInProof hfac hPowIdentity_720
  have h5 : n.factorial + n * ((M + 1) * N) + n * N ≤ G^[5] b := h.add_memInProof h4 (h.up hnN (by norm_num))
  have hsum : n.factorial + n * ((M + 1) * N) + n * N ≤ G' b := hG.le h5 (by norm_num)
  have l1 : Real.log n.factorial ≤ n.factorial := Real.log_le_self (Nat.cast_nonneg _)
  have l2Impl : Real.log ((M + 1) * N : ℕ) ≤ ((M + 1) * N : ℕ) := Real.log_le_self (Nat.cast_nonneg _)
  have expLeNorm : Real.log N ≤ N := Real.log_le_self (Nat.cast_nonneg _)
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hcast : (n.factorial : ℝ) + n * (((M + 1) * N : ℕ) : ℝ) + n * N ≤ G' b := by exact_mod_cast hsum
  linarith [mul_le_mul_of_nonneg_left l2Impl hn0Impl, mul_le_mul_of_nonneg_left expLeNorm hn0Impl]

open ArithmeticCondition_55 Classical in
theorem arithmeticLeLog_3 (maximalIdealEqLog : NumberFieldFinitePlaceCondition_4) (rankOne : AbsoluteValueMatrixCondition_2) (n N : ℕ) {F B Φ : Type} [Field F] [NumberField F]
    [Fintype B] [Fintype Φ] (j : B → F) (u : B → Fin n → F) (ℓ : B → Matrix (Fin n) (Fin n) F) (c : F) (f : Φ → ℚ)
    (m : Φ → Fin n → ℚ) (E : Finset Nat.Primes) (Λ : ℝ) (hN : 0 < N) (hc : c ≠ 0)
    (hNeInProof_14 : ∀ β, j β ≠ 0 ∧ (∀ k, u β k ≠ 0) ∧ c * j β = (ℓ β).det) (hf : ∀ φ, f φ ≠ 0)
    (primesInProof_23 : ∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) (valuationWithZero_4 : ExpPrimesCondition E Λ f m)
    (hexpImpl : ∀ β k, InfinitePlaceFinitePlaceCondition N (u β k) (fun a => ℓ β a k) (fun φ => (f φ : F)) fun φ a => (m φ a : F))
    (a : InfinitePlace F → B) (b : FinitePlace F → B) :
    Arithmetic.V.infinitePlaceMult j u a b ≤ Real.log |(discr F : ℝ)| + finrank ℚ F * (n * Λ +
      (Real.log n.factorial + n * Real.log ((Fintype.card Φ + 1) * N : ℕ) + n * Real.log N)) := by
  set M := Fintype.card Φ
  have hΦ : Fintype.card Φ ≤ M := le_rfl
  obtain ⟨hPowEqMapPow, vAddRingChar, hw, hD⟩ := maximalIdealEqLog F
  obtain ⟨hValuationSubring, detIdentity_104⟩ := valuationWithZero_4
  simp only [InfinitePlaceFinitePlaceCondition] at hexpImpl
  have hdetImpl : ∀ β, (ℓ β).det = c * j β := fun β => ((hNeInProof_14 β).2.2).symm
  have hdet0 : ∀ β, (ℓ β).det ≠ 0 := fun β => by
    rw [hdetImpl]
    exact mul_ne_zero hc (hNeInProof_14 β).1
  have inlInr : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have hfin : (Function.mulSupport (fun w : FinitePlace F => w c) ∪
      Function.mulSupport (fun w : FinitePlace F => w (N : F)) ∪
      ⋃ β, (Function.mulSupport (fun w : FinitePlace F => w (j β)) ∪
        ⋃ k, Function.mulSupport (fun w : FinitePlace F => w (u β k)))).Finite :=
    ((FinitePlace.hasFiniteMulSupport hc).union (FinitePlace.hasFiniteMulSupport inlInr)).union
      (Set.finite_iUnion fun β => (FinitePlace.hasFiniteMulSupport (hNeInProof_14 β).1).union
        (Set.finite_iUnion fun k => FinitePlace.hasFiniteMulSupport ((hNeInProof_14 β).2.1 k)))
  have hout : ∀ w, w ∉ hfin.toFinset → w c = 1 ∧ w (N : F) = 1 ∧ ∀ β, w (j β) = 1 ∧ ∀ k, w (u β k) = 1 := by
    intro w hw
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_iUnion, Function.mem_mulSupport, not_or,
      not_exists, not_not] at hw
    exact ⟨hw.1.1, hw.1.2, fun β => ⟨(hw.2 β).1, (hw.2 β).2⟩⟩
  unfold Arithmetic.V.infinitePlaceMult
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) ?sub]
  case sub =>
    intro w hw
    by_contra hwS
    obtain ⟨_, _, hj⟩ := hout w hwS
    apply hw
    simp [(hj (b w)).1, (hj (b w)).2]
  have hinf : ∀ v : InfinitePlace F, Real.log (v (ℓ (a v)).det) ≤
      Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ := by
    intro v
    have h1 := detLeFactorial_4 n N M hΦ v (ℓ (a v)) m Λ hValuationSubring fun k => (hexpImpl (a v) k).1 v
    have hpos : 0 < v (ℓ (a v)).det := InfinitePlace.pos_iff.mpr (hdet0 _)
    have hMN : (0 : ℝ) < ((M + 1) * N : ℕ) := by exact_mod_cast Nat.mul_pos (Nat.succ_pos M) hN
    have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have h2 := Real.log_le_log hpos h1
    rw [Real.log_mul hfac.ne' (by positivity), Real.log_pow, Real.log_mul hMN.ne' (Real.exp_pos Λ).ne',
      Real.log_exp] at h2
    linarith
  refine le_trans (add_le_add (Finset.sum_le_sum (g := fun v : InfinitePlace F => (v.mult : ℝ) *
      (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ - Real.log (v c))) fun v _ => ?_)
    (Finset.sum_le_sum (g := fun w : FinitePlace F => -Real.log (w c) - n * Real.log (w (N : F)) +
      (if hPowEqMapPow w ∉ E then vAddRingChar w * Real.log (hPowEqMapPow w : ℕ) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0))
      fun w _ => ?_)) ?_
  · have hvImpl : Real.log (v (j (a v))) = Real.log (v (ℓ (a v)).det) - Real.log (v c) := by
      rw [hdetImpl, map_mul, Real.log_mul (InfinitePlace.pos_iff.mpr hc).ne'
        (InfinitePlace.pos_iff.mpr (hNeInProof_14 _).1).ne']
      ring
    rw [hvImpl]
    exact mul_le_mul_of_nonneg_left (by linarith [hinf v]) (Nat.cast_nonneg _)
  · obtain ⟨hEPos, hvalImpl, hnorm, hlt⟩ := hw w
    obtain ⟨ρ, hEqInProof_46, hρ, hm⟩ := detIdentity_104 (hPowEqMapPow w)
    have hj : Real.log (w (j (b w))) = Real.log (w (ℓ (b w)).det) - Real.log (w c) := by
      rw [hdetImpl, map_mul, Real.log_mul (FinitePlace.pos_iff.mpr hc).ne'
        (FinitePlace.pos_iff.mpr (hNeInProof_14 _).1).ne']
      ring
    have complexInProof_7 : 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := Real.log_natCast_nonneg _
    rw [hj]
    split_ifs with hu hCoeffEqPolynomial hCoeffEqPolynomial
    · have key := logBound_427 rankOne n N hN w (hPowEqMapPow w) (vAddRingChar w) hEPos hvalImpl hnorm hlt E (primesInProof_23 _) f hf m ρ hEqInProof_46 hρ hm
        (ℓ (b w)) (u (b w)) (hdet0 _) (fun k => (hexpImpl (b w) k).2 w) _ complexInProof_7 fun _ => rfl
      linarith [key.1 hCoeffEqPolynomial]
    · have key := logBound_427 rankOne n N hN w (hPowEqMapPow w) (vAddRingChar w) hEPos hvalImpl hnorm hlt E (primesInProof_23 _) f hf m ρ hEqInProof_46 hρ hm
        (ℓ (b w)) (u (b w)) (hdet0 _) (fun k => (hexpImpl (b w) k).2 w) _ complexInProof_7 fun _ => rfl
      linarith [key.2 hCoeffEqPolynomial]
    · have key := logBound_427 rankOne n N hN w (hPowEqMapPow w) (vAddRingChar w) hEPos hvalImpl hnorm hlt E (primesInProof_23 _) f hf m ρ hEqInProof_46 hρ hm
        (ℓ (b w)) (u (b w)) (hdet0 _) (fun k => (hexpImpl (b w) k).2 w) 0 le_rfl fun h => absurd h hu
      linarith [key.1 hCoeffEqPolynomial]
    · have key := logBound_427 rankOne n N hN w (hPowEqMapPow w) (vAddRingChar w) hEPos hvalImpl hnorm hlt E (primesInProof_23 _) f hf m ρ hEqInProof_46 hρ hm
        (ℓ (b w)) (u (b w)) (hdet0 _) (fun k => (hexpImpl (b w) k).2 w) 0 le_rfl fun h => absurd h hu
      linarith [key.2 hCoeffEqPolynomial]
  · set S := hfin.toFinset
    have hpc := infinitePlaceEqZero_3 c hc S fun w hw => (hout w hw).1
    have coprimeCard := infinitePlaceEqZero_3 (N : F) inlInr S fun w hw => (hout w hw).2.1
    have hmult : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    simp only [InfinitePlace.map_natCast] at coprimeCard
    rw [← Finset.sum_mul, hmult] at coprimeCard
    have hD' := hD (S.filter fun w => hPowEqMapPow w ∉ E)
    rw [Finset.sum_filter] at hD'
    have h1 : ∑ v : InfinitePlace F, (v.mult : ℝ) *
        (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ - Real.log (v c)) =
        finrank ℚ F * (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ) -
          ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v c) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmult]
    have h2 : ∑ w ∈ S, (-Real.log (w c) - n * Real.log (w (N : F)) +
        (if hPowEqMapPow w ∉ E then vAddRingChar w * Real.log (hPowEqMapPow w : ℕ) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) =
        -∑ w ∈ S, Real.log (w c) - n * ∑ w ∈ S, Real.log (w (N : F)) +
          ∑ w ∈ S, (if hPowEqMapPow w ∉ E then vAddRingChar w * Real.log (hPowEqMapPow w : ℕ) -
            Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
    have h3 : (n : ℝ) * ∑ w ∈ S, Real.log (w (N : F)) = -(n * (finrank ℚ F * Real.log N)) := by
      rw [show ∑ w ∈ S, Real.log (w (N : F)) = -(finrank ℚ F * Real.log N) by linarith]
      ring
    rw [h1, h2, h3]
    have h4 : (finrank ℚ F : ℝ) * (n * Λ + (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) +
        n * Real.log N)) = finrank ℚ F * (Real.log n.factorial + n * Real.log ((M + 1) * N : ℕ) + n * Λ) +
          n * (finrank ℚ F * Real.log N) := by ring
    rw [h4]
    linarith

end NumberFieldMatrixCondition_33

open NumberFieldMatrixCondition_33 in
theorem liftCondition_66 : LiftCondition_116 := by
  intro maximalIdealEqLog rankOne G G' hG n N F B Φ _ _ _ _ j u ℓ c f m E Λ hN hc hNeInProof_14 hf primesInProof_23 valuationWithZero_4 hexpImpl a b
  refine (arithmeticLeLog_3 maximalIdealEqLog rankOne n N j u ℓ c f m E Λ hN hc hNeInProof_14 hf primesInProof_23 valuationWithZero_4 hexpImpl a b).trans ?_
  have hC := logBound_5 hG n N (Fintype.card Φ) hN
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  gcongr

end Arithmetic.V.EffectiveLogDerivatives.mvPolynomialMatrix
