module

public import P.BinaryFormInterpolation.NodePolynomials.NodeSub
public import P.BinaryFormInterpolation.NodePolynomials.RelIdentity

@[expose] public section

noncomputable section

namespace ArtinLSeries.NodeInterpolation.NodePrimesTheory

open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry ArithmeticProofFramework.BinaryForms Matrix Polynomial

theorem padicValIntIdentity_8 (ℓ : Nat.Primes) {σ : Type} (s : Finset σ) (f : σ → ℤ)
    (hf : ∀ x ∈ s, f x ≠ 0) : padicValInt ℓ (∏ x ∈ s, f x) = ∑ x ∈ s, padicValInt ℓ (f x) := by
  classical
  haveI := Fact.mk ℓ.2
  revert hf
  refine Finset.induction_on s (fun _ => by simp) ?_
  intro a s ha ih hf
  rw [Finset.prod_insert ha, Finset.sum_insert ha,
    padicValInt.mul (hf a (Finset.mem_insert_self a s))
      (Finset.prod_ne_zero_iff.2 fun x hx => hf x (Finset.mem_insert_of_mem hx)),
    ih fun x hx => hf x (Finset.mem_insert_of_mem hx)]

theorem padicValIntIdentity_9 (ℓ : Nat.Primes) {a : ℤ} (ha : a ≠ 0) (n : ℕ) :
    padicValInt ℓ (a ^ n) = n * padicValInt ℓ a := by
  have h := padicValIntIdentity_8 ℓ (Finset.range n) (fun _ => a) (fun _ _ => ha)
  simpa [Finset.prod_const, Finset.card_range] using h

theorem padicValIntIdentity_10 (ℓ : Nat.Primes) (a : ℤ) : padicValInt ℓ (-a) = padicValInt ℓ a := by
  simp [padicValInt]

variable {A : ArithmeticGaussianGeometry} {k : ℕ} (F : NodeInjInjectiveNodeData A k)

theorem nodeNeZero_4 {v w : Fin k} (h : v ≠ w) : F.node v - F.node w ≠ 0 :=
  sub_ne_zero.2 (F.inj.ne h)

theorem univIdentity_16 (v : Fin k) :
    F.metricStrictBound v = ∏ w ∈ Finset.univ.erase v, (F.node v - F.node w) := by
  unfold NodeInjInjectiveNodeData.metricStrictBound NodeInjInjectiveNodeData.univErase
  rw [Polynomial.eval_prod]
  simp

theorem coeffEqUniv_2 (b : ℕ) (m : Fin k) :
    (univFilter_17 F b m).coeff 0 =
      ∏ w ∈ (Finset.univ : Finset (Fin k)).filter (fun w => w < m), (F.node m - F.node w) ^ b := by
  unfold univFilter_17
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
  simp

theorem coeffNeZero_18 (b : ℕ) (m : Fin k) : (univFilter_17 F b m).coeff 0 ≠ 0 := by
  rw [coeffEqUniv_2]
  exact Finset.prod_ne_zero_iff.2 fun w hw =>
    pow_ne_zero _ (nodeNeZero_4 F (ne_of_gt (Finset.mem_filter.1 hw).2))

theorem padicValIntIdentity_3 (ℓ : Nat.Primes) (b : ℕ) :
    ∑ m, (padicValInt ℓ ((univFilter_17 F b m).coeff 0) : ℝ) =
      (b / 2 : ℝ) * ∑ v, (padicValInt ℓ (F.metricStrictBound v) : ℝ) := by
  classical
  set g : Fin k → Fin k → ℝ := fun v w => (padicValInt ℓ (F.node v - F.node w) : ℝ) with hg
  have hsym : ∀ v w, g v w = g w v := fun v w => by
    simp only [hg]
    rw [← neg_sub, padicValIntIdentity_10]
  have h1 : ∀ m, (padicValInt ℓ ((univFilter_17 F b m).coeff 0) : ℝ) =
      b * ∑ w, if w < m then g m w else 0 := by
    intro m
    have hNeInProof : ∀ w ∈ (Finset.univ : Finset (Fin k)).filter (fun w => w < m),
        (F.node m - F.node w) ^ b ≠ 0 :=
      fun w hw => pow_ne_zero _ (nodeNeZero_4 F (ne_of_gt (Finset.mem_filter.1 hw).2))
    rw [coeffEqUniv_2, padicValIntIdentity_8 ℓ _ _ hNeInProof, Nat.cast_sum, Finset.sum_filter,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs with hw
    · rw [padicValIntIdentity_9 ℓ (nodeNeZero_4 F (ne_of_gt hw))]
      push_cast
      rfl
    · simp
  have h2 : ∀ v, (padicValInt ℓ (F.metricStrictBound v) : ℝ) = ∑ w, if w ≠ v then g v w else 0 := by
    intro v
    rw [univIdentity_16 F v, padicValIntIdentity_8 ℓ _ _
      (fun w hw => nodeNeZero_4 F (Finset.ne_of_mem_erase hw).symm), Nat.cast_sum,
      ← Finset.filter_ne', Finset.sum_filter]
  have hsplit : ∀ v w, (if w ≠ v then g v w else 0) =
      (if w < v then g v w else 0) + (if v < w then g v w else 0) := by
    intro v w
    rcases lt_trichotomy w v with h | h | h
    · simp [h, h.ne, (not_lt.2 h.le)]
    · subst h
      simp
    · simp [h, h.ne', (not_lt.2 h.le)]
  have h3 : ∑ v, ∑ w, (if w ≠ v then g v w else 0) =
      2 * ∑ m, ∑ w, (if w < m then g m w else 0) := by
    have hc : ∑ v, ∑ w, (if v < w then g v w else 0) = ∑ v, ∑ w, (if w < v then g v w else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      rw [hsym]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [hc]
    ring
  rw [Finset.sum_congr rfl (fun m _ => h1 m), ← Finset.mul_sum,
    Finset.sum_congr rfl (fun v _ => h2 v), h3]
  ring

theorem polynomialNodeEqMul {b i : ℕ} (hbiImpl : b ≤ i) (m : Fin k) : polynomialNode F i m = univFilter_17 F b m * univErase_5 F b i m := by
  classical
  have hQ : polynomialNode F i m =
      ∏ w ∈ Finset.univ.erase m, (Polynomial.X + Polynomial.C (F.node m - F.node w)) ^ i := by
    unfold polynomialNode NodeInjInjectiveNodeData.univErase
    rw [Polynomial.prod_comp, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun w _ => ?_
    congr 1
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    rw [Polynomial.C_sub]
    ring
  rw [hQ]
  unfold univFilter_17 univErase_5
  rw [← Finset.filter_ne']
  simp only [Finset.prod_filter]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rcases lt_trichotomy w m with h | h | h
  · simp only [if_pos h, if_pos h.ne]
    rw [← pow_add, Nat.add_sub_cancel' hbiImpl]
  · subst h
    simp
  · simp only [if_pos h.ne', if_neg (not_lt.2 h.le)]
    rw [one_mul]

theorem padicValIntDistinct (ℓ : Nat.Primes) {b i : ℕ} (hbiImpl : b ≤ i) (hi : i ≤ 2 * F.intermediateFieldFrame) (m : Fin k) :
    ∃ f' : ℤ[X], ∃ c : ℤ, c ≠ 0 ∧ (padicValInt ℓ c : ℝ) ≤ F.padicValIntInProof_3 ℓ m ∧
      ∀ j < b, (univErase_5 F b i m * f').coeff j = if j = 0 then c else 0 := by
  classical
  set ddImpl : {w : Fin k // w ≠ m} → ℤ := fun s => F.node m - F.node s.1 with hdd
  have hPowerSeriesIdentity_4 : ∀ s, ddImpl s ≠ 0 := fun s => nodeNeZero_4 F s.2.symm
  set n : {w : Fin k // w ≠ m} → ℕ := fun s => if s.1 < m then i - b else i with hn
  obtain ⟨f', hf'⟩ := polynomialEqProd ddImpl hPowerSeriesIdentity_4 n b
  have hq : univErase_5 F b i m = ∏ s, (Polynomial.X + Polynomial.C (ddImpl s)) ^ n s := by
    unfold univErase_5
    exact Finset.prod_subtype _ (fun w => by simp) _
  refine ⟨f', ∏ s, ddImpl s ^ (n s + b),
    Finset.prod_ne_zero_iff.2 fun s _ => pow_ne_zero _ (hPowerSeriesIdentity_4 s), ?_, ?_⟩
  · have hd : F.metricStrictBound m = ∏ s : {w : Fin k // w ≠ m}, ddImpl s := by
      rw [univIdentity_16 F m]
      exact Finset.prod_subtype _ (fun w => by simp) _
    rw [padicValIntIdentity_8 ℓ _ _ (fun s _ => pow_ne_zero _ (hPowerSeriesIdentity_4 s))]
    unfold NodeInjInjectiveNodeData.padicValIntInProof_3
    rw [hd, padicValIntIdentity_8 ℓ _ _ (fun s _ => hPowerSeriesIdentity_4 s)]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [padicValIntIdentity_9 ℓ (hPowerSeriesIdentity_4 s)]
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have : n s + b ≤ 2 * (2 * F.intermediateFieldFrame) := by
      simp only [hn]
      split_ifs <;> omega
    exact_mod_cast this
  · intro j hj
    rw [hq]
    exact hf' j hj

end ArtinLSeries.NodeInterpolation.NodePrimesTheory
