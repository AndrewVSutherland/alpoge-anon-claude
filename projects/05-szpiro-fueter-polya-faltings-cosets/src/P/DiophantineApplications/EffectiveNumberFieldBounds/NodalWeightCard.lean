module
public import P.DiophantineApplications.EffectiveNumberFieldBounds.CorollariesCondition5

@[expose] public section

noncomputable section

namespace Corollaries.EffectiveNumberFieldBounds

open NumberField Height Real Module Polynomial Lagrange AbcStatement Arithmetic.V.EffectiveForm

variable {L : Type} [Field L]

private def nodalWeightInProof {N : ℕ} (A : Finset (Fin N)) (e : Fin N → L) (m : ℕ) :
    Fin m × Fin N → L :=
  fun p => if p.2 ∈ A then nodalWeight A e p.2 * e p.2 ^ (p.1 : ℕ) else 0

private lemma powEqNodal {N : ℕ} {A : Finset (Fin N)} {e : Fin N → L}
    (he : Set.InjOn e A) {x : L} (hx : ∀ a ∈ A, x ≠ e a) (j : Fin A.card) :
    x ^ (j : ℕ) = (nodal A e).eval x *
      ∑ a, nodalWeightInProof A e A.card (j, a) * DefsAppendTheory.separableInProof_3 A e x a := by
  have hdegImpl : ((X : L[X]) ^ (j : ℕ)).degree < A.card := by
    rw [degree_X_pow]
    exact_mod_cast j.isLt
  have h := congrArg (eval x) (eq_interpolate he hdegImpl)
  rw [eval_interpolate_not_at_node _ hx] at h
  simp only [eval_pow, eval_X] at h
  rw [h, ← Finset.sum_subset (Finset.subset_univ A)
    (fun a _ ha => by simp [nodalWeightInProof, ha])]
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [nodalWeightInProof, DefsAppendTheory.separableInProof_3, ha, ite_true]
  ring

private lemma logHeightLeTotalWeight_11 [NumberField L] {N : ℕ} {A : Finset (Fin N)} {e : Fin N → L}
    (he : Set.InjOn e A) {x : L} (hx : ∀ a ∈ A, x ≠ e a) :
    logHeight (fun j : Fin A.card => x ^ (j : ℕ)) ≤
      totalWeight L * log N + logHeight (nodalWeightInProof A e A.card) +
        logHeight (DefsAppendTheory.separableInProof_3 A e x) := by
  have hf : (nodal A e).eval x ≠ 0 := by
    rw [eval_nodal]
    exact Finset.prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr (hx a ha)
  have hvImpl : (fun j : Fin A.card => x ^ (j : ℕ)) = (nodal A e).eval x •
      fun j : Fin A.card =>
        ∑ a, nodalWeightInProof A e A.card (j, a) * DefsAppendTheory.separableInProof_3 A e x a := by
    funext j
    rw [Pi.smul_apply, smul_eq_mul]
    exact powEqNodal he hx j
  rw [hvImpl, logHeight_smul_eq_logHeight _ hf]
  simpa using logHeight_linearMap_apply_le (nodalWeightInProof A e A.card)
    (DefsAppendTheory.separableInProof_3 A e x)

private lemma cardLeLogHeight [NumberField L] {N : ℕ} {A : Finset (Fin N)}
    {e : Fin N → L} (he : Set.InjOn e A) {x : L} (hx : ∀ a ∈ A, x ≠ e a) :
    ((A.card : ℝ) - 1) * logHeight₁ x ≤ logHeight (DefsAppendTheory.separableInProof_3 A e x) +
      (totalWeight L * log N + logHeight (nodalWeightInProof A e A.card)) := by
  have hu := logHeight_nonneg (DefsAppendTheory.separableInProof_3 A e x)
  have hN := Real.log_natCast_nonneg N
  have hc := logHeight_nonneg (nodalWeightInProof A e A.card)
  have hw : (0 : ℝ) ≤ totalWeight L := Nat.cast_nonneg _
  obtain hm | hm := Nat.eq_zero_or_pos A.card
  · have h0 := zero_le_logHeight₁ x
    have hm' : (A.card : ℝ) = 0 := by exact_mod_cast hm
    rw [hm']
    nlinarith
  · have hy := logHeightLeTotalWeight_11 he hx
    have hg : ![x ^ (A.card - 1), 1] = (fun j : Fin A.card => x ^ (j : ℕ)) ∘
        ![⟨A.card - 1, by omega⟩, ⟨0, hm⟩] := by
      funext i
      fin_cases i <;> simp
    have h1 : ((A.card : ℝ) - 1) * logHeight₁ x = logHeight ![x ^ (A.card - 1), 1] := by
      rw [← logHeight₁_eq_logHeight, logHeight₁_pow, Nat.cast_sub (by omega : 1 ≤ A.card),
        Nat.cast_one]
    rw [h1, hg]
    linarith [logHeight_comp_le ![(⟨A.card - 1, by omega⟩ : Fin A.card), ⟨0, hm⟩]
      (fun j : Fin A.card => x ^ (j : ℕ))]

private lemma prodLeSum_3 [NumberField L] {ι : Type} (s : Finset ι) (f : ι → L) :
    ht (∏ i ∈ s, f i) ≤ ∑ i ∈ s, ht (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    linarith [mulLeAdd_2 (f a) (∏ i ∈ s, f i)]

private lemma nodalWeightLeAdd [NumberField L] {g N : ℕ} {A : Finset (Fin N)} {e : Fin N → L}
    (hN : N ≤ g) (he : ∀ a, ht (e a) ≤ g) (p : Fin A.card × Fin N) :
    ht (nodalWeightInProof A e A.card p) ≤ (g : ℝ) * (2 * g + 1) + g * g := by
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hA : (A.card : ℝ) ≤ g := by
    exact_mod_cast (Finset.card_le_univ A).trans (by simpa using hN)
  unfold nodalWeightInProof
  split_ifs with ha
  · have hw : ht (nodalWeight A e p.2) ≤ g * (2 * g + 1) := by
      refine (prodLeSum_3 _ _).trans ?_
      have hsub : ∀ b ∈ A.erase p.2, ht (e p.2 - e b)⁻¹ ≤ 2 * g + 1 := fun b _ => by
        rw [unfoldLogHeightEq]
        linarith [subLeLog (e p.2) (e b), he p.2, he b,
          Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine (Finset.sum_le_card_nsmul _ _ _ hsub).trans ?_
      rw [nsmul_eq_mul]
      have hc : ((A.erase p.2).card : ℝ) ≤ g :=
        (Nat.cast_le.mpr (Finset.card_erase_le)).trans hA
      gcongr
    have hj : ((p.1 : ℕ) : ℝ) ≤ g := (Nat.cast_le.mpr p.1.isLt.le).trans hA
    have hp : ht (e p.2 ^ (p.1 : ℕ)) ≤ g * g := by
      rw [powEqMul_3]
      exact mul_le_mul hj (he p.2) (valueNonneg_2 _) hg
    linarith [mulLeAdd_2 (nodalWeight A e p.2) (e p.2 ^ (p.1 : ℕ))]
  · rw [valueEqZero_19]
    positivity

private lemma logLePow_2 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    g + g * g * (g * g + g + g * g + g * g) ≤ G' g := by
  have h := hG.1
  have s₀ : g ≤ G^[0] g := h.bLePow 0 g
  have s₁ : g * g ≤ G^[1] g := h.mulLeMax s₀ s₀
  have s₂ : g * g + g ≤ G^[2] g := h.add_memInProof s₁ (h.up s₀ (by norm_num))
  have s₃ : g * g + g + g * g ≤ G^[3] g := h.add_memInProof s₂ (h.up s₁ (by norm_num))
  have s₄ : g * g + g + g * g + g * g ≤ G^[4] g := h.add_memInProof s₃ (h.up s₁ (by norm_num))
  have s₅ : g * g * (g * g + g + g * g + g * g) ≤ G^[5] g := h.mulLeMax (h.up s₁ (by norm_num)) s₄
  exact hG.le (h.add_memInProof (h.up s₀ (by norm_num)) s₅) (by norm_num)

theorem nodalWeightCard : LiftCondition_208 := by
  intro G G' hG hT g L _ _ N e A hN he hinj x hx
  set M := nodalWeightInProof A e A.card
  set d : ℝ := (finrank ℚ L : ℝ)
  set c : ℝ := (g : ℝ) * (2 * g + 1) + g * g
  have hd : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hc : 0 ≤ c := by positivity
  have hM : logHeight M ≤ g * g * c * d := by
    refine (hT L _ M).trans ?_
    have hentry : ∀ p ∈ Finset.univ, logHeight₁ (M p) ≤ c * d := fun p _ => by
      have h₁ := nodalWeightLeAdd hN he p
      rw [ht, div_le_iff₀ hd] at h₁
      exact h₁
    refine (Finset.sum_le_card_nsmul _ _ _ hentry).trans ?_
    rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Nat.cast_mul]
    have hA : (A.card : ℝ) ≤ g := by
      exact_mod_cast (Finset.card_le_univ A).trans (by simpa using hN)
    have hN' : (N : ℝ) ≤ g := by exact_mod_cast hN
    calc (A.card : ℝ) * N * (c * d) ≤ g * g * (c * d) := by gcongr
      _ = g * g * c * d := by ring
  have differentiableOnEqExp : log N ≤ g := (Real.log_le_self (Nat.cast_nonneg N)).trans (by exact_mod_cast hN)
  have hK : (g : ℝ) + g * g * c ≤ G' g := by
    have h₁ : ((g + g * g * (g * g + g + g * g + g * g) : ℕ) : ℝ) ≤ G' g :=
      by exact_mod_cast logLePow_2 hG g
    push_cast at h₁
    linarith
  have key := cardLeLogHeight hinj hx
  rw [totalWeight_eq_finrank] at key
  have hmainImpl : ((A.card : ℝ) - 1) * logHeight₁ x ≤
      logHeight (DefsAppendTheory.separableInProof_3 A e x) + (g + g * g * c) * d := by
    nlinarith
  simp only [CharZeroTrdegCondition.logHeightFinrank_4, ht]
  calc ((A.card : ℝ) - 1) * (logHeight₁ x / d)
      = ((A.card : ℝ) - 1) * logHeight₁ x / d := (mul_div_assoc _ _ _).symm
    _ ≤ (logHeight (DefsAppendTheory.separableInProof_3 A e x) + (g + g * g * c) * d) / d := by gcongr
    _ = logHeight (DefsAppendTheory.separableInProof_3 A e x) / d + (g + g * g * c) := by
      rw [add_div, mul_div_cancel_right₀ _ hd.ne']
    _ ≤ logHeight (DefsAppendTheory.separableInProof_3 A e x) / d + G' g := by gcongr

end Corollaries.EffectiveNumberFieldBounds
