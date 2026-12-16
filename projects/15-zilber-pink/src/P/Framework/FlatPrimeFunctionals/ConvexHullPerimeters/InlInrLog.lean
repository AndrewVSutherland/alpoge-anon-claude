module

public import P.Framework.FlatPrimeFunctionals.ConvexHullPerimeters.BoxStartData

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
open Flat (Vleft)

theorem startPolynomial {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [∀ v, Fintype (X v)] {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → EuclideanPlane} {c C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (k : A → EuclideanPlane),
      G.val (labelledTensor T y) + c * Vleft k - C * Vleft k ^ 2 ≤
        G.val (labelledTensor (subalgebraInProof_23 T A) fun p => y p.1 + k p.2)) :
    PolynomialVleftCondition G T y c := by
  intro A _ _ _ k
  have h0 : G.val (labelledTensor (subalgebraInProof_23 T A) fun p => y p.1) ≤ G.val (labelledTensor T y) := by
    rw [polynomialEqEvalIdentity_2, polynomialEqEvalIdentity]
    exact polynomialBoundImpLe G _ fun p => Or.inr ⟨p.1, rfl, le_rfl⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hD : 0 < C * Vleft k ^ 2 + 1 := by positivity
  obtain ⟨τ, inlInProof_57, hτ1, mvPolynomialEval_45⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ τ * (C * Vleft k ^ 2 + 1) ≤ ε :=
    ⟨_, lt_min one_pos (div_pos hε hD), min_le_left _ _, (le_div_iff₀ hD).1 (min_le_right _ _)⟩
  have hcvImpl := (G.polynomialGt (subalgebraInProof_23 T A)).2 (Set.mem_univ fun p : V × A => y p.1)
    (Set.mem_univ fun p : V × A => y p.1 + k p.2) (sub_nonneg.2 hτ1) inlInProof_57.le (sub_add_cancel 1 τ)
  have hy : ((1 - τ) • fun p : V × A => y p.1) + (τ • fun p : V × A => y p.1 + k p.2) =
      fun p => y p.1 + τ • k p.2 := by
    funext p; simp only [Pi.add_apply, Pi.smul_apply]; module
  simp only [hy, smul_eq_mul] at hcvImpl
  have hk := h A fun a => τ • k a
  rw [vleftIdentity_4 k inlInProof_57.le] at hk
  nlinarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hτ1)]

variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem polynomialLeLog_3 (h : EquivPermRangeChainData T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (labelledTensor T (inlInr_23 ξ L)) ≤ (L - 1) * logInProof_26 T (.inl true) + logInProof_26 T (.inl false) +
      ioiLog T ξ + logInProof_26 T (.inl false) * Y ^ 2 / 4 := by
  have hy : Function.update (inlInr_23 ξ 1) (.inl true) !₂[0, L] = inlInr_23 ξ L := by
    funext v; rcases v with (_ | _) | e <;> simp [inlInr_23]
  classical
  have hm := G.move T (inlInr_23 ξ 1) (.inl true) !₂[0, L]
    {a : X (.inl true) | ∃ x, T x ≠ 0 ∧ x (.inl true) = a}
    fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, rfl⟩
  have hd : dist (inlInr_23 ξ 1 (.inl true)) !₂[0, L] = L - 1 := by
    rw [EuclideanSpace.dist_eq]
    simp [inlInr_23, Fin.sum_univ_two]
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
  rw [hy, G.d_eq_dist, hd] at hm
  change _ ≤ _ + logInProof_26 T (.inl true) * (L - 1) at hm
  have hinImpl := polynomialLeLog_4 h G one_pos
  norm_num at hinImpl
  linarith

private theorem polynomialBound_35 (G : Flat) {L η : ℝ} (hL : 0 < L) (hη : 0 ≤ η) :
    (L / 2 + η) * G.val (labelledTensor T (inlInr_23 ξ L)) ≤
      η * G.val (labelledTensor T (inlInr_23 ξ (L / 2))) + L / 2 * G.val (labelledTensor T (inlInr_23 ξ (L + η))) := by
  have hs : 0 < L / 2 + η := by linarith
  have hcvImpl := (G.polynomialGt T).2 (Set.mem_univ (inlInr_23 ξ (L / 2)))
    (Set.mem_univ (inlInr_23 ξ (L + η))) (div_nonneg hη hs.le)
    (div_nonneg (by linarith : (0 : ℝ) ≤ L / 2) hs.le) (by field_simp <;> ring)
  have hy : (η / (L / 2 + η)) • inlInr_23 ξ (L / 2) +
      (L / 2 / (L / 2 + η)) • inlInr_23 ξ (L + η) = inlInr_23 ξ L := by
    funext v; ext i
    rcases v with (_ | _) | e <;> fin_cases i <;> simp [inlInr_23] <;> field_simp <;> ring
  simp only [hy, smul_eq_mul, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hs] at hcvImpl
  linarith

section sum
variable (h : EquivPermRangeChainData T ξ Y Γ ρ) (G : Flat) {L D δ Q : ℝ} (hL : 2 ≤ L)
  (inlInProof_59 : logInProof_26 T (.inl false) ≤ logInProof_26 T (.inl true) + δ) (hQ : ∀ s, logInProof_26 T (.inl s) * Y ^ 2 ≤ Q)
  (hf : L * logInProof_26 T (.inl true) + ioiLog T ξ - D ≤ G.val (labelledTensor T (inlInr_23 ξ L)))
include h hL hQ hf

include inlInProof_59 in
private theorem polynomialBound_53 {η : ℝ} (hη : 0 ≤ η) :
    G.val (labelledTensor T (inlInr_23 ξ L)) + (logInProof_26 T (.inl true) - 2 * ((D + δ + Q / 4) / L)) * η ≤
      G.val (labelledTensor T (inlInr_23 ξ (L + η))) := by
  have hc := polynomialBound_35 (T := T) (ξ := ξ) (L := L) G (by linarith) hη
  have ho := polynomialLeLog_3 h G (L := L / 2) (by linarith)
  have e : L / 2 * (2 * ((D + δ + Q / 4) / L)) * η = (D + δ + Q / 4) * η := by
    field_simp <;> ring
  refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < L / 2)
  nlinarith [hQ false]

private theorem logBound_405 (hAevalGtElim : 0 ≤ Q) :
    logInProof_26 T (.inl true) - (D + Q / 8) / L ≤ logInProof_26 T (.inl false) := by
  have hL0Impl : 0 < L := by linarith
  have hi := polynomialLeLog_4 h G hL0Impl
  have h1 : logInProof_26 T (.inl false) * Y ^ 2 / (4 * L) ≤ Q / 8 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [hQ false, mul_nonneg (sub_nonneg.2 hL) hAevalGtElim]
  by_contra hc
  have := mul_lt_mul_of_pos_left (not_le.1 hc) hL0Impl
  linarith [div_mul_cancel₀ (D + Q / 8) hL0Impl.ne']

include inlInProof_59 in
private theorem polynomialBound_42 (hD : 0 ≤ D) (hδ : 0 ≤ δ) {A : Type} [Fintype A] [DecidableEq A]
    {k : A → EuclideanPlane} {q : A} {ϖ : ℝ} (hk : BoxStartData k q ϖ) (hlowImpl : ∃ a, k a 1 = 0) :
    G.val (labelledTensor T (inlInr_23 ξ L)) + (logInProof_26 T (.inl true) - 4 * (D + δ + Q) / L) * Vleft k -
        logInProof_26 T (.inl true) / L * Vleft k ^ 2 ≤
      G.val (labelledTensor (subalgebraInProof_23 T A) fun p => inlInr_23 ξ L p.1 + k p.2) := by
  obtain ⟨a, ha⟩ := hlowImpl
  obtain ⟨b, hb⟩ := hk.left
  have hL0Impl : 0 < L := by linarith
  have ho := logNonneg_9 T (.inl true)
  have hAevalGtElim := (mul_nonneg ho (sq_nonneg Y)).trans (hQ true)
  have hV := vleftNonneg k
  have hd : ∀ i j n, k i n - k j n ≤ Vleft k := fun i j n => by
    rw [vleftEqRange]
    exact (le_abs_self _).trans ((PiLp.dist_apply_le _ _ n).trans
      (distBound_47 (Set.finite_range k).isBounded ⟨i, rfl⟩ ⟨j, rfl⟩))
  have hToAdd : k q 1 ≤ Vleft k := by linarith [hd q a 1]
  have hVleftIdentity_2 : ϖ ≤ Vleft k := by linarith [hd q b 0, hk.right]
  have hwV : rangeInProof_18 k ≤ Vleft k := by linarith [rangeEqVleft k, rangeBound_15 k q, (hk.box q).2.2]
  have hscalarImpl : (rangeInProof_19 k + rangeInProof_18 k) * logInProof_26 T (.inl true) = Vleft k * logInProof_26 T (.inl true) := by
    rw [rangeEqVleft]
  have hY : (Y / L) ^ 2 * logInProof_26 T (.inl true) ≤ Q / L / 2 := by
    rw [div_div, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos hL0Impl 2) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right (hQ true) (by linarith : (0 : ℝ) ≤ L * 2),
      mul_nonneg (mul_nonneg hL0Impl.le (sub_nonneg.2 hL)) hAevalGtElim]
  linarith [polynomialBound_8 h G hk hL0Impl, polynomialBound_53 h G hL inlInProof_59 hQ hf (hk.box q).2.2,
    mul_le_mul_of_nonneg_left (logBound_405 h G hL hQ hf hAevalGtElim) (by linarith [rangeBound_21 k a] : 0 ≤ rangeInProof_18 k),
    mul_le_mul_of_nonneg_left hwV (div_nonneg (by linarith : 0 ≤ D + Q / 8) hL0Impl.le),
    mul_le_mul_of_nonneg_left hToAdd (div_nonneg (by linarith : 0 ≤ D + δ + Q / 4) hL0Impl.le),
    mul_le_mul_of_nonneg_left hY hV,
    mul_le_mul_of_nonneg_left hVleftIdentity_2 (mul_nonneg (div_nonneg ho hL0Impl.le) hV),
    mul_nonneg (div_nonneg (by linarith : 0 ≤ D + 2 * δ + 23 * Q / 8) hL0Impl.le) hV,
    show Vleft k * (ϖ / L) * logInProof_26 T (.inl true) = logInProof_26 T (.inl true) / L * Vleft k * ϖ by ring,
    show 4 * (D + δ + Q) / L * Vleft k = 2 * ((D + δ + Q / 4) / L) * Vleft k + (D + Q / 8) / L * Vleft k +
      Vleft k * (Q / L / 2) + (D + 2 * δ + 23 * Q / 8) / L * Vleft k by ring]

include inlInProof_59 in
theorem inlInrLog (hD : 0 ≤ D) (hδ : 0 ≤ δ) :
    PolynomialVleftCondition G T (inlInr_23 ξ L) (logInProof_26 T (.inl true) - 4 * (D + δ + Q) / L) := by
  refine startPolynomial (C := logInProof_26 T (.inl true) / L)
    (div_nonneg (logNonneg_9 _ _) (by linarith)) fun A _ _ _ k => ?_
  obtain ⟨q, hq⟩ := Finite.exists_max fun a => k a 0
  obtain ⟨b, hb⟩ := Finite.exists_min fun a => k a 0
  obtain ⟨m, hm⟩ := Finite.exists_min fun a => k a 1
  have hs := polynomialBound_42 h G hL inlInProof_59 hQ hf hD hδ (k := fun a => k a + !₂[-k q 0, -k m 1]) (q := q)
    (ϖ := k q 0 - k b 0) ⟨fun a => ⟨by simp; linarith [hb a], by simp; linarith [hq a],
      by simp; linarith [hm a]⟩, ⟨b, by simp; ring⟩, by simp⟩ ⟨m, by simp⟩
  have ht := G.evalIdentity_10 (labelledTensor (subalgebraInProof_23 T A) fun p => inlInr_23 ξ L p.1 + k p.2) !₂[-k q 0, -k m 1]
  change G.val (labelledTensor (subalgebraInProof_23 T A) fun p => inlInr_23 ξ L p.1 + k p.2 + _) = _ at ht
  simp only [add_assoc] at ht
  rwa [vleftIdentity_3, ht] at hs

end sum

end ArithmeticProofFramework.FlatRealization.SetoidSubsetConvexHullTheory
