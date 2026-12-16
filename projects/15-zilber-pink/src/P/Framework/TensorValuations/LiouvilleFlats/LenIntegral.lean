module

public import P.Framework.TensorValuations.LiouvilleFlats.ExpLen

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

open AccSumPowTheory

namespace Liouville

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {E : Finset (Λ × Λ)} {len : Λ × Λ → ℝ}
  {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Λ → Type} [∀ i p, Fintype (A i p)]

abbrev ExpLenCarrier (E : Finset (Λ × Λ)) (len : Λ × Λ → ℝ) (ρ : ℝ) : Type :=
  Σ e : E, Fin ⌈Real.exp (ρ / len e)⌉₊

noncomputable def lenInProof_10 (E : Finset (Λ × Λ)) (len : Λ × Λ → ℝ) (ℓ : ∀ i, (∀ p, A i p) → ℚ)
    (a : ℕ) (ρ : ι → ℝ) : (∀ p, Σ i, (Fin a → A i p) × ExpLenCarrier E len (ρ i)) → ℚ :=
  sumMemSubmodule (X := fun i p => (Fin a → A i p) × ExpLenCarrier E len (ρ i)) fun i =>
    tensorKroneckerProduct (tensorPower a (ℓ i)) (expLen E len (ρ i))

variable {ℓ : ∀ i, (∀ p, A i p) → ℚ} {a : ℕ} {ρ : ι → ℝ}

theorem integralLen (h : ∀ i, Integral (ℓ i)) : Integral (lenInProof_10 E len ℓ a ρ) :=
  Integral.sumMemSubmodule fun i => ((h i).finrankEqSubmodule a).kroneckerMapEqTrace integralExpLen

theorem lenNeZero [Nonempty Λ] (hE : E.Nonempty) {i : ι} (h : ℓ i ≠ 0) :
    lenInProof_10 E len ℓ a ρ ≠ 0 :=
  (MaxCondition.subInProof_44 _ i).finrankBound.lamNeZero (valueNeZero_9 (valueNeZero_8 h a) (expLenNeZero hE))

theorem lenLeExp [Nonempty Λ] (z) :
    |(lenInProof_10 E len ℓ a ρ z : ℝ)| ≤ Real.exp ((∑ i, expLeY (ℓ i)) * a) := by
  by_cases hz : lenInProof_10 E len ℓ a ρ z = 0
  · rw [hz, Rat.cast_zero, abs_zero]; positivity
  obtain ⟨i, x, rfl⟩ := existsSumIdentitySumApply hz
  rw [lenInProof_10, sumIdentitySumApplyGt, tensorKroneckerProduct, Rat.cast_mul, abs_mul]
  calc _ ≤ expLeY (tensorPower a (ℓ i)) * 1 :=
        mul_le_mul (singleLeSumAbsNonnegLe _ _) (expLenLeOne _) (abs_nonneg _) (valueNonneg_35 _)
    _ ≤ _ := (mul_one _).trans_le ((expBound_37 a _).trans (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right (single_le_sum (fun j _ => valueNonneg_35 (ℓ j)) (mem_univ i))
        a.cast_nonneg)))

omit [DecidableEq ι] in
theorem lenLeCard {l₀ Γ : ℝ} (hl₀ : 0 < l₀) (hlen : ∀ e ∈ E, l₀ ≤ len e) (hΓ : 0 ≤ Γ)
    (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ Γ) (p : Λ) :
    Real.log (Fintype.card (Σ i, (Fin a → A i p) × ExpLenCarrier E len (ρ i))) ≤
      Fintype.card ι + ((∑ i, (Fintype.card (A i p) : ℝ)) * a + (Real.log #E + Γ / l₀ + 1)) := by
  have hK : 0 ≤ Real.log #E + Γ / l₀ + 1 := by have := div_nonneg hΓ hl₀.le; positivity
  rcases (Nat.cast_nonneg (α := ℝ)
    (Fintype.card (Σ i, (Fin a → A i p) × ExpLenCarrier E len (ρ i)))).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]; positivity
  rw [Real.log_le_iff_le_exp h0, Real.exp_add, Fintype.card_sigma, Nat.cast_sum]
  refine (sum_le_card_nsmul _ _ (Real.exp ((∑ i, (Fintype.card (A i p) : ℝ)) * a +
    (Real.log #E + Γ / l₀ + 1))) fun i _ => ?_).trans ?_
  · have hG : (Fintype.card (ExpLenCarrier E len (ρ i)) : ℝ) ≤
        Real.exp (Real.log #E + Γ / l₀ + 1) := by
      rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card (ExpLenCarrier E len (ρ i)))).eq_or_lt
        with h1 | h1
      · rw [← h1]; positivity
      rw [← Real.log_le_iff_le_exp h1]
      refine (logBound_165 (hρ i).1 hl₀ hlen).trans ?_
      gcongr
      exact (hρ i).2
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
    rw [Real.exp_add]
    refine mul_le_mul ((powLeExp_2 (Nat.cast_nonneg _) a).trans (Real.exp_le_exp.2 ?_)) hG
      (Nat.cast_nonneg _) (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right (single_le_sum (f := fun j => (Fintype.card (A j p) : ℝ))
      (fun j _ => Nat.cast_nonneg _) (mem_univ i))
      a.cast_nonneg
  · rw [card_univ, nsmul_eq_mul]
    gcongr
    exact expBound_9 _

theorem polynomialLen (F : TensorValuation Λ) {L Γ : ℝ} (hL : 0 ≤ L) (hΓ : 0 ≤ Γ)
    (hE : ∀ e ∈ E, 0 < len e ∧ len e ≤ L ∧ F.d e.1 e.2 ≤ len e)
    (hρ : ∀ i, 0 ≤ ρ i ∧ a * F.val (labelledTensor (ℓ i) id) + ρ i ≤ Γ) :
    F.val (labelledTensor (lenInProof_10 E len ℓ a ρ) id) ≤
      Γ + (L + F.g (id : Λ → Λ) * Real.log #E + F.g (id : Λ → Λ) * Real.log (Fintype.card ι)) := by
  have hg := mul_nonneg (F.valueNonneg_17 (id : Λ → Λ)) (Real.log_natCast_nonneg #E)
  refine (F.logBound_24 _ id (s := Γ + L + F.g id * Real.log #E) (by linarith)
    fun i => (F.mulLeMax _ _ id).trans ?_).trans_eq (by ring)
  rw [F.pow]
  linarith [F.polynomialExpLen (hρ i).1 hL hE, (hρ i).2]

theorem polynomialBound_37 (f : TensorValuation Λ) (hE : E.Nonempty) {i : ι} (h : ℓ i ≠ 0) :
    a * f.val (labelledTensor (ℓ i) id) + f.val (labelledTensor (expLen E len (ρ i)) id) ≤
      f.val (labelledTensor (lenInProof_10 E len ℓ a ρ) id) := by
  rw [← f.pow, ← f.mul _ _ id (valueNeZero_8 h a) (expLenNeZero hE)]
  exact f.isEmptyOrNonemptyFinrankBoundLe (fun i => tensorKroneckerProduct (tensorPower a (ℓ i)) (expLen E len (ρ i))) id i

theorem polynomialBound_16 [Nonempty Λ] (F : TensorValuation Λ) (hE : E.Nonempty) (hlen : ∀ e ∈ E, 0 < len e)
    (hF : ∀ e ∈ E, F.d e.1 e.2 ≤ len e) (hℓ : ∀ i, Integral (ℓ i)) {i₀ : ι} (h₀ : ℓ i₀ ≠ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (a : ℕ) (Γ : ℝ), (∀ i, a * F.val (labelledTensor (ℓ i) id) ≤ Γ) →
      ∃ (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), Integral b ∧ b ≠ 0 ∧
        ∑ p, Real.log (Fintype.card (Y p)) ≤ c * (Γ + a + 1) ∧
        (∀ z, |(b z : ℝ)| ≤ Real.exp (c * (Γ + a + 1))) ∧
        F.val (labelledTensor b id) ≤ Γ + c ∧
        ∀ f : TensorValuation Λ, ∃ s : ℝ, 0 ≤ s ∧ (∀ e ∈ E, f.d e.1 e.2 ≤ s * len e) ∧
          ∀ i, ℓ i ≠ 0 → a * f.val (labelledTensor (ℓ i) id) + (Γ - a * F.val (labelledTensor (ℓ i) id)) * s ≤
            f.val (labelledTensor b id) := by
  obtain ⟨e₀, he₀, hminImpl⟩ := E.exists_min_image len hE
  have hl₀ := hlen e₀ he₀
  have hL : 0 ≤ ∑ e ∈ E, len e := sum_nonneg fun e he => (hlen e he).le
  have hg := F.valueNonneg_17 (id : Λ → Λ)
  have hc₀ : 0 ≤ ∑ e ∈ E, len e + F.g (id : Λ → Λ) * Real.log #E +
      F.g (id : Λ → Λ) * Real.log (Fintype.card ι) := by positivity
  have hc₁ : 0 ≤ ∑ i, expLeY (ℓ i) := sum_nonneg fun i _ => valueNonneg_35 (ℓ i)
  have hc₂ : 0 ≤ ∑ p, ∑ i, (Fintype.card (A i p) : ℝ) := by positivity
  have hc₃ : 0 ≤ Fintype.card Λ / len e₀ := div_nonneg (Nat.cast_nonneg _) hl₀.le
  have hc₄ : 0 ≤ Fintype.card Λ * (Fintype.card ι + Real.log #E + 1 : ℝ) := by positivity
  refine ⟨_, add_nonneg (add_nonneg (add_nonneg (add_nonneg hc₀ hc₁) hc₂) hc₃) hc₄,
    fun a Γ hLe_67 => ?_⟩
  have hΓ : 0 ≤ Γ := (mul_nonneg a.cast_nonneg (F.valueNonneg_3 _)).trans (hLe_67 i₀)
  have hρ : ∀ i, 0 ≤ Γ - a * F.val (labelledTensor (ℓ i) id) ∧ Γ - a * F.val (labelledTensor (ℓ i) id) ≤ Γ := fun i =>
    ⟨by linarith [hLe_67 i], by linarith [mul_nonneg a.cast_nonneg (F.valueNonneg_3 (labelledTensor (ℓ i) id))]⟩
  have ha := a.cast_nonneg (α := ℝ)
  refine ⟨_, fun _ => inferInstance, lenInProof_10 E len ℓ a fun i => Γ - a * F.val (labelledTensor (ℓ i) id),
    integralLen hℓ, lenNeZero hE h₀, ?_, fun z => (lenLeExp z).trans ?_, ?_,
    fun f => ?_⟩
  · refine (sum_le_sum fun p _ => lenLeCard hl₀ (fun e he => hminImpl e he) hΓ hρ p).trans ?_
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul]
    rw [mul_add, mul_add, ← mul_div_assoc, div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
    nlinarith
  · exact Real.exp_le_exp.2 (by nlinarith)
  · refine (polynomialLen F hL hΓ (fun e he =>
      ⟨hlen e he, single_le_sum (fun e he => (hlen e he).le) he, hF e he⟩)
      fun i => ⟨(hρ i).1, by linarith⟩).trans ?_
    linarith
  · obtain ⟨s, hs, hd, hvImpl⟩ := f.genEqAlgebraMap hlen
    exact ⟨s, hs, hd, fun i hi => by
      linarith [hvImpl _ (hρ i).1,
        polynomialBound_37 (len := len) (a := a) (ρ := fun i => Γ - a * F.val (labelledTensor (ℓ i) id)) f hE hi]⟩

end Liouville

end ArithmeticProofFramework
