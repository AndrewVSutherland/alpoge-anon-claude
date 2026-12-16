module

public import P.Framework.DyadicCycleBound.EqualityGadgets.OrderReductionHypotheses

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction.DualNumberInProof
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {D IsSymmSubCondition : Type} [Fintype D] [Fintype IsSymmSubCondition]

def numMemSpan (b : Bool) (p : Fin 5) (g : TwoFamGenSymData D IsSymmSubCondition) : TwoFamGenSymData D IsSymmSubCondition :=
  let x := (g.1, g.2.2.1, g.2.1, g.2.2.2)
  let y := (g.2.2.1, g.2.1, g.1, g.2.2.2)
  cond b (![y, g, y, y, x] p) g
lemma involutiveInProof_2 (b p) : Function.Involutive (numMemSpan (D := D) (IsSymmSubCondition := IsSymmSubCondition) b p) := by
  intro g; cases b <;> fin_cases p <;> rfl
def sd (b : Bool) : Fin 5 → Bool × Bool :=
  ![(false, false), (true, !b), (false, true), (false, true), (true, false)]
abbrev submoduleInProof_69 := (ℕ × ℕ) × (Bool → ℕ)
def toAffinePoint (s : ℕ × ℕ) := min s.1 s.2 / 4
def valuationLtOne_5 (b : Bool) (s : submoduleInProof_69) : Fin 5 → ℕ :=
  ![toAffinePoint s.1 * 4, toAffinePoint s.1 * 4, s.2 (!b), s.1.1 - toAffinePoint s.1 * 4, s.1.2 - toAffinePoint s.1 * 4]
def appendEquivInProof (μ : TwoFamGenSymData D IsSymmSubCondition → submoduleInProof_69) (b : Bool) (g : TwoFamGenSymData D IsSymmSubCondition) : ℝ :=
  ∑ p, ((if (sd b p).1 = (sd b p).2 then 0 else valuationLtOne_5 b (μ (numMemSpan b p g)) p : ℕ) : ℝ)
def dimInProof (μ : TwoFamGenSymData D IsSymmSubCondition → submoduleInProof_69) (b : Bool) : ℝ := ∑ g, appendEquivInProof μ b g ^ 2
def opt (μ : TwoFamGenSymData D IsSymmSubCondition → submoduleInProof_69) : Bool := decide (dimInProof μ true < dimInProof μ false)
lemma mulLeMin (s : ℕ × ℕ) : toAffinePoint s * 4 ≤ min s.1 s.2 := by
  exact Nat.div_mul_le_self _ _
lemma dimBound_21 (μ : TwoFamGenSymData D IsSymmSubCondition → submoduleInProof_69) (b : Bool) : dimInProof μ (opt μ) ≤ dimInProof μ b := by
  by_cases h : dimInProof μ true < dimInProof μ false <;> cases b <;> simp [opt, h] <;> linarith
lemma elimBound_4 {c J w s : ℝ} (hJImpl : 0 ≤ J) (hc : J ≤ c) (hw : 0 ≤ w) (hs : 0 ≤ s) (h : s ≤ 4 ∨ w ≤ 4) :
    316 * (8 * c - J + w + s) ^ 2 +
      17 / 2 * ((4 * c) ^ 2 + (3 * c + 5 * J) ^ 2 + 16 * (w ^ 2 + s ^ 2)) ≤
      1279 / 2 * ((4 * c + w) ^ 2 + (4 * c + s) ^ 2) + 10240 := by
  rcases h with h | h <;>
    nlinarith [mul_nonneg hJImpl (sub_nonneg.2 hc), mul_nonneg hJImpl hw, mul_nonneg hJImpl hs,
    mul_nonneg (hJImpl.trans hc) hJImpl, mul_nonneg (hJImpl.trans hc) hw, mul_nonneg (hJImpl.trans hc) hs,
    mul_nonneg (sub_nonneg.2 h) hw, mul_nonneg (sub_nonneg.2 h) hs, sq_nonneg (w - 8),
    sq_nonneg (s - 8),
    sq_nonneg c, sq_nonneg w, sq_nonneg s]
lemma dimLeSum (μ : TwoFamGenSymData D IsSymmSubCondition → submoduleInProof_69) :
    4 * dimInProof μ true ≤ ∑ g, 17 / 2 * ((valuationLtOne_5 true (μ g) 1 : ℝ) ^ 2 +
      ((valuationLtOne_5 true (μ g) 2 : ℝ) ^ 2 + 16 * (valuationLtOne_5 true (μ g) 3 : ℝ) ^ 2) +
      16 * (valuationLtOne_5 true (μ g) 4 : ℝ) ^ 2) := by
  have cs (a b c d x : ℝ) (h : x = a + b + c + d) :
      4 * x ^ 2 ≤ 17 / 2 * (a ^ 2 + b ^ 2 + 16 * c ^ 2 + 16 * d ^ 2) := by
    subst h
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - 16 * c), sq_nonneg (a - 16 * d),
      sq_nonneg (b - 16 * c), sq_nonneg (b - 16 * d), sq_nonneg (c - d)]
  rw [dimInProof, Finset.mul_sum]
  refine (Finset.sum_le_sum fun g _ => cs (valuationLtOne_5 true (μ g) 1) (valuationLtOne_5 true (μ (numMemSpan true 2 g)) 2)
    (valuationLtOne_5 true (μ (numMemSpan true 3 g)) 3) (valuationLtOne_5 true (μ (numMemSpan true 4 g)) 4) _ ?_).trans_eq ?_
  · simp [appendEquivInProof, Fin.sum_univ_five, sd, numMemSpan]
  · simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, add_assoc,
      fun p => (involutiveInProof_2 (D := D) (IsSymmSubCondition := IsSymmSubCondition) true p).bijective.sum_comp
        fun g => (valuationLtOne_5 true (μ g) p : ℝ) ^ 2]
lemma uniformBoundsLeCard (μ : TwoFamGenSymData D IsSymmSubCondition → submoduleInProof_69)
    (h : ∀ g, ∃ J : ℕ, J ≤ toAffinePoint (μ g).1 ∧ (μ g).2 true + J = 8 * toAffinePoint (μ g).1 ∧
    (μ g).2 false = 3 * toAffinePoint (μ g).1 + 5 * J) : dimInProof μ (opt μ) / 1279 ≤
      (∑ g, ((μ g).1.1 : ℝ) ^ 2 + ∑ g, ((μ g).1.2 : ℝ) ^ 2) / 640 + card (TwoFamGenSymData D IsSymmSubCondition) := by
  have k2Impl : 316 * dimInProof μ false + 4 * dimInProof μ true ≤
      ∑ g, (1279 / 2 * (((μ g).1.1 : ℝ) ^ 2 + ((μ g).1.2 : ℝ) ^ 2) + 10240) := by
    refine (add_le_add le_rfl (dimLeSum μ)).trans ?_
    rw [dimInProof, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    obtain ⟨J, hJImpl, h1, h2⟩ := h g
    have := elimBound_4 (c := toAffinePoint (μ g).1) (J := J) (w := ((μ g).1.1 - toAffinePoint (μ g).1 * 4 : ℕ))
      (s := ((μ g).1.2 - toAffinePoint (μ g).1 * 4 : ℕ)) (by positivity) (by exact_mod_cast hJImpl) (by positivity)
      (by positivity) (by unfold toAffinePoint; norm_cast; omega)
    simp [appendEquivInProof, Fin.sum_univ_five, sd, valuationLtOne_5, numMemSpan, h2, show (μ g).2 true = 8 * toAffinePoint (μ g).1 - J by omega,
      Nat.cast_sub (by omega : J ≤ 8 * toAffinePoint (μ g).1),
      Nat.cast_sub ((mulLeMin (μ g).1).trans (min_le_left _ _)),
      Nat.cast_sub ((mulLeMin (μ g).1).trans (min_le_right _ _))] at this ⊢
    linarith
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at k2Impl
  linarith [dimBound_21 μ true, dimBound_21 μ false, (by positivity : (0 : ℝ) ≤ card (TwoFamGenSymData D IsSymmSubCondition))]
def rowCond (s : submoduleInProof_69) (f : ℕ) : submoduleInProof_69 := (s.1, fun row => cond row (s.2 true) (s.2 false - 5 * f))

lemma rowCondBound (μ : TwoFamGenSymData D IsSymmSubCondition → submoduleInProof_69) (f : TwoFamGenSymData D IsSymmSubCondition → ℕ) (b g) :
    appendEquivInProof μ b g ≤ appendEquivInProof (fun g => rowCond (μ g) (f g)) b g + 5 * f (numMemSpan b 2 g) := by
  unfold appendEquivInProof
  rw [← Nat.cast_sum, ← Nat.cast_sum]
  norm_cast
  cases b <;> simp [Fin.sum_univ_five, sd, valuationLtOne_5, rowCond] <;> omega
lemma powBoundInProof_215 {δ a b : ℝ} (hδ : 0 < δ) : (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 := by
  nlinarith [mul_nonneg (inv_pos.2 hδ).le (sq_nonneg (δ * a - b)), (by
    linear_combination (δ * a ^ 2 - 2 * a * b) * inv_mul_cancel₀ hδ.ne' :
      δ⁻¹ * (δ * a - b) ^ 2 = δ * a ^ 2 - 2 * a * b + δ⁻¹ * b ^ 2)]
lemma dimLeCard {δ : ℝ} (hδ : 0 < δ) (μ : TwoFamGenSymData D IsSymmSubCondition → submoduleInProof_69) (f : TwoFamGenSymData D IsSymmSubCondition → ℕ)
    (h : ∀ g, ∃ J : ℕ, J ≤ toAffinePoint (μ g).1 ∧ (μ g).2 true + J = 8 * toAffinePoint (μ g).1 ∧
      (μ g).2 false = 3 * toAffinePoint (μ g).1 + 5 * J + 5 * f g) : dimInProof μ (opt μ) / 1279 ≤
      (1 + δ) * ((∑ g, ((μ g).1.1 : ℝ) ^ 2 + ∑ g, ((μ g).1.2 : ℝ) ^ 2) / 640 + card (TwoFamGenSymData D IsSymmSubCondition)) +
        (1 + δ⁻¹) * ∑ g, (f g : ℝ) ^ 2 := by
  have k1Impl := uniformBoundsLeCard (fun g => rowCond (μ g) (f g)) fun g => by
    obtain ⟨J, h1, h2, h3⟩ := h g
    exact ⟨J, h1, h2, by simp only [rowCond, cond_false]; omega⟩
  have k2Impl := Finset.sum_le_sum fun g (_ : g ∈ Finset.univ) => (pow_le_pow_left₀
    (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
    (rowCondBound μ f (opt fun g => rowCond (μ g) (f g)) g) 2).trans
    (powBoundInProof_215 hδ)
  have k3 := dimBound_21 μ (opt fun g => rowCond (μ g) (f g))
  simp only [dimInProof, rowCond, Finset.sum_add_distrib, ← Finset.mul_sum, mul_pow,
    fun b => (involutiveInProof_2 (D := D) (IsSymmSubCondition := IsSymmSubCondition) b 2).bijective.sum_comp fun g => (f g : ℝ) ^ 2]
    at k1Impl k2Impl k3 ⊢
  nlinarith [k2Impl, mul_le_mul_of_nonneg_left k1Impl (by linarith : (0 : ℝ) ≤ 1 + δ),
    mul_nonneg (by linarith [inv_pos.2 hδ] : (0 : ℝ) ≤ 1 + δ⁻¹)
      (by positivity : (0 : ℝ) ≤ ∑ g, (f g : ℝ) ^ 2)]
end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction.DualNumberInProof
