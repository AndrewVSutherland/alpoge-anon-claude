module
public import P.SmallPlaneModels.SectionLatticeNorms.ExistsTranscendentalAlgebraicClosure

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open NumberField IsDedekindDomain AbcStatement Module

theorem existsKeyInr {P : ℝ → Prop} {B : ℝ} (hB : 0 < B) (h₀ : ∃ J, P J)
    (h : ∀ J, P J → B ≤ J → P (J / 2)) : ∃ J ≤ B, P J := by
  obtain ⟨J₀, hJ₀⟩ := h₀
  have key : ∀ k : ℕ, (∃ J ≤ B, P J) ∨ P (J₀ / 2 ^ k) := by
    intro k
    induction k with
    | zero => exact Or.inr (by simpa using hJ₀)
    | succ k ih =>
      rcases ih with hex | hk
      · exact Or.inl hex
      rcases le_or_gt (J₀ / 2 ^ k) B with hle | hlt
      · exact Or.inl ⟨_, hle, hk⟩
      · right
        have := h _ hk hlt.le
        rwa [div_div, ← pow_succ] at this
  obtain ⟨k, hk⟩ := exists_nat_gt (J₀ / B)
  rcases key k with hex | hP
  · exact hex
  refine ⟨_, ?_, hP⟩
  have hAddLePmin : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self).le
  rw [div_le_iff₀ (by positivity)]
  rw [div_lt_iff₀ hB] at hk
  nlinarith

theorem BaseRedAlgebraMapOnFunData.SubmoduleReductionData.mono {g d : ℕ} {X : BaseRedAlgebraMapOnFunData g d} {J J' : ℝ} {e : Fin (corollariesLogCotangent g d) → X.K}
    (h : X.SubmoduleReductionData J e) (hJImpl : J ≤ J') : X.SubmoduleReductionData J' e :=
  ⟨⟨h.span_eq, h.reductionInProof_2.mono hJImpl⟩, h.hSubmoduleIdentity_2⟩

theorem existsSize_3 (g d : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (X : BaseRedAlgebraMapOnFunData g d) (B : ℝ), 0 ≤ B →
    X.GeneratesIntermediateFieldCondition B → ∃ e, X.SubmoduleReductionData (C * (B + X.size)) e := by
  obtain ⟨IsDomainHenselianLocalRingCondition, extInProof_5, hgen⟩ := logEqSubmodule d
  obtain ⟨TorsionValuationSubringCondition, evalEvalInProof_14, hcomp⟩ := sumBound_130 (8 * g - 8) (7 * (g - 1))
  set m : ℝ := ((8 * g - 8 : ℕ) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  refine ⟨TorsionValuationSubringCondition * (2 * m + 8 + IsDomainHenselianLocalRingCondition + 1) + 1, by positivity, ?_⟩
  intro X B hB ⟨Λ, Λ', N, N', n', f, lam, f', mvPolynomialInProof_1020, hf, hf', hloc, hΛ, hN, hmul, hlam, expInProof_154⟩
  have finiteIndexInProof_17 := hfIndex hB hf hf' hΛ hN hmul hlam expInProof_154
  obtain ⟨N₀, hN₀, hIndex_3, hidx⟩ := hf.index
  obtain ⟨P, hP, hspanImpl, hValueEqBy⟩ :=
    hgen X.F X.K X.finrank_eq _ f Λ N₀ hf.linearIndependent hf.mem hN₀ hidx
  have hsize : 1 ≤ X.size := oneBound_74 _
  have hD : 1 + Real.log |(discr X.F : ℝ)| ≤ X.size := logBound_100 _
  have differentiableOnEqExp : Real.log N₀ ≤ B := by
    rw [Real.log_le_iff_le_exp (by exact_mod_cast hN₀)]
    exact hIndex_3
  set B₁ := (2 * m + 8) * B + IsDomainHenselianLocalRingCondition * (B + X.size)
  have hAddEqLeAddOfNonnegRight : (2 * m + 8) * B ≤ B₁ := le_add_of_nonneg_right (by nlinarith)
  have hSize : ∀ i a, ht (P i a) ≤ B₁ := fun i a =>
    (hP i a).trans (by nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 + Real.log N₀ + Real.log
      |(discr X.F : ℝ)| ≤ B + X.size) extInProof_5])
  have he := hcomp X.F X.K (Fin ((d + 1) * (7 * (g - 1)))) f P B₁ (by positivity)
    (finiteIndexInProof_17.mono hAddEqLeAddOfNonnegRight) hSize
  refine ⟨fun i => ∑ a, P i a • f a, ⟨⟨hValueEqBy.trans hf.span_eq, he.mono ?_⟩, fun l hl => ?_⟩⟩
  · have h1 : B₁ + 1 ≤ (2 * m + 8 + IsDomainHenselianLocalRingCondition + 1) * (B + X.size) := by
      simp only [B₁]
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * m + 8) (by linarith : (0 : ℝ) ≤ X.size)]
    calc TorsionValuationSubringCondition * (B₁ + 1) ≤ TorsionValuationSubringCondition * ((2 * m + 8 + IsDomainHenselianLocalRingCondition + 1) * (B + X.size)) := mul_le_mul_of_nonneg_left h1 evalEvalInProof_14
      _ ≤ _ := by nlinarith
  · obtain ⟨hle, hLogGt⟩ := hloc l hl
    exact submoduleEqA hspanImpl hle (fun c hc h hh => (X.place l hl).smulMemMem hc hh) hLogGt

theorem SizeCondition.existsSize (h : SizeCondition) {g d : ℕ} (hg : 2 ≤ g) : ∃ (c : ℕ) (C : ℝ), 0 < C ∧
    ∀ X : BaseRedAlgebraMapOnFunData g d, X.AsIdealCondition_2 c → (∃ J e, X.SubmoduleReductionData J e) → ∃ e, X.SubmoduleReductionData (C * X.size) e := by
  obtain ⟨C₀, hC₀, hbal_2⟩ := existsSize_3 g d
  obtain ⟨c, ρ, hρ, hc⟩ := h g d hg (1 / (4 * C₀)) (by positivity)
  refine ⟨c, max (1 / ρ) (4 * C₀), by positivity, fun X hX ⟨J, e, he⟩ => ?_⟩
  have hsize : 1 ≤ X.size := oneBound_74 _
  obtain ⟨J', hJ', e', heImpl⟩ := existsKeyInr (P := fun J => ∃ e, X.SubmoduleReductionData J e)
    (B := max (1 / ρ) (4 * C₀) * X.size) (by positivity) ⟨J, e, he⟩ fun J ⟨e, he⟩ hJImpl => by
      have h1 : 1 / ρ * X.size ≤ J := (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans hJImpl
      have h2 : 4 * C₀ * X.size ≤ J := (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)).trans hJImpl
      have hJ0Impl : 0 ≤ J := le_trans (by positivity) h2
      have hsJImpl : X.size ≤ ρ * J := by
        rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hρ] at h1
        linarith
      obtain ⟨e', heImpl⟩ := hbal_2 X _ (by positivity) (hc X hX J e he hsJImpl)
      refine ⟨e', heImpl.mono ?_⟩
      have : C₀ * (1 / (4 * C₀) * J) = J / 4 := by field_simp
      nlinarith
  exact ⟨e', heImpl.mono hJ'⟩

end Arithmetic.CurveReduction
