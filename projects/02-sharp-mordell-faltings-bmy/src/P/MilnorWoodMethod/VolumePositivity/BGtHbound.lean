import P.MilnorWoodMethod.VolumePositivity.DiamondLowerBound

noncomputable section

open MeasureTheory Set Filter Topology

namespace Arithmetic.MilnorWood.VolumePositivity
open Hyperbolic (Space)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private def SubmoduleLenCondition (U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)) (Λ : X → ℝ) (μ : ℕ) {r : ℕ} (ξ : Fin r → Space (n + 1)) : Prop :=
  ∀ i, MvPolynomial.eval (ξ i) U.Δ ≠ 0 ∧ ∃ k : ℕ, 0 < k ∧ ∃ σ ∈ U.isBoundedAtImInftyGtModularForm ((k : ℝ) • Λ),
    (∀ x ∈ U.detLogIff (ξ i), σ x ≠ 0) ∧ ∀ j < i, U.EvalCondition σ (ξ j) (k * μ)

omit [TopologicalSpace X] in
private lemma valueEqZero_1384 {U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)} {σ : X → ℂ} {ξ : Space (n + 1)} {m : ℕ}
    (h : U.EvalCondition σ ξ m) (hm : 0 < m) : ∀ x ∈ U.detLogIff ξ, σ x = 0 := by
  obtain ⟨C, hC⟩ := h
  intro x hx
  have := hC.self_of_nhds x hx
  rw [sub_self, norm_zero, zero_pow hm.ne', mul_zero] at this
  exact norm_le_zero_iff.mp this

private lemma snocSpace {U : SpaceMvPolynomialIsCoveringMapOnData X (n + 1)} {Λ : X → ℝ} {μ r : ℕ} {ξ : Fin r → Space (n + 1)}
    (hξ : SubmoduleLenCondition U Λ μ ξ) {η : Space (n + 1)} (hη : MvPolynomial.eval η U.Δ ≠ 0) {k : ℕ} (hk : 0 < k)
    {σ : X → ℂ} (hσ : σ ∈ U.isBoundedAtImInftyGtModularForm ((k : ℝ) • Λ)) (hNeInProof : ∀ x ∈ U.detLogIff η, σ x ≠ 0)
    (hvan : ∀ j, U.EvalCondition σ (ξ j) (k * μ)) :
    SubmoduleLenCondition U Λ μ (Fin.snoc ξ η : Fin (r + 1) → Space (n + 1)) := by
  intro i
  induction i using Fin.lastCases with
  | last =>
    simp only [Fin.snoc_last]
    refine ⟨hη, k, hk, σ, hσ, hNeInProof, fun j hj => ?_⟩
    induction j using Fin.lastCases with
    | last => exact absurd hj (lt_irrefl _)
    | cast j => simpa only [Fin.snoc_castSucc] using hvan j
  | cast i =>
    obtain ⟨hi, k', hk', σ', hσ', hne', hAevalIdentity_25⟩ := hξ i
    simp only [Fin.snoc_castSucc]
    refine ⟨hi, k', hk', σ', hσ', hne', fun j hj => ?_⟩
    induction j using Fin.lastCases with
    | last => exact absurd hj (not_lt.mpr (Fin.castSucc_lt_last i).le)
    | cast j => simpa only [Fin.snoc_castSucc] using hAevalIdentity_25 j (Fin.castSucc_lt_castSucc_iff.mp hj)

theorem bGtHbound : ModelConditionCondition_15 := by
  intro l _ logHeightInProof_8 n μ X _ U Λ hU hΛ hμ
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have circleMapInProof_4 := l.fderivIdentity_2 (n + 1) X U hU.1
  have hMvPolynomialDistinct_23 : MvPolynomial.eval (U.p x₀) U.Δ ≠ 0 := hU.1.2.1 x₀ hx₀
  have hdegImpl : 0 < U.asIdealEqP := by
    rw [← circleMapInProof_4.2.1 _ hMvPolynomialDistinct_23]
    exact (Set.ncard_pos (hU.1.2.2.2 _)).mpr ⟨x₀, hx₀, rfl⟩
  have hSLeUniv : ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 → (U.detLogIff ξ).Nonempty := fun ξ hξ =>
    Set.nonempty_of_ncard_ne_zero (by rw [circleMapInProof_4.2.1 ξ hξ]; exact hdegImpl.ne')
  have hEqInProof_42 : ∀ r (ξ : Fin r → Space (n + 1)), SubmoduleLenCondition U Λ μ ξ →
      r ≤ ⌈U.integralIdentity (Λ + (μ : ℝ) • U.α)⌉₊ := by
    intro r ξ h
    have h1 := logHeightInProof_8 n μ r X U Λ ξ hU hΛ h
    have hpos : (1 : ℝ) ≤ U.asIdealEqP * μ ^ (n + 1) := by
      have : 1 ≤ U.asIdealEqP * μ ^ (n + 1) :=
        Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hdegImpl.ne' (pow_ne_zero _ hμ.ne'))
      exact_mod_cast this
    have : (r : ℝ) ≤ ⌈U.integralIdentity (Λ + (μ : ℝ) • U.α)⌉₊ :=
      calc (r : ℝ) = r * 1 := (mul_one _).symm
        _ ≤ r * (U.asIdealEqP * μ ^ (n + 1)) := by gcongr
        _ = r * U.asIdealEqP * μ ^ (n + 1) := by ring
        _ ≤ U.integralIdentity (Λ + (μ : ℝ) • U.α) := h1
        _ ≤ ⌈U.integralIdentity (Λ + (μ : ℝ) • U.α)⌉₊ := Nat.le_ceil _
    exact_mod_cast this
  let S := {r : ℕ | ∃ ξ : Fin r → Space (n + 1), SubmoduleLenCondition U Λ μ ξ}
  have hS0 : 0 ∈ S := ⟨Fin.elim0, fun i => i.elim0⟩
  have hSb : BddAbove S := ⟨_, fun r ⟨ξ, h⟩ => hEqInProof_42 r ξ h⟩
  obtain ⟨ξ, hξ⟩ := Nat.sSup_mem ⟨0, hS0⟩ hSb
  refine ⟨sSup S, ξ, ?_, fun i => (hξ i).1, logHeightInProof_8 n μ _ X U Λ ξ hU hΛ hξ, ?_⟩
  · have key : ∀ i j, i < j → ξ i ≠ ξ j := by
      intro i j h hij
      obtain ⟨hΔ, k, hk, σ, -, hσ, hvImpl⟩ := hξ j
      obtain ⟨x, hx⟩ := hSLeUniv _ hΔ
      exact hσ x hx (valueEqZero_1384 (hvImpl i h) (Nat.mul_pos hk hμ) x (hij ▸ hx))
    intro i j hij
    by_contra hNeInProof
    rcases lt_or_gt_of_ne hNeInProof with h | h
    · exact key i j h hij
    · exact key j i h hij.symm
  · intro k hk σ hσ hvan
    by_contra algebraMapInProof_146
    have hsupp : ∃ x ∈ U.Ω, σ x ≠ 0 := by
      by_contra hallImpl
      push Not at hallImpl
      apply algebraMapInProof_146
      funext x
      by_cases hx : x ∈ U.Ω
      · exact hallImpl x hx
      · exact hσ.2.1 x hx
    have mvPolynomialInProof_1019 := (circleMapInProof_4.2.2.2.2.2.2.1 hU.2.isPreconnected σ hσ.1 hsupp).2
    have hO : IsOpen {η : Space (n + 1) | MvPolynomial.eval η U.Δ ≠ 0} :=
      isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
    have hMeasurePosIdentity := (hO.measure_pos volume ⟨U.p x₀, hMvPolynomialDistinct_23⟩).ne'
    obtain ⟨η, valuationSubringAlgebraicClosure, hSubringBound_2⟩ : ({η : Space (n + 1) | MvPolynomial.eval η U.Δ ≠ 0} \
        U.p '' {x ∈ U.Ω | σ x = 0}).Nonempty :=
      nonempty_of_measure_ne_zero (by rwa [measure_sdiff_null mvPolynomialInProof_1019])
    have fIdentity := snocSpace hξ valuationSubringAlgebraicClosure hk hσ (fun x hx h0 => hSubringBound_2 ⟨x, ⟨hx.1, h0⟩, hx.2⟩) hvan
    have := le_csSup hSb ⟨_, fIdentity⟩
    omega

end Arithmetic.MilnorWood.VolumePositivity
