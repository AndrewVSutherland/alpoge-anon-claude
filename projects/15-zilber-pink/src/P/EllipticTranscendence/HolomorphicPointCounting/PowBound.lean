import Mathlib
import P.EllipticTranscendence.HolomorphicPointCounting.BallDifferentiableOn
import P.EllipticTranscendence.HolomorphicPointCounting.SubmoduleMemInf

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace JInvariantUnlikelyIntersections.A.MaxSynthPendingDepthSubsingletonTheory

open Metric

theorem zMembership_20 {ι : Type} [Fintype ι] {J : ι → Type} [∀ a, Fintype (J a)]
    (c : ∀ a, ℂ → J a → ℂ) (P : ∀ a, J a → Prop) (μ : ℕ) (κ ρ : ℝ) (naturalInProof_46 : ℂ) (hρ : 0 < ρ)
    (conjInProof_3 : ∀ a α, P a α → DifferentiableOnBallCondition_3 μ κ ρ (fun z => c a z α) naturalInProof_46) (hθ : 0 < aevalIdentity_4 μ κ) :
    ∃ Z : Finset ℂ, naturalInProof_46 ∈ Z ∧ (∀ z ∈ Z, z ∈ ball naturalInProof_46 (aevalIdentity_4 μ κ * ρ)) ∧
      (Z.card : ℝ) ≤ 1 + (Fintype.card (Σ a, J a) : ℝ) * μ ∧
      ∀ a α z, P a α → z ∈ ball naturalInProof_46 (aevalIdentity_4 μ κ * ρ) → c a z α = 0 → z ∈ Z := by
  let setInProof_12 : (Σ a, J a) → Set ℂ := fun x =>
    {z | z ∈ ball naturalInProof_46 (aevalIdentity_4 μ κ * ρ) ∧ P x.1 x.2 ∧ c x.1 z x.2 = 0}
  have xEmb : ∀ x, (setInProof_12 x).encard ≤ μ := by
    intro x
    by_cases hP : P x.1 x.2
    · have hsub : setInProof_12 x ⊆ {z | z ∈ ball naturalInProof_46 (aevalIdentity_4 μ κ * ρ) ∧ (fun z => c x.1 z x.2) z = 0} :=
        fun z hz => ⟨hz.1, hz.2.2⟩
      refine (Set.encard_le_encard hsub).trans ?_
      exact submoduleMemInf μ κ ρ _ naturalInProof_46 hρ (conjInProof_3 _ _ hP)
    · have : setInProof_12 x = ∅ := Set.eq_empty_of_forall_notMem fun z hz => hP hz.2.1
      rw [this, Set.encard_empty]
      simp
  have hfin : ∀ x, (setInProof_12 x).Finite := fun x => Set.finite_of_encard_le_coe (xEmb x)
  refine ⟨insert naturalInProof_46 (Finset.univ.biUnion fun x => (hfin x).toFinset), Finset.mem_insert_self _ _,
    ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact mem_ball_self (mul_pos hθ hρ)
    · obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.1 hz
      exact ((hfin x).mem_toFinset.1 hx).1
  · have hcard : ∀ x, (hfin x).toFinset.card ≤ μ := by
      intro x
      have h := xEmb x
      rw [(hfin x).encard_eq_coe_toFinset_card] at h
      exact_mod_cast h
    have h1 := Finset.card_insert_le naturalInProof_46 (Finset.univ.biUnion fun x => (hfin x).toFinset)
    have h2 : (Finset.univ.biUnion fun x => (hfin x).toFinset).card ≤
        Fintype.card (Σ a, J a) * μ := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ x, (hfin x).toFinset.card ≤ ∑ _x : (Σ a, J a), μ := Finset.sum_le_sum fun x _ => hcard x
        _ = Fintype.card (Σ a, J a) * μ := by simp
    have h3 : (insert naturalInProof_46 (Finset.univ.biUnion fun x => (hfin x).toFinset)).card ≤
        1 + Fintype.card (Σ a, J a) * μ := by omega
    exact_mod_cast h3
  · intro a α z hP hz h0
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2
      ⟨⟨a, α⟩, Finset.mem_univ _, (hfin _).mem_toFinset.2 ⟨hz, hP, h0⟩⟩)

theorem oneLeLog_21 {η : ℝ} (hη : 0 < η) (hLe_72 : η ≤ 1 / 4) : 1 ≤ Real.log (1 / η) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h4 : 4 ≤ 1 / η := by
    rw [le_div_iff₀ hη]
    linarith
  linarith [Real.exp_one_lt_d9]

theorem powBoundInProof_582 {r : ℝ} (hr : 0 < r) (hr4 : r ≤ 1 / 4) : 16 ≤ r⁻¹ ^ 2 := by
  have h4 : 4 ≤ r⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hr]
    linarith
  nlinarith

end JInvariantUnlikelyIntersections.A.MaxSynthPendingDepthSubsingletonTheory
