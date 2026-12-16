import P.MilnorWoodMethod.BranchedCoverFunctions.MeromorphicAtGtMvPolynomial

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.BranchedCoverAnalysis.AddSubgroupRealCondition
open Hyperbolic (Space detIdentity)

variable {X ι : Type} [TopologicalSpace X] {C : SpaceMvPolynomialIsCoveringMapOnData X 1} {β : ι → Option ℂ} {e : ι → ℕ} {σ : ι → ℂ → X}
  {r ρ : ℝ}

def mvPolynomialEval_14 (Δ : MvPolynomial (Fin 1) ℂ) (ρ : ℝ) : Set ℂ :=
  {z | ρ⁻¹ < ‖z‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) Δ = 0 ∧ ‖z - b‖ < ρ}

theorem isOpenInProof_6 (Δ : MvPolynomial (Fin 1) ℂ) (ρ : ℝ) : IsOpen (mvPolynomialEval_14 Δ ρ) := by
  have h : mvPolynomialEval_14 Δ ρ = {z | ρ⁻¹ < ‖z‖} ∪ ⋃ b ∈ {b : ℂ | MvPolynomial.eval (fun _ => b) Δ = 0}, ball b ρ := by
    ext z
    simp [mvPolynomialEval_14, dist_eq_norm]
  rw [h]
  exact (isOpen_lt continuous_const continuous_norm).union (isOpen_biUnion fun _ _ => isOpen_ball)

theorem isCompactInProof (Δ : MvPolynomial (Fin 1) ℂ) (ρ : ℝ) : IsCompact (mvPolynomialEval_14 Δ ρ)ᶜ :=
  (isCompact_closedBall (0 : ℂ) ρ⁻¹).of_isClosed_subset (isOpenInProof_6 Δ ρ).isClosed_compl fun _ hz =>
    mem_closedBall_zero_iff.2 (not_lt.1 fun h => hz (Or.inl h))

theorem mvPolynomialNeZero_21 {Δ : MvPolynomial (Fin 1) ℂ} (hρ : 0 < ρ) {z : ℂ}
    (hz : z ∉ mvPolynomialEval_14 Δ ρ) : MvPolynomial.eval (fun _ => z) Δ ≠ 0 := fun h =>
  hz (Or.inr ⟨z, h, by simpa using hρ⟩)

theorem sIdentityGt (h : C.MvPolynomialEvalCondition_7 β e σ r) (i : ι) {s : ℂ} (hs : s ∈ arithmeticInProof_5 (e i) r) :
    C.p (σ i s) = fun _ => elimInProof_11 (β i) (e i) s := by
  rw [← sIdentity_13 (C.p (σ i s)), ((h.2.2.1 i).2.2.2 s hs).2]

theorem iffPowPosNormPosIff (h : C.MvPolynomialEvalCondition_7 β e σ r) (hρ : 0 < ρ) (hρr : ρ ≤ r) (i : ι) {s : ℂ}
    (hs : s ∈ arithmeticInProof_5 (e i) r) : elimInProof_11 (β i) (e i) s ∈ mvPolynomialEval_14 C.Δ ρ ↔ s ∈ arithmeticInProof_5 (e i) ρ := by
  have ha : 0 < ‖s‖ ^ e i := pow_pos (norm_pos_iff.2 hs.1) _
  have hr : ‖s‖ ^ e i < r := hs.2
  rcases hβ : β i with _ | b
  · have hz : ‖elimInProof_11 none (e i) s‖ = (‖s‖ ^ e i)⁻¹ := by simp [elimInProof_11]
    refine ⟨fun hn => ⟨hs.1, ?_⟩, fun hn => Or.inl ?_⟩
    · rcases hn with hn | ⟨b, hb, hn⟩
      · rwa [hz, inv_lt_inv₀ hρ ha] at hn
      · have h1 := (h.2.1 b hb).1
        have h2 := norm_sub_norm_le (elimInProof_11 none (e i) s) b
        have h3 := (inv_lt_inv₀ h.1 ha).2 hr
        linarith
    · rw [hz, inv_lt_inv₀ hρ ha]
      exact hn.2
  · have hb := (h.2.2.1 i).2.1 b hβ
    have hz : ‖elimInProof_11 (some b) (e i) s - b‖ = ‖s‖ ^ e i := by simp [elimInProof_11]
    refine ⟨fun hn => ⟨hs.1, ?_⟩, fun hn => Or.inr ⟨b, hb, hz ▸ hn.2⟩⟩
    rcases hn with hn | ⟨b', hb', hn⟩
    · have h1 := (h.2.1 b hb).1
      have h2 := norm_sub_norm_le (elimInProof_11 (some b) (e i) s) b
      have h3 := inv_anti₀ hρ hρr
      linarith
    · by_cases hbbImpl : b' = b
      · rwa [hbbImpl, hz] at hn
      · have h1 := (h.2.1 b hb).2 b' hb' hbbImpl
        have h2 := norm_sub_le_norm_sub_add_norm_sub b' (elimInProof_11 (some b) (e i) s) b
        rw [norm_sub_rev] at hn
        linarith

theorem bijOnIdentity (h : C.MvPolynomialEvalCondition_7 β e σ r) (hρ : 0 < ρ) (hρr : ρ ≤ r) {z : ℂ} (hz : z ∈ mvPolynomialEval_14 C.Δ ρ) :
    BijOn (fun w : ι × ℂ => σ w.1 w.2) {w | w.2 ∈ arithmeticInProof_5 (e w.1) ρ ∧ elimInProof_11 (β w.1) (e w.1) w.2 = z}
      (C.detLogIff fun _ => z) := by
  have hu : ∀ x ∈ C.detLogIff fun _ => z, ∃! w : ι × ℂ, w.2 ∈ arithmeticInProof_5 (e w.1) r ∧ σ w.1 w.2 = x := fun x hx => by
    refine h.2.2.2 x hx.1 ?_
    rw [show C.p x = fun _ => z from hx.2]
    exact hz.imp (inv_anti₀ hρ hρr).trans_lt fun ⟨b, hb, hn⟩ => ⟨b, hb, hn.trans_le hρr⟩
  have hm : MapsTo (fun w : ι × ℂ => σ w.1 w.2) {w | w.2 ∈ arithmeticInProof_5 (e w.1) ρ ∧ elimInProof_11 (β w.1) (e w.1) w.2 = z}
      (C.detLogIff fun _ => z) := fun w hw =>
    ⟨((h.2.2.1 w.1).2.2.2 _ (transLeSubset _ hρr hw.1)).1, by
      rw [mem_preimage, sIdentityGt h _ (transLeSubset _ hρr hw.1), hw.2, mem_singleton_iff]⟩
  refine ⟨hm, fun w hw w' hw' he => ?_, fun x hx => ?_⟩
  · exact (hu _ (hm hw')).unique ⟨transLeSubset _ hρr hw.1, he⟩ ⟨transLeSubset _ hρr hw'.1, rfl⟩
  · obtain ⟨w, hw, rfl⟩ := (hu x hx).exists
    have he : elimInProof_11 (β w.1) (e w.1) w.2 = z := congrFun ((sIdentityGt h _ hw).symm.trans hx.2) 0
    exact ⟨w, ⟨(iffPowPosNormPosIff h hρ hρr _ hw).1 (he ▸ hz), he⟩, rfl⟩

end Arithmetic.MilnorWood.BranchedCoverAnalysis.AddSubgroupRealCondition
