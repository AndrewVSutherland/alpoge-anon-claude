module

public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition7

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

theorem mulPosDvdTrans_2 : ArithmeticAbelianHeightsCondition_221 := by
  intro symplecticGroupInProof_19 hB hC g
  obtain ⟨ArithmeticActionDenCondition, hMb, hb⟩ := hB g
  obtain ⟨coreInProof_2, hMc, hc⟩ := hC g
  refine ⟨ArithmeticActionDenCondition * coreInProof_2, Nat.mul_pos hMb hMc, fun M hM hdivImpl τ z₀ hτ hz ε hε => ?_⟩
  obtain ⟨K, hK, hKs, O, hO, eReal_11⟩ :=
    hb M hM (dvd_trans (Dvd.intro _ rfl) hdivImpl) τ z₀ hτ hz
  have hcc := hc M hM (dvd_trans (Dvd.intro_left _ rfl) hdivImpl) τ z₀ hτ hz
  let W : Set (Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ) :=
    {p | ∀ᶠ q in nhds p, SiegelImpl q.1 →
      ∃ (τ'' : Matrix (Fin g) (Fin g) ℂ) (z' : Fin g → ℂ) (s' r' : ℂ), SiegelImpl τ'' ∧
        elimInProof_13 M τ'' z' s' r' = elimInProof_13 M q.1 q.2.1 q.2.2.1 q.2.2.2 ∧
        (∀ i j, ‖τ'' i j - τ i j‖ < ε) ∧ (∀ j, ‖z' j - z₀ j‖ < ε) ∧
        ‖s' - 1‖ < ε ∧ ‖r' - 1‖ < ε}
  have isOpenInProof_31 : IsOpen W := isOpen_setOfPred_eventually_nhds
  have himgImpl : IsCompact ((fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
      elimInProof_13 M p.1 p.2.1 p.2.2.1 p.2.2.2) '' (K \ W)) :=
    (hK.diff isOpenInProof_31).image_of_continuousOn ((symplecticGroupInProof_19 g M).mono fun p hp => hKs p hp.1)
  have hp0 : elimInProof_14 M τ z₀ ∉ (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ =>
      elimInProof_13 M p.1 p.2.1 p.2.2.1 p.2.2.2) '' (K \ W) := by
    rintro ⟨p, ⟨mulRingNorm, hpW⟩, hfp⟩
    exact hpW (hcc p (hKs p mulRingNorm) hfp ε hε)
  refine ⟨O ∩ _, Filter.inter_mem hO (himgImpl.isClosed.isOpen_compl.mem_nhds hp0), ?_⟩
  rintro τ' z s r hτ' ⟨hxO, hxW⟩
  obtain ⟨p, mulRingNorm, hfp⟩ := eReal_11 τ' z s r hτ' hxO
  have hpW : p ∈ W := by
    by_contra h
    exact hxW ⟨p, ⟨mulRingNorm, h⟩, hfp⟩
  obtain ⟨τ'', z', s', r', h₁, h₂, h₃⟩ := Filter.Eventually.self_of_nhds hpW (hKs p mulRingNorm)
  exact ⟨τ'', z', s', r', h₁, h₂.trans hfp, h₃⟩

end Arithmetic.AbelianHeights
