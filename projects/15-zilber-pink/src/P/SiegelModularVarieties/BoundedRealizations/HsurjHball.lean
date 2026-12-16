import P.SiegelModularVarieties.BoundedRealizations.Hscalar
set_option autoImplicit false

namespace PureShimura.MonodromyFramework
open SiegelModularVarieties.SequenceOfBlowupsCondition OptimalSubvarieties.UniformizingMaps
open Filter Topology Metric

private lemma inrIdentity_17 {g : MatrixMvPolynomialMatrixZeroLocus} {m d e : Type} [Fintype m] [Fintype d] [Fintype e] {U : IooCarrierCondition g m}
    {Q : MvPolynomialTotalDegreeCondition_2 d (m ⊕ e)} {w : d → ℂ} {q : ZModTailDistSigData g e} {γ : submoduleAddSubmonoid g} (hγ : γ ∈ U.Γ)
    (hq : SubMatrixRelEqCases U Q w q) : SubMatrixRelEqCases U Q w (inrIdentity γ q) := by
  obtain ⟨hh, mvPowerSeriesPderiv, heq⟩ := hq
  refine ⟨hh, (U.intermediateFieldAlgebraicNumbers γ hγ q.1 mvPowerSeriesPderiv).1, ?_⟩
  simpa only [inrIdentity, (U.intermediateFieldAlgebraicNumbers γ hγ q.1 mvPowerSeriesPderiv).2] using heq

theorem hsurjHball : HscalarIdealCondition := by
  intro coreInProof_10 coreInProof_20 g m d _ _ U Q Z i hZImpl hTensorProductEqAlgebraMap hZeq hsurj
  obtain ⟨finsuppStrictBound, hw0⟩ := (coreInProof_10 d Q.h Q.ne).nonempty
  obtain ⟨r, hr, 𝓑, hIdealCondition, hball, memUnivPi, hcov⟩ := coreInProof_20 g m d Empty U Q finsuppStrictBound hw0
  have hr2Impl : ball finsuppStrictBound (r / 2) ⊆ ball finsuppStrictBound r := ball_subset_ball (half_le_self hr.le)
  have hcb : closedBall finsuppStrictBound (r / 2) ⊆ ball finsuppStrictBound r := closedBall_subset_ball (half_lt_self hr)
  set T : Set ((d → ℂ) × (m → ℂ)) := {p | p.2 ∈ Z ∧ p.2 ∘ i = p.1}
  have hT : IsClosed T := by
    refine (hZImpl.preimage continuous_snd).inter (isClosed_eq ?_ continuous_fst)
    exact continuous_pi fun k => (continuous_apply (i k)).comp continuous_snd
  have hcont : ∀ b : 𝓑, ContinuousOn (fun w => (w, U.x (b.1.1 w).1)) (closedBall finsuppStrictBound (r / 2)) := by
    intro b
    have hb := memUnivPi b.1 b.2
    have h1 : ContinuousOn (fun w => U.x (b.1.1 w).1) (ball finsuppStrictBound r) :=
      U.analyticAtGtPolynomial.continuousOn.comp hb.1.continuousOn.fst fun w hw => (hb.2.2 w hw).1
    exact continuousOn_id.prodMk (h1.mono hcb)
  set A : 𝓑 → Set (d → ℂ) := fun b =>
    closedBall finsuppStrictBound (r / 2) ∩ (fun w => (w, U.x (b.1.1 w).1)) ⁻¹' T
  have hA : ∀ b, IsClosed (A b) := fun b =>
    (hcont b).preimage_isClosed_of_isClosed isClosed_closedBall hT
  have hByIdentity_122 : ∀ w ∈ ball finsuppStrictBound (r / 2), ∃ b : 𝓑, w ∈ A b := by
    intro w hw
    obtain ⟨z, hz, hzw⟩ := hsurj w (hball w (hr2Impl hw))
    obtain ⟨v, hvImpl, hValuationEqOne_3⟩ := hTensorProductEqAlgebraMap hz
    let q : ZModTailDistSigData g Empty := (v, fun e => e.elim)
    have hq : SubMatrixRelEqCases U Q w q := by
      refine ⟨hball w (hr2Impl hw), hvImpl, fun j => ?_⟩
      rcases j with j | e
      · have := hZeq z hz j
        rw [hzw, ← hValuationEqOne_3] at this
        exact this
      · exact e.elim
    obtain ⟨γ, hγ, b, hb, hmem⟩ := hcov w (hr2Impl hw) q hq
    have heq := ((memUnivPi b hb).2.2 w (hr2Impl hw)).2 _ hmem (inrIdentity_17 hγ hq)
    have hx : U.x (b.1 w).1 = z := by
      rw [← heq]
      exact ((U.intermediateFieldAlgebraicNumbers γ hγ v hvImpl).2).trans hValuationEqOne_3
    refine ⟨⟨b, hb⟩, ball_subset_closedBall hw, ?_⟩
    show U.x (b.1 w).1 ∈ Z ∧ U.x (b.1 w).1 ∘ i = w
    rw [hx]
    exact ⟨hz, hzw⟩
  obtain ⟨b0Impl, -⟩ := hByIdentity_122 finsuppStrictBound (mem_ball_self (half_pos hr))
  have := hIdealCondition.to_subtype
  set f : 𝓑 → Set (d → ℂ) := fun b => A b ∪ (ball finsuppStrictBound (r / 2))ᶜ
  have hf : ∀ b, IsClosed (f b) := fun b => (hA b).union isOpen_ball.isClosed_compl
  have hfU : ⋃ b, f b = Set.univ := by
    refine Set.eq_univ_of_forall fun w => ?_
    by_cases hw : w ∈ ball finsuppStrictBound (r / 2)
    · obtain ⟨b, hb⟩ := hByIdentity_122 w hw
      exact Set.mem_iUnion.2 ⟨b, Or.inl hb⟩
    · exact Set.mem_iUnion.2 ⟨b0Impl, Or.inr hw⟩
  obtain ⟨p, hpB, hpU⟩ := (dense_iUnion_interior_of_closed hf hfU).inter_open_nonempty
    (ball finsuppStrictBound (r / 2)) isOpen_ball ⟨finsuppStrictBound, mem_ball_self (half_pos hr)⟩
  obtain ⟨b, hpb⟩ := Set.mem_iUnion.1 hpU
  have hV : interior (f b) ∩ ball finsuppStrictBound (r / 2) ∈ 𝓝 p :=
    (isOpen_interior.inter isOpen_ball).mem_nhds ⟨hpb, hpB⟩
  refine ⟨p, b.1.1, (memUnivPi b.1 b.2).1 p (hr2Impl hpB), Filter.mem_of_superset hV fun w hw => ?_⟩
  have hwA : w ∈ A b := by
    rcases interior_subset hw.1 with h | h
    · exact h
    · exact absurd hw.2 h
  obtain ⟨hPointIdentity, hCircleIntegrableEqBy⟩ : U.x (b.1.1 w).1 ∈ Z ∧ U.x (b.1.1 w).1 ∘ i = w := hwA.2
  have hwr : w ∈ ball finsuppStrictBound r := hcb hwA.1
  refine ⟨⟨hball w hwr, ((memUnivPi b.1 b.2).2.2 w hwr).1, fun j => ?_⟩, hPointIdentity, hCircleIntegrableEqBy⟩
  rcases j with j | e
  · have := hZeq _ hPointIdentity j
    rw [hCircleIntegrableEqBy] at this
    exact this
  · exact e.elim

end PureShimura.MonodromyFramework
