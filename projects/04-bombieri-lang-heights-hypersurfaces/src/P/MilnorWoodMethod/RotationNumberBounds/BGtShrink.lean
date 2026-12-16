import P.MilnorWoodMethod.RotationNumberBounds.LevelBoundValuationIdentityOrderData

noncomputable section

open Set Filter Topology

namespace Arithmetic.MilnorWood.CoeffCondition
open _root_.Arithmetic.MilnorWood.Order

private theorem coveringMono {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G]
    [MulAction G Z] {π : Z → X} {Ω Ω' : Set X} (h : MatrixSquareAlternatingBlockData G π Ω) (mvPowerSeriesPderiv : Ω' ⊆ Ω) : MatrixSquareAlternatingBlockData G π Ω' where
  covering := h.covering.mono mvPowerSeriesPderiv
  cont := h.cont
  inv := h.inv
  surj x hx := h.surj x (mvPowerSeriesPderiv hx)
  trans z z' hz hzzImpl := h.trans z z' (mvPowerSeriesPderiv hz) hzzImpl

private theorem isOpenMembership {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    IsOpen (arithmeticInProof_5 e r) ∧ arithmeticInProof_5 e r ∈ 𝓝[≠] (0 : ℂ) := by
  have hc : Continuous fun s : ℂ => ‖s‖ ^ e := continuous_norm.pow e
  refine ⟨isOpen_ne.inter (isOpen_lt hc continuous_const), inter_mem_nhdsWithin _ ?_⟩
  exact hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa [zero_pow he.ne'] using hr))

private theorem meromorphicAtInProof_2 (β : Option ℂ) (e : ℕ) : MeromorphicAt (elimInProof_11 β e) 0 := by
  cases β with
  | none => exact ((MeromorphicAt.id 0).pow e).inv
  | some b => exact (analyticAt_const.add ((analyticAt_id).pow e)).meromorphicAt

private theorem hcontHmaps {X : Type} [TopologicalSpace X] {C C' : SpaceMvPolynomialIsCoveringMapOnData X 1} (hp : C'.p = C.p)
    (mvPowerSeriesPderiv : C'.Ω ⊆ C.Ω) {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ}
    (shrinkInProof : C'.MvPolynomialEvalCondition_7 β e σ r) (i : Fin k) : C.PowerSeriesCoeffCondition (σ i) := by
  obtain ⟨hr, -, hi, -⟩ := shrinkInProof
  obtain ⟨he, -, hcont, hmaps⟩ := hi i
  obtain ⟨hopen, hmem⟩ := isOpenMembership he hr
  refine ⟨?_, fun j => ?_⟩
  · filter_upwards [hmem] with t ht
    exact ⟨hcont.continuousAt (hopen.mem_nhds ht), mvPowerSeriesPderiv (hmaps t ht).1⟩
  · rw [Subsingleton.elim j 0]
    refine (meromorphicAtInProof_2 (β i) (e i)).congr ?_
    filter_upwards [hmem] with t ht
    rw [← hp]
    exact ((hmaps t ht).2).symm

theorem bGtShrink_2 : ModelConditionCondition_95 := by
  intro bGt normalFormInProof_6 shrink orderInProof_13 X Z G T _ _ _ _ _ _ C π c s ψ L hC hIsLocalRingEqBy_2 hLinearIndependentEqBy_2 hc hψ hL hs hPrincipal lmulCharpoly_4
  have hB : {t | ¬ChartPushforward C π s (mvPolynomialEqAeval t)}.Finite := normalFormInProof_6 X Z G C π s L hC hIsLocalRingEqBy_2 hL hs hPrincipal
  obtain ⟨Δ', hspImpl, -, primeFactorsInProof_6⟩ := shrink X C _ hC hB
  set C' : SpaceMvPolynomialIsCoveringMapOnData X 1 := ⟨{x ∈ C.Ω | C.p x 0 ∉ {t | ¬ChartPushforward C π s (mvPolynomialEqAeval t)}}, C.p, Δ'⟩
  have hsub : C'.Ω ⊆ C.Ω := fun x hx => hx.1
  obtain ⟨hL', hAlgebraMapEqBy_2⟩ := primeFactorsInProof_6 L hL
  obtain ⟨hψ', hNatDegreeLeOfDvdIdentity⟩ := primeFactorsInProof_6 ψ hψ
  have hcont : ∀ φ, C'.ContinuousOnClosedBallCondition φ → ContinuousOn φ C'.Ω := fun φ hφ =>
    ((bGt.detIdentityZeroLeOne 1 X C' hspImpl).2.2.2.2.2.2.2.2 φ hφ).1
  have hdata : IsOpenIndepCondition G C' π c s L := by
    refine ⟨hspImpl, coveringMono hIsLocalRingEqBy_2 hsub, hLinearIndependentEqBy_2, hc, ?_, hcont L hL', ?_⟩
    · exact ⟨fun O σ hσ => hs.1 O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨hsub (hσ.2.2 ξ hξ).1, (hσ.2.2 ξ hξ).2⟩⟩,
        hs.2.imp fun K hK x hx => hK x (hsub hx)⟩
    · intro ξ x hx
      have hA : ChartPushforward C π s (mvPolynomialEqAeval (C.p x 0)) := by
        by_contra h
        exact hx.1.2 h
      have hptImpl : C.p x = mvPolynomialEqAeval (C.p x 0) := funext fun i => by rw [Subsingleton.elim i 0]; rfl
      exact hA x ⟨hx.1.1, hptImpl⟩
  obtain ⟨k, β, e, σ, r₀, shrinkInProof⟩ := bGt.topIdentity X C' hspImpl
  have hE := bGt.sliceInProof_2 X C' k β e σ r₀ hspImpl shrinkInProof
  choose a ha using fun i => hE.2.2.2.1 ψ i hψ'
  have dirInProof_13 : ∀ i, ContinuousOnIccCondition G π (σ i) (MatrixAlgCondition c (-a i)) := fun i =>
    lmulCharpoly_4 (σ i) (a i) (hcontHmaps (C := C) (C' := C') rfl hsub shrinkInProof i) (ha i)
  have hBGtIdentity_11 : C'.SpaceMvPolynomialCondition_2 L (C'.transcendentalEqFinrank L) := ((bGt.degree X C' hspImpl).2.2.2.2 L hL').1
  have hbound := orderInProof_13 X Z G T C' π c s L (C'.transcendentalEqFinrank L) k β e σ r₀ (fun i => -a i) hdata hBGtIdentity_11 shrinkInProof dirInProof_13
  have hNatDegreeIdentity_9 : C'.transcendentalEqFinrank ψ = -∑ i, a i :=
    (bGt.degree X C' hspImpl).1 _ _ (hE.2.2.2.2.1 ψ a (hcont _ hψ') ha)
  rw [← hNatDegreeLeOfDvdIdentity, ← hAlgebraMapEqBy_2, hNatDegreeIdentity_9]
  have hle := le_abs_self (∑ i, -a i)
  rw [Finset.sum_neg_distrib] at hle hbound
  linarith

end Arithmetic.MilnorWood.CoeffCondition
