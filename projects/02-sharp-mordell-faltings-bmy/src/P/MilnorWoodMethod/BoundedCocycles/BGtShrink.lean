import P.MilnorWoodMethod.BoundedCocycles.BirationalData

noncomputable section

open Set Filter Topology

namespace Arithmetic.MilnorWood.Order
open Hyperbolic (Space detIdentity)

private theorem coveringMemUniv {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G]
    [MulAction G Z] {π : Z → X} (h : MatrixSquareAlternatingBlockData G π univ) (Ω : Set X) : MatrixSquareAlternatingBlockData G π Ω where
  covering := h.covering.mono (subset_univ Ω)
  cont := h.cont
  inv := h.inv
  surj x _ := h.surj x (mem_univ x)
  trans z z' _ hz := h.trans z z' (mem_univ _) hz

private theorem arithmeticPos_5 {X : Type} [TopologicalSpace X] {d : ℕ} (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (y : X → Space (d + 2))
    (hy : C.ContinuousInjectiveCondition y) : C.LinearIndependentCondition (maxLeRange y) := by
  refine ⟨d + 2, fun i x => y x i, hy.2.2, fun x _ => ⟨?_, rfl⟩⟩
  show 0 < ∑ i, ‖y x i‖ ^ 2
  have h1 : ‖y x 1‖ ^ 2 = 1 := by rw [(hy.2.1 x).2.2]; simp
  calc (0 : ℝ) < ‖y x 1‖ ^ 2 := by rw [h1]; exact one_pos
    _ ≤ ∑ i, ‖y x i‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ‖y x i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ 1)

theorem bGtShrink : ModelConditionArithmeticCondition := by
  intro bGt normalFormInProof_19 normalFormInProof_6 shrink normalFormInProof_12 d A X Z _ _ _ C y π ι s L hC hy hpullImpl hL hs hPrincipal
  have hIsLocalRingEqBy_2 : ∀ Ω, MatrixSquareAlternatingBlockData A.G π Ω := coveringMemUniv hpullImpl.1
  have hB : {t | ¬ChartPushforward C π s (mvPolynomialEqAeval t)}.Finite := normalFormInProof_6 X Z A.G C π s L hC (hIsLocalRingEqBy_2 _) hL hs hPrincipal
  obtain ⟨Δ', hspImpl, hmodImpl, primeFactorsInProof_6⟩ := shrink X C _ hC hB
  set C' : SpaceMvPolynomialIsCoveringMapOnData X 1 := ⟨{x ∈ C.Ω | C.p x 0 ∉ {t | ¬ChartPushforward C π s (mvPolynomialEqAeval t)}}, C.p, Δ'⟩
  have hsub : C'.Ω ⊆ C.Ω := fun x hx => hx.1
  have hSubmoduleIdentity_133 : C.ContinuousOnClosedBallCondition (maxLeRange y) := Submodule.subset_span (arithmeticPos_5 C y hy)
  obtain ⟨hL', hAlgebraMapEqBy_2⟩ := primeFactorsInProof_6 L hL
  obtain ⟨hShrink_2, hShrink⟩ := primeFactorsInProof_6 _ hSubmoduleIdentity_133
  have hcont : ∀ φ, C'.ContinuousOnClosedBallCondition φ → ContinuousOn φ C'.Ω := fun φ hφ =>
    ((bGt.detIdentityZeroLeOne 1 X C' hspImpl).2.2.2.2.2.2.2.2 φ hφ).1
  have hdata : IsOpenIndepCondition A.G C' π A.c s L := by
    refine ⟨hspImpl, hIsLocalRingEqBy_2 _, A.isDiag, A.matrixCastMulEq, ?_, hcont L hL', ?_⟩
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
  choose a ha using fun i => hE.2.2.2.1 (maxLeRange y) i hShrink_2
  have matrixZMod_46 : ∀ i, ContinuousOnIccCondition_2 A.G π A.c (σ i) (-a i) := by
    intro i
    have hMeromorphicAtGt : ∀ j, MeromorphicAt (fun t => (y ∘ σ i) t j) 0 := fun j =>
      (hE.2.1 _ (hmodImpl _ (hy.2.2 j)).1).mp (hmodImpl _ (hy.2.2 j)) i
    have key := normalFormInProof_19 d A (y ∘ σ i) (a i) hMeromorphicAtGt
      (Filter.Eventually.of_forall fun t => ⟨(hy.2.1 _).1, (hy.2.1 _).2.1⟩) (ha i)
    unfold ContinuousOnIccCondition_2 at key ⊢
    filter_upwards [key] with r hr γ hγ hCircleMapIdentity g hg
    refine hr (ι ∘ γ) (hpullImpl.2.1.comp_continuousOn hγ) (fun θ hθ => ?_) g ?_
    · simp only [Function.comp]
      rw [hpullImpl.2.2.2, hCircleMapIdentity θ hθ]
    · simp only [Function.comp]
      rw [hg, hpullImpl.2.2.1]
  have : Nonempty A.T := ⟨A.t₀⟩
  have hBGtIdentity_11 : C'.SpaceMvPolynomialCondition_2 L (C'.transcendentalEqFinrank L) := ((bGt.degree X C' hspImpl).2.2.2.2 L hL').1
  have hbound := normalFormInProof_12 X Z A.G A.T C' π A.c s L (C'.transcendentalEqFinrank L) k β e σ r₀ (fun i => -a i) hdata hBGtIdentity_11
    shrinkInProof matrixZMod_46
  have hSumIdentity_71 : C'.transcendentalEqFinrank (maxLeRange y) = -∑ i, a i :=
    (bGt.degree X C' hspImpl).1 _ _ (hE.2.2.2.2.1 (maxLeRange y) a (hcont _ hShrink_2) ha)
  rw [← hShrink, ← hAlgebraMapEqBy_2, hSumIdentity_71]
  have hle := le_abs_self (∑ i, -a i)
  rw [Finset.sum_neg_distrib] at hle hbound
  linarith

end Arithmetic.MilnorWood.Order
