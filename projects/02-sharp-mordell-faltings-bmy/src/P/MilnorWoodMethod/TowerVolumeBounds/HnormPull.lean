import P.MilnorWoodMethod.TowerVolumeBounds.OrderOneCentersIsolated

noncomputable section

open Set Filter Topology

namespace Arithmetic.MilnorWood.Core

section SubalgebraAbsoluteValueCondition

variable {X Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] {n : ℕ}
  {U : SpaceMvPolynomialIsCoveringMapOnData X n} {π' : Y → X} {π : Y' → X} {s : Y' → Y}

private lemma pullInProof_17 (hs : Continuous s) (pullInProof_24 : ∀ w, π' (s w) = π w) {f : Y → ℂ}
    (hf : (U.pull π').OpensDifferentiableAtToMulData f) : (U.pull π).OpensDifferentiableAtToMulData (f ∘ s) := by
  intro O σ hσ
  have circleMapInProof_4 : (U.pull π').IsOpenDifferentiableOnCondition O (s ∘ σ) := by
    refine ⟨hσ.1, hs.comp_continuousOn hσ.2.1, fun ξ hξ => ?_⟩
    obtain ⟨h₁, h₂⟩ := hσ.2.2 ξ hξ
    refine ⟨?_, ?_⟩
    · show π' (s (σ ξ)) ∈ U.Ω
      rw [pullInProof_24]
      exact h₁
    · show U.p (π' (s (σ ξ))) = ξ
      rw [pullInProof_24]
      exact h₂
  exact hf O (s ∘ σ) circleMapInProof_4

private lemma pullMembership_8 (hs : Continuous s) (pullInProof_24 : ∀ w, π' (s w) = π w) {c : ℕ} {f : Y → ℂ}
    (hf : f ∈ (U.pull π').isBoundedAtImInftyGtModularForm ((c : ℝ) • (U.pull π').α)) :
    f ∘ s ∈ (U.pull π).isBoundedAtImInftyGtModularForm ((c : ℝ) • (U.pull π).α) := by
  obtain ⟨t2SpaceInProof_4, hzeroImpl, C, hC⟩ := hf
  refine ⟨pullInProof_17 hs pullInProof_24 t2SpaceInProof_4, fun w hw => hzeroImpl _ ?_, C, fun w hw => ?_⟩
  · show π' (s w) ∉ U.Ω
    rw [pullInProof_24]
    exact hw
  · have hα : (U.pull π).α w = (U.pull π').α (s w) := by
      show Real.log (1 + Hyperbolic.detIdentity (U.p (π w))) = Real.log (1 + Hyperbolic.detIdentity (U.p (π' (s w))))
      rw [pullInProof_24]
    have hb := hC (s w) (show π' (s w) ∈ U.Ω by rw [pullInProof_24]; exact hw)
    show ‖f (s w)‖ ^ 2 ≤ C * Real.exp ((c : ℝ) * (U.pull π).α w)
    rw [hα]
    exact hb

private lemma pullInProof_18 (hs : Continuous s) (pullInProof_24 : ∀ w, π' (s w) = π w) {f : Y → ℂ}
    {y : Y'} {μ : ℕ} (hf : (U.pull π').IsLocalRingMaximalIdealCondition f (s y) μ) : (U.pull π).IsLocalRingMaximalIdealCondition (f ∘ s) y μ := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, ?_⟩
  have ht : Tendsto s (𝓝[(U.pull π).Ω] y) (𝓝[(U.pull π').Ω] (s y)) :=
    hs.continuousWithinAt.tendsto_nhdsWithin fun w hw => show π' (s w) ∈ U.Ω by rw [pullInProof_24]; exact hw
  have hp : ∀ w, (U.pull π).p w = (U.pull π').p (s w) := fun w => by
    show U.p (π w) = U.p (π' (s w))
    rw [pullInProof_24]
  filter_upwards [ht.eventually hC] with w hw
  rw [Function.comp_apply, hp, hp]
  exact hw

end SubalgebraAbsoluteValueCondition

private lemma mvPolynomialIff_31 {n : ℕ} {S : Set (Fin n → ℂ)} {Q : MvPolynomial (Fin n) ℂ} :
    Q ∈ MvPolynomial.vanishingIdeal ℂ S ↔ ∀ ξ ∈ S, MvPolynomial.eval ξ Q = 0 :=
  Iff.rfl

theorem hnormPull : OrderOneCentersIsolatedCondition := by
  intro hl hvImpl valuationCondition_94 hnorm hunc n c μ X _ A U z hU hno hsep hz
  by_contra hfin
  obtain ⟨S, hS⟩ : ∃ S : ℕ → Set (Fin n → ℂ), ∀ j,
      S j = (U.pull (A.proj j)).p '' (U.pull (A.proj j)).algebraMapIdentity c (Quotient.mk'' z) μ := ⟨_, fun _ => rfl⟩
  have hx : ∀ j, (Quotient.mk'' z : A.GenElimCondition j) ∈ (U.pull (A.proj j)).Ω := fun _ => hz
  have hPullIdentity : ∀ j, (U.pull (A.proj j)).MvPolynomialEvalCondition := fun j =>
    (hl.cover n X (A.GenElimCondition j) U (A.proj j) _ hU ((hvImpl X A j).2.1 n U)).1
  have hmodImpl : ∀ j f, f ∈ (U.pull (A.proj j)).isBoundedAtImInftyGtModularForm ((c : ℝ) • (U.pull (A.proj j)).α) →
      (U.pull (A.proj j)).MvPolynomialEvalCondition_3 f := by
    intro j f hf
    have transcendentalAlgebraMap_9 := (hl.detIdentityZeroLeOne n _ _ (hPullIdentity j)).2.2.2.2.2.2.1
    have primeFactorsInProof_6 : (U.pull (A.proj j)).ContinuousOnClosedBallCondition ((c : ℝ) • (U.pull (A.proj j)).α) :=
      Submodule.smul_mem _ _ (Submodule.subset_span transcendentalAlgebraMap_9)
    exact ((hl.sliceInProof n _ _ (hPullIdentity j)).2 _ primeFactorsInProof_6).2.2.1 f (Or.inr hf)
  have hSBound_10 : ∀ j, ∀ ξ ∈ S j, MvPolynomial.eval ξ U.Δ ≠ 0 := by
    intro j ξ hξ
    rw [hS] at hξ
    obtain ⟨w, hw, rfl⟩ := hξ
    exact (hPullIdentity j).2.1 w hw.1
  have hmono : ∀ i j, i ≤ j → S j ⊆ S i := by
    intro i j hij
    rw [hS i, hS j]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hcomm, hcov, -⟩ := (hvImpl X A j).2.2.2.2.2 i hij
    have pullInProof_24 : ∀ w, A.proj i (A.polynomialIdentity_2 hij w) = A.proj j w := fun w => congrFun hcomm w
    refine ⟨A.polynomialIdentity_2 hij w, ⟨?_, fun f hf hvan => hw.2 (f ∘ A.polynomialIdentity_2 hij)
      (pullMembership_8 hcov.continuous pullInProof_24 hf)
      (pullInProof_18 (y := Quotient.mk'' z) hcov.continuous pullInProof_24 hvan)⟩, ?_⟩
    · show A.proj i (A.polynomialIdentity_2 hij w) ∈ U.Ω
      rw [pullInProof_24]
      exact hw.1
    · show U.p (A.proj i (A.polynomialIdentity_2 hij w)) = U.p (A.proj j w)
      rw [pullInProof_24]
  have hclosed : ∀ j ξ, MvPolynomial.eval ξ U.Δ ≠ 0 →
      (∀ Q ∈ MvPolynomial.vanishingIdeal ℂ (S j), MvPolynomial.eval ξ Q = 0) → ξ ∈ S j := by
    intro j ξ hΔ hQ
    obtain ⟨-, r, g, hg, hbase⟩ :=
      valuationCondition_94 n c μ (A.GenElimCondition j) (U.pull (A.proj j)) (hPullIdentity j) (hsep j) _ (hx j)
    obtain ⟨I, hI, -⟩ := hnorm n r (A.GenElimCondition j) (U.pull (A.proj j)) g (hPullIdentity j) fun i => hmodImpl j _ (hg i).1
    have hMvPolynomialIdentity_18 : S j = {ξ | MvPolynomial.eval ξ U.Δ ≠ 0 ∧ ∀ Q ∈ I, MvPolynomial.eval ξ Q = 0} := by
      rw [hS j, hbase]
      exact hI
    rw [hMvPolynomialIdentity_18]
    refine ⟨hΔ, fun Q hMvPolynomialIdentity_15 => hQ Q (mvPolynomialIff_31.2 fun finiteIndexInProof hAevalIffEval => ?_)⟩
    rw [hMvPolynomialIdentity_18] at hAevalIffEval
    exact hAevalIffEval.2 Q hMvPolynomialIdentity_15
  obtain ⟨j₀, hMulLeAdd⟩ := (monotone_stabilizes_iff_noetherian (R := MvPolynomial (Fin n) ℂ)).mpr inferInstance
    ⟨fun j => MvPolynomial.vanishingIdeal ℂ (S j), fun i j hij => MvPolynomial.vanishingIdeal_anti_mono (hmono i j hij)⟩
  have hstab : ∀ j, j₀ ≤ j →
      MvPolynomial.vanishingIdeal ℂ (S j₀) = MvPolynomial.vanishingIdeal ℂ (S j) := hMulLeAdd
  have hinf : (S j₀).Infinite := by
    intro hFinrankEqNatDegree
    refine hfin ⟨j₀, (hFinrankEqNatDegree.biUnion fun ξ _ => (hPullIdentity j₀).2.2.2 ξ).subset fun w hw => ?_⟩
    refine mem_biUnion (x := (U.pull (A.proj j₀)).p w) ?_ ⟨hw.1, rfl⟩
    rw [hS]
    exact ⟨w, hw, rfl⟩
  have hLogEqBy_8 : {ξ : Fin n → ℂ | MvPolynomial.eval ξ U.Δ ≠ 0 ∧
      ∀ Q ∈ MvPolynomial.vanishingIdeal ℂ (S j₀), MvPolynomial.eval ξ Q = 0}.Infinite :=
    hinf.mono fun ξ hξ => ⟨hSBound_10 j₀ ξ hξ, fun Q hQ => mvPolynomialIff_31.1 hQ ξ hξ⟩
  obtain ⟨j, hmainImpl, hjj⟩ := ((hunc n ((μ + n - 1).choose n) X A U
    (MvPolynomial.vanishingIdeal ℂ (S j₀)) hU hno hLogEqBy_8).and (eventually_ge_atTop j₀)).exists
  obtain ⟨hcountImpl, r, g, hg, hbase⟩ :=
    valuationCondition_94 n c μ (A.GenElimCondition j) (U.pull (A.proj j)) (hPullIdentity j) (hsep j) _ (hx j)
  obtain ⟨ξ, hΔ, hQ, hnone⟩ := hmainImpl r g (fun i => hmodImpl j _ (hg i).1) fun ξ => by
    have hsetImpl : {w ∈ (U.pull (A.proj j)).detLogIff ξ | ∀ i, g i w = 0} =
        (U.pull (A.proj j)).algebraMapIdentity c (Quotient.mk'' z) μ ∩ (U.pull (A.proj j)).detLogIff ξ := by
      rw [hbase]
      ext w
      exact ⟨fun ⟨⟨h₁, h₂⟩, h₃⟩ => ⟨⟨h₁, h₃⟩, h₁, h₂⟩, fun ⟨⟨h₁, h₃⟩, _, h₂⟩ => ⟨⟨h₁, h₂⟩, h₃⟩⟩
    rw [hsetImpl]
    exact hcountImpl ξ
  have hξ : ξ ∈ S j := hclosed j ξ hΔ (by rw [← hstab j hjj]; exact hQ)
  rw [hS, hbase] at hξ
  obtain ⟨w, hw, rfl⟩ := hξ
  obtain ⟨i, hi⟩ := hnone w ⟨hw.1, rfl⟩
  exact hi (hw.2 i)

end Arithmetic.MilnorWood.Core
