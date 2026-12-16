import P.SiegelModularVarieties.BoundedRealizations.Hscalar

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace PureShimura.MonodromyFramework
open SiegelModularVarieties.SequenceOfBlowupsCondition OptimalSubvarieties.UniformizingMaps

private lemma isEmptyElimSubsingletonEq {d : Type} [IsEmpty d] {D : Set ℂ} (hD : IsPreconnected D)
    {ξ : ℂ → d → ℂ} {φ : ℂ → ℂ} (hφ : ContinuousOn φ D) (h : PolynomialMvPolynomialCondition_2 D ξ φ) {w w' : ℂ}
    (hw : w ∈ D) (hw' : w' ∈ D) : φ w = φ w' := by
  obtain ⟨P, hP, logHeightLeFinrank⟩ := h
  let e : d → ℂ := isEmptyElim
  have hξ : ∀ v, ξ v = e := fun v => Subsingleton.elim _ _
  have hinj : Function.Injective (MvPolynomial.eval e : MvPolynomial d ℂ →+* ℂ) := by
    intro x y hxy
    rw [MvPolynomial.eq_C_of_isEmpty x, MvPolynomial.eq_C_of_isEmpty y] at hxy ⊢
    simpa using hxy
  have hq : P.map (MvPolynomial.eval e) ≠ 0 := by
    intro hq
    apply hP
    apply Polynomial.map_injective _ hinj
    simpa using hq
  have hmaps : Set.MapsTo φ D ((P.map (MvPolynomial.eval e)).roots.toFinset : Set ℂ) := by
    intro v hvImpl
    have := logHeightLeFinrank v hvImpl
    rw [subInProof_4, hξ v] at this
    simpa [Polynomial.mem_roots hq] using this
  exact hD.constant_of_mapsTo (Set.Finite.isDiscrete (Finset.finite_toSet _)) hφ hmaps hw hw'

theorem existsBallAnalyticOnNhdMetric : SubmoduleMatrixSubmoduleCondition := by
  intro n1 coreInProof_15 coreInProof_18 elimCondition g m _ U α C hα hnc
  classical
  obtain ⟨r, hr, hRootsEqMultiset⟩ := hα.exists_ball_analyticOnNhd
  obtain ⟨ε, hε, hSqrtEqBy_6⟩ := Metric.mem_nhds_iff.1
    (hα.continuousAt.preimage_mem_nhds (C.isOpen.mem_nhds C.mem))
  set ρ := min r ε
  have hρ : 0 < ρ := lt_min hr hε
  set D : Set ℂ := ball 0 ρ
  have generatorInProof_11 : AnalyticOnNhd ℂ α D := hRootsEqMultiset.mono (ball_subset_ball (min_le_left _ _))
  have hWD : Set.MapsTo α D C.W := fun u hu => hSqrtEqBy_6 (ball_subset_ball (min_le_right _ _) hu)
  have hIsOpenEqIsOpenBall : IsOpen D := isOpen_ball
  have hIsPreconnectedEqConvexBall : IsPreconnected D := (convex_ball 0 ρ).isPreconnected
  have hMvPolynomialEqBy_9 : (0 : ℂ) ∈ D := mem_ball_self hρ
  have hDne : D.Nonempty := ⟨0, hMvPolynomialEqBy_9⟩
  have hxW : ∀ j, AnalyticOnNhd ℂ (fun v => U.x v j) C.W := fun j =>
    (analyticOnNhd_pi_iff.1 (U.analyticAtGtPolynomial.mono C.sub)) j
  have updateComm : ∀ p, AnalyticOnNhd ℂ (fun u => α u p) D := fun p => analyticOnNhd_pi_iff.1 generatorInProof_11 p
  have hIdealIdentity_14 : ∀ j, AnalyticOnNhd ℂ (fun u => U.x (α u) j) D := fun j => (hxW j).comp generatorInProof_11 hWD
  let F : ℂ → matrixInProof_34 g ⊕ matrixInProof_34 g → ℂ := fun u => Sum.elim (α u) (fun p => U.x (α u) (C.f p))
  have hF : ∀ i, AnalyticOnNhd ℂ (fun u => F u i) D := by
    rintro (p | p)
    · exact updateComm p
    · exact hIdealIdentity_14 (C.f p)
  let SubringMvPolynomialCondition : ℂ → nonUnitalSubalgebra g × nonUnitalSubalgebra g → ℂ := fun u e => C.G (α u) e.1 e.2
  have hGf : ∀ e, AnalyticOnNhd ℂ (fun u => SubringMvPolynomialCondition u e) D := by
    intro e u hu
    have hW := hWD hu
    have hμ : AnalyticAt ℂ (fun u => (C.μ (α u))⁻¹) u :=
      ((C.analyticOnNhdInProof_7 _ hW).comp (generatorInProof_11 u hu)).inv (C.ne _ hW).1
    have hG : AnalyticAt ℂ (fun u => C.subgroupInProof_15 (α u) e.1 e.2) u :=
      (C.subgroupInProof_30 e.1 e.2 _ (C.sub hW)).comp (generatorInProof_11 u hu)
    have hfunImpl : (fun u => SubringMvPolynomialCondition u e) = fun u => (C.μ (α u))⁻¹ * C.subgroupInProof_15 (α u) e.1 e.2 := by
      funext u
      simp [SubringMvPolynomialCondition, submonoidMatrix.G]
    rw [hfunImpl]
    exact hμ.mul hG
  obtain ⟨s, hsind, hAlgebraMapIdentity_45⟩ := (elimCondition ℂ (matrixInProof_34 g ⊕ matrixInProof_34 g) D F).1 hDne
  have hFs : AnalyticOnNhd ℂ (fun u (i : s) => F u i.1) D :=
    analyticOnNhd_pi_iff.2 fun i => hF i.1
  have hNeInProof : Nonempty s := by
    rcases s.eq_empty_or_nonempty with h | h
    · exfalso
      subst h
      apply hnc
      filter_upwards [hIsOpenEqIsOpenBall.mem_nhds hMvPolynomialEqBy_9] with u hu
      funext p
      exact isEmptyElimSubsingletonEq hIsPreconnectedEqConvexBall (updateComm p).continuousOn (hAlgebraMapIdentity_45 (.inl p)) hu hMvPolynomialEqBy_9
    · exact h.to_subtype
  obtain ⟨t, hAlgebraicIndependentIdentity_4, hIsAlgebraicEqBy_3⟩ := (elimCondition ℂ (nonUnitalSubalgebra g × nonUnitalSubalgebra g) D SubringMvPolynomialCondition).2 s (fun u (i : s) => F u i.1) hsind
  refine ⟨s, t, ρ, fun u => Sum.elim (fun i : s => F u i.1) (fun i : t => SubringMvPolynomialCondition u i.1),
    ⟨hρ, generatorInProof_11, hWD, ?_, hAlgebraicIndependentIdentity_4, hNeInProof, fun p => hAlgebraMapIdentity_45 (.inl p), ?_, fun i j => hIsAlgebraicEqBy_3 (i, j)⟩,
    (n1 s).2 D _ hIsPreconnectedEqConvexBall hFs hsind 0 hMvPolynomialEqBy_9⟩
  · refine analyticOnNhd_pi_iff.2 ?_
    rintro (i | i)
    · exact hF i.1
    · exact hGf i.1
  · intro j
    obtain ⟨R, ⟨v0, ⟨u0, hu0, rfl⟩, hR0Impl⟩, hR⟩ :=
      coreInProof_15 (matrixInProof_34 g) C.W (α '' D) (fun v p => U.x v (C.f p)) (fun v => U.x v j) C.isOpen
        (analyticOnNhd_pi_iff.2 fun p => hxW (C.f p)) C.chartImpl (hxW j).continuousOn (C.coeffNeEval j)
        (Set.image_subset_iff.2 hWD) (hDne.image α)
    exact coreInProof_18 ℂ s (matrixInProof_34 g) D (fun u (i : s) => F u i.1) (fun u p => U.x (α u) (C.f p))
      (fun u => U.x (α u) j) R hIsOpenEqIsOpenBall hIsPreconnectedEqConvexBall (fun i => hF i.1)
      (fun k => ⟨hF (.inr k), hAlgebraMapIdentity_45 (.inr k)⟩) ⟨u0, hu0, hR0Impl⟩
      (fun u hu => hR (α u) ⟨u, hu, rfl⟩)

end PureShimura.MonodromyFramework
