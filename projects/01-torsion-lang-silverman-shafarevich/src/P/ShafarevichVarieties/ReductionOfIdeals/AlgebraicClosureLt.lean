import P.ShafarevichVarieties.ReductionOfIdeals.ComponentsSummandData

set_option autoImplicit false
noncomputable section
open MvPolynomial SmoothHypersurfaces

namespace ProjectiveVarieties.D
attribute [local irreducible] elimInr_3 aevalInProof elimInrMonomial colLeSpan

theorem algebraicClosureLt : SmoothHypersurfacesBGtSummandData → CharZeroIdealCondition_6 → CharZeroIntermediateFieldCondition_27 → CharZeroIsAlgClosureCondition_5 → ∀ a b, 0 < a → CharZeroMvPolynomialCondition_13 a b → SummandCompactnessTheory.CharZeroIntermediateFieldCondition_2 a b := by
  classical
  intro o up valuationLtOne_3 mapDomainEqDegree a b a0 finsuppAntidiagIffDegree N n d K _ _ T fg
  obtain ⟨D, up⟩ := up N d
  choose c hc using fun s => valuationLtOne_3 a b a0 finsuppAntidiagIffDegree s N n D K T fg
  have cl : ∀ s (z : LieSubmoduleSubmoduleCondition_2 s N (AlgebraicClosure K)), ∃ c' : Finset (LieSubmoduleSubmoduleCondition_2 s N K), ∀ F, ValuationSubringAevalCondition_4 n D a b T F → ∀ h : GL (Fin N) (AlgebraicClosure K),
      aevalInProof h.val (map (algebraMap K _) F) = z → ∃ (u : Kˣ) (γ : GL (Fin N) K), C (u : K) * aevalInProof γ.val F ∈ c' := fun s z => by
    by_cases ex : ∃ F, ValuationSubringAevalCondition_4 n D a b T F ∧ ∃ h : GL (Fin N) (AlgebraicClosure K), aevalInProof h.val (map (algebraMap K _) F) = z
    · obtain ⟨F₀, f₀, h₀, e₀⟩ := ex
      refine (mapDomainEqDegree s N n D a b K (AlgebraicClosure K) T F₀ a0 (o.smoothHypersurfaces_7 K fg) f₀).imp fun c' q F f h e => q F f ⟨h₀ * h⁻¹, ?_⟩
      rw [Units.val_mul, ← (o.aevalInProof s N _ _).2.1, e₀, ← e, (o.aevalInProof s N _ _).2.1, ← Units.val_mul, mul_inv_cancel, Units.val_one, (o.aevalInProof s N _ _).1]
    · exact ⟨∅, fun F f h e => (ex ⟨F, f, h, e⟩).elim⟩
  choose c' hc' using cl
  refine ⟨insert ⊥ ((Finset.range (finsuppAntidiagUniv N D).card).biUnion fun s => (c s).biUnion fun z => (c' s z).image (colLeSpan D)), fun I h ln smImpl => ?_⟩
  obtain ⟨h', grImpl⟩ := up n a b K I h
  rcases o.stabInProof_4 N n D a b K I a0 h' ln with rfl | ⟨s, hs, F, aMemIntermediateField, rfl⟩
  · exact ⟨1, Finset.mem_insert.2 (.inl (o.move N K ⊥ 1).1)⟩
  have e : ∀ (u : Kˣ) (g : GL (Fin N) K), colLeSpan D (C (u : K) * aevalInProof g.val F) = move g (colLeSpan D F) := fun u g =>
    (((o.globalInProof s N n D a b K _).1 (((o.globalInProof s N n D a b K F).1 aMemIntermediateField).1 g).1).2.1 u).2.trans (((o.globalInProof s N n D a b K F).1 aMemIntermediateField).1 g).2
  have f : ValuationSubringAevalCondition_4 n D a b T F := ⟨aMemIntermediateField, fun O hO => by
    obtain ⟨g, m⟩ := grImpl O (smImpl O hO)
    have ge := (((o.globalInProof s N n D a b K F).1 aMemIntermediateField).1 g).1
    obtain ⟨u, p⟩ := ((o.globalInProof_2 s N n D a b K O _ ge.valueEqZero_17).1 ge.ne).1
    exact ⟨u, g, p, by rwa [e]⟩⟩
  obtain ⟨k, m⟩ := hc s F f
  obtain ⟨u, γ, w⟩ := hc' s _ F f k rfl
  exact ⟨γ, Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨s, Finset.mem_range.2 hs, Finset.mem_biUnion.2 ⟨_, m, Finset.mem_image.2 ⟨_, w, e u γ⟩⟩⟩)⟩

end ProjectiveVarieties.D
