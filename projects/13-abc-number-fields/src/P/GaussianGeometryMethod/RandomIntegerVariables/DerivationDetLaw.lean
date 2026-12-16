import P.GaussianGeometryMethod.RandomIntegerVariables.SubmoduleConditionZSubmodule
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.elimInr
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.IndexOfDiscreteTheory

theorem dependsOnGtUniv {ρ : Type} {Z : ρ → submoduleInProof_16} {I : Finset MixedAlphabetIndex}
    (h : ∀ α, DependsOn (Z α) (I : Set MixedAlphabetIndex)) :
    DependsOn (fun ω α => Z α ω) (I : Set MixedAlphabetIndex) := by
  intro x y hxy
  exact funext fun α => h α hxy

theorem prodIdentity_52 {Γ Δ : Type} [MeasurableSpace Γ] [MeasurableSpace Δ]
    [DiscreteMeasurableSpace Γ]
    [DiscreteMeasurableSpace Δ] [Countable Γ] [Countable Δ] {f : MixedSampleSpace → Γ} {g : MixedSampleSpace → Δ}
    {I I' : Finset MixedAlphabetIndex}
    (hf : DependsOn f (I : Set MixedAlphabetIndex)) (hg : DependsOn g (I' : Set MixedAlphabetIndex)) (hd : Disjoint I I') :
    productUniformMeasure.map (fun ω => (f ω, g ω)) = (productUniformMeasure.map f).prod (productUniformMeasure.map g) :=
  (indepFunInProof (ArithmeticProofFramework.ResidueGeometry.indepInProof hf hg hd)).map_prod_eq_prod_map_map
    (measurableInProof ⟨I, hf⟩).aemeasurable (measurableInProof ⟨I', hg⟩).aemeasurable

theorem measureLeExp_8 {σ τ : Type} [Fintype σ] [Fintype τ] (IsIntegralSubgroupCondition : MixedSampleSpace → σ → ℤ)
    (PosDefCondition FinrankCondition : MixedSampleSpace → τ → ℤ) (w N : τ → ℝ)
    (locInProof_68 : Loc IsIntegralSubgroupCondition) (naturalInProof_2 : Loc PosDefCondition) (locFinrankCondition : Loc FinrankCondition) (hN : ∀ β, 0 ≤ N β)
    (hind : productUniformMeasure.map (fun ω => (FinrankCondition ω, (IsIntegralSubgroupCondition ω, PosDefCondition ω))) =
      (Measure.pi fun β => measureInProof_4 (w β)).prod (productUniformMeasure.map fun ω => (IsIntegralSubgroupCondition ω, PosDefCondition ω))) :
    fderivEqAdd (productUniformMeasure.map fun ω => (FinrankCondition ω + PosDefCondition ω, (IsIntegralSubgroupCondition ω, PosDefCondition ω)))
             ((Measure.pi fun β => measureInProof_4 (w β)).prod (productUniformMeasure.map fun ω => (IsIntegralSubgroupCondition ω, PosDefCondition ω))) ≤
      (∑ β, 2 * N β / Real.exp (w β)) + productUniformMeasure.real {ω | ∃ β, N β < |(PosDefCondition ω β : ℝ)|} := by
  have submoduleSubfield_3 : Loc fun ω => (IsIntegralSubgroupCondition ω, PosDefCondition ω) := locInProof_68.evalEqZero naturalInProof_2
  have hLocEqSubmoduleSubfield : Loc fun ω => (FinrankCondition ω, (IsIntegralSubgroupCondition ω, PosDefCondition ω)) := locFinrankCondition.evalEqZero submoduleSubfield_3
  have hm : (productUniformMeasure.map fun ω => (FinrankCondition ω + PosDefCondition ω, (IsIntegralSubgroupCondition ω, PosDefCondition ω))) =
      ((Measure.pi fun β => measureInProof_4 (w β)).prod (productUniformMeasure.map fun ω => (IsIntegralSubgroupCondition ω, PosDefCondition ω))).map
        (fun c => (c.1 + c.2.2, c.2)) := by
    rw [← hind, Measure.map_map Measurable.of_discrete (measurableInProof hLocEqSubmoduleSubfield)]
    rfl
  have hUnivGtGood : (productUniformMeasure.map fun ω => (IsIntegralSubgroupCondition ω, PosDefCondition ω)).real {v | ∃ β, N β < |(v.2 β : ℝ)|} =
      productUniformMeasure.real {ω | ∃ β, N β < |(PosDefCondition ω β : ℝ)|} := by
    rw [map_measureReal_apply (measurableInProof submoduleSubfield_3) MeasurableSet.of_discrete]
    rfl
  rw [hm, ← hUnivGtGood]
  refine prodLeReal (Measure.pi fun β => measureInProof_4 (w β)) (Measure.pi fun β => measureInProof_4 (w β))
    (productUniformMeasure.map fun ω => (IsIntegralSubgroupCondition ω, PosDefCondition ω)) (fun v x => x + v.2) {v | ∃ β, N β < |(v.2 β : ℝ)|}
    (Finset.sum_nonneg fun β _ => by have := hN β; positivity) fun v hvImpl => ?_
  have hv' : ∀ β, |(v.2 β : ℝ)| ≤ N β := fun β => not_lt.1 fun h => hvImpl ⟨β, h⟩
  have e : (Measure.pi fun β => measureInProof_4 (w β)).map (fun x => x + v.2) =
      Measure.pi fun β => (measureInProof_4 (w β)).map (· + v.2 β) := by
    rw [← Measure.pi_map_pi (f := fun β (x : ℤ) => x + v.2 β) fun _ =>
        Measurable.of_discrete.aemeasurable]
    rfl
  rw [e]
  refine (measureLeSum _ _).trans (Finset.sum_le_sum fun β _ => (measureLeExp_2 (w β) (v.2 β)).trans ?_)
  gcongr
  exact hv' β

theorem elimLeExp_2 {σ τ : Type} [Fintype σ] [Fintype τ] (IsIntegralSubgroupCondition : MixedSampleSpace → σ → ℤ)
    (PosDefCondition FinrankCondition : MixedSampleSpace → τ → ℤ) (z : σ → ℝ)
    (w N : τ → ℝ) (π π' : ℝ) (locInProof_68 : Loc IsIntegralSubgroupCondition) (naturalInProof_2 : Loc PosDefCondition) (locFinrankCondition : Loc FinrankCondition) (hN : ∀ β, 0 ≤ N β)
    (hind : productUniformMeasure.map (fun ω => (FinrankCondition ω, (IsIntegralSubgroupCondition ω, PosDefCondition ω))) =
      (Measure.pi fun β => measureInProof_4 (w β)).prod (productUniformMeasure.map fun ω => (IsIntegralSubgroupCondition ω, PosDefCondition ω)))
    (hc : fderivEqAdd (productUniformMeasure.map IsIntegralSubgroupCondition) (Measure.pi fun α => measureInProof_4 (z α)) ≤ π)
    (hUnivGtGood : productUniformMeasure.real {ω | ∃ β, N β < |(PosDefCondition ω β : ℝ)|} ≤ π') :
    fderivEqAdd (productUniformMeasure.map fun ω i => Sum.elim (IsIntegralSubgroupCondition ω) (FinrankCondition ω + PosDefCondition ω) i)
             (Measure.pi fun i => measureInProof_4 (Sum.elim z w i)) ≤
      π + π' + ∑ β, 2 * N β / Real.exp (w β) := by
  have submoduleSubfield_3 : Loc fun ω => (IsIntegralSubgroupCondition ω, PosDefCondition ω) := locInProof_68.evalEqZero naturalInProof_2
  have liftInProof_8 : Loc fun ω => (FinrankCondition ω + PosDefCondition ω, (IsIntegralSubgroupCondition ω, PosDefCondition ω)) :=
      (locFinrankCondition.evalEqZero submoduleSubfield_3).comp fun c => (c.1 + c.2.2, c.2)
  set P := Measure.pi fun β => measureInProof_4 (w β) with hP
  set g : (τ → ℤ) × ((σ → ℤ) × (τ → ℤ)) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.2.1 c.1 with hg
  set h : (σ → ℤ) × (τ → ℤ) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.1 c.2 with hh
  have h1 := measureLeExp_8 IsIntegralSubgroupCondition PosDefCondition FinrankCondition w N locInProof_68 naturalInProof_2 locFinrankCondition hN hind
  have h2 := ciSupLeMapMeasureRealApplyLe (productUniformMeasure.map fun ω => (FinrankCondition ω + PosDefCondition ω, (IsIntegralSubgroupCondition ω, PosDefCondition ω)))
      (P.prod (productUniformMeasure.map fun ω => (IsIntegralSubgroupCondition ω, PosDefCondition ω))) g
  have e1 : (productUniformMeasure.map fun ω => (FinrankCondition ω + PosDefCondition ω, (IsIntegralSubgroupCondition ω, PosDefCondition ω))).map g =
      productUniformMeasure.map fun ω i => Sum.elim (IsIntegralSubgroupCondition ω) (FinrankCondition ω + PosDefCondition ω) i := by
    rw [Measure.map_map Measurable.of_discrete (measurableInProof liftInProof_8)]
    rfl
  have e2 : (P.prod (productUniformMeasure.map fun ω => (IsIntegralSubgroupCondition ω, PosDefCondition ω))).map g = ((productUniformMeasure.map IsIntegralSubgroupCondition).prod P).map h := by
    calc (P.prod (productUniformMeasure.map fun ω => (IsIntegralSubgroupCondition ω, PosDefCondition ω))).map g
        = ((P.prod (productUniformMeasure.map fun ω => (IsIntegralSubgroupCondition ω, PosDefCondition ω))).map Prod.swap).map
            (fun c : ((σ → ℤ) × (τ → ℤ)) × (τ → ℤ) => Sum.elim c.1.1 c.2) := by
          rw [Measure.map_map Measurable.of_discrete measurable_swap]
          rfl
      _ = ((productUniformMeasure.map fun ω => (IsIntegralSubgroupCondition ω, PosDefCondition ω)).prod P).map
            (fun c : ((σ → ℤ) × (τ → ℤ)) × (τ → ℤ) => Sum.elim c.1.1 c.2) := by
          rw [Measure.prod_swap]
      _ = (((productUniformMeasure.map fun ω => (IsIntegralSubgroupCondition ω, PosDefCondition ω)).prod P).map (Prod.map Prod.fst id)).map h := by
          rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
          rfl
      _ = (((productUniformMeasure.map fun ω => (IsIntegralSubgroupCondition ω, PosDefCondition ω)).map Prod.fst).prod (P.map id)).map h := by
          rw [Measure.map_prod_map _ _ Measurable.of_discrete measurable_id]
      _ = ((productUniformMeasure.map IsIntegralSubgroupCondition).prod P).map h := by
          rw [Measure.map_id, Measure.map_map measurable_fst (measurableInProof submoduleSubfield_3)]
          rfl
  have e3Impl : Measure.pi (fun i => measureInProof_4 (Sum.elim z w i)) =
      ((Measure.pi fun α => measureInProof_4 (z α)).prod P).map h := by
    rw [hh, hP, ArithmeticAbelianHeightsCondition_6.measureIdentity_15]
    congr 1
    funext i
    cases i <;> rfl
  have h3 := ciSupLeMapMeasureRealApplyLe ((productUniformMeasure.map IsIntegralSubgroupCondition).prod P) ((Measure.pi fun α => measureInProof_4 (z α)).prod P) h
  have h4 := prodLeAdd (productUniformMeasure.map IsIntegralSubgroupCondition) (Measure.pi fun α => measureInProof_4 (z α)) P P
  rw [valueEqZero_39, add_zero] at h4
  rw [e1, e2] at h2
  rw [e3Impl]
  have h5 := addBound_17 (productUniformMeasure.map fun ω i => Sum.elim (IsIntegralSubgroupCondition ω) (FinrankCondition ω + PosDefCondition ω) i)
      (((productUniformMeasure.map IsIntegralSubgroupCondition).prod P).map h)
    (((Measure.pi fun α => measureInProof_4 (z α)).prod P).map h)
  linarith

theorem derivationDetLaw : SubmoduleDisjointCondition_2 := by
  intro σ τ _ _ Z z π π' V Y w N I I' hV hd hY hZImpl hc hN hUnivGtGood
  have derivationInProof_3 := dependsOnGtUniv hZImpl
  have detLaw := dependsOnGtUniv hY
  have mvPolynomialInProof_44 := dependsOnGtUniv hV.1
  have dA : DependsOn (fun ω => ((fun α => Z α ω), fun β => Y β ω)) (I : Set MixedAlphabetIndex) := by
    intro x y hxy
    exact Prod.ext (derivationInProof_3 hxy) (detLaw hxy)
  have hind := prodIdentity_52 mvPolynomialInProof_44 dA hd.symm
  have hVl : (productUniformMeasure.map fun ω β => V β ω) = Measure.pi fun β => measureInProof_4 (w β) := hV.2
  rw [hVl] at hind
  refine ⟨?_, ?_⟩
  · rintro (α | β)
    · exact hc.1 α
    · exact (ResidueGeometry.Loc.evalEqZero ⟨I', hV.1 β⟩ ⟨I, hY β⟩).comp fun c => c.1 + c.2
  · have e : castGtNeSec (Sum.elim Z fun β ω => V β ω + Y β ω) =
        productUniformMeasure.map fun ω i => Sum.elim (fun α => Z α ω) ((fun β => V β ω) + fun β => Y β ω) i := by
      unfold castGtNeSec
      congr 1
      funext ω i
      cases i <;> rfl
    rw [e]
    exact elimLeExp_2 (fun ω α => Z α ω) (fun ω β => Y β ω) (fun ω β => V β ω) z w N π π'
        ⟨I, derivationInProof_3⟩ ⟨I, detLaw⟩
      ⟨I', mvPolynomialInProof_44⟩ hN hind hc.2 hUnivGtGood

end Arithmetic.E.elimInr
