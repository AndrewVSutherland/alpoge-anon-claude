import P.ShafarevichVarieties.EffectiveVarietyCounts.GaugeEffectiveData
import P.ShafarevichVarieties.EffectiveVarietyCounts.Forms
import P.ShafarevichVarieties.EffectiveVarietyCounts.RatFuncMonomial
import P.ShafarevichVarieties.EffectiveVarietyCounts.ValuationBoundNeTopMap
set_option autoImplicit false

noncomputable section
namespace ProjectiveVarieties.C
open MvPolynomial SmoothHypersurfaces ProjectiveVarieties.E ProjectiveVarieties.B Set

theorem integrableGtNeIffMap_2 : ConductorGenConditionEffectiveData → ProjectiveVarietiesCondition_2 → GeneralTypeCondition := by
  intro o ga N n d k R J _ _ _ _ _ _ G x y D evalEqZero_3 integrableGt isHomogeneousIdentity m e m0 ⟨h, hh, x₀, u, w, p, t, r⟩
  obtain ⟨ρ, r₁, r₂, r₃⟩ := ga N n d k R J G x y D evalEqZero_3 integrableGt isHomogeneousIdentity
  obtain ⟨l₀, x0⟩ := Function.ne_iff.1 integrableGt.1.1
  have mvPolynomialInProof_10 : ∀ (f : AddSubmonoidSubmoduleCarrier N k) m, homogeneousComponent m f ∈ inrBound (gen G) ↔ aeval x (homogeneousComponent m f) = 0 := fun f m => integrableGt.1.2 _ m (homogeneousComponent_isHomogeneous m f)
  have z : ∀ f : AddSubmonoidSubmoduleCarrier N k, aeval (fun i => algebraMap R (RatFunc R) (x i) * RatFunc.X) f = 0 ↔ f ∈ inrBound (gen G) := fun f => (MvPolynomialIdealCondition.aevalIff f).trans
    ⟨fun q => (congrArg (· ∈ inrBound (gen G)) (sum_homogeneousComponent f)).mp (sum_mem fun m _ => (mvPolynomialInProof_10 f m).2 (q m)),
      fun q m => (mvPolynomialInProof_10 f m).1 (((o.gen N k J G).2.1 (fun _ => d) evalEqZero_3.1).2.1 f q m)⟩
  have on : subringInProof_3 (gen G) (algebraMap k R) x := (o.effectiveInProof N d k R J G x evalEqZero_3.1 integrableGt).1.1
  have va : ∀ f ∈ inrBound (gen G), aeval x f = 0 := (((o.sat N k _).2.2.2.1 R _ x).1.2 on).2
  obtain ⟨ι, κ, s, -, n0⟩ := evalEqZero_3.2.1 R _ x on
  rw [eval₂_mul] at n0
  have ex : ∀ i, ∃ g, ∀ v, aeval x (h i v) = g * (x v.1 ^ (e + m * (n + 1)) * ρ v.2 ^ m) := fun i =>
    idealMvPowerSeries_3.formsImpl (M := fun a => aeval x (adjugateEqPerm G a κ)) (H := fun v => aeval x (h i v)) (fun a b => r₁ a b κ) r₂ (u := (l₀, ι)) x0 (right_ne_zero_of_mul n0) fun v => by
      have := va _ ((AddValuationCondition.valuationBound_4 o evalEqZero_3.2.1 _).2 ((hh i v).2 (l₀, ι) κ))
      simp only [linearIndependentIdentity, map_sub, map_mul, map_pow, aeval_X] at this
      exact this
  choose g hg using ex
  obtain ⟨a, b⟩ := idealMvPowerSeries_3.totalDegreeEqAeval (h := fun i => h i u) (fun i => (hh i u).1) (fun i => hg i u)
    (idealMvPowerSeries_3.sMemEval o.toCramerGeneratesSolutionsGlobalData evalEqZero_3.2.1 (MvPolynomialIdealCondition.top integrableGt.2 x0 RatFunc.X_ne_zero RatFunc.adjoin_X) z p t (h := fun i => h i u) r)
  refine idealMvPowerSeries_3.generalTypeAdjoin o.factorialBound isHomogeneousIdentity m0 (fun i => (r₃ m (g i)).2 fun O l c pMemIdeal n1 q => ?_) a b
  rw [idealMvPowerSeries_3.existsMvPolynomialAeval_2 n1 e, ← hg i (l, c)]
  exact idealMvPowerSeries_3.zModIff (hh i (l, c)).1 pMemIdeal q
end ProjectiveVarieties.C
