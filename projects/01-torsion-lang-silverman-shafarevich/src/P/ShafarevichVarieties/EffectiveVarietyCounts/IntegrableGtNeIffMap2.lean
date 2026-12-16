import P.ShafarevichVarieties.EffectiveVarietyCounts.GaugeEffectiveData
import P.ShafarevichVarieties.EffectiveVarietyCounts.RatFuncMonomial
set_option autoImplicit false

noncomputable section
namespace ProjectiveVarieties.C
open MvPolynomial SmoothHypersurfaces ProjectiveVarieties.E ProjectiveVarieties.B Set

theorem integrableGtNeIffMap : ConductorGenConditionEffectiveData → GenElimCondition_2 := by
  intro o N n d k R J _ _ _ _ _ _ G x y D evalEqZero_3 integrableGt _ M e s σ he h l
  obtain ⟨l₀, x0⟩ := Function.ne_iff.1 integrableGt.1.1
  have mvPolynomialInProof_10 : ∀ (f : AddSubmonoidSubmoduleCarrier N k) m, homogeneousComponent m f ∈ inrBound (gen G) ↔ aeval x (homogeneousComponent m f) = 0 := fun f m => integrableGt.1.2 _ m (homogeneousComponent_isHomogeneous m f)
  have z : ∀ f : AddSubmonoidSubmoduleCarrier N k, aeval (fun i => algebraMap R (RatFunc R) (x i) * RatFunc.X) f = 0 ↔ f ∈ inrBound (gen G) := fun f => (MvPolynomialIdealCondition.aevalIff f).trans
    ⟨fun q => (congrArg (· ∈ inrBound (gen G)) (sum_homogeneousComponent f)).mp (sum_mem fun m _ => (mvPolynomialInProof_10 f m).2 (q m)),
      fun q m => (mvPolynomialInProof_10 f m).1 (((o.gen N k J G).2.1 (fun _ => d) evalEqZero_3.1).2.1 f q m)⟩
  have c := o.conductor N n d 0 0 k J G evalEqZero_3.1 M (RatFunc R) (fun i => algebraMap R (RatFunc R) (x i) * RatFunc.X) (algebraMap R (RatFunc R) σ * RatFunc.X ^ s)
    (MvPolynomialIdealCondition.top integrableGt.2 x0 RatFunc.X_ne_zero RatFunc.adjoin_X) z (MvPolynomialIdealCondition.int x0 h)
  refine MvPolynomialIdealCondition.transitionMapImpl (H := elimInProof_7 (N - (n + 1)) G) (he l) (Sum.forall.2 ⟨fun a => ?_, fun a => c a.1 a.2⟩)
  rw [(z (elimInProof_7 (N - (n + 1)) G (Sum.inl a))).2 ((o.sat N k _).1 (Ideal.subset_span ⟨a, rfl⟩)), zero_mul]
  exact zero_mem _
end ProjectiveVarieties.C
