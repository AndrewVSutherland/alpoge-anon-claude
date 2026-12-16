import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.MonodromyEvalConditionGenerationData
import P.ShafarevichVarieties.HermiteMinkowskiFiniteness.Fin
set_option autoImplicit false

namespace SmoothHypersurfaces
open MvPolynomial
theorem finInjMap : MvPolynomialIsHomogeneousCondition_3 → CosSinDistCondition → MvPolynomialIsHomogeneousCondition_49 := fun constantCoeffEqAdd sh n d L _ F d3 ho smImpl => NotMemHyperfilterFiniteSetOfIsRootTheory.fin fun Γ i j h inj => by
  obtain ⟨Ω, _, π, O, c, o⟩ := NotMemHyperfilterFiniteSetOfIsRootTheory.valuationEqOne_2 inj
  have a : subst Γ.val (map (Pi.constRingHom ℕ L) F) = map (Pi.constRingHom ℕ L) F := MvPolynomial.ext _ _ fun α => funext fun m => by
    obtain ⟨g, q, e⟩ := h m
    have u : map (Pi.evalRingHom (fun _ => L) m) (map (Pi.constRingHom ℕ L) F) = F := (map_map _ _ F).trans (map_id F)
    have v := ((constantCoeffEqAdd n _ (map (Pi.constRingHom ℕ L) F)).2.2.2.2.2.1 L (Pi.evalRingHom (fun _ => L) m)).1 Γ.val
    rw [e, u, show subst g.val F = F from q] at v
    exact (coeff_map (Pi.evalRingHom (fun _ => L) m) _ α).symm.trans ((congrArg (·.coeff α) (v.trans u.symm)).trans (coeff_map (Pi.evalRingHom (fun _ => L) m) _ α))
  have b := ((constantCoeffEqAdd n _ (map (Pi.constRingHom ℕ L) F)).2.2.2.2.2.1 Ω π).1 Γ.val
  rw [a, map_map] at b
  have g : MvPolynomialSubtypeCondition O (map (π.comp (Pi.constRingHom ℕ L)) F) :=
    ⟨map ((π.comp (Pi.constRingHom ℕ L)).codRestrict O c) F, map_map _ _ F, ((constantCoeffEqAdd n L F).2.2.2.2.2.1 O _).2.2.2.2 smImpl⟩
  exact o (sh n d Ω O _ (Matrix.GeneralLinearGroup.map π Γ) d3 (ho.map _) g ((congrArg (MvPolynomialSubtypeCondition O) b).mp g) i j).1
end SmoothHypersurfaces
