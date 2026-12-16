import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.ComputableHeightBounds.FderivEqAdd

set_option autoImplicit false
open MvPolynomial
namespace ProjectiveVarieties.E
open MapMonomialFinrankOfPiTheory
theorem coeffMapEvalIffMap : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → ValuationSubringCondition_7 := by
  intro _ _ s N c d e K L _ _ φ F mu
  refine ⟨fun Z ⟨h1, z, m, h2, h3, h4⟩ => ⟨fun α => ⟨_, h1 α, (coeff_map φ F α).symm⟩, fun t => φ ∘ z t, fun u t => φ (m u t),
    fun t => ⟨fun q => ⟨_, (h2 t).1 q, rfl⟩, fun u => ⟨_, (h2 t).2 u, rfl⟩⟩, matrixIffEval.2 fun u r => (evalIff_3 φ u r).2 (congrArg φ (matrixIffEval.1 h3 u r)), fun l => ?_⟩,
    fun O Z sub ⟨h1, z, m, h2, h3, h4⟩ => ?_⟩
  · obtain ⟨q, a, b⟩ := h4 l
    exact ⟨fun j => map φ (q j), fun j => ⟨(Finset.sup_mono (support_map_subset φ (q j))).trans (a j).1, fun α => ⟨_, (a j).2 α, (coeff_map φ _ α).symm⟩⟩,
      (specIffTop φ l e q).2 (congrArg (map φ) b)⟩
  let ψ : O →+* L := φ.comp O.subtype
  have inj : Function.Injective ψ := φ.injective.comp O.subtype_injective
  have constantCoeffEqAdd : Z ⊆ Set.range ψ := fun x a => (sub a).elim fun y b => ⟨⟨y, b.1⟩, b.2⟩
  obtain ⟨F₀, e0⟩ := mvPolynomialEqT ψ fun α => constantCoeffEqAdd (h1 α)
  have e1 : map O.subtype F₀ = F := map_injective φ φ.injective ((map_map _ _ _).trans e0)
  choose z₀ ez using fun t q => constantCoeffEqAdd ((h2 t).1 q)
  choose m₀ em using fun u t => constantCoeffEqAdd ((h2 t).2 u)
  obtain rfl : (fun t => ψ ∘ z₀ t) = z := funext₂ ez
  obtain rfl : (fun u t => ψ (m₀ u t)) = m := funext₂ em
  rw [← e0] at h3 h4
  refine ⟨F₀, e1, uNeFinrank (z := z₀) (e := e) (fun α a => mu (e1 ▸ (support_map_of_injective F₀ O.subtype_injective).ge a)) fun l => ?_,
    mvPolynomialIdentity (z := z₀) (m := m₀) fun u r => inj ((evalIff_3 ψ u r).1 (matrixIffEval.1 h3 u r))⟩
  obtain ⟨q, a, b⟩ := h4 l
  choose q₀ eq using fun j => mvPolynomialEqT ψ fun α => constantCoeffEqAdd ((a j).2 α)
  obtain rfl : (fun j => map ψ (q₀ j)) = q := funext eq
  exact ⟨q₀, map_injective ψ inj ((specIffTop ψ l e q₀).1 b)⟩
end ProjectiveVarieties.E
