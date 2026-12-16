import P.ShafarevichVarieties.ComputableSearch.ConductorLevelGenConditionSearchData
import P.ShafarevichVarieties.AlternantForms.Null

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ProjectiveVarieties.E

theorem genCondition_2 : CramerGeneratesSolutionsGlobalData → SizedSizedTransferSearchData → GenCondition := by
  intro o _ N d k J _ _ _ _ G _ n a b e hN hS
  have on : ∀ x, Pt G x → subringInProof_3 (gen G) (RingHom.id k) x := fun x hx => ((o.gen N k J G).1 k (RingHom.id k) x).1.2 hx
  constructor
  · rintro ⟨γ, hγ, h⟩
    refine ⟨γ, SubmoduleSubmonoidMatrixCondition_4.pNeNatDegree_2 o.gen o.globalInProof_5 hS hN hγ fun x x0 hx => ⟨(h x ⟨x0, hx⟩).1, fun ι κ μ l l' S S' => ?_⟩⟩
    refine (hInlGt.evalEqMatrix_5 (RingHom.id k) x γ (G ∘ ι) κ μ l l' S S').trans (sub_eq_zero.2 ?_)
    exact (h x ⟨x0, hx⟩).2 (fun i m => eval₂ (RingHom.id k) x (detEqUpdate (G ∘ ι) κ (μ i) (X m)))
      (fun i j => SubmoduleSubmonoidMatrixCondition_4.aevalNeElim o.gen o.cramer o.globalInProof_5 hS hN (on x ⟨x0, hx⟩) ι κ (μ i) j) l l' S S'
  · rintro ⟨γ, h⟩
    exact ⟨γ, h.1, fun x hx => ⟨((o.globalInProof_5 N n a b e k J G γ hS hN h.1).1 h k _ x (on x hx)).1,
      fun w hw => SubmoduleSubmonoidMatrixCondition_4.matrixIdentity_3 o.gen h (on x hx) w hw⟩⟩

end ProjectiveVarieties.E
