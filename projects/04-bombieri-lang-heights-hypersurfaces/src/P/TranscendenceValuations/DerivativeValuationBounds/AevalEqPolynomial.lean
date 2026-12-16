import P.TranscendenceValuations.DerivativeValuationBounds.RelativeInequalityAt
import P.TranscendenceValuations.DerivativeValuationBounds.VarsMkFintype
set_option autoImplicit false

namespace UniformBounds.UnreachableTacticUnusedTacticTheory
open IntermediateField Set

theorem aevalEqPolynomial (eta : UniformBounds.ValuationSubringPolynomialCondition) (existsMvPolynomialTotalDegree : UniformBounds.IsIntegralComapCondition) : UniformBounds.SubmoduleAnalyticOnNhdCondition := by
  intro k K _ _ _ _ fg σ _ _ O u i δ natDegreeBound un mvPolynomialIff
  obtain ⟨θ, χ, top, etaleLam⟩ := (existsMvPolynomialTotalDegree k K fg σ O u i natDegreeBound).2 un
  have : CharZero (adjoin k (range u)) := charZero_of_injective_algebraMap (algebraMap k _).injective
  have e := eta (adjoin k (range u)) K O θ χ δ etaleLam (by
    rintro _ ⟨a, rfl⟩ o
    exact mvPolynomialIffMatrix natDegreeBound.2.1 natDegreeBound.2.2 un.1 δ (fun c => mvPolynomialIff _ (Or.inl ⟨c, rfl⟩) (algebraMapMemO natDegreeBound.2.2 c))
      (fun j => mvPolynomialIff _ (Or.inr ⟨j, rfl⟩) (oMembership_3 natDegreeBound.2.1 natDegreeBound.2.2 j)) _ a.2 o)
  rw [top] at e
  exact fun a _ o => e a IntermediateField.mem_top o

end UniformBounds.UnreachableTacticUnusedTacticTheory
