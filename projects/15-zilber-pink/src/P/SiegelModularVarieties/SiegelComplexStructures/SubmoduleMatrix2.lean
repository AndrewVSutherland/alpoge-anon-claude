import Mathlib
import P.SiegelModularVarieties.SiegelComplexStructures.SliceLie
import P.SiegelModularVarieties.SiegelComplexStructures.ContainsSpecialLinearCardCondition
set_option autoImplicit false

theorem SiegelModularVarieties.QuotientGroupMkOutEqMulTheory.submoduleMatrix_65 : SiegelModularVarieties.submoduleMatrix_4 → SiegelModularVarieties.CharZeroCardCondition := by
  intro hA2 g M 𝒯 hL
  obtain ⟨-, -, -, hNeInProof, -⟩ := hA2 g M 𝒯 hL
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hL
  exact ⟨hNeInProof, hB.aevalIdentity_3, fun x _ hT hP => hB.image x hT hP⟩
