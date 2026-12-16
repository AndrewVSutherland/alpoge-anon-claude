import P.NumberFieldHouses.RestrictionOfScalars.IdealEqRingHom
import P.NumberFieldHouses.RestrictionOfScalars.LinearMapNeZero
import P.NumberFieldHouses.RestrictionOfScalars.AevalEqCoeff
import P.NumberFieldHouses.RestrictionOfScalars.MinpolyEqFinrank
import P.NumberFieldHouses.RestrictionOfScalars.ExistsCharZeroFractionRing
import P.NumberFieldHouses.RestrictionOfScalars.MapNatCastCharPEq

noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module Polynomial

theorem linearMapCharpolyMonic : NumberFieldPrimesCondition_3 := by
  intro 𝔽 _ _ P ψ hP
  obtain ⟨J, θ, hJImpl, hRingHomBound, hθ, hValueNeZero_46, hgen⟩ := idealEqRingHom_2 P ψ hP
  obtain ⟨hr, hd⟩ := linearMapNeZero P ψ J θ hJImpl hRingHomBound hθ hValueNeZero_46 hgen
  obtain ⟨β, hβ, filterInProof_54⟩ := aevalEqCoeff_5 P _ (LinearMap.charpoly_monic _) (ψ θ) hr hd
  obtain ⟨τ, hτ⟩ := existsCharZeroFractionRing P θ (minpolyEqFinrank_2 P θ (ψ θ) hr hd) β hβ
  refine ⟨τ, mapNatCastCharPEq P _ ψ J θ hJImpl hθ hValueNeZero_46 hgen ?_⟩
  change (τ θ).coeff 0 = ψ θ
  rw [hτ, filterInProof_54]

end Arithmetic.AllDegreesForm
