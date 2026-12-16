import P.TranscendenceValuations.ComputableDegreeBounds.PreIrreducible
import P.TranscendenceValuations.ComputableDegreeBounds.CoeffsOptionEquivLeft

set_option autoImplicit false
namespace UniformPoints.SubsetAdjoinRangeSubsetIffTheory

theorem uniformPoints_13 : UniformPoints.IsAlgClosedMvPolynomialCondition_3 := fun _ _ _ _ _ _ _ _ => ⟨fun _ => vanishingIdealEqIdeal, fun _ i => ⟨fun _ h p => le_antisymm
  (fun _ a => Ideal.mem_span_singleton.2 (gen i p h a)) ((Ideal.span_singleton_le_iff_mem _).2 h),
    fun n => ((RingHom.ker_isPrime _).exists_mem_prime_of_ne_bot n).imp fun _ q => ⟨q.1, q.2.irreducible⟩⟩⟩

end UniformPoints.SubsetAdjoinRangeSubsetIffTheory
