import P.ArithmeticMiyaokaYau.FunctionDegrees.PlaceGt
noncomputable section
namespace Arithmetic.EffectiveFormImpl
open FunctionFieldCurves ParamUnusedSectionVarsTheory

theorem submoduleGtHQ : ArithmeticEffectiveFormCondition_13 := by
  intro L dl tendstoGtCoeff pl fd _ kl pb
  exact ⟨pb,
    fun hc hR => submoduleGt_95 pb hc hR,
    fun hc hR => submoduleGt_20 dl pb hc hR,
    fun hc hQ hQ' => submoduleIdentity_61 fd dl kl pb hc hQ hQ',
    fun hc hQ hφ => graphHcGt L dl tendstoGtCoeff kl pb hc hQ hφ,
    fun hc hQ hφ => submoduleEqOne_3 L dl fd kl pb hc hQ hφ,
    fun hc matrixInProof_26 hQ hφ => submoduleGt_44 L dl fd kl pb hc matrixInProof_26 hQ hφ,
    fun hc mapMulMulNeZeroEq hφ => submoduleGtToNat L dl pl fd kl pb hc mapMulMulNeZeroEq hφ,
    fun hc hX hQ => submoduleEqZero_14 L dl fd kl pb hc hX hQ,
    fun hc hX mapDomainEqDegree hφ => submoduleGt_50 L dl fd kl pb hc hX mapDomainEqDegree hφ,
    fun hc hX mapDomainEqDegree hJImpl hφ => submoduleIdentity_127 L dl fd kl pb hc hX mapDomainEqDegree hJImpl hφ,
    fun hc tg => submoduleIdentity_147 L dl fd kl pb hc tg,
    fun hc hφ h0 hψ => placeGt L dl tendstoGtCoeff pl fd kl pb hc hφ h0 hψ⟩

end Arithmetic.EffectiveFormImpl
