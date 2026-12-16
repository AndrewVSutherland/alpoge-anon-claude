module
public import P.EffectiveFaltingsCosets.EffectiveCosetList.ComapSubmoduleEqIcc

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent

open GCondition_2 in
theorem gHJ_3 : GCondition_2 := by
  intro G G' G'' hJImpl hJ' hT logMax_19 hBallMembership_3 submoduleFrame_2 hFE primeCondition_23 mDifferentiableAt hTSubsetIcc hTsubH hASImpl g k _ _ θ r ι ι' _ ρ hρ ω G₀ hspImpl hclImpl hΛ hsize
    hPowEqMatrix K _ _ o ζ hgen σ hσ sizedInProof_31 F E _ _ _ _ _ _ _ _ P n z subringInProof_502 hn hz
  have : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
  have : IsAlgClosure k E := IsAlgClosure.ofAlgebraic k F E
  exact comapSubmoduleEqIcc hJImpl hJ' hT logMax_19 hBallMembership_3 submoduleFrame_2 hFE primeCondition_23 mDifferentiableAt hTSubsetIcc hTsubH hASImpl ⟨k, r, ι, ρ, hρ, ω, G₀, hspImpl, hclImpl, E⟩
    ⟨inferInstance, hsize, hPowEqMatrix⟩ hΛ K o ζ hgen hσ sizedInProof_31 F P n z subringInProof_502 hn hz

end Corollaries.LogCotangent
