import P.NumberFieldHouses.RestrictionOfScalars.SubApp

open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module modularFormCard

namespace ClosedSubMatrixActData
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {T T' : ClosedSubmoduleSystem} (h : ClosedSubMatrixActData T T' (Fin (finrank ℚ 𝔽)))
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def subInProof_88 (t : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) : T'.Sub κ := (h.e κ).symm ((h.e ι X).map (funcGtCardIdentity ω t))

theorem matrixFinrankEq (t : Matrix κ ι ℤ) (X : T'.Sub ι) : h.subInProof_88 ω (intMatrixCast (𝓞 𝔽) t) X = X.map t := by
  have hc : intMatrixCast ℤ (matrixInProof_109 (Fin (finrank ℚ 𝔽)) t) = matrixInProof_109 (Fin (finrank ℚ 𝔽)) t := by
    ext k i
    simp
  rw [subInProof_88, matrixOfApplyEq_2, hc, ← h.map, OrderIso.symm_apply_apply]

theorem mulIdentity_248 (t : Matrix μ κ (𝓞 𝔽)) (s : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.subInProof_88 ω (t * s) X = h.subInProof_88 ω t (h.subInProof_88 ω s X) := by
  rw [subInProof_88, subInProof_88, subInProof_88, OrderIso.apply_symm_apply, SubmoduleSystem.Sub.hIdentity, mulIdentity_348]

theorem mapSupSubmoduleSystemEq (t : Matrix κ ι (𝓞 𝔽)) (X X' : T'.Sub ι) :
    h.subInProof_88 ω t (X ⊔ X') = h.subInProof_88 ω t X ⊔ h.subInProof_88 ω t X' := by
  rw [subInProof_88, subInProof_88, subInProof_88, (h.e ι).map_sup, SubmoduleSystem.Sub.subDirectSumSubmodules, (h.e κ).symm.map_sup]

theorem addBound_109 (t t' : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.subInProof_88 ω (t + t') X ≤ h.subInProof_88 ω t X ⊔ h.subInProof_88 ω t' X := by
  rw [subInProof_88, subInProof_88, subInProof_88, ← (h.e κ).symm.map_sup, (h.e κ).symm.le_iff_le, addIdentity_293]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hy
  let _ : Module ℤ T.W := T.mod
  rw [arithmeticActionIdentity_5]
  exact add_mem (SubmoduleSystem.Sub.iffIffConst.1 le_sup_left (SubmoduleSystem.Sub.specIffTop.2 ⟨x, hx, rfl⟩))
    (SubmoduleSystem.Sub.iffIffConst.1 le_sup_right (SubmoduleSystem.Sub.specIffTop.2 ⟨x, hx, rfl⟩))

end ClosedSubMatrixActData

namespace NumberFieldBasisFinrankActData
variable {A : ArithmeticGaussianGeometry} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldBasisFinrankActData A.toGaussianGeometry 𝔽 ω) (ℓ : Nat.Primes) {T' : ClosedSubmoduleSystem}
  (h : ClosedSubMatrixActData (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem grpOverLeIffLeLe (t : Matrix κ ι (𝓞 𝔽)) (S : E.B.M.Sub ι) :
    h.subInProof_88 ω t (E.subInProof_84 ℓ h ι S) ≤ E.subInProof_84 ℓ h κ (S.map (mvPolynomialFractionRing t)) := by
  change (h.e κ).symm ((h.e ι (E.subInProof_84 ℓ h ι S)).map (funcGtCardIdentity ω t)) ≤
    (h.e κ).symm (A.realize ℓ (E.st.e κ (S.map (mvPolynomialFractionRing t))))
  rw [grpOverIdentity_10, (h.e κ).symm.le_iff_le, E.st.map, matrixOfApplyEq E.b_eq]
  exact A.map_realize_le ℓ _ _

end NumberFieldBasisFinrankActData
end Arithmetic.AllDegreesForm
