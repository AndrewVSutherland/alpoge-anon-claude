import P.CurvesOverFunctionFields.NodalModelStabilization.Count
import P.CurvesOverFunctionFields.PluriformReduction.OneSigmaMkInjective

noncomputable section

namespace Arithmetic.FunctionFieldCurves.SkelParTheory

open Module
open scoped NNReal Classical

theorem hMRed : GroundCoreConditionCondition_2 := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM S' M' hM' π hπ
  have hV := hM.toValuationAlgebraMapInjRedData
  have hW := hM'.toValuationAlgebraMapInjRedData
  have A : ∀ i, ∃ φ : S.K i ≃ₐ[L] S'.K (π i), ∀ f, M.v i f ≤ 1 → M'.red (π i) f = φ (M.red i f) := by
    intro i
    choose g g1 g2 using hV.hRedEqY i
    have le : ∀ {f}, M.v i f ≤ 1 → M'.v (π i) f ≤ 1 := fun h => hπ i ▸ h
    have wd : ∀ f, M.v i f ≤ 1 → M'.red (π i) (g (M.red i f)) = M'.red (π i) f := fun f hf =>
      (hW.polynomialIdentityIffCoeff (le (g1 _)) (le hf)).mpr (hπ i ▸ (hV.polynomialIdentityIffCoeff (g1 _) hf).mp (g2 _))
    have coeffEqSupport : ∀ c, M'.red (π i) (g (algebraMap L _ c)) = algebraMap L _ c := fun c => by
      rw [← hV.polynomialIdentityEqAlgebraMap, wd _ ((hV.ext i _).le.trans (b.algebraMapLeOne_2 c)), hW.polynomialIdentityEqAlgebraMap]
    let ψ : S.K i →ₐ[L] S'.K (π i) :=
      { toFun := fun y => M'.red (π i) (g y)
        map_one' := by simpa using coeffEqSupport 1
        map_zero' := by simpa using coeffEqSupport 0
        map_mul' := fun y y' => by
          rw [← hW.polynomialIdentityIdentity _ _ _ (le (g1 y)) (le (g1 y')), ← wd _ (hV.mulLeOne (g1 y) (g1 y')),
            hV.polynomialIdentityIdentity _ _ _ (g1 y) (g1 y'), g2, g2]
        map_add' := fun y y' => by
          rw [← hW.polynomialIdentityIdentity_2 _ _ _ (le (g1 y)) (le (g1 y')), ← wd _ (hV.addLeOne (g1 y) (g1 y')),
            hV.polynomialIdentityIdentity_2 _ _ _ (g1 y) (g1 y'), g2, g2]
        commutes' := coeffEqSupport }
    refine ⟨.ofBijective ψ ⟨ψ.toRingHom.injective, fun y => ?_⟩, fun f hf => (wd f hf).symm⟩
    obtain ⟨f, hf, rfl⟩ := hW.hRedEqY _ y
    exact ⟨M.red i f, wd f (hπ i ▸ hf)⟩
  choose φ hφ using A
  refine ⟨⟨π, φ⟩, rfl, hφ, .ofBijective _ ((K.skel L S).2.2.2.2.2.2 S' ⟨π, φ⟩).1, rfl,
    fun β => ⟨hπ β.1, fun f hf => ?_⟩⟩
  have := G.aevalEqAlgebraMap.ratFunc_12 _ _ _ ⟨(φ β.1).toRingEquiv, .refl L, (φ β.1).commutes⟩ β.2 (M.red β.1 f)
  exact ⟨(congrArg _ (hφ β.1 f hf)).trans this.1, (congrArg _ (hφ β.1 f hf)).trans this.2⟩

end Arithmetic.FunctionFieldCurves.SkelParTheory
