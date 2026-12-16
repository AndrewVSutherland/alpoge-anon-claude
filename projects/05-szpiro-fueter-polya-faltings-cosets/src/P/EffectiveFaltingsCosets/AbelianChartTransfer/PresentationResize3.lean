import P.EffectiveFaltingsCosets.AbelianChartTransfer.AevalIdentity2
import P.EffectiveFaltingsCosets.AbelianChartTransfer.AbelianSettingCondition
import P.EffectiveVojtaInequality.HeightBounds.FramesRoot

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial Corollaries.LogCotangent
  Arithmetic.V.EffectiveForm

open ResizeOfMulInvTheory in
theorem presentationResize_2 : AbelianSettingCondition_8 := by
  intro aevalAevalInProof presentation abelianSetting G G' hJImpl resize approx g K _ θ A r c hc n σ e hn hEqInvOfMulEqOneLeftIdentity sizedInProof_31 F _ h P z hz hNeInProof V
  obtain ⟨m, ρ, ω, G₁, f, L, _, _, o, ζ, hρ, span, closed, hΛ, hdata, hframesInProof, hgen, hf⟩ :=
    aevalIdentity_60 aevalAevalInProof presentation abelianSetting resize hc
  letI : Algebra K F := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower K F Algebraic := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have unitInProof_2 := (hf P _).2 hz
  have hz0Impl : z ≠ 0 := fun h0 => unitInProof_2.lamNeZero (funext fun l => by simp [h0])
  have hzρ : ∀ i, aeval z (ρ i) = 0 := fun i => by
    have h1 := unitInProof_2.aevalIffEval hρ i
    rw [show (fun l => (z l : Algebraic)) = algebraMap F Algebraic ∘ z from rfl, aeval_algebraMap_apply] at h1
    exact (algebraMap F Algebraic).injective (h1.trans (map_zero _).symm)
  have hg := addBound_9 hJImpl g
  have hA := approx (G g) K θ r (Fin m) ρ hρ ω G₁ span closed hΛ hdata (boundedDegree_51 hg hframesInProof) L o ζ hgen
    (Fin n) σ e hEqInvOfMulEqOneLeftIdentity (by rw [Fintype.card_fin]; omega) (fun i => sizedInProof hg (sizedInProof_31 i)) F z hz0Impl hzρ hNeInProof V
  refine hA.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right ?_ (logHeight_nonneg z))
    (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun w _ => Real.log_natCast_nonneg _)))
    (mul_le_mul_of_nonneg_right ?_ (by linarith [Arithmetic.V.valuationInProof.logNonneg F])))
  · exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hg 1)
  · exact_mod_cast liftLeRflLe hJImpl g
  · exact_mod_cast addBound_111 hJImpl g _

end AbelianSetting
