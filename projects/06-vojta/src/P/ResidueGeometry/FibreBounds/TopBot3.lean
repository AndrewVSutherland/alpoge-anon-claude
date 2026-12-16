import P.ResidueGeometry.FibreBounds.ArithmeticAllDegreesFormCondition
import P.ResidueGeometry.FibreBounds.Matrix

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

namespace PrimeNeZeroCondition_54

variable {p : ℕ} [Fact p.Prime] [NeZero p]

theorem topIdentity_47 {n : ℕ} (κ : ℝ) {σ B : Type} [Fintype B] (top bot : B → σ) (a b : σ × Fin n → ℝ≥0) :
    topBot_3 κ top bot (a + b) = topBot_3 κ top bot a + topBot_3 κ top bot b := by
  unfold topBot_3
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [Ultralimits.eNNRealLeMetric, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
  ring

theorem matrixIdentity_173 {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ξ : SubmoduleZModCarrier W n} {κ : ℝ} {ζ : BotStepLinesCases W n}
    (hR : BaseSubmoduleZModBotData ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    {Z : A → MixedSampleSpace → ZMod (p ^ n)} {w : Matrix σ A (WittVectorSubfieldCarrier p)} (hZImpl : IsUniformLocal (fun ω α => Z α ω)) (hw : OrthonormalCondition w)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) :
    conePairing (ξ Z w a) (ξ Z w (b₁ + b₂)) = conePairing (ξ Z w a) (ξ Z w b₁) + conePairing (ξ Z w a) (ξ Z w b₂) := by
  rw [hR.gram Z w a _ hZImpl hw, hR.gram Z w a _ hZImpl hw, hR.gram Z w a _ hZImpl hw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

theorem lowIdentity {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ξ : SubmoduleZModCarrier W n} {κ : ℝ} {ζ : BotStepLinesCases W n}
    (hR : BaseSubmoduleZModBotData ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    {Z : A → MixedSampleSpace → ZMod (p ^ n)} {w : Matrix σ A (WittVectorSubfieldCarrier p)} {top bot : B → σ} {k : ℕ} {N : Fin k → ℤ} {s : WittVectorSubfieldCarrier p}
    {a b₁ b₂ : σ × Fin n → ℝ≥0} {c₁ c₂ : BinaryForms.submonoidEnd (BinaryForms.Frobenius.ofPerfectRing (ResidueGeometry.PrimeFieldClosure p) p) W.M}
    (hZImpl : IsUniformLocal (fun ω α => Z α ω)) (hw : OrthonormalCondition w) (hinj : Function.Injective (Sum.elim top bot))
    (h₁ : SubmoduleZModMatrixBotData ξ κ Z w top bot N s a b₁ c₁) (h₂ : SubmoduleZModMatrixBotData ξ κ Z w top bot N s a b₂ c₂) :
    conePairing c₁ c₂ = ∑ x, ∑ y, (b₁ x : ℝ) * Ultralimits.cardEqT σ n κ x y * b₂ y := by
  have hlim := (BinaryForms.submonoidEnd.tendstoGtMatrix c₁ c₂).comp
    (OnePoint.coe_injective (X := ResidueGeometry.PrimeFieldClosure p)).tendsto_cofinite
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [h₁.specIdentity, h₂.specIdentity] with t e₁ e₂
  simp only [Function.comp_apply, e₁, e₂]
  exact (hR.gram _ _ _ _ hZImpl (PrimeNeZeroCondition_22.matrixTop hinj _ hw)).symm

end PrimeNeZeroCondition_54

theorem topBot_14 : PrimeNeZeroCondition_54 := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b₁ b₂ c₁ c₂ hZImpl hw hinj hN h₁ h₂
  have hfr : ∀ x, OrthonormalCondition (matrixInProof_83 top bot x w) := fun x => PrimeNeZeroCondition_22.matrixTop hinj x hw
  have hip := PrimeNeZeroCondition_54.lowIdentity hR hZImpl hw hinj h₁ h₂
  have prodMulDistribHprod : ∀ t x, c₁.ringHomBound t = ξ Z (matrixInProof_83 top bot x w) b₁ → c₂.ringHomBound t = ξ Z (matrixInProof_83 top bot x w) b₂ →
      (c₁ ⊞₂ c₂).ringHomBound t = ξ Z (matrixInProof_83 top bot x w) (b₁ + b₂) := by
    intro t x e₁ e₂
    rw [BinaryForms.submonoidEnd.antisymmMatrixBoundEq_2 c₁ c₂ t (le_of_eq (by rw [e₁, e₂, hip, hR.gram _ _ _ _ hZImpl (hfr x)])), e₁, e₂,
      hR.add _ _ _ _ hZImpl (hfr x)]
  refine ⟨h₁.fin.box h₂.fin, prodMulDistribHprod _ _ h₁.fib h₂.fib, ?_, ?_⟩
  · filter_upwards [h₁.specIdentity, h₂.specIdentity] with t e₁ e₂ using prodMulDistribHprod _ _ e₁ e₂
  · have hptImpl : Function.Injective fun v => onePointAlgebraicClosure (N v : ZMod p) := fun u v h =>
      hN (RingHom.injective _ (OnePoint.coe_injective h))
    have hD : ∀ c : BinaryForms.submonoidEnd (BinaryForms.Frobenius.ofPerfectRing (ResidueGeometry.PrimeFieldClosure p) p) W.M,
        BinaryForms.submonoidEnd.TotalDegreeTopCondition (Finset.univ.map ⟨_, hptImpl⟩)
          (Function.extend (fun v => onePointAlgebraicClosure (N v : ZMod p))
            (fun v => ξ Z (matrixInProof_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) fun _ => 0) c =
        ∑ v, c.isIntegralToSubring (onePointAlgebraicClosure (N v : ZMod p)) (ξ Z (matrixInProof_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) - c.ringHomEqSupport := by
      intro c
      rw [BinaryForms.submonoidEnd.TotalDegreeTopCondition, Finset.sum_map]
      refine congrArg (· - c.ringHomEqSupport) (Finset.sum_congr rfl fun v _ => ?_)
      exact congrArg (fun y => BinaryForms.submonoidEnd.isIntegralToSubring _ y c) (hptImpl.extend_apply _ (fun _ => 0) v)
    have hsup := BinaryForms.submonoidEnd.addBound_18 (Finset.univ.map ⟨_, hptImpl⟩)
      (Function.extend (fun v => onePointAlgebraicClosure (N v : ZMod p))
        (fun v => ξ Z (matrixInProof_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) fun _ => 0) h₁.fin h₂.fin
    rw [hD, hD, hD] at hsup
    have e₁ := h₁.deg
    have e₂ := h₂.deg
    rw [PrimeNeZeroCondition_54.topIdentity_47, Finset.sum_congr rfl fun v _ => PrimeNeZeroCondition_54.matrixIdentity_173 hR hZImpl (hfr _) a b₁ b₂,
      Finset.sum_add_distrib]
    linarith

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
