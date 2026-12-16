import P.ResidueGeometry.FibreBounds.ArithmeticAllDegreesFormCondition5
import P.ResidueGeometry.FibreBounds.TopBot4

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

namespace PrimeNeZeroCondition_44

theorem matrixEqPow_23 {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : BotStepLinesCases W n}
    {ξ : SubmoduleZModCarrier W n} {κ : ℝ} (hR : BaseSubmoduleZModBotData ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    [DecidableEq σ] {Z : A → MixedSampleSpace → ZMod (p ^ n)} (hZImpl : IsUniformLocal (fun ω α => Z α ω)) {w w' : Matrix σ A (WittVectorSubfieldCarrier p)}
    (hw : OrthonormalCondition w) (hw' : OrthonormalCondition w') (a : σ × Fin n → ℝ≥0) :
    conePairing (ξ Z w' a) (ξ Z w' a) = radius (ξ Z w a) ^ 2 := by
  rw [← matrixEqPow, hR.gram Z w' a a hZImpl hw', hR.gram Z w a a hZImpl hw]

theorem sumLeMatrix_3 {p : ℕ} [Fact p.Prime] (W : ResidueGeometry.ResidueGaussianGeometry p) {k : ℕ}
    {N : Fin k → OnePoint (ResidueGeometry.PrimeFieldClosure p)} (hN : Function.Injective N) (u : Fin k → W.M.F)
    (c : BinaryForms.submonoidEnd (BinaryForms.Frobenius.ofPerfectRing (ResidueGeometry.PrimeFieldClosure p) p) W.M) (hc : c.MatrixSubmonoidEndCondition) (s : OnePoint (ResidueGeometry.PrimeFieldClosure p)) :
    ∑ v, c.isIntegralToSubring (N v) (u v) - c.ringHomEqSupport ≤ conePairing (evalIdentity_7 p N u s) (c.ringHomBound s) := by
  classical
  have hle := (ResidueGeometry.submoduleInProof_52 p (Finset.univ.image N) (Function.extend N u 0)).le c hc
  rw [BinaryForms.submonoidEnd.TotalDegreeTopCondition, Finset.sum_image hN.injOn] at hle
  simp only [hN.extend_apply] at hle
  have hSLeUniv := BinaryForms.submonoidEnd.matrixBound_5 c (ResidueGeometry.submoduleInProof_34 p (Finset.univ.image N) (Function.extend N u 0)) s
  rw [ResidueGeometry.submoduleIdentity_2] at hSLeUniv
  unfold evalIdentity_7
  rw [matrixIdentity]
  linarith

end PrimeNeZeroCondition_44

open PrimeNeZeroCondition_44 in
theorem topBot_16 : PrimeNeZeroCondition_44 := by
  intro p _ _ W n ξ κ ζ hR hW A σ B _ _ _ _ _ Z w a top bot k N s hZImpl hw hinj hI hN hs
  obtain ⟨c, hc⟩ := hW Z w a top bot k N s hZImpl hw hinj hI hN hs
  have hK : Function.Injective (fun v => onePointAlgebraicClosure (N v : ZMod p)) := fun v v' h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  have key := sumLeMatrix_3 W hK (fun v => ξ Z (matrixInProof_83 top bot (N v : WittVectorSubfieldCarrier p) w) a) c hc.fin (onePointSubfield_2 s)
  rw [hc.fib] at key
  have hdegImpl := hc.deg
  simp only [matrixEqPow_23 hR hZImpl hw (GaussianGeometryMethod.SubmoduleTopCondition.matrixTop hinj _ hw), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hdegImpl
  linarith

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
