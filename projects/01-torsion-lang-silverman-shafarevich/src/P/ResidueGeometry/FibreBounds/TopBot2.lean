import P.ResidueGeometry.FibreBounds.ArithmeticAllDegreesFormCondition5
import P.ResidueGeometry.FibreBounds.TopBot4

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

namespace PrimeNeZeroCondition_36

variable {p : ℕ} [Fact p.Prime]

theorem injectiveGtZMod {k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective fun v => (N v : ZMod p)) :
    Function.Injective fun v => onePointAlgebraicClosure (N v : ZMod p) := by
  intro v v' h
  refine hN ?_
  have h' : algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v) =
      algebraMap (ZMod p) (AlgebraicClosure (ZMod p)) (N v') := Option.some_injective _ h
  exact (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective h'

theorem distBound_196 {W : ResidueGeometry.ResidueGaussianGeometry p} {k : ℕ} {N : Fin k → ℤ}
    (hN : Function.Injective fun v => (N v : ZMod p)) (u z : Fin k → W.M.F) (s : OnePoint (ResidueGeometry.PrimeFieldClosure p)) :
    dist (evalIdentity_7 p (fun v => onePointAlgebraicClosure (N v : ZMod p)) u s) (evalIdentity_7 p (fun v => onePointAlgebraicClosure (N v : ZMod p)) z s) ≤
      ∑ v, dist (u v) (z v) := by
  classical
  have hi := injectiveGtZMod hN
  refine (ResidueGeometry.distBound_8 p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hi.injOn]
  simp only [hi.extend_apply]

theorem addMonoidAlgebraEqSupport [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ζ : BotStepLinesCases W n} {ξ : SubmoduleZModCarrier W n} {κ : ℝ}
    (hR : BaseSubmoduleZModBotData ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    (Z : A → MixedSampleSpace → ZMod (p ^ n)) {w w' : Matrix σ A (WittVectorSubfieldCarrier p)} (a : σ × Fin n → ℝ≥0) (hZImpl : IsUniformLocal (fun ω α => Z α ω))
    (hw : OrthonormalCondition w) (hw' : OrthonormalCondition w') : radius (ξ Z w a) = radius (ξ Z w' a) := by
  have h := hR.gram Z w a a hZImpl hw
  have h' := hR.gram Z w' a a hZImpl hw'
  rw [ZeroSmulMetricSpaceTheory.matrixEqPow] at h h'
  rw [← h'] at h
  exact (pow_left_inj₀ (ZeroSmulMetricSpaceTheory.valueNonneg _) (ZeroSmulMetricSpaceTheory.valueNonneg _) two_ne_zero).1 h

end PrimeNeZeroCondition_36

open PrimeNeZeroCondition_36 in
theorem topBot_12 : PrimeNeZeroCondition_36 := by
  intro p _ _ W n ξ κ ζ hR hE A σ B _ _ _ _ _ Z w a top bot k N u s hZImpl hw hinj hI hN hs
  set z : WittVectorSubfieldCarrier p → W.M.F := fun t => ξ Z (matrixInProof_83 top bot t w) a
  set X := radius (ξ Z w a)
  have hX : 0 ≤ X := ZeroSmulMetricSpaceTheory.valueNonneg _
  have hzs : radius (z s) = X :=
    addMonoidAlgebraEqSupport hR Z a hZImpl (GaussianGeometryMethod.SubmoduleTopCondition.matrixTop hinj s hw) hw
  have hex := hE Z w a top bot k N s hZImpl hw hinj hI hN hs
  have hd := distBound_196 hN u (fun v => z (N v : WittVectorSubfieldCarrier p)) (onePointSubfield_2 s)
  have hip := matrixLeDist (z s) (evalIdentity_7 p (fun v => onePointAlgebraicClosure (N v : ZMod p)) (fun v => z (N v : WittVectorSubfieldCarrier p)) (onePointSubfield_2 s))
    (evalIdentity_7 p (fun v => onePointAlgebraicClosure (N v : ZMod p)) u (onePointSubfield_2 s))
  rw [matrixIdentity (z s), matrixIdentity (z s), hzs, dist_comm] at hip
  have hsum : ∑ v, X * (X - dist (u v) (z (N v : WittVectorSubfieldCarrier p))) = k * X ^ 2 - X * ∑ v, dist (u v) (z (N v : WittVectorSubfieldCarrier p)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.mul_sum]
    ring
  change ∑ v, X * (X - dist (u v) (z (N v : WittVectorSubfieldCarrier p))) - topBot_3 κ top bot a ≤ _
  rw [hsum]
  have := mul_le_mul_of_nonneg_left hd hX
  unfold topBot_3 at hex ⊢
  linarith

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
