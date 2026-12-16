module

public import P.WittLinearExtension.WittFrames.MatrixDetCondition
public import P.WittLinearExtension.WittFrames.CombAddIdentityMatrixCombData
public import P.Framework.PointHyperplaneModels.ModelAxioms.MatrixBound
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.PrimePowerFiltrationSystem
public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.WeightedProjectiveModel

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArtinLSeries.WittLinearExtension
open ArithmeticProofFramework.PrimePowerModules (SubMatrixLowRelEqCases CondSuccCondition isHomogeneousInProof)

namespace MatrixCondition_21

variable {p : ℕ} [Fact p.Prime]

theorem wittVectorIdentity_68 {n : ℕ} (hn : 0 < n) {x y : WittVectorSubfieldCarrier p} (hxy : (p : WittVectorSubfieldCarrier p) ^ n ∣ x - y) :
    WittVector.constantCoeff x = WittVector.constantCoeff y := by
  obtain ⟨c, hc⟩ := hxy
  have hp : WittVector.constantCoeff (p : WittVectorSubfieldCarrier p) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero _ p
  have h := congrArg (WittVector.constantCoeff (p := p) (R := ResidueGeometry.PrimeFieldClosure p)) hc
  rw [map_sub, map_mul, map_pow, hp, zero_pow hn.ne', zero_mul] at h
  exact sub_eq_zero.mp h

theorem wittVectorIdentity_80 {B : Type} {n : ℕ} (hn : 0 < n) {g h : Matrix B B (WittVectorSubfieldCarrier p)}
    (hgh : ∀ a b, (p : WittVectorSubfieldCarrier p) ^ n ∣ g a b - h a b) :
    g.map WittVector.constantCoeff = h.map WittVector.constantCoeff :=
  Matrix.ext fun a b => wittVectorIdentity_68 hn (hgh a b)

theorem wittVectorIdentity_22 {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (WittVectorSubfieldCarrier p)) :
    WittVector.constantCoeff g.det = (g.map WittVector.constantCoeff).det := by
  rw [RingHom.map_det]; rfl

theorem wittVectorConstantCoeff_2 {B σ : Type} [Fintype B] [DecidableEq B] {L : Matrix σ B (WittVectorSubfieldCarrier p)} {g : Matrix B B (WittVectorSubfieldCarrier p)}
    (hL : OrthonormalCondition L) (hg : IsUnit g.det) : OrthonormalCondition (L * g) := by
  set g' := g.map (WittVector.constantCoeff (p := p) (R := ResidueGeometry.PrimeFieldClosure p))
  have hg' : IsUnit g' := by
    rw [Matrix.isUnit_iff_isUnit_det, ← wittVectorIdentity_22]; exact hg.map _
  have hrows : (fun α l => ((L * g) α l).coeff 0) =
      fun α => Matrix.vecMulLinear g' (fun l => (L α l).coeff 0) := by
    funext α l
    simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Matrix.mul_apply, g', Matrix.map_apply,
      ← WittVector.constantCoeff_apply, map_sum, map_mul]
  unfold OrthonormalCondition
  rw [hrows]
  refine LinearIndependent.map' hL _ (LinearMap.ker_eq_bot.mpr ?_)
  exact Matrix.vecMul_injective_iff_isUnit.mpr hg'

theorem powDvdMul_3 {B σ : Type} [Fintype B] {n : ℕ} (L : Matrix σ B (WittVectorSubfieldCarrier p)) {g h : Matrix B B (WittVectorSubfieldCarrier p)}
    (hgh : ∀ a b, (p : WittVectorSubfieldCarrier p) ^ n ∣ g a b - h a b) (α : σ) (l : B) :
    (p : WittVectorSubfieldCarrier p) ^ n ∣ (L * g) α l - (L * h) α l := by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun k _ => by rw [← mul_sub]; exact dvd_mul_of_dvd_right (hgh k l) _

end MatrixCondition_21

open MatrixCondition_21 in
theorem wittVectorIsUnitOfCoeffZeroNeZero : MatrixCondition_21 := by
  intro p _ _ W n ζ ξ κ hn _ _ hξ B _ _ g h hgh hg
  obtain ⟨hdetImpl, homogeneousComponentMemMove⟩ := hg
  refine ⟨?_, fun Z I τ _ _ L a hZImpl hL => ?_⟩
  · refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, wittVectorIdentity_22, ← wittVectorIdentity_80 hn hgh, ← wittVectorIdentity_22]
    exact (hdetImpl.map WittVector.constantCoeff).ne_zero
  · obtain ⟨E, hE, valuationAlgebraMap_5⟩ := homogeneousComponentMemMove Z L a hZImpl hL
    refine ⟨E, hE, fun ε hε => ?_⟩
    obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, hpts⟩ := valuationAlgebraMap_5 ε hε
    refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun i => ?_⟩
    have hc := hξ.congr Z (L i * g) (L i * h) (a i) hZImpl (wittVectorConstantCoeff_2 (hL i) hdetImpl) (powDvdMul_3 (L i) hgh)
    have hi : CondSuccCondition (isHomogeneousInProof hΦ (ξ E (L i) (a i))) (ξ Z (L i * g) (a i)) ε := hpts i
    rw [hc] at hi
    exact hi

end ArtinLSeries.WittLinearExtension.ModuleRealization.FramesImpl
