module
public import P.WittLinearExtension.TeichmullerFibres.SubmoduleZModFixOnePointData
public import P.WittLinearExtension.TeichmullerFibres.GamSum

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction ArithmeticProofFramework.BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n r : ℕ}

theorem matrixLeGam (hW : ZeroFreeHalfPlane.IooCondition) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ windowRange p)
    {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) {v : ℤ} {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : AntitoneCondition n y) (hgy : CastSuccSuccCondition_2 p (gam U) (gam_2 y U)) {η : MonotoneCharZeroCondition p W.M} (hη : SubmoduleZModFixOnePointData S n U Z v y η)
    {w : MonotoneCharZeroCondition p W.M} (hw : w.MatrixSubmonoidEndCondition) {z₀ : W.M.F}
    (hz₀ : conePairing z₀ (coneAevalIdentity S n (gam_2 y U) Z v) ≤ conePairing (submonoidEnd.coeffEqSupport _ z₀) η) :
    conePairing η w ≤ submonoidEnd.isIntegralToSubring (SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p (some v)) (z₀ ⊞₂ coneAevalIdentity S n (gam_2 y U) Z v) w -
      submonoidEnd.isIntegralToSubring (SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p (some v)) z₀ w := by
  have hT : MeasurableConditionCondition n (gam_2 y U) := MeasureTheoryBigOperatorsTheory.gam_7 hy hU.measurableSet hUI
  have ht2Impl : radius (coneAevalIdentity S n (gam_2 y U) Z v) ^ 2 = coneInProof_3 p n (gam_2 y U) (gam_2 y U) := by
    rw [← matrixIdentity_32 S hT hT hZImpl (some v)]
    show _ = conePairing (coneAevalIdentity S n (gam_2 y U) Z v) (coneAevalIdentity S n (gam_2 y U) Z v)
    unfold conePairing
    rw [dist_self]
    ring
  have hN : radius (coneAevalIdentity S n (gam_2 y U) Z v) = radius η := by
    have e : radius (coneAevalIdentity S n (gam_2 y U) Z v) ^ 2 = radius η ^ 2 := ht2Impl.trans hη.powEqFinrank.symm
    have h0 : 0 ≤ radius (coneAevalIdentity S n (gam_2 y U) Z v) := dist_nonneg
    have h0Impl : 0 ≤ radius η := dist_nonneg
    exact le_antisymm (by nlinarith) (by nlinarith)
  have prodMulDistribHprod : submonoidEnd.isIntegralToSubring (SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p (some v)) (coneAevalIdentity S n (gam_2 y U) Z v) η + conePairing (submonoidEnd.coeffEqSupport _ z₀) η ≤
      submonoidEnd.isIntegralToSubring (SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p (some v)) (z₀ ⊞₂ coneAevalIdentity S n (gam_2 y U) Z v) η := by
    rw [boxMidIdentityEq z₀]
    exact submonoidEnd.addBound_8 (ξ := η) (s := SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p (some v)) (z := coneAevalIdentity S n (gam_2 y U) Z v) (z' := z₀)
  have hcon := hη.con y hy hgy
  have hSLeUniv : submonoidEnd.isIntegralToSubring (SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p (some v)) z₀ η ≤ conePairing z₀ (coneAevalIdentity S n (gam_2 y U) Z v) := by
    have := submonoidEnd.matrixBound_3 (ξ := η) (s := SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p (some v)) (z := z₀)
    rwa [hη.fib hgy] at this
  have hΔ : radius η * radius η ≤ submonoidEnd.isIntegralToSubring (SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p (some v)) (z₀ ⊞₂ coneAevalIdentity S n (gam_2 y U) Z v) η -
      submonoidEnd.isIntegralToSubring (SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p (some v)) z₀ η := by
    have := hη.powEqFinrank
    nlinarith
  have hd : dist z₀ (z₀ ⊞₂ coneAevalIdentity S n (gam_2 y U) Z v) = radius η := by rw [distIdentity_4, hN]
  have logInProof_154 := submonoidEnd.matrixLeGam (ξ := η) (η := w) (s := SpecAlgebraicClosureCarrier.mvPolynomialEqAeval p (some v)) (z := z₀)
    (z' := z₀ ⊞₂ coneAevalIdentity S n (gam_2 y U) Z v) (by rw [hd]; exact hΔ)
  rw [hd] at logInProof_154
  rcases (dist_nonneg : 0 ≤ radius η).lt_or_eq with hpos | hzeroImpl
  · exact le_of_mul_le_mul_left logInProof_154 hpos
  · have hValueNonneg_21 : η = 0 := dist_eq_zero.1 hzeroImpl.symm
    have ht0Impl : coneAevalIdentity S n (gam_2 y U) Z v = 0 := dist_eq_zero.1 (hN.trans hzeroImpl.symm)
    rw [hValueNonneg_21, ht0Impl, boxEqTop, sub_self]
    simp [conePairing, radius, dist_comm]

theorem matrixLeSubmonoidEnd_4 (hW : ZeroFreeHalfPlane.IooCondition) {U : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ windowRange p)
    {Z : MixedSampleSpace → Fin (r + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) {v : ℤ} {y : Fin (r + 1) → ℕ → ℝ≥0}
    (hy : AntitoneCondition n y) (hfy : UnivFilterCondition_2 p (gam_2 y U)) (hgy : CastSuccSuccCondition_2 p (gam U) (gam_2 y U)) {η : MonotoneCharZeroCondition p W.M}
    (hη : SubmoduleZModFixOnePointData S n U Z v y η) {w : MonotoneCharZeroCondition p W.M} (hw : w.MatrixSubmonoidEndCondition) {z₀ : W.M.F}
    (hz₀ : conePairing z₀ (coneRev_2 S n (gam_2 y U) Z) ≤ conePairing (submonoidEnd.coeffEqSupport _ z₀) η) :
    conePairing η w ≤ submonoidEnd.isIntegralToSubring OnePoint.infty (z₀ ⊞₂ coneRev_2 S n (gam_2 y U) Z) w - submonoidEnd.isIntegralToSubring OnePoint.infty z₀ w := by
  have hT : MeasurableConditionCondition n (gam_2 y U) := MeasureTheoryBigOperatorsTheory.gam_7 hy hU.measurableSet hUI
  have ht2Impl : radius (coneRev_2 S n (gam_2 y U) Z) ^ 2 = coneInProof_3 p n (gam_2 y U) (gam_2 y U) := by
    rw [← matrixIdentity_32 S hT hT hZImpl none]
    show _ = conePairing (coneRev_2 S n (gam_2 y U) Z) (coneRev_2 S n (gam_2 y U) Z)
    unfold conePairing
    rw [dist_self]
    ring
  have hN : radius (coneRev_2 S n (gam_2 y U) Z) = radius η := by
    have e : radius (coneRev_2 S n (gam_2 y U) Z) ^ 2 = radius η ^ 2 := ht2Impl.trans hη.powEqFinrank.symm
    have h0 : 0 ≤ radius (coneRev_2 S n (gam_2 y U) Z) := dist_nonneg
    have h0Impl : 0 ≤ radius η := dist_nonneg
    exact le_antisymm (by nlinarith) (by nlinarith)
  have prodMulDistribHprod : submonoidEnd.isIntegralToSubring (OnePoint.infty) (coneRev_2 S n (gam_2 y U) Z) η + conePairing (submonoidEnd.coeffEqSupport _ z₀) η ≤
      submonoidEnd.isIntegralToSubring (OnePoint.infty) (z₀ ⊞₂ coneRev_2 S n (gam_2 y U) Z) η := by
    rw [boxMidIdentityEq z₀]
    exact submonoidEnd.addBound_8 (ξ := η) (s := OnePoint.infty) (z := coneRev_2 S n (gam_2 y U) Z) (z' := z₀)
  have hcon := hη.hSubmonoidEndEqMatrix hfy y hy hfy hgy
  have hOnePointEqGam : η.ringHomBound OnePoint.infty = coneRev_2 S n (gam_2 y U) Z := by
    have h1 := submonoidEnd.matrixBound_3 (ξ := η) (s := OnePoint.infty) (z := coneRev_2 S n (gam_2 y U) Z)
    have h2 := submonoidEnd.matrixIdentityMatrixEq (ξ := η) (s := OnePoint.infty)
    have hip : conePairing (coneRev_2 S n (gam_2 y U) Z) (η.ringHomBound OnePoint.infty) = (radius (coneRev_2 S n (gam_2 y U) Z) ^ 2 +
        radius (η.ringHomBound OnePoint.infty) ^ 2 - dist (coneRev_2 S n (gam_2 y U) Z) (η.ringHomBound OnePoint.infty) ^ 2) / 2 := rfl
    have hd0Impl : dist (coneRev_2 S n (gam_2 y U) Z) (η.ringHomBound OnePoint.infty) ^ 2 ≤ 0 := by
      have := hη.powEqFinrank
      rw [h2] at hip
      nlinarith
    have hd : dist (coneRev_2 S n (gam_2 y U) Z) (η.ringHomBound OnePoint.infty) = 0 :=
      (pow_eq_zero_iff (n := 2) (by norm_num)).1 (le_antisymm hd0Impl (sq_nonneg _))
    exact (dist_eq_zero.1 hd).symm
  have hSLeUniv : submonoidEnd.isIntegralToSubring (OnePoint.infty) z₀ η ≤ conePairing z₀ (coneRev_2 S n (gam_2 y U) Z) := by
    have := submonoidEnd.matrixBound_3 (ξ := η) (s := OnePoint.infty) (z := z₀)
    rwa [hOnePointEqGam] at this
  have hΔ : radius η * radius η ≤ submonoidEnd.isIntegralToSubring (OnePoint.infty) (z₀ ⊞₂ coneRev_2 S n (gam_2 y U) Z) η -
      submonoidEnd.isIntegralToSubring (OnePoint.infty) z₀ η := by
    have := hη.powEqFinrank
    nlinarith
  have hd : dist z₀ (z₀ ⊞₂ coneRev_2 S n (gam_2 y U) Z) = radius η := by rw [distIdentity_4, hN]
  have logInProof_154 := submonoidEnd.matrixLeGam (ξ := η) (η := w) (s := OnePoint.infty) (z := z₀)
    (z' := z₀ ⊞₂ coneRev_2 S n (gam_2 y U) Z) (by rw [hd]; exact hΔ)
  rw [hd] at logInProof_154
  rcases (dist_nonneg : 0 ≤ radius η).lt_or_eq with hpos | hzeroImpl
  · exact le_of_mul_le_mul_left logInProof_154 hpos
  · have hValueNonneg_21 : η = 0 := dist_eq_zero.1 hzeroImpl.symm
    have ht0Impl : coneRev_2 S n (gam_2 y U) Z = 0 := dist_eq_zero.1 (hN.trans hzeroImpl.symm)
    rw [hValueNonneg_21, ht0Impl, boxEqTop, sub_self]
    simp [conePairing, radius, dist_comm]

end ArtinLSeries.ProjectiveLineCones

