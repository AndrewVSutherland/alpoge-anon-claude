module

public import P.ResidueBoxFamilies.FamilyClosenessBounds.IndepCondition
public import P.ResidueBoxFamilies.UniformVariables.DistLeMul
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.DistIdentity
public import P.ResidueBoxFamilies.FamilyClosenessBounds.LogBound
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.LogBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.TilesHXTheory.TilesConstSmulTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ResidueFamilyEstimates ArtinLSeries.InvLeInvAddLeftTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {grImpl : TendstoFinsetSumCondition} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

namespace ModEqSubModSubLeftTheory

theorem zModIdentity_285 {Q : ℕ} (y : ZMod q) :
    ((((-1 - y).val : ℤ)) : ZMod Q) = (q : ZMod Q) - 1 - (((y.val : ℤ)) : ZMod Q) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hm1 : ((-1 : ZMod q)).val = q - 1 := by
    have e : (-1 : ZMod q) = ((q - 1 : ℕ) : ZMod q) := by
      rw [Nat.cast_sub hq, ZMod.natCast_self]
      ring
    rw [e, ZMod.val_cast_of_lt (by omega)]
  have h := ZMod.val_add y (-1 - y)
  rw [show y + (-1 - y) = -1 by ring, hm1] at h
  have hy := ZMod.val_lt y
  have hz := ZMod.val_lt (-1 - y)
  have hsum : (-1 - y).val + y.val + 1 = q := by
    by_cases hs : y.val + (-1 - y).val < q
    · rw [Nat.mod_eq_of_lt hs] at h
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
      omega
  have hc := congrArg (Nat.cast : ℕ → ZMod Q) hsum
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at hc
  rw [Int.cast_natCast, Int.cast_natCast]
  linear_combination hc

end ModEqSubModSubLeftTheory

theorem distLeAdd_47 (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {a : ℕ → ℝ → ℝ≥0} {Q : ℕ} [NeZero Q] (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : w.AtTopMeasureCondition sc Q a) {ζ : NeZeroFamZModCellData w sc q a} (hζ : ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ)
    {Y : MixedSampleSpace → ZMod q} (hY : IsUniformLocal Y) :
    dist (ζ.Y fun o => -1 - Y o) (ζ.Y Y) ≤ 2 / sc.T + 100 * sc.e := by
  classical
  have hT0Impl : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have hLogIdentity_174 : Real.log Q ≤ sc.T / 2 := by
    have h1 := HinnerInvEqOneDivTheory.powBoundInProof_133 hT
    have h0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hT0Impl _
    linarith
  obtain ⟨B, hB, matrixInProof_88⟩ := isRatLeSqrt (ZMod Q) hY.1
  obtain ⟨hIndepMatrix_2, hIndepMatrix⟩ := Indep.mvPolynomialDvdAeval hY matrixInProof_88.symm fun _ : ZMod Q => Equiv.subLeft (-1 : ZMod q)
  obtain ⟨Y', updateLimUnder⟩ : ∃ Y' : MixedSampleSpace → ZMod q, Y' = fun o => -1 - Y o := ⟨_, rfl⟩
  have hSubLeft : IsUniformLocal Y' := by rw [updateLimUnder]; exact hIndepMatrix_2
  have hIndepIdentity_152 : Indep Y' B := by rw [updateLimUnder]; exact hIndepMatrix
  obtain ⟨hZModEqBy_2, hIndepMatrix_3⟩ := Indep.mvPolynomialDvdAeval hB matrixInProof_88 fun _ : ZMod q => Equiv.subLeft (1 - (q : ZMod Q))
  obtain ⟨B', hLogHeight_13⟩ : ∃ B' : MixedSampleSpace → ZMod Q, B' = fun o => 1 - (q : ZMod Q) - B o := ⟨_, rfl⟩
  have hSubLeft_2 : IsUniformLocal B' := by rw [hLogHeight_13]; exact hZModEqBy_2
  have hIndepIdentity_122 : Indep B' Y := by rw [hLogHeight_13]; exact hIndepMatrix_3
  obtain ⟨hOneIdentity_15, -⟩ := Indep.mvPolynomialDvdAeval hSubLeft_2 hIndepIdentity_122 fun y : ZMod q => Equiv.addRight (((y.val : ℤ)) : ZMod Q)
  have hElimIdentity_22 : IsUniformLocal (mvPolynomialPolynomial_2 B' (lieLeNorm Y)) := hOneIdentity_15
  have hIndepIffIdentity_28 : IsUniformLocal (pairVariables B' Y) := indepIff.2 ⟨hSubLeft_2, hY, hIndepIdentity_122⟩
  have hIndepIffIdentity_30 : IsUniformLocal (pairVariables B Y') := indepIff.2 ⟨hB, hSubLeft, hIndepIdentity_152.symm⟩
  have hshift : mvPolynomialPolynomial_2 B (lieLeNorm Y') = fun o => -(mvPolynomialPolynomial_2 B' (lieLeNorm Y) o) := by
    rw [updateLimUnder, hLogHeight_13]
    funext o
    simp only [mvPolynomialPolynomial_2, lieLeNorm]
    rw [ModEqSubModSubLeftTheory.zModIdentity_285]
    ring
  have logHeightInProof_10 : entropyFiltration w.A.toGaussianGeometry B' = entropyFiltration w.A.toGaussianGeometry B := by
    refine leAntisymmSetoidBoundEq (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · rw [hLogHeight_13]
      exact congrArg (fun b => 1 - (q : ZMod Q) - b) h
    · rw [hLogHeight_13] at h
      simpa only [sub_right_inj] using h
  set MvPolynomialSubringCondition_2 := entropyFiltration w.A.toGaussianGeometry B with distCone
  have c1 : dist (_J.Y (mvPolynomialPolynomial_2 B (lieLeNorm Y')) ⊞₂ MvPolynomialSubringCondition_2) (ζ.Y Y' ⊞₂ MvPolynomialSubringCondition_2) ≤ 1 / sc.T := ζ.cell Q hQ hLogIdentity_174 _J B Y' hIndepIffIdentity_30
  have c2 := ζ.cell Q hQ hLogIdentity_174 _J B' Y hIndepIffIdentity_28
  rw [logHeightInProof_10] at c2
  have c3Impl := distLeMul_58 hT hLogLePow_11 _J hElimIdentity_22
  rw [← hshift] at c3Impl
  have hDistEqBy : dist (_J.Y (mvPolynomialPolynomial_2 B (lieLeNorm Y')) ⊞₂ MvPolynomialSubringCondition_2) (_J.Y (mvPolynomialPolynomial_2 B' (lieLeNorm Y)) ⊞₂ MvPolynomialSubringCondition_2) ≤ 100 * sc.e := by
    refine (distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact c3Impl
  have key : dist (ζ.Y Y' ⊞₂ MvPolynomialSubringCondition_2) (ζ.Y Y ⊞₂ MvPolynomialSubringCondition_2) ≤ 2 / sc.T + 100 * sc.e := by
    have t := dist_triangle4 (ζ.Y Y' ⊞₂ MvPolynomialSubringCondition_2) (_J.Y (mvPolynomialPolynomial_2 B (lieLeNorm Y')) ⊞₂ MvPolynomialSubringCondition_2) (_J.Y (mvPolynomialPolynomial_2 B' (lieLeNorm Y)) ⊞₂ MvPolynomialSubringCondition_2)
      (ζ.Y Y ⊞₂ MvPolynomialSubringCondition_2)
    rw [dist_comm] at c1
    have h2 : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    rw [h2]
    linarith
  have hByIdentity_617 : IsDeterminedBy Y' Y := by
    intro ω ω' h
    rw [updateLimUnder]
    exact congrArg (fun y => -1 - y) h
  have fx : IsFixedByStabilizer Y (ζ.Y Y') := LeSqrtPowLePowIffLeftTheory.submoduleMatrix_45 hByIdentity_617 (ζ.fix Y' hSubLeft)
  have fx' : IsFixedByStabilizer Y (ζ.Y Y) := ζ.fix Y hY
  have hc := distIdentity_89 (w := w) matrixInProof_88.symm (ζ.mean Y' hSubLeft) (ζ.mean Y hY) fx fx' (submoduleMatrix_3 hB.1)
  rw [hc, updateLimUnder] at key
  exact key

end ArtinLSeries.CoefficientNets.TilesHXTheory.TilesConstSmulTheory
