module
public import P.WittLinearExtension.ProjectiveLineCones.MvPolynomialEqAeval
public import P.WittLinearExtension.ProjectiveLineCones.ToNNRealGt
public import P.WittLinearExtension.ProjectiveLineCones.SpanRangeGam
public import P.WittLinearExtension.ProjectiveLineCones.MatrixEqMeasurePrime
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.ResidueGeometry.FiltrationSystems.MeasurePrimeLeMatrix
public import P.ResidueGeometry.AdaptedBases.FgSpanSingletonIsCompl
public import P.Framework.SubmoduleSystems.CAT0Geometry.ProdMkLeftHn
public import P.Framework.SubmoduleSystems.FiniteMassSystems.ShiftIsCompl

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

omit [W.IsDense] in
theorem measurePrimeIdentity_44 (t : ℝ≥0) :
    weightInner p (t • gam U) (t • gam U) = (t : ℝ) ^ 2 * weightInner p (gam U) (gam U) := by
  unfold weightInner
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem coneRevEqMeasurePrime (hW : ZeroFreeHalfPlane.IooCondition) (hUo : IsOpen U) (hUI : U ⊆ windowRange p) (v : SpecAlgebraicClosureCarrier) :
    radius (coneRev S 1 (coneInProof_6 r 1 (gam U)) (dNotMemAdjoin ι r) v) ^ 2 =
      (∑ i : Fin (r + 1), ((r : ℝ) - i) ^ 2) * weightInner p (gam U) (gam U) := by
  have hb := coneGam (p := p) (r := r) hW hUo hUI
  rw [← matrixEqPow, matrixIdentity_32 S hb hb (subgroupZModFinrankIdentity (ι := ι)) v, coneInProof_3, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : coneInProof_6 r 1 (gam U) i = ((r - (i : ℕ) : ℕ) : ℝ≥0) • ZeroFreeHalfPlane.Cone.coneInProof_2 1 (gam U) := by
    funext k μ
    simp only [coneInProof_6, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  have e0 : (((r - (i : ℕ) : ℕ) : ℝ≥0) • ZeroFreeHalfPlane.Cone.coneInProof_2 1 (gam U)) 0 = ((r - (i : ℕ) : ℕ) : ℝ≥0) • gam U := by
    funext μ
    simp [ZeroFreeHalfPlane.Cone.coneInProof_2]
  rw [e, ZeroFreeHalfPlane.Cone.cardEqT, Finset.sum_range_one, e0, ZeroFreeHalfPlane.Cone.AntitoneNatOfSuccLeHantiTheory.gamIdentity_2 hUI, measurePrimeIdentity_44]
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
  rw [NNReal.coe_natCast, Nat.cast_sub hi]

theorem lamEqMatrixZMod (hW : ZeroFreeHalfPlane.IooCondition) (hUo : IsOpen U) (hUI : U ⊆ windowRange p) (hok : SubringLamCondition p (gam U) lam) (v : SpecAlgebraicClosureCarrier) :
    radius (mvPolynomialEqAeval S U lam ι r v) ^ 2 = (∑ i, matrixZMod r i ^ 2) * weightInner p (gam U) (gam U) := by
  have ihInProof_2 := (S.wittVectorLow_2 (ι := ι) hok 0 (r + 1)).1
  have edgeInProof_6 := spanRangeGam S (r := r) (ι := ι) hW hUo hUI hok v
  have hparImpl := (ihInProof_2.symm.sEqStep _).1 edgeInProof_6
  have hT := coneRevEqMeasurePrime S (ι := ι) (r := r) hW hUo hUI v
  have updateInProof_20 := RangeOneSumRangeOneTheory.matrixEqMeasurePrime_5 S (r := r) (ι := ι) hW hUo hUI hok v
  have hNZ := (matrixIdentity_21 (show S.wittVector_4 (gam U) ι (low p 0 (r + 1)) ⊞₂ S.spanRange_6 (gam U) lam ι 0 (r + 1) = 0 from ihInProof_2)).1
  have hZImpl := (S.lamInProof_23 (ι := ι) (m := 0) hok).powEqBot (lowInProof (r + 1))
  rw [S.lamEqWittVector (lam := lam) (lowInProof (r + 1)), IioEqRangeMapValEmbeddingUnivTheory.lowEqAdd, botEqSum (fun _ => le_rfl),
    ← IioEqRangeMapValEmbeddingUnivTheory.lowEqAdd] at hZImpl
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hZImpl
  unfold mvPolynomialEqAeval
  rw [powEqMatrix, ← matrixEqPow (((r : ℝ≥0) / 2) • _), matrixIdentity_9, matrixEqPow, matrixIdentity_2, hT, hNZ, hZImpl]
  have hadmImpl : conePairing (coneRev S 1 (coneInProof_6 r 1 (gam U)) (dNotMemAdjoin ι r) v) (S.spanRange_6 (gam U) lam ι 0 (r + 1)) =
      -((∑ i : Fin (r + 1), ((r : ℝ) - i)) * weightInner p (gam U) (gam U)) := by
    linarith
  rw [hadmImpl]
  have hρ : ∑ i, matrixZMod r i ^ 2 =
      ∑ i : Fin (r + 1), ((r : ℝ) - i) ^ 2 - r * ∑ i : Fin (r + 1), ((r : ℝ) - i) + (r + 1) * ((r : ℝ) / 2) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hc : (r + 1 : ℝ) * ((r : ℝ) / 2) ^ 2 = ∑ _i : Fin (r + 1), ((r : ℝ) / 2) ^ 2 := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [hc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [matrixZMod]
    ring
  rw [hρ]
  push_cast
  ring

end ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory
