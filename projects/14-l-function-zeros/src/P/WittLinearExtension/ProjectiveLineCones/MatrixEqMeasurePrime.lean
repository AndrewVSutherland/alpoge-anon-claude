module
public import P.WittLinearExtension.ProjectiveLineCones.MvPolynomialEqAeval
public import P.WittLinearExtension.ProjectiveLineCones.ToNNRealGt
public import P.WittLinearExtension.TeichmullerFibres.AddIdentity
public import P.ResidueGeometry.FiltrationSystems.MeasurePrimeLeMatrix
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.LowLam
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.FixFlat
public import P.LogMeasureWeights.ConePointAverages.YMemSubfield
public import P.PrimeDigitModels.WeightApproximation.MeasurePrimeIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory.RangeOneSumRangeOneTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

omit [W.IsDense] in
theorem measurePrimeIdentity_52 (t : ℝ≥0) :
    weightInner p (t • gam U) (gam U) = (t : ℝ) * weightInner p (gam U) (gam U) := by
  unfold weightInner
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem spanRangeEqGam (hUI : U ⊆ windowRange p) (E : MixedSampleSpace → ZMod (p ^ 1)) :
    ZeroFreeHalfPlane.spanRange S 1 (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (gam U)) E = S.G (gam U) 1 1 E := by
  have hd := ZeroFreeHalfPlane.Cone.zModIdentity_57 (p := p) (gam U) 0 0
  have hc : ZeroFreeHalfPlane.aevalEqRange p (gam U) = gam U := by
    simpa using ZeroFreeHalfPlane.Cone.AntitoneNatOfSuccLeHantiTheory.gamIdentity_2 hUI (1 : ℝ≥0)
  simp only [if_pos rfl, hc] at hd
  rw [ZeroFreeHalfPlane.Cone.spanRangeEqSpan, Finset.range_one, SupportSingleSubsetIsDenseTheory.spanIdentity_8, hd]
  simp

theorem wittVectorEqConeRev (hW : ZeroFreeHalfPlane.IooCondition) (hUo : IsOpen U) (hUI : U ⊆ windowRange p) (hok : SubringLamCondition p (gam U) lam)
    (v : SpecAlgebraicClosureCarrier) :
    S.wittVector_4 (gam U) ι (low p 0 (r + 1)) = coneRev S 1 (fun _ => ZeroFreeHalfPlane.Cone.coneInProof_2 1 (gam U)) (dNotMemAdjoin ι r) v := by
  classical
  have hst : ZeroFreeHalfPlane.MeasurableCondition 1 (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (gam U)) :=
    ZeroFreeHalfPlane.Cone.AntitoneNatOfSuccLeHantiTheory.measurableConditionGam (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  rw [coneIdentity_7 S (fun _ => hst) (fun _ => rfl) (subgroupZModFinrankIdentity (ι := ι)) v, IioEqRangeMapValEmbeddingUnivTheory.wittVectorEqSpan S hok.pf (r + 1)]
  obtain ⟨ℒ, coneInProof_45, hmem, -, -⟩ := S.matrixEqZero_5 (n := 1) (E := fun α ω => dNotMemAdjoin ι r ω α) (subgroupZModFinrankIdentity (ι := ι))
  have hu : ∀ i < r + 1, (fun l : ℕ => S.G (gam U) (0 + 1) (0 + 1) (isHomogeneousIdentity ι (basisVec l : VectorModPow p 0))) i ∈ ℒ := by
    intro i hi
    have h := hmem ⟨i, hi⟩ _ (ZeroFreeHalfPlane.Cone.coneSpanRange_2 S hst (E := fun ω => dNotMemAdjoin ι r ω ⟨i, hi⟩))
    rw [spanRangeEqGam S hUI] at h
    exact h
  refine (IndepIsDenseTheory.spanIdentity_31 coneInProof_45 hu).trans ?_
  unfold ZeroFreeHalfPlane.Cone.lNeCard
  refine IndepIsDenseTheory.spanIdentity fun α _ => ?_
  rw [spanRangeEqGam S hUI]
  rfl

theorem matrixEqMeasurePrime_5 (hW : ZeroFreeHalfPlane.IooCondition) (hUo : IsOpen U) (hUI : U ⊆ windowRange p) (hok : SubringLamCondition p (gam U) lam) (v : SpecAlgebraicClosureCarrier) :
    conePairing (coneRev S 1 (coneInProof_6 r 1 (gam U)) (dNotMemAdjoin ι r) v) (S.wittVector_4 (gam U) ι (low p 0 (r + 1))) =
      (∑ i : Fin (r + 1), ((r : ℝ) - i)) * weightInner p (gam U) (gam U) := by
  have hst : ZeroFreeHalfPlane.MeasurableCondition 1 (ZeroFreeHalfPlane.Cone.coneInProof_2 1 (gam U)) :=
    ZeroFreeHalfPlane.Cone.AntitoneNatOfSuccLeHantiTheory.measurableConditionGam (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have hb := coneGam (p := p) (r := r) hW hUo hUI
  have hc : ZeroFreeHalfPlane.aevalEqRange p (gam U) = gam U := by
    simpa using ZeroFreeHalfPlane.Cone.AntitoneNatOfSuccLeHantiTheory.gamIdentity_2 hUI (1 : ℝ≥0)
  rw [wittVectorEqConeRev S hW hUo hUI hok v, matrixIdentity_32 S hb (fun _ => hst) (subgroupZModFinrankIdentity (ι := ι)) v, coneInProof_3,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e0 : coneInProof_6 r 1 (gam U) i 0 = ((r - (i : ℕ) : ℕ) : ℝ≥0) • gam U := by
    funext μ
    simp [coneInProof_6, ZeroFreeHalfPlane.Cone.coneInProof_2, nsmul_eq_mul]
  have e1 : ZeroFreeHalfPlane.Cone.coneInProof_2 1 (gam U) 0 = gam U := by
    simp [ZeroFreeHalfPlane.Cone.coneInProof_2]
  rw [ZeroFreeHalfPlane.Cone.cardEqT, Finset.sum_range_one, e0, e1, ZeroFreeHalfPlane.Cone.AntitoneNatOfSuccLeHantiTheory.gamIdentity_2 hUI, hc,
    measurePrimeIdentity_52]
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
  rw [NNReal.coe_natCast, Nat.cast_sub hi]

end ArtinLSeries.ProjectiveLineCones.IsOpenIsDenseTheory.RangeOneSumRangeOneTheory
