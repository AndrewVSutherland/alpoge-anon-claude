module

public import P.ResidueConePoints.ProfileSpans.IntermediateFieldGt
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
import P.ResidueConePoints.ProfileSpans.OfBlowupDataOfSeq
import P.ResidueConePoints.ProfileSpans.SqrtBound
import P.ResidueConePoints.ProfileSpans.ValuePos
import P.WittLinearExtension.TeichmullerFibres.MatrixZMod
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.MatrixIdentity
import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.MatrixDerivationCondition
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.ResidueConePoints.ProfileSpans.ArtinLSeries

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.IsSaturatedImpl.ValRevEqOneOfDvdOneTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 ArtinLSeries.ProjectiveLineCones ArtinLSeries.IsSaturatedImpl ArtinLSeries.MatrixCommuteCondition

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (S : PrimePowerFiltrationSystem D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

private def toNNRealInProof_25 (m k : ℕ) (f : ℝ → ℕ) : FinSignTypeAttributeData m :=
  fun i j μ => if j < f μ then μ.toNNReal * ((m - (i : ℕ) + k : ℕ) : ℝ≥0) else 0

private def elimInr_47 (m k : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) : FinSignTypeAttributeData m :=
  fun i j μ => if j < f μ then (4 * (ϖ : ℝ) - μ).toNNReal * ((m - (i : ℕ) + k : ℕ) : ℝ≥0) else 0

private def cardInProof_68 (m : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) : FinSignTypeAttributeData m :=
  fun i j μ => if j < f μ then ϖ * ((3 * (m - (i : ℕ)) : ℕ) : ℝ≥0) else 0

private theorem addEqCard_4 : (ϖ • artinLSeriesIsSaturated (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) f) = cardInProof_68 m ϖ f := by
  funext i j μ
  simp only [cardInProof_68, artinLSeriesIsSaturated, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  unfold ArtinLSeries.IsSaturatedImpl.adjoinEqTop
  by_cases h : j < f μ <;> simp [h]

private theorem toNNRealInProof_21 (hf : OfSupportFiniteCoeCondition p n ϖ f) : MeasurableConditionCondition n (toNNRealInProof_25 m k f) :=
  measurableMeasurableLt hf _ (fun _ => measurable_id.real_toNNReal.mul_const _) ((4 * ϖ) * ((m + k : ℕ) : ℝ≥0))
    fun i μ h => by
      have hμ := iccMembership_10 hf h
      gcongr
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by have := hμ.1; have := ϖ.2; linarith)]
        push_cast; exact hμ.2
      · exact_mod_cast (by omega)

private theorem elimInr_74 (hf : OfSupportFiniteCoeCondition p n ϖ f) : MeasurableConditionCondition n (elimInr_47 m k ϖ f) :=
  measurableMeasurableLt hf _ (fun _ => (measurable_const.sub measurable_id).real_toNNReal.mul_const _)
    ((4 * ϖ) * ((m + k : ℕ) : ℝ≥0))
    fun i μ h => by
      have hμ := iccMembership_10 hf h
      gcongr
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith [hμ.2])]
        push_cast; have := hμ.1; linarith [ϖ.2]
      · exact_mod_cast (by omega)

private theorem cardInProof_108 (hf : OfSupportFiniteCoeCondition p n ϖ f) : MeasurableConditionCondition n (cardInProof_68 m ϖ f) :=
  measurableMeasurableLt hf _ (fun _ => measurable_const) (ϖ * ((3 * m : ℕ) : ℝ≥0))
    fun i μ _ => by gcongr; exact_mod_cast (by omega)

private theorem toNNRealInProof_20 : UnivFilterCondition_2 p (toNNRealInProof_25 m k f) := by
  intro i j μ _
  simp only [toNNRealInProof_25, Fin.val_succ, Fin.val_castSucc]
  split_ifs
  · gcongr; omega
  · exact le_rfl

private theorem elimInr_78 : UnivFilterCondition_2 p (elimInr_47 m k ϖ f) := by
  intro i j μ _
  simp only [elimInr_47, Fin.val_succ, Fin.val_castSucc]
  split_ifs
  · gcongr; omega
  · exact le_rfl

private theorem toNNRealBound_12 (i : Fin m) (l : ℕ) (μ : ℝ) :
    toNNRealInProof_25 m k f i.castSucc l μ ≤ toNNRealInProof_25 m k f i.succ l μ + μ.toNNReal := by
  simp only [toNNRealInProof_25, Fin.val_succ, Fin.val_castSucc]
  split_ifs
  · have e : m - (i : ℕ) + k = (m - ((i : ℕ) + 1) + k) + 1 := by omega
    rw [e, Nat.cast_succ, mul_add, mul_one]
  · simp

private theorem cardBound_278 (hf : OfSupportFiniteCoeCondition p n ϖ f) (i : Fin m) (l : ℕ) (μ : ℝ) :
    cardInProof_68 m ϖ f i.castSucc l μ ≤ cardInProof_68 m ϖ f i.succ l μ + μ.toNNReal := by
  simp only [cardInProof_68, Fin.val_succ, Fin.val_castSucc]
  split_ifs with h
  · have hμ := iccMembership_10 hf (by omega : 0 < f μ)
    have e : 3 * (m - (i : ℕ)) = 3 * (m - ((i : ℕ) + 1)) + 3 := by omega
    have h3 : 3 * ϖ ≤ μ.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by have := hμ.1; have := ϖ.2; linarith)]
      push_cast; exact hμ.1
    rw [e, Nat.cast_add, mul_add]
    gcongr
    calc ϖ * ((3 : ℕ) : ℝ≥0) = 3 * ϖ := by push_cast; ring
      _ ≤ μ.toNNReal := h3
  · simp

open Classical in
private def aevalLam (m k : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) (v : OnePoint (ZMod p)) : FinSignTypeAttributeData m :=
  if v = OnePoint.infty then toNNRealInProof_25 m k f else cardInProof_68 m ϖ f

open Classical in
private def onePointInfty_10 (m k : ℕ) (ϖ : ℝ≥0) (f : ℝ → ℕ) (v : OnePoint (ZMod p)) : FinSignTypeAttributeData m :=
  if v = OnePoint.infty then elimInr_47 m k ϖ f else 0

private def lift (p : ℕ) (v : OnePoint (ZMod p)) : SpecAlgebraicClosureCarrier :=
  Option.elim v none fun a => some (if a = -1 then -1 else if a = -2 then -2 else ((ZMod.val a : ℕ) : ℤ))

private theorem liftEqV (v : OnePoint (ZMod p)) : (lift p v).idealInclusion p = v := by
  rcases v with _ | a
  · rfl
  · simp only [lift, Option.elim, SpecAlgebraicClosureCarrier.idealInclusion]
    split_ifs with h1 h2
    · subst h1; push_cast; rfl
    · subst h2; push_cast; rfl
    · simp only [Int.cast_natCast, ZMod.natCast_zmod_val]; rfl

private theorem zModDistinct_13 : ((-1 : ℤ) : ZMod p) ≠ ((-2 : ℤ) : ZMod p) := by
  intro h
  have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub (-1) (-2) p).1 h
  have h2 : (p : ℤ) ∣ 1 := by have := h1.neg_right; simpa using this
  have h3 := Int.eq_one_of_dvd_one (by positivity) h2
  have := (Fact.out : p.Prime).one_lt
  omega

private theorem submoduleMatrix_180 : SubmoduleMatrixSubmoduleSize (0 : W.M.F) := ⟨∅, ArithmeticProofFramework.ResidueGeometry.MvPolynomialReflMoveIntegerCases.submoduleMatrix_12 _⟩

private theorem coneIdentity_36 {Z : MixedSampleSpace → Fin (m + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) (v : ℤ) :
    coneAevalIdentity S n (0 : FinSignTypeAttributeData m) Z v = 0 := by
  unfold coneAevalIdentity
  have h0 : (0 : FinSignTypeAttributeData m) = (0 : ℝ≥0) • (0 : FinSignTypeAttributeData m) := (_root_.zero_smul ℝ≥0 (0 : FinSignTypeAttributeData m)).symm
  rw [h0, ZeroFreeHalfPlane.Cone.coreIdentityConeEq S (fun _ => measurableConstLeRfl _) 0 (ArtinLSeries.ProjectiveLineCones.PrimeCharPCondition_5.aevalIdentityGt hZImpl _), RadialMetricAction.valueEqZero_3]

private theorem addEqToNNReal (hf : OfSupportFiniteCoeCondition p n ϖ f) :
    (ϖ • artinLSeriesIsSaturated (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) f) = toNNRealInProof_25 m k f + elimInr_47 m k ϖ f := by
  funext i j μ
  simp only [artinLSeriesIsSaturated, Pi.smul_apply, Pi.add_apply, toNNRealInProof_25, elimInr_47]
  simp only [ArtinLSeries.IsSaturatedImpl.adjoinEqTop, smul_eq_mul, nsmul_eq_mul]
  by_cases h : j < f μ
  · simp only [h, if_true, mul_one]
    have hμ := iccMembership_10 hf (by omega : 0 < f μ)
    rw [← NNReal.coe_inj]
    push_cast
    rw [Real.coe_toNNReal _ (by have := hμ.1; have := ϖ.2; linarith),
      Real.coe_toNNReal _ (by linarith [hμ.2])]
    ring
  · simp [h]

private theorem zModDistinct_15 : (-2 : ZMod p) ≠ -1 := fun h =>
  zModDistinct_13 (by push_cast; exact h.symm)

private theorem coneRevEqAdd (hf : OfSupportFiniteCoeCondition p n ϖ f) {Z : MixedSampleSpace → Fin (m + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) :
    ∀ v ∈ onePointZMod_3 p, (coneRev S n (aevalLam m k ϖ f v) Z (lift p v) ⊞₂ coneRev S n (onePointInfty_10 m k ϖ f v) Z (lift p v) ⊞₂
      (0 : W.M.F)) = onePointZMod_8 S n (ϖ • artinLSeriesIsSaturated (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) f)
        (ϖ • artinLSeriesIsSaturated (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) f)
        (ϖ • artinLSeriesIsSaturated (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) f) Z v := by
  intro v hvImpl
  rw [addEqCard_4]
  simp only [onePointZMod_3, Finset.mem_insert, Finset.mem_singleton] at hvImpl
  rcases hvImpl with rfl | rfl | rfl
  · have hne1 : SpecAlgebraicClosureCarrier.idealInclusion p (some (-1)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
    have hIdealInclusionDistinct_2 : SpecAlgebraicClosureCarrier.idealInclusion p (some (-1)) ≠ SpecAlgebraicClosureCarrier.idealInclusion p none := hne1
    have hne2 : SpecAlgebraicClosureCarrier.idealInclusion p (some (-1)) ≠ SpecAlgebraicClosureCarrier.idealInclusion p (some (-2)) := fun h =>
      zModDistinct_13 (Option.some_injective _ h)
    have hl : lift p (SpecAlgebraicClosureCarrier.idealInclusion p (some (-1))) = some (-1) := by
      simp only [lift, Option.elim, SpecAlgebraicClosureCarrier.idealInclusion]
      push_cast
      rw [if_pos rfl]
    rw [show aevalLam m k ϖ f (SpecAlgebraicClosureCarrier.idealInclusion p (some (-1))) = cardInProof_68 m ϖ f from if_neg hne1,
      show onePointInfty_10 m k ϖ f (SpecAlgebraicClosureCarrier.idealInclusion p (some (-1))) = 0 from if_neg hne1, hl]
    simp only [onePointZMod_8, if_neg hIdealInclusionDistinct_2, if_neg hne2, coneRev, coneIdentity_36 S hZImpl, RadialMetricAction.boxEqTop]
  · have hne1 : SpecAlgebraicClosureCarrier.idealInclusion p (some (-2)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
    have hIdealInclusionDistinct_2 : SpecAlgebraicClosureCarrier.idealInclusion p (some (-2)) ≠ SpecAlgebraicClosureCarrier.idealInclusion p none := hne1
    have hl : lift p (SpecAlgebraicClosureCarrier.idealInclusion p (some (-2))) = some (-2) := by
      simp only [lift, Option.elim, SpecAlgebraicClosureCarrier.idealInclusion]
      push_cast
      rw [if_neg zModDistinct_15, if_pos rfl]
    rw [show aevalLam m k ϖ f (SpecAlgebraicClosureCarrier.idealInclusion p (some (-2))) = cardInProof_68 m ϖ f from if_neg hne1,
      show onePointInfty_10 m k ϖ f (SpecAlgebraicClosureCarrier.idealInclusion p (some (-2))) = 0 from if_neg hne1, hl]
    simp only [onePointZMod_8, if_neg hIdealInclusionDistinct_2, coneRev, coneIdentity_36 S hZImpl, RadialMetricAction.boxEqTop, ite_true]
  · rw [show aevalLam m k ϖ f (SpecAlgebraicClosureCarrier.idealInclusion p none) = toNNRealInProof_25 m k f from if_pos rfl,
      show onePointInfty_10 m k ϖ f (SpecAlgebraicClosureCarrier.idealInclusion p none) = elimInr_47 m k ϖ f from if_pos rfl,
      show lift p (SpecAlgebraicClosureCarrier.idealInclusion p none) = none from rfl]
    simp only [onePointZMod_8, coneRev, RadialMetricAction.boxEqTop]
    rw [addEqToNNReal hf]
    unfold coneRev_2
    exact (ZeroFreeHalfPlane.Cone.addIdentity_18 S (fun α => toNNRealInProof_21 hf _) (fun α => elimInr_74 hf _) hZImpl).symm

private theorem evalLeRoots (hf : OfSupportFiniteCoeCondition p n ϖ f) (hmkImpl : m + k = r) (μ : ℝ) :
    (∑ i, ∑ j ∈ Finset.range n, (ZeroFreeHalfPlane.aevalEqRange p (cardInProof_68 m ϖ f i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (polynomialInProof_3 r m k f i j) μ : ℝ))
    + (∑ i, ∑ j ∈ Finset.range n, (ZeroFreeHalfPlane.aevalEqRange p (cardInProof_68 m ϖ f i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (polynomialInProof_3 r m k f i j) μ : ℝ))
    + (∑ i, ∑ j ∈ Finset.range n, (ZeroFreeHalfPlane.aevalEqRange p (toNNRealInProof_25 m k f i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (polynomialInProof_3 r m k f i j) μ : ℝ))
    + (∑ i, ∑ j ∈ Finset.range n,
        (ZeroFreeHalfPlane.aevalEqRange p ((elimInr_47 m k ϖ f ∘ Fin.rev) i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (polynomialInProof_3 r m k f i j) μ : ℝ))
    - 2 * ∑ i, ArtinLSeries.ProjectiveLineCones.matrixZMod m i * ∑ j ∈ Finset.range n,
        (ZeroFreeHalfPlane.aevalEqRange p (polynomialInProof_3 r m k f i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (fun μ : ℝ => μ.toNNReal) μ : ℝ)
    - (ϖ : ℝ) * (∑ i, ∑ j ∈ Finset.range n,
        (ZeroFreeHalfPlane.aevalEqRange p (polynomialInProof_3 r m k f i j) μ : ℝ) * (ZeroFreeHalfPlane.aevalEqRange p (polynomialInProof_3 r m k f i j) μ : ℝ)) = 0 := by
  by_cases hμ : μ ∈ windowRange p
  · simp only [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_mem hμ]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_).trans
      (rangeEqZero_12 m n (f μ) (hf.le μ) (fun ν => (ϖ : ℝ) * ((5 * r - k + (m - ν) : ℕ) : ℝ)))
    simp only [cardInProof_68, toNNRealInProof_25, elimInr_47, polynomialInProof_3, Function.comp_apply, Fin.val_rev, ArtinLSeries.ProjectiveLineCones.matrixZMod]
    by_cases h : (i : ℕ) + j < f μ
    · have hj : j < f μ := by omega
      have hI := iccMembership_10       hf (by omega : 0 < f μ)
      have hi : (i : ℕ) ≤ m := by omega
      have ht : m - ((i : ℕ) + j) ≤ m := Nat.sub_le _ _
      have h0 : 0 ≤ μ := by have := hI.1; have := ϖ.2; linarith
      have h4 : 0 ≤ 4 * (ϖ : ℝ) - μ := by linarith [hI.2]
      simp only [h, hj, if_true,
        show m - (m + 1 - ((i : ℕ) + 1)) + k = (i : ℕ) + k by omega,
        show 5 * r - k + (m - (i : ℕ) - j) = 5 * m + 4 * k + (m - ((i : ℕ) + j)) by omega,
        show 5 * r - k + (m - ((i : ℕ) + j)) = 5 * m + 4 * k + (m - ((i : ℕ) + j)) by omega]
      have hA : ((m - (i : ℕ) : ℕ) : ℝ) = (m : ℝ) - ((i : ℕ) : ℝ) := Nat.cast_sub hi
      have hB : ((m - (m - ((i : ℕ) + j)) : ℕ) : ℝ) = (m : ℝ) - ((m - ((i : ℕ) + j) : ℕ) : ℝ) :=
        Nat.cast_sub ht
      generalize m - ((i : ℕ) + j) = t at hB ⊢
      generalize m - (i : ℕ) = a at hA ⊢
      generalize m - t = b at hB ⊢
      push_cast
      rw [hA, hB, Real.coe_toNNReal _ h0, Real.coe_toNNReal _ h4]
      ring
    · simp [h]
  · simp [ZeroFreeHalfPlane.aevalEqRange, Set.indicator_of_notMem hμ]

private theorem sMemEval (hW : ZeroFreeHalfPlane.IooCondition) (hf : OfSupportFiniteCoeCondition p n ϖ f) (hmkImpl : m + k = r) :
    coneInProof_3 p n (cardInProof_68 m ϖ f) (polynomialInProof_3 r m k f) + coneInProof_3 p n (cardInProof_68 m ϖ f) (polynomialInProof_3 r m k f) +
      coneInProof_3 p n (toNNRealInProof_25 m k f) (polynomialInProof_3 r m k f) + coneRev_3 p n (elimInr_47 m k ϖ f) (polynomialInProof_3 r m k f) - matrixZModRange p n (polynomialInProof_3 r m k f) =
      ϖ * coneInProof_3 p n (polynomialInProof_3 r m k f) (polynomialInProof_3 r m k f) := by
  have hP : MeasurableConditionCondition n (polynomialInProof_3 r m k f) := polynomialInProof_13 hf
  have hInrEqElim : MeasurableConditionCondition n (elimInr_47 m k ϖ f ∘ Fin.rev) := fun i => elimInr_74 hf _
  rw [coneRevEqCone, coneEqRange_3 (cardInProof_108 hf) hP, coneEqRange_3 (toNNRealInProof_21 hf) hP, coneEqRange_3 hInrEqElim hP,
    artinLSeriesIdentity hW hP, coneEqRange_3 hP hP]
  exact measureIdentity_36 (integrableGtRange (cardInProof_108 hf) hP) (integrableGtRange (toNNRealInProof_21 hf) hP) (integrableGtRange hInrEqElim hP)
    (integrableGtArtinLSeries hW hP) (integrableGtRange hP hP) _ (evalLeRoots hf hmkImpl)

theorem coneLeMatrix_6 (hW : ZeroFreeHalfPlane.IooCondition) (hp : 7 ≤ p) (hn : 1 ≤ n) (hϖ : 0 < ϖ) (hf : OfSupportFiniteCoeCondition p n ϖ f)
    (hmkImpl : m + k = r) {Z : MixedSampleSpace → Fin (m + 1) → ZMod (p ^ n)} (hZImpl : IsUniformLocal Z) :
    coneInProof_3 p n (polynomialInProof_3 r m k f) (polynomialInProof_3 r m k f) ≤ conePairing (existsDetNatAbs S n ϖ m k f Z) (coneAevalIdentity S n (polynomialInProof_3 r m k f) Z 0) := by
  classical
  have hPdimT : MeasurableConditionCondition n (polynomialInProof_3 r m k f) := polynomialInProof_13 hf
  have hy : ∀ v : OnePoint (ZMod p), MeasurableConditionCondition n (aevalLam m k ϖ f v) := by
    intro v
    by_cases hvImpl : v = OnePoint.infty
    · rw [aevalLam, if_pos hvImpl]; exact toNNRealInProof_21 hf
    · rw [aevalLam, if_neg hvImpl]; exact cardInProof_108 hf
  have hy₀ : ∀ v : OnePoint (ZMod p), MeasurableConditionCondition n (onePointInfty_10 m k ϖ f v) := by
    intro v
    by_cases hvImpl : v = OnePoint.infty
    · rw [onePointInfty_10, if_pos hvImpl]; exact elimInr_74 hf
    · rw [onePointInfty_10, if_neg hvImpl]; exact measurableConstLeRfl
  have hyyInProof_2 : ∀ v : OnePoint (ZMod p), UnivFilterCondition_2 p (onePointInfty_10 m k ϖ f v) := by
    intro v
    by_cases hvImpl : v = OnePoint.infty
    · rw [onePointInfty_10, if_pos hvImpl]; exact elimInr_78
    · rw [onePointInfty_10, if_neg hvImpl]; exact fun _ _ _ _ => le_rfl
  have hMatrixBound : ∀ (v : OnePoint (ZMod p)) (i : Fin m) (l : ℕ), ∀ μ ∈ windowRange p, (∃ i' l', polynomialInProof_3 r m k f i' l' μ ≠ 0) →
      aevalLam m k ϖ f v i.castSucc l μ ≤ aevalLam m k ϖ f v i.succ l μ + μ.toNNReal := by
    intro v i l μ _ _
    by_cases hvImpl : v = OnePoint.infty
    · rw [aevalLam, if_pos hvImpl]; exact toNNRealBound_12 i l μ
    · rw [aevalLam, if_neg hvImpl]; exact cardBound_278 hf i l μ
  have hEqInProof_57 : ∀ v : OnePoint (ZMod p), lift p v = none → UnivFilterCondition_2 p (aevalLam m k ϖ f v) := fun v hvImpl => by
    have : v = OnePoint.infty := by rw [← liftEqV v, hvImpl]; rfl
    subst this
    rw [aevalLam, if_pos rfl]
    exact toNNRealInProof_20
  have key := coneLeMatrix_2 S hW hn hZImpl hPdimT polynomialInProof_38 (onePointZMod_3 p) (aevalLam m k ϖ f) (onePointInfty_10 m k ϖ f) hy hy₀
    hyyInProof_2 hMatrixBound (lift p) (lift p) liftEqV liftEqV hEqInProof_57 (fun _ => (0 : W.M.F)) (fun _ => submoduleMatrix_180) (some 0)
  have hlab := ArithmeticProofFramework.ResidueGeometry.memMapInvFunEq (C := onePointZMod_3 p) (coneRevEqAdd S (k := k) hf hZImpl) (SpecAlgebraicClosureCarrier.idealInclusion p (some 0))
  have hsum : ∑ v ∈ onePointZMod_3 p, (coneInProof_3 p n (aevalLam m k ϖ f v) (polynomialInProof_3 r m k f) + coneRev_3 p n (onePointInfty_10 m k ϖ f v) (polynomialInProof_3 r m k f))
      - matrixZModRange p n (polynomialInProof_3 r m k f) = ϖ * coneInProof_3 p n (polynomialInProof_3 r m k f) (polynomialInProof_3 r m k f) := by
    have hne1 : SpecAlgebraicClosureCarrier.idealInclusion p (some (-1)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
    have hne2 : SpecAlgebraicClosureCarrier.idealInclusion p (some (-2)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
    have hIdealInclusionDistinct : SpecAlgebraicClosureCarrier.idealInclusion p (some (-1)) ≠ SpecAlgebraicClosureCarrier.idealInclusion p (some (-2)) := fun h =>
      zModDistinct_13 (Option.some_injective _ h)
    have hN : onePointZMod_3 p = {SpecAlgebraicClosureCarrier.idealInclusion p (some (-1)), SpecAlgebraicClosureCarrier.idealInclusion p (some (-2)), SpecAlgebraicClosureCarrier.idealInclusion p none} := by
      ext x; simp [onePointZMod_3]
    have h1 : SpecAlgebraicClosureCarrier.idealInclusion p (some (-1)) ∉ ({SpecAlgebraicClosureCarrier.idealInclusion p (some (-2)), SpecAlgebraicClosureCarrier.idealInclusion p none} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hIdealInclusionDistinct, hne1⟩
    have h2 : SpecAlgebraicClosureCarrier.idealInclusion p (some (-2)) ∉ ({SpecAlgebraicClosureCarrier.idealInclusion p none} : Finset (OnePoint (ZMod p))) := by
      simp only [Finset.mem_singleton]
      exact hne2
    rw [hN, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton,
      show aevalLam m k ϖ f (SpecAlgebraicClosureCarrier.idealInclusion p (some (-1))) = cardInProof_68 m ϖ f from if_neg hne1,
      show onePointInfty_10 m k ϖ f (SpecAlgebraicClosureCarrier.idealInclusion p (some (-1))) = 0 from if_neg hne1,
      show aevalLam m k ϖ f (SpecAlgebraicClosureCarrier.idealInclusion p (some (-2))) = cardInProof_68 m ϖ f from if_neg hne2,
      show onePointInfty_10 m k ϖ f (SpecAlgebraicClosureCarrier.idealInclusion p (some (-2))) = 0 from if_neg hne2,
      show aevalLam m k ϖ f (SpecAlgebraicClosureCarrier.idealInclusion p none) = toNNRealInProof_25 m k f from if_pos rfl,
      show onePointInfty_10 m k ϖ f (SpecAlgebraicClosureCarrier.idealInclusion p none) = elimInr_47 m k ϖ f from if_pos rfl, coneRevEqZero]
    have := sMemEval hW hf hmkImpl
    linarith
  rw [hsum] at key
  have valuationAlgebraMap_7 : (0 : ℝ) < (ϖ : ℝ) := by exact_mod_cast hϖ
  unfold existsDetNatAbs
  rw [RadialMetricAction.matrixIdentity_4, ← hlab, NNReal.coe_inv, ← div_eq_inv_mul, le_div_iff₀ valuationAlgebraMap_7]
  calc coneInProof_3 p n (polynomialInProof_3 r m k f) (polynomialInProof_3 r m k f) * ϖ = ϖ * coneInProof_3 p n (polynomialInProof_3 r m k f) (polynomialInProof_3 r m k f) := mul_comm _ _
    _ ≤ _ := key

end ArtinLSeries.IsSaturatedImpl.ValRevEqOneOfDvdOneTheory
