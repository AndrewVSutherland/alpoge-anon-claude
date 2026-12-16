import P.LocalDegreesAtPrimes.ImageDefectBasics.PrimesRelCondition
import P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.Const
import P.LocalDegreesAtPrimes.ImageDefectBasics.FinCoeInjective
import P.GaussianGeometryEstimates.ShearFamilies.ArithmeticFilter3
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod ArithmeticProofFramework.BinaryForms

namespace PrimesSupportMonomialCondition_7

variable (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k)

theorem subEqZero_5 (ℓ : Nat.Primes) (n : A.X ℓ) : A.B.grpOverPrimes ℓ (⊥ : A.M.Sub Unit) n = 0 := by
  rw [NumberFieldPrimesPlaceDegData.grpOverPrimes, A.B.hGrpOverIdentity_2, (A.natDegreeNeEval_2 ℓ).subEqBot, ClosedSubmoduleSystem.subEqZero_2 n.pt.2]

theorem subEqZero_4 (ℓ : Nat.Primes) {n : A.X ℓ} (hn : (A.natDegreeNeEval_2 ℓ).integralIdentity n = 0) :
    A.B.grpOverPrimes ℓ (⊤ : A.M.Sub Unit) n = 0 := by
  have top := ClosedSubmoduleSystem.cardIdentity_6 (ι := Unit) n.pt.2
  rw [ClosedSubmoduleSystem.nIdentity] at top
  rw [NumberFieldPrimesPlaceDegData.grpOverPrimes, A.B.hGrpOverIdentity_2, (A.natDegreeNeEval_2 ℓ).subIdentity_2, top]
  exact mul_eq_zero_of_right _ hn

theorem iocIdentity_3 (ℓ : Nat.Primes) {y : A.M.F} {R : ℕ} (hy : IsIntegerStepWithin y R) {n : A.X ℓ}
    (hn : (A.natDegreeNeEval_2 ℓ).integralIdentity n = 0) :
    (A.natDegreeNeEval_2 ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.B.grpOverPrimes ℓ (y.step i) n := by
  rw [(A.natDegreeNeEval_2 ℓ).grpOverIdentity_2 y ((supportMonomialIff.2 hy).finiteDimensionalFieldRange one_pos) n hn]
  simp only [← A.B.hGrpOverIdentity_2]
  exact hy.stepEqIoc (fun S => A.B.grpOverPrimes ℓ S n) (subEqZero_5 A ℓ n) (subEqZero_4 A ℓ hn)

theorem matrixIdentity_728 (u : ℤ) (e : ℕ) : intMatrixCast A.F (PadicValIntPureTheory.ev u e) = monomialRow ((u : A.F), 1) e := by
  ext r i
  simp [monomialRow]

theorem iocEqRange_3 (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.sumR : ℤ)) E.sumR, f (E.sectionCoeffCountAt i) =
    ∑ e ∈ Finset.range (2 * E.sumR), f (e + 1) := by
  refine Finset.sum_nbij' (fun i => (E.sumR - i).toNat) (fun e => E.sumR - e) ?_ ?_ ?_ ?_ fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range, Data.sectionCoeffCountAt, Int.ceil_intCast] at *
  all_goals first | (intros; omega) | (congr 1; omega)

theorem rangeEqSum_2 : ∑ e ∈ Finset.range (2 * E.sumR), E.matrixZMod (e + 1) = E.sumR + ∑ v, (E.z v).firstMoment := by
  have largeImpl := E.addEqSum_2 0
  have zero : FiniteMassSubmoduleSystem.rank (E.sections 0) = 0 := by rw [SubmoduleSystem.Sub.sIdentity_2 (E.sections 0) ⊥, FiniteMassSubmoduleSystem.rank_bot]
  rw [zero_add (2 * E.sumR)] at largeImpl
  refine (Finset.sum_range_sub (fun e => FiniteMassSubmoduleSystem.rank (E.sections e)) _).trans ?_
  rw [zero, largeImpl, A.eNNRealLeMetric, Finset.sum_add_distrib]
  simp [Data.sumR, add_comm]

theorem valueEqZero_243 (z : A.M.F) (R : ℕ) : (E.saturatedHull 0).matrixLimUnder 1 z R = 0 := by
  have e : E.saturatedHull 0 = SaturatedFamily.const ⊥ := SaturatedFamily.ext
      (funext fun e' => (E.botIdentity_3 e').trans (SaturatedFamily.constEqBot_2 e').symm)
  rw [e, SaturatedFamily.matrixLimUnder, SaturatedFamily.constIdentity _ (by simp), SaturatedFamily.constIdentity_3, subEqBot_6, bot_inf_eq, FiniteMassSubmoduleSystem.rank_bot,
      FiniteMassSubmoduleSystem.rank_bot,
    mul_zero, sub_zero]

theorem topConstEq {z : A.M.F} {R : ℕ} (hz : IsIntegerStepWithin z R) {e : ℕ} (he : 2 * E.sumR < e) :
    (E.saturatedHull e).matrixLimUnder 1 z R = z.firstMoment := by
  have top : E.saturatedHull e = SaturatedFamily.const ⊤ := SaturatedFamily.ext
      (funext fun e' => (E.topIdentity_5 he e').trans (SaturatedFamily.constEqTop e').symm)
  rw [top, SaturatedFamily.matrixLimUnder, SaturatedFamily.constIdentity _ (by simp), SaturatedFamily.constIdentity_3, subEqTop, top_inf_eq, mulEqPrime, sumIdentity_7,
    Fin.sum_univ_eq_sum_range fun i => FiniteMassSubmoduleSystem.rank (z.step (R - i)), ← hz.addEqRange, FiniteMassSubmoduleSystem.mass,
        add_sub_cancel_right]

theorem massEqRange {z : A.M.F} {R : ℕ} (hz : IsIntegerStepWithin z R) : (E.h A.eNNRealLeMetric).matrixLimUnder 1 z R =
    ∑ e ∈ Finset.range (2 * E.sumR), (E.saturatedHull (e + 1)).matrixLimUnder 1 z R - E.sumR * z.firstMoment := by
  have ae : (fun a : ℝ => (E.saturatedHull (E.sectionCoeffCountAt a)).matrixLimUnder 1 z R - if a < 0 then z.firstMoment else 0) =ᵐ[volume]
      fun a => (E.saturatedHull (E.sectionCoeffCountAt a)).matrixLimUnder 1 z R - if a ≤ 0 then z.firstMoment else 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a (ha : a ≠ 0)
    simp only [le_iff_lt_or_eq, ha, or_false]
  have count : ∑ i ∈ Finset.Ioc (-(E.sumR : ℤ)) E.sumR, (if (i : ℝ) ≤ 0 then z.firstMoment else 0) =
      E.sumR * z.firstMoment := by
    have : (Finset.Ioc (-(E.sumR : ℤ)) E.sumR).filter (fun i : ℤ => (i : ℝ) ≤ 0) =
        Finset.Ioc (-(E.sumR : ℤ)) 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]
      omega
    rw [← Finset.sum_filter, this]
    simp
  refine (integral_congr_ae ae).trans ?_
  rw [integralEqIoc one_pos (r := E.sumR) (fun a => ?_) (fun a ha => ?_) fun a ha => ?_]
  · simp only [mul_one, one_mul]
    rw [Finset.sum_sub_distrib, count, iocEqRange_3 A E fun e => (E.saturatedHull e).matrixLimUnder 1 z R]
  · simp only [div_one, one_mul, Data.sectionCoeffCountAt, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_nonpos]
  · have : ⌈a⌉ ≤ -(E.sumR : ℤ) := Int.ceil_le.2 (by simpa using ha)
    rw [topConstEq A E hz (by rw [Data.sectionCoeffCountAt]; omega), ite_eq_left (ha.trans (by simp)),
        sub_self]
  · have : (E.sumR : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [show E.sectionCoeffCountAt a = 0 by rw [Data.sectionCoeffCountAt]; omega, valueEqZero_243,
      ite_eq_right (not_le.2 (lt_of_le_of_lt (by positivity) ha)), sub_self]

end PrimesSupportMonomialCondition_7

open PrimesSupportMonomialCondition_7 in
theorem finLab (h : PrimesSupportMonomialCondition) : PrimesSupportMonomialCondition_7 := by
  intro A k E ℓ u z R h₀ hu hoff fin hz
  have lab := E.onePointInfty hoff.1
  rw [E.stepIdentityUnusedVariablesEq hoff] at lab
  have steps := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * E.sumR)) =>
    h A E ℓ h₀ hu hoff fin hz (e + 1)
  rw [iocIdentity_3 A ℓ lab ((A.natDegreeNeEval_2 ℓ).integralIdentityIdentity _ 0).2.1]
  simp only [E.stepEqComapDistinct hoff, ← matrixIdentity_728]
  rw [iocEqRange_3 A E fun e => A.B.grpOverPrimes ℓ ((E.sections e).map (intMatrixCast A.F (PadicValIntPureTheory.ev u e))) _,
      massEqRange A E hz, rangeToReal]
  refine le_trans (le_of_eq ?_) steps
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum,
    rangeEqSum_2 A E]
  ring

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms RadialMetricAction ArithmeticProofFramework.SubmoduleSystem.Sub Arithmetic.AllDegreesForm

theorem matrixDet_13 : SupportMonomialStepCondition_2 := by
  intro A k E s j hk hs
  set g : Matrix (Fin 2) (Fin 2) A.F := !![1, -s; 0, 1] with hg
  have det : g.det ≠ 0 := by simp [hg, Matrix.det_fin_two]
  have pt : onePointMatrix g = (s, 1) := by simp [hg, onePointMatrix]
  have idx : E.sectionCoeffCountAt ((E.sumR : ℝ) - j) = j + 1 := by
    rw [Data.sectionCoeffCountAt, show ((E.sumR : ℝ) - j : ℝ) =
        ((E.sumR - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  have supportMemIdeal := submoduleInProof_28.stepBoundInProof_8 E.toData hk det (pt ▸ hs) ((E.sumR : ℝ) - j) (j + 1)
  rw [pt, E.stepIdentityUnusedVariablesEq hs, show E.saturatedFiltration.step ((E.sumR : ℝ) - j) =
      E.saturatedHull (j + 1) from congrArg E.saturatedHull idx] at supportMemIdeal
  have one : trunc A.F (j + 1) (j + 1) = 1 := by
    ext a b
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have low : (E.sections (j + 1)).comap (symPowMatrix g (j + 1)) ≤ (E.saturatedHull (j + 1)).supportMemIdeal g (j + 1) :=
    le_iSup_of_le (j + 1) (by rw [one, SubmoduleSystem.Sub.matrixEqS]; exact monotoneSetoid _ (E.leRflMonotoneLe le_rfl))
  have unit := (matrixNeZero_2 det (j + 1)).isUnit
  have back : E.sections (j + 1) = ((E.sections (j + 1)).comap (symPowMatrix g (j + 1))).map
      (symPowMatrix g (j + 1)) := by
    rw [comapSubmoduleIdentity (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), comapEqV,
      Matrix.mul_nonsing_inv _ unit, comapIffValuation_4]
  refine back.le.trans (monoIdentity _ ((low.trans supportMemIdeal).trans (subTopUniqueLe fun i => L2Filtration.anti _ ?_)))
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesRelCondition

theorem matrixIdentity_324 {R : Type} [CommRing R] {ι : Type} [Fintype ι] (a : R)
    (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => a) * t = a • t := by
  ext x i
  simp [Matrix.mul_apply]

theorem matrixIdentity_387 {R : Type} [CommRing R] (a b : R) :
    (Matrix.of fun _ _ : Unit => a * b) = (Matrix.of fun _ _ : Unit => a) * Matrix.of fun _ _ :
        Unit => b := by
  ext x y
  simp [Matrix.mul_apply]

theorem supportMonomialEqMatrix {R : Type} [CommRing R] (a : R) (e : ℕ) :
    BinaryForms.monomialRow (a, 1) e = ∑ i : Fin e, a ^ (i : ℕ) • BinaryForms.coordImpl R e i := by
  ext x c
  simp [BinaryForms.monomialRow, BinaryForms.coordImpl, Matrix.sum_apply, Fin.val_inj]

theorem supportMonomialBound_2 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {e : ℕ} (V : Fin e → M.Sub Unit)
    (i : Fin e) :
    (BinaryForms.piSubspace V).map (BinaryForms.coordImpl K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (BinaryForms.iffEquivIdentity V x).1 hx i
  convert hx' using 1
  funext k
  simp [arithmeticActionEqSum, BinaryForms.coordImpl, Fin.val_inj]

variable (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes)

theorem opSupSupEqRightLe {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.idealMvPowerSeries) {S S' : (A.natDegreeNeEval_2 ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

theorem grpOverBound_7 {ι : Type} [Fintype ι] (t : Matrix Unit ι A.idealMvPowerSeries) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.grpOver ℓ S) ≤ (A.natDegreeNeEval_2 ℓ).T.o := by
  refine (A.B.matrixSub_2 ℓ t S).trans ?_
  rw [← (A.natDegreeNeEval_2 ℓ).subIdentity_2, ← A.B.hGrpOverIdentity_2]
  exact (A.B.grpOver ℓ).mono le_top

theorem matrixLeV (a : A.idealMvPowerSeries) (V : A.M.Sub Unit) :
    V.map (mvPolynomialFractionRing (Matrix.of fun _ _ : Unit => a)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : arithmeticAction A.M.W (mvPolynomialFractionRing (Matrix.of fun _ _ : Unit => a)) x = (a : A.F) • x := by
    funext k
    simp [arithmeticActionEqSum]
  rw [e]
  exact V.1.smul_mem _ hx

end PrimesRelCondition

open PrimesRelCondition in
theorem hsSub : ∀ (h : SupportMonomialStepCondition_2), PrimesRelCondition := by
  intro h A k E ℓ s u j G hk hs hus h₀ hs'
  set V : Fin (j + 1) → A.M.Sub Unit := fun i =>
      (E.ringHomBound ((s : A.F), 1)).step ((E.sumR : ℝ) - j - (i : ℕ) * k)
  set Y := A.B.grpOver ℓ ((E.ringHomBound ((s : A.F), 1)).step ((E.sumR : ℝ) - j - G * k)) ⊔
    A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.natDegreeNeEval_2 ℓ).T.o
  set g : Matrix (Fin 2) (Fin 2) A.idealMvPowerSeries := !![1, s; 0, 1]
  set C : Fin (j + 1) → Matrix Unit (Fin (j + 1)) A.idealMvPowerSeries :=
      fun i => BinaryForms.coordImpl A.idealMvPowerSeries (j + 1) i * BinaryForms.symPowMatrix g (j + 1)
  have hΓ := h A E (s : A.F) j hk hs'
  have coef : ∀ i, A.B.op ℓ (C i) (A.B.grpOver ℓ (E.sections (j + 1))) ≤ A.B.grpOver ℓ (V i) := by
    intro i
    refine (A.B.matrixSub_2 ℓ _ _).trans ((A.B.grpOver ℓ).mono ((SubmoduleSystem.Sub.monoIdentity _ hΓ).trans ?_))
    have hg : (!![1, -(s : A.F); 0, 1] : Matrix (Fin 2) (Fin 2) A.F) * g.map
        (algebraMap A.idealMvPowerSeries A.F) = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
    have hc : (BinaryForms.coordImpl A.idealMvPowerSeries (j + 1) i).map (algebraMap A.idealMvPowerSeries A.F) = BinaryForms.coordImpl A.F (j + 1) i := by
      ext x c
      simp [BinaryForms.coordImpl, apply_ite (algebraMap A.idealMvPowerSeries A.F)]
    have ht : mvPolynomialFractionRing (C i) * BinaryForms.symPowMatrix !![1, -(s : A.F); 0, 1] (j + 1) =
        BinaryForms.coordImpl A.F (j + 1) i := by
      rw [mvPolynomialFractionRing, Matrix.map_mul, hc, BinaryForms.matrixIdentity_35, Matrix.mul_assoc, ← BinaryForms.matrixIdentity_16, hg,
          BinaryForms.matrixEqOne_3,
        Matrix.mul_one]
    rw [SubmoduleSystem.Sub.hIdentity, ht]
    exact supportMonomialBound_2 _ i
  have logHeightLeFinrank : intMatrixCast A.idealMvPowerSeries (PadicValIntPureTheory.ev 0 (j + 1)) =
      ∑ i : Fin (j + 1), (Matrix.of fun _ _ : Unit => (-s) ^ (i : ℕ)) * C i := by
    have h1 : BinaryForms.symPowMatrix !![1, -s; 0, 1] (j + 1) * BinaryForms.symPowMatrix g (j + 1) = 1 := by
      rw [← BinaryForms.matrixIdentity_16]
      have : g * !![1, -s; 0, 1] = 1 := by
        ext a b
        fin_cases a <;> fin_cases b <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, BinaryForms.matrixEqOne_3]
    have h0 : intMatrixCast A.idealMvPowerSeries (PadicValIntPureTheory.ev 0 (j + 1)) = BinaryForms.monomialRow ((0 : A.idealMvPowerSeries), 1) (j + 1) := by
      simpa [intMatrixCast] using BinaryForms.matrixIdentity_69 (Int.castRingHom A.idealMvPowerSeries) ((0 : ℤ), (1 : ℤ)) (j + 1)
    calc intMatrixCast A.idealMvPowerSeries (PadicValIntPureTheory.ev 0 (j + 1))
        = BinaryForms.monomialRow ((0 : A.idealMvPowerSeries), 1) (j + 1) * BinaryForms.symPowMatrix !![1, -s; 0, 1] (j + 1) * BinaryForms.symPowMatrix g
            (j + 1) := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one, h0]
      _ = BinaryForms.monomialRow (-s, 1) (j + 1) * BinaryForms.symPowMatrix g (j + 1) := by
          rw [BinaryForms.matrixIdentity_38]
          simp
      _ = _ := by
          rw [supportMonomialEqMatrix, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, matrixIdentity_324]
  have key : (A.B.grpOver ℓ (E.sections (j + 1))).map (PadicValIntPureTheory.ev 0 (j + 1)) ≤ Y := by
    rw [← A.B.matrixInProof_101, logHeightLeFinrank]
    refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.grpOver ℓ (E.sections (j + 1))) ≤ Y)
      (fun a b ha hb => (A.B.op_add ℓ a b _).trans (sup_le ha hb)) ?_ fun i _ => ?_
    · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => u ^ G : Matrix Unit Unit A.idealMvPowerSeries))
          (o := Fin (j + 1)),
        A.B.op_mul]
      exact le_sup_of_le_right (opSupSupEqRightLe A ℓ _ (grpOverBound_7 A ℓ _ _))
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · rw [A.B.op_mul]
      refine le_sup_of_le_left ((opSupSupEqRightLe A ℓ _ (coef i)).trans ((A.B.matrixSub_2 ℓ _ _).trans
        ((A.B.grpOver ℓ).mono ((matrixLeV A _ _).trans (L2Filtration.anti _ ?_)))))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have hk0Impl : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨b, hb⟩ : u ^ G ∣ (-s) ^ (i : ℕ) :=
        (pow_dvd_pow_of_dvd (dvd_neg.2 hus) G).trans (pow_dvd_pow _ hi)
      rw [hb, matrixIdentity_387, Matrix.mul_assoc, A.B.op_mul, A.B.op_mul]
      refine le_sup_of_le_right (opSupSupEqRightLe A ℓ _ ?_)
      rw [← A.B.op_mul]
      exact grpOverBound_7 A ℓ _ _
  have e0 : (E.ringHomBound (0, 1)).step ((E.sumR : ℝ) - j) =
      (E.sections (j + 1)).map (intMatrixCast A.F (PadicValIntPureTheory.ev 0 (j + 1))) := by
    rw [RedDisjointEmptyLeftTheory.stepEqAdd E.toData h₀ j]
    congr 1
    simpa [intMatrixCast] using (BinaryForms.matrixIdentity_69 (Int.castRingHom A.F) ((0 : ℤ), (1 : ℤ)) (j + 1)).symm
  calc (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ ((E.ringHomBound (0, 1)).step ((E.sumR : ℝ) - j))) Y
      ≤ (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ ((E.ringHomBound (0, 1)).step ((E.sumR : ℝ) - j)))
          ((A.B.grpOver ℓ (E.sections (j + 1))).map (PadicValIntPureTheory.ev 0 (j + 1))) +
        (A.natDegreeNeEval_2 ℓ).T.rel ((A.B.grpOver ℓ (E.sections (j + 1))).map (PadicValIntPureTheory.ev 0 (j + 1))) Y :=
        MeasuredSubmoduleSystem.relBound_2 _ _ _ _
    _ = A.B.relGrpOver ℓ (PadicValIntPureTheory.ev 0 (j + 1)) (E.sections (j + 1)) := by
        rw [(A.natDegreeNeEval_2 ℓ).T.rel_eq_zero_of_le key, add_zero, e0]
        rfl

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace KposCeilNatCastTheory

theorem powEqRange_2 (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) {p : A.F × A.F} (hp : E.subalgebraMvPolynomial p) :
    radius (E.ringHomBound p).shiftByNegFirstMoment ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * E.sumR), FiniteMassSubmoduleSystem.rank (E.sections (e + 1)) -
        (2 * E.sumR + 1) * ∑ v, (E.z v).firstMoment - E.sumR *
            (E.sumR + 1) * A.M.mass - (∑ v, (E.z v).firstMoment) ^ 2 := by
  have a := BinaryForms.Data.rangeEqSum E.toData hp.1
  have b := BinaryForms.Data.sumIdentity_3 E.toData hp.1
  rw [BinaryForms.Data.stepIdentityUnusedVariablesEq E.toData hp] at a b
  have hm : totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  rw [L2Filtration.powIdentity_3 hm, b]
  linarith

theorem sqrtSqValueNonnegEq (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) {p p' : A.F × A.F} (hp : E.subalgebraMvPolynomial p)
    (hp' : E.subalgebraMvPolynomial p') :
    radius (E.ringHomBound p).shiftByNegFirstMoment = radius (E.ringHomBound p').shiftByNegFirstMoment := by
  rw [← Real.sqrt_sq (valueNonneg (E.ringHomBound p).shiftByNegFirstMoment), ← Real.sqrt_sq (valueNonneg (E.ringHomBound p').shiftByNegFirstMoment),
    powEqRange_2 A E hp, powEqRange_2 A E hp']

end KposCeilNatCastTheory

open KposCeilNatCastTheory in
theorem kposSupportMonomial (hclosedInProof : PadicValIntENNRealTheory.PrimesLogCondition_4) (hOneIdentity_19 : PadicValIntENNRealTheory.PrimesSupportMonomialCondition_7) : PrimesLogCondition_5 := by
  intro A k R H N z C hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hCardLeR : C.E.sumR = k * R := by simp [BinaryForms.Data.sumR, C.range]
  have hs0 : ∀ v, (0 : A.idealMvPowerSeries) ≠ N v := fun v h => by
    have e : (0 : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have hAlgebraicClosureIdentity_2 : C.E.subalgebraMvPolynomial (0, 1) := by simpa using SubBigOperatorsTheory.SupportMonomialCondition_3.existsMvPolynomialAeval C hs0
  have powMemSubmodule_2 : A.RangeStepCondition (C.E.ringHomBound (0, 1)) := by
    simpa [SubmoduleMaskElimMaskData.MvPolynomialPolynomialConstBallData.ringHomBound] using SubBigOperatorsTheory.SupportMonomialCondition_3.fin C hs0
  have isIntegralInProof_15 : BinaryForms.IsIntegerStepWithin (C.E.ringHomBound (0, 1)) (k * R) := by
    simpa [SubmoduleMaskElimMaskData.MvPolynomialPolynomialConstBallData.ringHomBound] using SubBigOperatorsTheory.SupportMonomialCondition_3.mulGeValuation C hs0
  refine ⟨PadicValIntENNRealTheory.rangeToReal A C.E, ⟨fun ℓ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg,
      fun s => ?_⟩,
    fun q m => ?_⟩
  · refine (hclosedInProof A C.E hAlgebraicClosureIdentity_2 s).trans ?_
    have hD := A.valueNonneg_4 powMemSubmodule_2
    have differentiableOnEqExp : 0 ≤ Real.log (2 * H * (k * R : ℝ)) := by
      have h := Real.log_natCast_nonneg (2 * H * (k * R))
      push_cast at h
      exact h
    simp only [logInProof_6, C.lab, hCardLeR, C.diteEqLeftConstEq]
    push_cast
    nlinarith [mul_nonneg (sq_nonneg ((k : ℝ) * R)) differentiableOnEqExp]
  have := Fact.mk q.2
  set u : ℤ := (((q : ℕ) ^ m : ℕ) : ℤ) with hu
  have vMemSubmodule_2 : (0 : ℤ) < u := by rw [hu]; exact_mod_cast pow_pos q.2.pos m
  have hvu : padicValInt q u = m := by rw [hu, padicValInt.of_nat, padicValNat.prime_pow]
  have hsuImpl : ∀ v, (((q : ℕ) ^ m : ℕ) : A.idealMvPowerSeries) ≠ N v := fun v h => by
    have e : (((q : ℕ) ^ m : ℕ) : ℤ) = N v := by exact_mod_cast h
    linarith [hN v]
  have hKposInProof : C.E.subalgebraMvPolynomial ((u : A.F), 1) := by simpa [hu] using SubBigOperatorsTheory.SupportMonomialCondition_3.existsMvPolynomialAeval C hsuImpl
  have e0 : C.ringHomBound 0 = C.E.ringHomBound (0, 1) := by simp [SubmoduleMaskElimMaskData.MvPolynomialPolynomialConstBallData.ringHomBound]
  have e1 : C.ringHomBound ((q : ℕ) ^ m) = C.E.ringHomBound ((u : A.F), 1) := by simp [SubmoduleMaskElimMaskData.MvPolynomialPolynomialConstBallData.ringHomBound, hu]
  obtain ⟨z', subringInProof_8, isIntegralInProof, -, totalDegreeEqElim⟩ := A.supportMonomialLeDist powMemSubmodule_2 (BinaryForms.IsIntegerStepWithin.existsComputableEffectiveCase isIntegralInProof_15) ((k : ℝ≥0)⁻¹)
  have hSupportMonomialEqBy : BinaryForms.IsIntegerStepWithin z' (R + 1) := by
    have e : ⌈(((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ)⌉₊ = R := by
      rw [show (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * R : ℕ) : ℝ) = R by push_cast; field_simp]
      exact Nat.ceil_natCast R
    rwa [e] at isIntegralInProof
  have G := hOneIdentity_19 A C.E q hAlgebraicClosureIdentity_2 vMemSubmodule_2.ne' hKposInProof subringInProof_8 hSupportMonomialEqBy
  rw [hvu] at G
  push_cast at G
  have addBound_2 := BinaryForms.addBound_2 A.eNNRealLeMetric C.E.toData hk 1 (by simp) (by simpa using hAlgebraicClosureIdentity_2) k (by simp)
    (by exact_mod_cast (show k ≠ 0 by omega)) z' (R + 1) hSupportMonomialEqBy
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
      neg_zero,
    NNReal.coe_natCast] at addBound_2
  have hm : totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  have short := L2Filtration.distBound_2 hm z' ((k : ℝ≥0)⁻¹ • C.E.ringHomBound (0, 1))
  rw [L2Filtration.eqOrNeFieldSimpEq] at short
  have ContainsSpecialLinearPtsCondition : 0 ≤ radius (C.E.ringHomBound (0, 1)).shiftByNegFirstMoment := valueNonneg _
  have hQ : radius (C.E.ringHomBound (0, 1)).shiftByNegFirstMoment ^ 2 / k - 2 * radius (C.E.ringHomBound (0, 1)).shiftByNegFirstMoment ≤
      (C.E.h A.eNNRealLeMetric).matrixLimUnder 1 z' (R + 1) - z'.firstMoment * ∑ v, (C.E.z v).firstMoment := by
    nlinarith [addBound_2, mul_le_mul_of_nonneg_right (short.trans totalDegreeEqElim) ContainsSpecialLinearPtsCondition]
  have hb : ((m : ℝ≥0) : ℝ) * ((radius (C.E.ringHomBound (0, 1)).shiftByNegFirstMoment / k) ^ 2 - 2 *
      (radius (C.E.ringHomBound (0, 1)).shiftByNegFirstMoment / k)) -
      2 * ((R : ℝ) + 1) * PadicValIntENNRealTheory.rangeToReal A C.E q / k ≤
      (A.natDegreeNeEval_2 q).b ((k : ℝ≥0)⁻¹ • C.E.ringHomBound ((u : A.F), 1)) ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • z')) := by
    have h := (A.natDegreeNeEval_2 q).natAbsEqMul (k : ℝ≥0)⁻¹ 0 (C.E.ringHomBound ((u : A.F), 1)) ((A.natDegreeNeEval_2 q).isUnitIffEval ((m : ℝ≥0) • z'))
    rw [L2Filtration.natAbsEqX, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, NNReal.coe_natCast]
    have hm1 := mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg (α := ℝ) m)
    have hG := (sub_le_sub_right hm1 (2 * ((R : ℝ) + 1) * PadicValIntENNRealTheory.rangeToReal A C.E q)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have hClosedBallMembership : radius ((k : ℝ≥0)⁻¹ • C.E.ringHomBound (0, 1)).shiftByNegFirstMoment = radius (C.E.ringHomBound (0, 1)).shiftByNegFirstMoment / k := by
    rw [L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.valuationIdentity_3, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : radius ((k : ℝ≥0)⁻¹ • C.E.ringHomBound ((u : A.F), 1)).shiftByNegFirstMoment = radius (C.E.ringHomBound (0, 1)).shiftByNegFirstMoment / k := by
    rw [L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.valuationIdentity_3, sqrtSqValueNonnegEq A C.E hKposInProof hAlgebraicClosureIdentity_2, NNReal.coe_inv,
        NNReal.coe_natCast,
      inv_mul_eq_div]
  have hX : radius (C.E.ringHomBound (0, 1)).shiftByNegFirstMoment / k ≤ R := by
    rw [div_le_iff₀ kpos]
    have h := CastRingHomSeparableCondition.rBound_7 hm (Nat.cast_nonneg _) (supportMonomialIff.2 isIntegralInProof_15)
    push_cast at h
    linarith
  have step := Arithmetic.E.PminBigOperatorsTheory.filterInProof.SubmodulePrimesCondition.aMemIntermediateField (A.natDegreeNeEval_2 q) _ _ z' (m : ℝ≥0) _ _ hClosedBallMembership hX1 totalDegreeEqElim hb
  rw [NNReal.coe_natCast] at step
  rw [e0, e1]
  refine step.trans ?_
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hinImpl : (m : ℝ) ^ 2 * (8 * (radius (C.E.ringHomBound (0, 1)).shiftByNegFirstMoment / k) + 4) +
      2 * m * (2 * ((R : ℝ) + 1) * PadicValIntENNRealTheory.rangeToReal A C.E q / k) ≤
      (m : ℝ) ^ 2 * (8 * R + 4) + 4 * m * (R + 1) * PadicValIntENNRealTheory.rangeToReal A C.E q / k := by
    have h1 : (m : ℝ) ^ 2 * (8 * (radius (C.E.ringHomBound (0, 1)).shiftByNegFirstMoment / k) + 4) ≤
        (m : ℝ) ^ 2 * (8 * R + 4) := by gcongr
    have h2 : 2 * (m : ℝ) * (2 * ((R : ℝ) + 1) * PadicValIntENNRealTheory.rangeToReal A C.E q / k) =
        4 * m * (R + 1) * PadicValIntENNRealTheory.rangeToReal A C.E q / k := by ring
    linarith
  linarith [Real.sqrt_le_sqrt hinImpl]

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates

end

end
