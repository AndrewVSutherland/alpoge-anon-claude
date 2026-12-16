module

public import P.ResidueBoxFamilies.OrderReduction.BoxValCastOfLt
public import P.RationalPointApproximation.BoxShearEstimates.ResLeSum
public import P.RationalPointApproximation.FamilyOperations.SupportMonomialLeDist2
import P.RationalPointApproximation.BoxShearEstimates.DistLeAdd
import P.RationalPointApproximation.BoxShearEstimates.PowBound
import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.AppRangeCondition
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SatTendstoAtTopCiSup
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedHull
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.RBound
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.InjectiveGtMatrix
import P.ResidueGeometry.UnipotentAveraging.DistBound
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.MeasureTheoryBigOperatorsTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.GoodReductionFstZeroTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

open Classical in
theorem resEqDist {sc : UltrafilterTendstoAtTopRepData} {Γ : Type} [Fintype Γ] {k : ℕ} (hk : 0 < k) (hkT : (k : ℝ) ≤ sc.T)
    {ν : Fin k → ℤ} (hν : Function.Injective ν) {Hn : ℝ} (hHn : 1 ≤ Hn) (realInProof_57 : ∀ v, |(ν v : ℝ)| ≤ Hn)
    (logInProof_157 : Real.log Hn ≤ sc.T) {pt : ℤ × ℤ} (hptImpl : GcdCondition ν pt) (realInProof_168 : |(pt.1 : ℝ)| ≤ Hn ∧ |(pt.2 : ℝ)| ≤ Hn)
    {t : ℝ≥0} (ht : 1 ≤ t) {R₁ D₁ o : ℝ} (hR₁ : 1 ≤ R₁) (hPowBound_73 : 0 ≤ D₁) (ho : 0 ≤ o) (hPrimrecSuccIdentity : o ≤ 1) {R : ℕ}
    (hR : (t : ℝ) * (R₁ + o) + 4 ≤ R) (hR' : (R : ℝ) ≤ t * (R₁ + o) + 5)
    (hΛ : ((t : ℝ) * (R₁ + D₁ + 1) * sc.T) ^ 100 ≤ sc.ω.Λ) (z : Fin k → FamImpl w Γ) (X : MixedSampleSpace → Γ) (hX : IsUniformLocal X)
    (hz : ∀ v, w.IsHomogeneousSubalgebraCondition ((z v).Y X) R₁ D₁ o) :
    ∃ r : w.A.M.F, IsRat w.d r (R₁ + o + 10) (((t : ℝ) * (R₁ + D₁ + 1) * sc.T) ^ 10) ∧
      dist r ((aevalEqAlgebraMap hν pt t R z).Y X) ≤ o + 10 / t ∧
      sc.ω.EvalGtNcardCondition (1 / sc.T) fun P =>
        (Function.Injective fun v => ((ν v : ℤ) : AlgebraicClosureZMod P)) →
        ∀ s : AlgebraicClosureZMod P, (∀ v, s ≠ ((ν v : ℤ) : AlgebraicClosureZMod P)) → s * (pt.2 : AlgebraicClosureZMod P) = (pt.1 : AlgebraicClosureZMod P) →
        ∀ (y : Fin k → (w.A.res P).M.F) (z' : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F),
          (∀ v, z' (((ν v : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) = t • y v) →
          dist (w.A.reduceFiltration P r) (((k : ℝ≥0) * t)⁻¹ • frobeniusLimit (P : ℕ)
              (Finset.univ.image fun v => (((ν v : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) z' (s : OnePoint (AlgebraicClosureZMod P))) ≤
            (∑ v, (dist (w.A.reduceFiltration P ((z v).Y X)) (y v) + |(y v).firstMoment|)) / k + o + 10 / t := by
  classical
  generalize hMdefImpl : (t : ℝ) * (R₁ + D₁ + 1) * sc.T = M at hΛ ⊢
  have hT := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hk1Impl : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0Impl : (0 : ℝ) < k := by linarith
  have ht1Impl : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ht0Impl : (0 : ℝ) < (t : ℝ) := by linarith
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  have logHeightLeNum : ∀ v, ArtinLSeries.FamilyOperations.RationalPointInProof (z v) R₁ D₁ o := fun v => rationalPoint_2 (z v) X hX (hz v)
  obtain ⟨mvPolynomialInProof_7, hzI, hfin, hDt, hdist, -⟩ := supportMonomialLeDist_3 hk hν ht (R₀ := R) logHeightLeNum hR X hX
  set existsIsUnitFactorial : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => matrixInProof_13 (ν v) with hgzImpl
  have hdetImpl : ∀ v, (existsIsUnitFactorial v).det = 1 := fun v => onePointNeZero (ν v)
  have hap : Pairwise fun v v' => existsIsUnitFactorial v 0 0 * existsIsUnitFactorial v' 0 1 - existsIsUnitFactorial v 0 1 * existsIsUnitFactorial v' 0 0 ≠ 0 := pairwiseNeOnePoint hν
  set realInProof_146 : ℕ := ⌈Hn⌉₊ with hDist
  have hOneLeHn : Hn ≤ (realInProof_146 : ℝ) := Nat.le_ceil Hn
  have hAddEqCeilLtAddOne_2 : (realInProof_146 : ℝ) ≤ Hn + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have hOnePoint_12 : 1 ≤ realInProof_146 := by exact_mod_cast (show (1 : ℝ) ≤ realInProof_146 by linarith)
  have hH : ∀ v, maxEntryNatAbs (existsIsUnitFactorial v) ≤ realInProof_146 := by
    intro v
    have h1 : (ν v).natAbs ≤ realInProof_146 := by
      have h2 : ((ν v).natAbs : ℝ) ≤ realInProof_146 := by
        rw [Nat.cast_natAbs, Int.cast_abs]; exact (realInProof_57 v).trans hOneLeHn
      exact_mod_cast h2
    unfold maxEntryNatAbs
    refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, j⟩ := q
    fin_cases i <;> fin_cases j <;> simp [hgzImpl, matrixInProof_13] <;> omega
  have hp : IsCoprime pt.1 pt.2 := Int.isCoprime_iff_gcd_eq_one.mpr hptImpl.1
  have hoff : ∀ v, existsIsUnitFactorial v 0 0 * pt.1 + existsIsUnitFactorial v 0 1 * pt.2 ≠ 0 := by
    intro v h
    apply hptImpl.2 v
    simp [hgzImpl, matrixInProof_13] at h
    linarith
  have hFinrankIdentity : ArithmeticProofFramework.ht pt ≤ Real.log realInProof_146 := by
    unfold ArithmeticProofFramework.ht
    have a1 : (pt.1.natAbs : ℝ) ≤ realInProof_146 := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact realInProof_168.1.trans hOneLeHn
    have a2 : (pt.2.natAbs : ℝ) ≤ realInProof_146 := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact realInProof_168.2.trans hOneLeHn
    have hmax : ((max pt.1.natAbs pt.2.natAbs : ℕ) : ℝ) ≤ realInProof_146 := by
      push_cast; exact max_le a1 a2
    rcases Nat.eq_zero_or_pos (max pt.1.natAbs pt.2.natAbs) with h0 | h0
    · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast hOnePoint_12)
    · exact Real.log_le_log (by exact_mod_cast h0) hmax
  have normAddLe : (1 : ℝ) ≤ (t : ℝ) * (R₁ + D₁ + 1) := one_le_mul_of_one_le_of_one_le ht1Impl (by linarith)
  have symplecticGroupInProof_18 : sc.T ≤ M := hMdefImpl ▸ le_mul_of_one_le_left hT0Impl.le normAddLe
  have hM1 : 100 ≤ M := hT.trans symplecticGroupInProof_18
  have hMulEqBy_95 : (2 : ℝ) ≤ (t : ℝ) * (R₁ + D₁ + 1) := by
    nlinarith [mul_nonneg (sub_nonneg.2 ht1Impl) (show (0 : ℝ) ≤ R₁ + D₁ + 1 - 2 by linarith)]
  have hPowEqLeTrans_3 : 2 * sc.T ≤ M := hMdefImpl ▸ mul_le_mul_of_nonneg_right hMulEqBy_95 hT0Impl.le
  have submoduleFrame_2 : M ≤ M ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hSBound_3 : 100 ≤ M ^ 3 := hM1.trans submoduleFrame_2
  have hδ : 1 / M ^ 3 ≤ 1 / sc.T := one_div_le_one_div_of_le hT0Impl (symplecticGroupInProof_18.trans submoduleFrame_2)
  have hδ₁ : 1 / sc.T ≤ 1 := by rw [div_le_one hT0Impl]; linarith
  have hLogEqLogNonneg_30 : Real.log realInProof_146 ≤ 1 + sc.T := by
    have h1 : Real.log realInProof_146 ≤ Real.log (2 * Hn) :=
      Real.log_le_log (by exact_mod_cast hOnePoint_12) (by linarith)
    have h2 : Real.log (2 * Hn) = Real.log 2 + Real.log Hn :=
      Real.log_mul (by norm_num) (by linarith)
    have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    linarith
  have hFinrankIdentity_3 : Real.log realInProof_146 ≤ M ^ 3 := by linarith
  have hR0Impl : (0 : ℝ) ≤ R₁ + o := by linarith
  have factorialInProof_189 : (R : ℝ) ≤ 6 * ((t : ℝ) * (R₁ + D₁ + 1)) := by
    have h1 : (t : ℝ) * (R₁ + o) ≤ (t : ℝ) * (R₁ + D₁ + 1) := by
      apply mul_le_mul_of_nonneg_left _ ht0Impl.le; linarith
    linarith
  have hValueEqZero_15 : (k : ℝ) * R ≤ 6 * M := by
    calc (k : ℝ) * R ≤ sc.T * (6 * ((t : ℝ) * (R₁ + D₁ + 1))) :=
          mul_le_mul hkT factorialInProof_189 (Nat.cast_nonneg _) hT0Impl.le
      _ = 6 * M := by rw [← hMdefImpl]; ring
  have hM2 : (6 : ℝ) ≤ M ^ 2 := by nlinarith [hM1]
  have hρ : (k : ℝ) * R ≤ M ^ 3 :=
    hValueEqZero_15.trans (by calc 6 * M ≤ M ^ 2 * M := mul_le_mul_of_nonneg_right hM2 (by linarith)
      _ = M ^ 3 :=     by ring)
  have hSLeMul_2 : ∑ v, w.d.D (mvPolynomialInProof_7 v) ≤ M := by
    calc ∑ v, w.d.D (mvPolynomialInProof_7 v) ≤ ∑ _v : Fin k, (t : ℝ) * D₁ := Finset.sum_le_sum fun v _ => hDt v
      _ = k * ((t : ℝ) * D₁) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ sc.T * ((t : ℝ) * (R₁ + D₁ + 1)) := by
          apply mul_le_mul hkT _ (by positivity) hT0Impl.le
          apply mul_le_mul_of_nonneg_left _ ht0Impl.le; linarith
      _ = M := by rw [← hMdefImpl]; ring
  have hB : ∑ v, w.d.D (mvPolynomialInProof_7 v) ≤ M ^ 3 := hSLeMul_2.trans submoduleFrame_2
  have hValueNonneg_27 : (M ^ 3) ^ 20 ≤ sc.ω.Λ := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hΛ
  obtain ⟨hVolumeNeTop, hSubMemIdeal, hSigmaIdentity, hcomapEq, hDepGtIdentity⟩ :=
    stepConditionLog w.bGt sc.ω hSBound_3 hδ hδ₁ existsIsUnitFactorial hdetImpl hap hH hp hoff hOnePoint_12 hFinrankIdentity_3 hzI hfin hρ hB hValueNonneg_27
  set subfieldInProof_4 := (supportMonomialData existsIsUnitFactorial hdetImpl hap mvPolynomialInProof_7 R hzI).ringHomBound (atTopElim pt) with hF0
  set c : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with hc
  have hcrImpl : (c : ℝ) = ((k : ℝ) * t)⁻¹ := by rw [hc]; push_cast; ring
  have zeroLeCardDistinct : (0 : ℝ) < (k : ℝ) * t := by positivity
  have hc1 : ((k : ℝ) * t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le hk1Impl ht1Impl)
  have spanUniv_33 : ∀ v, |(mvPolynomialInProof_7 v).firstMoment| ≤ (t : ℝ) * o + 4 := by
    intro v
    have h1 := L2Filtration.subLeDist_2 hm (mvPolynomialInProof_7 v) (t • (z v).Y X)
    rw [L2Filtration.mulIdentity_2, (z v).mean X hX, mul_zero, sub_zero] at h1
    exact h1.trans (hdist v)
  have hIsRatIdentity := IsRat.smul w.bGt (IsRat.isMaximalIffAlgebraMap w.bGt hVolumeNeTop hSubMemIdeal) c
  refine ⟨c • subfieldInProof_4.shiftByNegFirstMoment, hIsRatIdentity.mono ?_ ?_, ?_, ?_⟩
  ·
    have isHomogeneousGt : |subfieldInProof_4.firstMoment| ≤ k * ((t : ℝ) * o + 4) := by
      rw [hSigmaIdentity]
      calc |∑ v, (mvPolynomialInProof_7 v).firstMoment| ≤ ∑ v, |(mvPolynomialInProof_7 v).firstMoment| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _v : Fin k, ((t : ℝ) * o + 4) := Finset.sum_le_sum fun v _ => spanUniv_33 v
        _ = k * ((t : ℝ) * o + 4) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hcrImpl]
    have hto : (t : ℝ) * o ≤ t := by simpa using mul_le_mul_of_nonneg_left hPrimrecSuccIdentity ht0Impl.le
    calc ((k : ℝ) * t)⁻¹ * (k * R + |subfieldInProof_4.firstMoment|) ≤ ((k : ℝ) * t)⁻¹ * (k * R + k * ((t : ℝ) * o + 4)) := by
          gcongr
      _ = (R + t * o + 4) / t := by field_simp; ring
      _ ≤ R₁ + o + 10 := by
          rw [div_le_iff₀ ht0Impl]
          linarith
  ·
    have hIdealEqPosOfNeZero : (1 : ℝ) ≤ R := by
      have := mul_nonneg ht0Impl.le hR0Impl; linarith
    have hAddIdentity_395 : (t : ℝ) * (R₁ + D₁ + 1) ≤ M :=
      hMdefImpl ▸ le_mul_of_one_le_right (by linarith) (by linarith)
    have hHnNonneg : (0 : ℝ) < realInProof_146 := by exact_mod_cast hOnePoint_12
    have hOnePoint_13 : (1 : ℝ) ≤ realInProof_146 := by exact_mod_cast hOnePoint_12
    have hLogIdentity_11 : Real.log (2 * realInProof_146 * k * R) ≤ 9 * M := by
      rw [Real.log_mul (mul_pos (mul_pos two_pos hHnNonneg) hk0Impl).ne' (ne_of_gt (by linarith)),
        Real.log_mul (mul_pos two_pos hHnNonneg).ne' hk0Impl.ne', Real.log_mul (by norm_num) hHnNonneg.ne']
      have h1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      have h2 : Real.log k ≤ k - 1 := Real.log_le_sub_one_of_pos hk0Impl
      have h3 : Real.log R ≤ R - 1 := Real.log_le_sub_one_of_pos (by linarith)
      linarith
    have hDivNonnegIdentity : 0 ≤ ArithmeticProofFramework.ht pt := Real.log_natCast_nonneg _
    have hL0Impl : 0 ≤ Real.log (2 * realInProof_146 * k * R) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) hOnePoint_13) hk1Impl) hIdealEqPosOfNeZero)
    have hsq : ((k : ℝ) * R) ^ 2 ≤ 36 * M ^ 2 := by
      calc ((k : ℝ) * R) ^ 2 ≤ (6 * M) ^ 2 := pow_le_pow_left₀ (by positivity) hValueEqZero_15 2
        _ = 36 * M ^ 2 := by ring
    have hOnePoint_14 : ArithmeticProofFramework.ht pt ≤ M := by linarith
    have e1 : ((k : ℝ) * R) ^ 2 * ArithmeticProofFramework.ht pt ≤ 36 * M ^ 3 := by
      calc ((k : ℝ) * R) ^ 2 * ArithmeticProofFramework.ht pt ≤ 36 * M ^ 2 * M := mul_le_mul hsq hOnePoint_14 hDivNonnegIdentity (by positivity)
        _ = 36 * M ^ 3 := by ring
    have e2 : 2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * realInProof_146 * k * R) ≤ 648000 * M ^ 3 := by
      calc 2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * realInProof_146 * k * R)
          = 2000 * (((k : ℝ) * R) ^ 2 * Real.log (2 * realInProof_146 * k * R)) := by ring
        _ ≤ 2000 * (36 * M ^ 2 * (9 * M)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hsq hLogIdentity_11 hL0Impl (by positivity)) (by norm_num)
        _ = 648000 * M ^ 3 := by ring
    have hbound : w.d.D subfieldInProof_4 ≤ 648037 * M ^ 3 := by linarith
    have hPowEqPowLtPowLeft_2 : (10 : ℝ) ^ 6 ≤ M ^ 7 := by
      calc (10 : ℝ) ^ 6 ≤ 100 ^ 7 := by norm_num
        _ ≤ M ^ 7 := pow_le_pow_left₀ (by norm_num) hM1 7
    have hB0 : 0 ≤ 648037 * M ^ 3 := by positivity
    rw [hcrImpl]
    calc ((k : ℝ) * t)⁻¹ * w.d.D subfieldInProof_4 ≤ ((k : ℝ) * t)⁻¹ * (648037 * M ^ 3) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ ≤ 1 * (648037 * M ^ 3) := mul_le_mul_of_nonneg_right hc1 hB0
      _ ≤ 10 ^ 6 * M ^ 3 := by linarith
      _ ≤ M ^ 7 * M ^ 3 := mul_le_mul_of_nonneg_right hPowEqPowLtPowLeft_2 (by positivity)
      _ = M ^ 10 := by ring
  ·
    have hByIdentity_73 : (supportMonomialData existsIsUnitFactorial hdetImpl hap mvPolynomialInProof_7 R hzI).subalgebraMvPolynomial (atTopElim pt) := zeroNeOneMatrix hdetImpl hap hp hoff mvPolynomialInProof_7 R hzI
    have hMvPolynomialEqSubfield : (supportMonomialData existsIsUnitFactorial hdetImpl hap mvPolynomialInProof_7 R hzI).saturatedFiltration.fiber (atTopElim pt) = subfieldInProof_4 := BinaryForms.Data.stepIdentityUnusedVariablesEq _ hByIdentity_73
    have hd := BinaryForms.distBound_11 (supportMonomialData existsIsUnitFactorial hdetImpl hap mvPolynomialInProof_7 R hzI) (supportMonomialData_2 hν t R z X) rfl (atTopElim pt) hByIdentity_73.1
    rw [hMvPolynomialEqSubfield] at hd
    have hlab : ∀ v, dist (mvPolynomialInProof_7 v) (BinaryForms.roundedTruncation R (t • (z v).Y X)) ≤ (t : ℝ) * o + 5 := by
      intro v
      rw [dist_comm]
      have hvImpl : dist (t • (z v).Y X) (mvPolynomialInProof_7 v) ≤ (t : ℝ) * o + 4 := by rw [dist_comm]; exact hdist v
      have := distLeAdd_27 (w := w) (x := t • (z v).Y X) (leBotIffLtCeil (hzI v)) hvImpl
      linarith
    have hsum : ∑ v, dist ((supportMonomialData existsIsUnitFactorial hdetImpl hap mvPolynomialInProof_7 R hzI).z v) ((supportMonomialData_2 hν t R z X).z v) ≤
        k * ((t : ℝ) * o + 5) := by
      calc _ ≤ ∑ _v : Fin k, ((t : ℝ) * o + 5) := Finset.sum_le_sum fun v _ => hlab v
        _ = k * ((t : ℝ) * o + 5) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 := L2Filtration.distBound_2 hm subfieldInProof_4 ((supportMonomialData_2 hν t R z X).saturatedFiltration.fiber (atTopElim pt))
    show dist (c • subfieldInProof_4.shiftByNegFirstMoment) (c • ((supportMonomialData_2 hν t R z X).saturatedFiltration.fiber (atTopElim pt)).shiftByNegFirstMoment) ≤ o + 10 / t
    rw [RadialMetricAction.distIdentity, hcrImpl]
    calc ((k : ℝ) * t)⁻¹ * dist subfieldInProof_4.shiftByNegFirstMoment ((supportMonomialData_2 hν t R z X).saturatedFiltration.fiber (atTopElim pt)).shiftByNegFirstMoment
        ≤ ((k : ℝ) * t)⁻¹ * (k * ((t : ℝ) * o + 5)) :=
          mul_le_mul_of_nonneg_left (h1.trans (hd.trans hsum)) (by positivity)
      _ = o + 5 / t := by field_simp
      _ ≤ o + 10 / t := by
          have : (5 : ℝ) / t ≤ 10 / t := div_le_div_of_nonneg_right (by norm_num) ht0Impl.le
          linarith
  ·
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω hDepGtIdentity le_rfl ?_
    intro P _ hP hInjectiveIdentity_21 s hCore_35 hzInProof_5 y z' hz'
    have hInjectiveEqOnePoint : Function.Injective fun v => (((ν v : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) :=
      fun a b h => hInjectiveIdentity_21 (OnePoint.coe_injective h)
    have mulLeAdd : ∀ v, mvPolynomialInProof_32 (existsIsUnitFactorial v) (BinaryForms.homogeneousCoords (((ν v : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) = 0 := by
      intro v
      show mvPolynomialInProof_32 (existsIsUnitFactorial v) (((ν v : ℤ) : AlgebraicClosureZMod P), 1) = 0
      simp [mvPolynomialInProof_32, hgzImpl, matrixInProof_13]
    have hsr : (s : OnePoint (AlgebraicClosureZMod P)) ∉ Set.range fun v => (((ν v : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) := by
      rintro ⟨v, hvImpl⟩
      exact hCore_35 v (OnePoint.coe_injective hvImpl).symm
    have hslImpl : (BinaryForms.homogeneousCoords (s : OnePoint (AlgebraicClosureZMod P))).1 * (pt.2 : AlgebraicClosureZMod P) =
        (BinaryForms.homogeneousCoords (s : OnePoint (AlgebraicClosureZMod P))).2 * (pt.1 : AlgebraicClosureZMod P) := by
      show s * (pt.2 : AlgebraicClosureZMod P) = 1 * (pt.1 : AlgebraicClosureZMod P)
      rw [one_mul]; exact hzInProof_5
    have h := hP _ hInjectiveEqOnePoint mulLeAdd _ hsr hslImpl z'
    simp only [hz'] at h
    have e1 : ∀ v, dist (w.A.reduceFiltration P (mvPolynomialInProof_7 v)) (t • y v) ≤
        ((t : ℝ) * o + 4) + t * dist (w.A.reduceFiltration P ((z v).Y X)) (y v) := by
      intro v
      calc dist (w.A.reduceFiltration P (mvPolynomialInProof_7 v)) (t • y v)
          ≤ dist (w.A.reduceFiltration P (mvPolynomialInProof_7 v)) (w.A.reduceFiltration P (t • (z v).Y X)) +
            dist (w.A.reduceFiltration P (t • (z v).Y X)) (t • y v) := dist_triangle _ _ _
        _ ≤ ((t : ℝ) * o + 4) + t * dist (w.A.reduceFiltration P ((z v).Y X)) (y v) := by
            gcongr
            · exact (distBound_3 P _ _).trans (hdist v)
            · rw [ArithmeticGaussianGeometry.resIdentity, RadialMetricAction.distIdentity]
    have e2 : |∑ v, (t • y v).firstMoment| ≤ t * ∑ v, |(y v).firstMoment| := by
      simp only [L2Filtration.mulIdentity_2]
      rw [← Finset.mul_sum, abs_mul, NNReal.abs_eq]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) t.2
    have e3Impl : ∑ v, dist (w.A.reduceFiltration P (mvPolynomialInProof_7 v)) (t • y v) ≤
        k * ((t : ℝ) * o + 4) + t * ∑ v, dist (w.A.reduceFiltration P ((z v).Y X)) (y v) := by
      calc _ ≤ ∑ v, (((t : ℝ) * o + 4) + t * dist (w.A.reduceFiltration P ((z v).Y X)) (y v)) :=
            Finset.sum_le_sum fun v _ => e1 v
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Finset.mul_sum]
    rw [Finset.sum_add_distrib]
    set mvPowerSeries_3 := ∑ v, dist (w.A.reduceFiltration P ((z v).Y X)) (y v)
    set subringInProof_5 := ∑ v, |(y v).firstMoment|
    have ncardInProof_5 : (1 : ℝ) ≤ sc.T := by linarith
    have hkeyImpl : ((k : ℝ) * t)⁻¹ * (k * ((t : ℝ) * o + 4) + t * mvPowerSeries_3 + 1 / sc.T + t * subringInProof_5) ≤
        (mvPowerSeries_3 + subringInProof_5) / k + o + 10 / t := by
      have e4 : ((k : ℝ) * t)⁻¹ * (k * ((t : ℝ) * o + 4) + t * mvPowerSeries_3 + 1 / sc.T + t * subringInProof_5) =
          o + 4 / t + (mvPowerSeries_3 + subringInProof_5) / k + 1 / (k * t * sc.T) := by field_simp; ring
      have e5 : (t : ℝ) ≤ k * t * sc.T := by
        calc (t : ℝ) = t * 1 := by ring
          _ ≤ t * (k * sc.T) := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hk1Impl ncardInProof_5) ht0Impl.le
          _ = k * t * sc.T := by ring
      have e6 : 1 / ((k : ℝ) * t * sc.T) ≤ 1 / t := one_div_le_one_div_of_le ht0Impl e5
      have e7Impl : 4 / (t : ℝ) + 1 / t ≤ 10 / t := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) ht0Impl.le
      rw [e4]; linarith
    rw [ArithmeticGaussianGeometry.resIdentity, RadialMetricAction.distIdentity, hcrImpl]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hkeyImpl
    linarith [h, e2, e3Impl]

end ArtinLSeries.BoxShearEstimates.MeasureTheoryBigOperatorsTheory_2
