module
public import P.BinaryFormInterpolation.RationalMapPullbacks.SubmoduleSystemIdentity
public import P.BinaryFormInterpolation.BinaryFormHeights.ComapAlgebraMap
public import P.BinaryFormInterpolation.BinaryFormHeights.SubmoduleSystemIdentity3
public import P.BinaryFormInterpolation.BinaryFormHeights.MatrixIdentityBound
public import P.BinaryFormInterpolation.BinaryFormHeights.MatrixIdentityIdentity
public import P.BinaryFormInterpolation.BinaryFormHeights.OneLeMatrixIdentity
public import P.BinaryFormInterpolation.BinaryFormHeights.MatrixIdentityBound2
public import P.BinaryFormInterpolation.BinaryFormHeights.RangeLePow
public import P.BinaryFormInterpolation.BinaryFormHeights.OneLeSupportMonomial
public import P.BinaryFormInterpolation.BinaryFormHeights.HeightIdentity
public import P.Framework.SubmoduleSystems.L2Filtrations.TopComapBoundConstData

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights

open ArithmeticProofFramework ZeroFreeHalfPlane ZeroFreeHalfPlane.Field RadialMetricAction
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

def SupportMonomialHeightCondition (k H : ℕ) (C : ℝ) : Prop :=
  ∀ (E : h.SupportMonomialDataMatrixExtData k) (R : ℕ), E.H ≤ H → E.subalgebraMvPolynomial (0, 1) → 1 ≤ R → (∀ v, BinaryForms.IsIntegerStepWithin (E.z v) R) →
    h.heightImpl (E.ringHomBound (0, 1)) ≤ ∑ v, h.heightImpl (E.z v) + C * ∑ v, radius (E.z v) ^ 2 + C * R * Real.log (2 * R)

def NumberFieldHouseCondition_10 (k H HsImpl : ℕ) (C : ℝ) : Prop :=
  ∀ (E : h.SupportMonomialDataMatrixExtData k) (s : 𝓞 L) (R : ℕ), E.H ≤ H → NumberField.house ((s : 𝓞 L) : L) ≤ HsImpl →
    E.subalgebraMvPolynomial (((s : 𝓞 L) : L), 1) → 1 ≤ R → (∀ v, BinaryForms.IsIntegerStepWithin (E.z v) R) →
      h.heightImpl (E.ringHomBound (((s : 𝓞 L) : L), 1)) ≤
        ∑ v, h.heightImpl (E.z v) + C * ∑ v, radius (E.z v) ^ 2 + C * R * Real.log (2 * R)

theorem valuationStrictBound (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ SupportMonomialHeightCondition h k H C := by
  obtain ⟨MvPolynomialTotalDegreeCondition, hCt, htop⟩ := oneLeSupportMonomial_2 h k H
  obtain ⟨CsImpl, hCs, hsum⟩ := oneLeMatrixIdentity h k H
  obtain ⟨Cb, sizesInProof_6, hbase⟩ := matrixIdentityBound_8 h k H
  have hl2Impl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4 * CsImpl + 4 * MvPolynomialTotalDegreeCondition + 6 * CsImpl + Cb / Real.log 2, by positivity, fun E R hH h₀ hR hz => ?_⟩
  have hfin : ∀ v, h.RangeStepCondition (E.z v) := E.fin
  set ν := Nat.clog 2 R with hν
  have hUnivEqCardUniv : R ≤ 2 ^ ν := Nat.le_pow_clog (by norm_num) R
  have hHRIdentity : 2 ^ ν ≤ 2 * R := by
    by_cases hR1 : R = 1
    · subst hR1
      simp [hν]
    · have h1 : 2 ^ ν.pred < R := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
      have hpos : ν ≠ 0 := by
        intro h0
        rw [h0, pow_zero] at hUnivEqCardUniv
        omega
      have e : ν = ν.pred + 1 := (Nat.succ_pred_eq_of_ne_zero hpos).symm
      rw [e, pow_succ]
      omega
  have hLogLeR_2 : ∀ v, BinaryForms.IsIntegerStepWithin (E.z v) (2 ^ ν) := fun v => (hz v).mono hUnivEqCardUniv
  have hzI : ∀ v, ∃ R' : ℕ, BinaryForms.IsIntegerStepWithin (E.z v) R' := fun v => ⟨R, hz v⟩
  set T : ℕ → Fin k → ℝ := fun i v => ∑ a ∈ Finset.Ioc (2 ^ i : ℕ) (2 ^ (i + 1)),
    (FiniteMassSubmoduleSystem.rank ((E.z v).step (a : ℝ)) + 1 - FiniteMassSubmoduleSystem.rank ((E.z v).step (1 - (a : ℝ)))) with hT
  set f : ℕ → ℝ := fun i => matrixIdentity_10 h E (artinLSeriesSubring h E.z (2 ^ i)) (2 ^ i) with hf
  have hstepImpl : ∀ i, f i - CsImpl * (2 : ℝ) ^ i * ∑ v, T i v - CsImpl * (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i) ≤
      f (i + 1) := by
    intro i
    have key := hsum E hH h₀ E.z hfin hzI (2 ^ i) Nat.one_le_two_pow
    rw [show 2 * 2 ^ i = 2 ^ (i + 1) by ring] at key
    have e : ((2 ^ i : ℕ) : ℝ) = (2 : ℝ) ^ i := by push_cast; ring
    rw [e] at key
    exact key
  have hchain : ∀ n, f 0 - ∑ i ∈ Finset.range n,
      (CsImpl * (2 : ℝ) ^ i * ∑ v, T i v + CsImpl * (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i)) ≤ f n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [hstepImpl n]
  have hPrimrecIdentity : -Cb ≤ f 0 := by
    have := hbase E hH h₀ E.z hfin
    simpa [hf] using this
  have hSupIdentity : subInProof_38 h (artinLSeriesSubring h E.z (2 ^ ν)) (2 ^ ν) = subInProof_38 h E.z (2 ^ ν) := by
    unfold subInProof_38 artinLSeriesSubring
    congr 1
    funext p
    rw [L2Filtration.stepIdentity]
    have hp : (p.2 : ℕ) < 2 * 2 ^ ν := p.2.isLt
    have hp' : ((p.2 : ℕ) : ℝ) < 2 * (2 : ℝ) ^ ν := by exact_mod_cast hp
    have c1 : ¬ (((2 ^ ν : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ) ≤ -(((2 ^ ν : ℕ) : ℝ≥0) : ℝ)) := by
      push_cast
      linarith
    have c2 : ((2 ^ ν : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ) ≤ (((2 ^ ν : ℕ) : ℝ≥0) : ℝ) := by
      push_cast
      linarith [(Nat.cast_nonneg (p.2 : ℕ) : (0 : ℝ) ≤ _)]
    rw [if_neg c1, if_pos c2]
  have hfν : f ν = h.onePoint (subEvalIdentity h E E.z (2 ^ ν)) - h.onePoint (subInProof_38 h E.z (2 ^ ν)) := by
    simp only [hf, matrixIdentity_10, subEvalIdentity, gam]
    rw [hSupIdentity]
  have htop' := htop E hH h₀ (2 ^ ν) Nat.one_le_two_pow hLogLeR_2
  have hvb := heightIdentity_15 h E.z hfin (2 ^ ν) hLogLeR_2
  set N : ℝ := ∑ v, radius (E.z v) ^ 2 with hN
  have inlInr : 0 ≤ N := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hnorm : ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * ∑ v, T i v ≤ 4 * N := by
    calc ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * ∑ v, T i v
        = ∑ i ∈ Finset.range ν, ∑ v, (2 : ℝ) ^ i * T i v :=
          Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ v, ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * T i v := Finset.sum_comm
      _ ≤ ∑ v, 4 * radius (E.z v) ^ 2 :=
          Finset.sum_le_sum fun v _ => rangeLePow_8 h (E.z v) (hfin v) ν
      _ = 4 * N := by rw [hN, Finset.mul_sum]
  have sqrtCard_3 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hPowIdentity_903 : ((2 : ℝ) ^ ν) ≤ 2 * R := by exact_mod_cast hHRIdentity
  have hPowEqLeCeil : (1 : ℝ) ≤ (2 : ℝ) ^ ν := one_le_pow₀ (by norm_num)
  have hLogEqLogLeLog_41 : Real.log 2 ≤ Real.log (2 * R) := Real.log_le_log (by norm_num) (by linarith)
  have hClosedBallMembership : 0 ≤ (R : ℝ) * Real.log (2 * R) := mul_nonneg (by linarith) (by linarith)
  have hgeom : ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i ≤ (2 : ℝ) ^ ν := by
    rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
    norm_num
  have hLogEqBy_4 : Real.log (4 * (2 : ℝ) ^ ν) ≤ 3 * Real.log (2 * R) := by
    calc Real.log (4 * (2 : ℝ) ^ ν) ≤ Real.log (4 * (2 * R)) :=
          Real.log_le_log (by positivity) (by linarith)
      _ = 2 * Real.log 2 + Real.log (2 * R) := by
          rw [Real.log_mul (by norm_num) (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          push_cast
          ring
      _ ≤ 3 * Real.log (2 * R) := by linarith
  have hLogBound_90 : ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i) ≤
      6 * ((R : ℝ) * Real.log (2 * R)) := by
    have hAlgebraMapNeZero : 0 ≤ Real.log (4 * (2 : ℝ) ^ ν) := Real.log_nonneg (by nlinarith)
    calc ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i)
        ≤ ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ ν) := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Real.log_le_log (by positivity) ?_
          have : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ ν :=
            pow_le_pow_right₀ (by norm_num) (Finset.mem_range.1 hi).le
          linarith
      _ = (∑ i ∈ Finset.range ν, (2 : ℝ) ^ i) * Real.log (4 * (2 : ℝ) ^ ν) := by rw [Finset.sum_mul]
      _ ≤ (2 : ℝ) ^ ν * Real.log (4 * (2 : ℝ) ^ ν) := mul_le_mul_of_nonneg_right hgeom hAlgebraMapNeZero
      _ ≤ (2 * R) * (3 * Real.log (2 * R)) := mul_le_mul hPowIdentity_903 hLogEqBy_4 hAlgebraMapNeZero (by linarith)
      _ = 6 * ((R : ℝ) * Real.log (2 * R)) := by ring
  have hcast : (((2 ^ ν : ℕ) : ℝ)) = (2 : ℝ) ^ ν := by push_cast; ring
  have hLastMap : MvPolynomialTotalDegreeCondition * ((2 ^ ν : ℕ) : ℝ) * Real.log (2 * ((2 ^ ν : ℕ) : ℝ)) ≤ 4 * MvPolynomialTotalDegreeCondition * ((R : ℝ) * Real.log (2 * R)) := by
    rw [hcast]
    have hl : Real.log (2 * (2 : ℝ) ^ ν) ≤ 2 * Real.log (2 * R) := by
      calc Real.log (2 * (2 : ℝ) ^ ν) ≤ Real.log (2 * (2 * R)) :=
            Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 2 + Real.log (2 * R) := Real.log_mul (by norm_num) (by positivity)
        _ ≤ 2 * Real.log (2 * R) := by linarith
    have hAlgebraMapNeZero : 0 ≤ Real.log (2 * (2 : ℝ) ^ ν) := Real.log_nonneg (by linarith)
    calc MvPolynomialTotalDegreeCondition * (2 : ℝ) ^ ν * Real.log (2 * (2 : ℝ) ^ ν) = MvPolynomialTotalDegreeCondition * ((2 : ℝ) ^ ν * Real.log (2 * (2 : ℝ) ^ ν)) := by ring
      _ ≤ MvPolynomialTotalDegreeCondition * ((2 * R) * (2 * Real.log (2 * R))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hPowIdentity_903 hl hAlgebraMapNeZero (by linarith)) hCt
      _ = 4 * MvPolynomialTotalDegreeCondition * ((R : ℝ) * Real.log (2 * R)) := by ring
  have hbmImpl : Cb ≤ Cb / Real.log 2 * ((R : ℝ) * Real.log (2 * R)) := by
    have h1 : Real.log 2 ≤ (R : ℝ) * Real.log (2 * R) := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2Impl]
    exact mul_le_mul_of_nonneg_left h1 sizesInProof_6
  have hc := hchain ν
  have hsplit : ∑ i ∈ Finset.range ν,
      (CsImpl * (2 : ℝ) ^ i * ∑ v, T i v + CsImpl * (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i)) =
      CsImpl * ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * ∑ v, T i v +
        CsImpl * ∑ i ∈ Finset.range ν, (2 : ℝ) ^ i * Real.log (4 * (2 : ℝ) ^ i) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit] at hc
  have t1 := mul_le_mul_of_nonneg_left hnorm hCs
  have t2 := mul_le_mul_of_nonneg_left hLogBound_90 hCs
  have t3Impl : 0 ≤ (4 * MvPolynomialTotalDegreeCondition + 6 * CsImpl + Cb / Real.log 2) * N := by positivity
  have univPiFinset : 0 ≤ 4 * CsImpl * ((R : ℝ) * Real.log (2 * R)) := by positivity
  rw [hfν] at hc
  rw [hvb] at hc
  nlinarith [htop', hLastMap, hbmImpl, hPrimrecIdentity, hc, t1, t2, t3Impl, univPiFinset]

theorem diteEqLeftDiteEqRightEq (k H HsImpl : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ NumberFieldHouseCondition_10 h k H HsImpl C := by
  obtain ⟨C, hC, algebraMapInProof_147⟩ := valuationStrictBound h k (2 * H * (1 + HsImpl))
  refine ⟨C, hC, fun E s R hH hs hoff hR hz => ?_⟩
  set γ : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![1, s; 0, 1] with gcdInProof_6
  have hγ : γ.det = 1 := by simp [γ, Matrix.det_fin_two_of]
  set hs' := NumberField.house (s : L)
  have hs0 : 0 ≤ hs' := NumberField.house_nonneg _
  have e1 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_intCast (K := L) 1
  have e0 : NumberField.house (0 : L) = 0 := by simpa using NumberField.house_intCast (K := L) 0
  have hNumberFieldEqBy : ∀ i j, NumberField.house ((γ i j : 𝓞 L) : L) ≤ 1 + hs' := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [γ, hs', e1, e0] <;> linarith
  have coeffCondition_100 : (E.H : ℝ) ≤ H := by exact_mod_cast hH
  have hsr : hs' ≤ HsImpl := hs
  have hE1 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hNormLeX : ∀ v i j, NumberField.house (((E.existsIsUnitFactorial v * γ) i j : 𝓞 L) : L) ≤ ((2 * H * (1 + HsImpl) : ℕ) : ℝ) := by
    intro v i j
    have e : (((E.existsIsUnitFactorial v * γ) i j : 𝓞 L) : L) = ((E.existsIsUnitFactorial v i 0 : 𝓞 L) : L) * ((γ 0 j : 𝓞 L) : L) +
        ((E.existsIsUnitFactorial v i 1 : 𝓞 L) : L) * ((γ 1 j : 𝓞 L) : L) := by
      rw [Matrix.mul_apply, Fin.sum_univ_two]; push_cast; ring
    rw [e]
    refine (NumberField.house_add_le _ _).trans ?_
    refine (add_le_add (NumberField.house_mul_le _ _) (NumberField.house_mul_le _ _)).trans ?_
    have h1 := E.bound v i 0
    have h2 := E.bound v i 1
    have g1 := hNumberFieldEqBy 0 j
    have g2 := hNumberFieldEqBy 1 j
    have n1 := NumberField.house_nonneg ((γ 0 j : 𝓞 L) : L)
    have n2Impl := NumberField.house_nonneg ((γ 1 j : 𝓞 L) : L)
    have m1 := NumberField.house_nonneg ((E.existsIsUnitFactorial v i 0 : 𝓞 L) : L)
    have prodEqMul := NumberField.house_nonneg ((E.existsIsUnitFactorial v i 1 : 𝓞 L) : L)
    push_cast
    have hH0 : (0 : ℝ) ≤ H := by linarith
    nlinarith [mul_le_mul h1 g1 n1 (by linarith), mul_le_mul h2 g2 n2Impl (by linarith),
      mul_le_mul coeffCondition_100 (by linarith : 1 + hs' ≤ 1 + (HsImpl : ℝ)) (by linarith) hH0]
  have expInProof_149 : 1 ≤ 2 * H * (1 + HsImpl) := by
    have := E.one_le
    have : 1 ≤ H := le_trans this hH
    nlinarith
  have hcol : (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) = ((s : L), 1) := by simp [γ]
  have hoff' : E.subalgebraMvPolynomial (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) := by rw [hcol]; exact hoff
  have key := algebraMapInProof_147 (OneLeIsGaloisTheory.move h E γ hγ _ expInProof_149 hNormLeX) R (OneLeIsGaloisTheory.moveIdentity_9 E γ hγ _ expInProof_149 hNormLeX).le
    (OneLeIsGaloisTheory.imageIdentity_2 E γ hγ _ expInProof_149 hNormLeX hoff') hR hz
  rw [OneLeIsGaloisTheory.moveIdentity_16 E γ hγ _ expInProof_149 hNormLeX hoff', hcol, OneLeIsGaloisTheory.moveIdentity_15] at key
  exact key

end ArtinLSeries.GaloisConjugateShifts.BinaryFormHeights
