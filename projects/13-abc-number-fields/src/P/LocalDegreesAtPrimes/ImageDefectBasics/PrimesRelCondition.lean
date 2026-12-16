import P.LocalDegreesAtPrimes.ImageDefectSums.PrimesStepCondition
import P.LocalDegreesAtPrimes.PrimeWeightedDegrees.AtTop4

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

def rangeToReal (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) (ℓ : Nat.Primes) : ℝ :=
  ∑ e ∈ Finset.range (2 * E.sumR), (A.B.relGrpOver ℓ (PadicValIntPureTheory.ev 0 (e + 1)) (E.sections (e + 1))).toReal

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

def IocStepCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) (y : A.M.F) (R : ℕ), A.RangeStepCondition y → BinaryForms.IsIntegerStepWithin y R →
    A.D y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.asIdealEqP (y.step i)

def LogDegCondition_2 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) (e : ℕ), e ≤ 2 * E.sumR + 1 → 1 ≤ E.sumR →
    ∑ v, -A.D (E.z v) - 300 * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR) ≤ A.dg.deg (E.sections e)

def SubDegCondition_4 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.toGaussianGeometry.IsStepGenerated S →
    A.dg.deg S + A.B.rankLeMinpoly (PadicValIntPureTheory.ev 0 e) S ≤
      A.dg.deg (S ⊓ (⊥ : A.M.Sub Unit).comap (intMatrixCast A.F (PadicValIntPureTheory.ev 0 e))) +
        A.dg.deg (S.map (intMatrixCast A.F (PadicValIntPureTheory.ev 0 e))) + 2 * lamBinEntropy (e + 1)

def SubDegCondition_5 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.toGaussianGeometry.IsStepGenerated S →
    A.dg.deg (S.map (intMatrixCast A.F (PadicValIntPureTheory.renameLeAdd e))) ≤ A.dg.deg S + 2 * lamBinEntropy (2 * e + 1)

def PrimesToRealCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k), E.subalgebraMvPolynomial (0, 1) → ∀ (s : Finset Nat.Primes) (e : ℕ),
    ∑ ℓ ∈ s, (A.B.relGrpOver ℓ (PadicValIntPureTheory.ev 0 (e + 1)) (E.sections (e + 1))).toReal * Real.log ℓ ≤
      A.dg.deg (E.sections e) - A.dg.deg (E.sections (e + 1)) + A.asIdealEqP ((E.ringHomBound (0, 1)).step ((E.sumR : ℝ) - e)) +
        4 * lamBinEntropy (2 * e + 2)

def PrimesLogCondition_4 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k), E.subalgebraMvPolynomial (0, 1) → ∀ s : Finset Nat.Primes,
    ∑ ℓ ∈ s, rangeToReal A E ℓ * Real.log ℓ ≤
      ∑ v, A.D (E.z v) - A.D (E.ringHomBound (0, 1)) + 400 * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR)

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
open ArithmeticProofFramework Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace SubDegCondition_5
universe u

def mvPolynomialInProof_275 (e : ℕ) : Fin 1 ⊕ Fin e ≃ Fin (e + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl 0) .inr
  left_inv x := by
    rcases x with i | i
    · simp [Fin.fin_one_eq_zero i]
    · simp
  right_inv k := by
    refine Fin.cases ?_ (fun i => ?_) k <;> simp

theorem matrixIdentity_547 (F : Type) [Field F] (e : ℕ) :
    reindexMatrix F (mvPolynomialInProof_275 e) * intMatrixCast F (inclRightMatrix (Fin 1) (Fin e)) = intMatrixCast F (PadicValIntPureTheory.renameLeAdd e) := by
  ext k j
  simp [Matrix.mul_apply, reindexMatrix, inclRightMatrix, BinaryForms.linearMulMatrix, mvPolynomialInProof_275]
  split_ifs <;> simp_all [Fin.ext_iff, eq_comm]

theorem matrixEqOne_69 (F : Type) [Field F] (e : ℕ) :
    (intMatrixCast F (inclRightMatrix (Fin 1) (Fin e))).transpose * intMatrixCast F (inclRightMatrix (Fin 1) (Fin e)) = 1 := by
  ext i j
  simp [Matrix.mul_apply, inclRightMatrix, Matrix.one_apply, eq_comm]

theorem comapSubmoduleEqA_4 {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι]
    [Fintype κ]
    [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (A : M.Sub ι) :
        (A.map t).comap t = A := by
  rw [SubmoduleSystem.Sub.algebraMapEqI]
  refine sup_eq_left.2 (le_trans ?_ bot_le)
  calc (⊥ : M.Sub κ).comap t = (((⊥ : M.Sub κ).comap t).map t).map s := by
        rw [SubmoduleSystem.Sub.hIdentity, h, SubmoduleSystem.Sub.matrixEqS]
    _ ≤ (⊥ : M.Sub κ).map s := SubmoduleSystem.Sub.monoIdentity s ((SubmoduleSystem.Sub.galoisConnectionSub_2 t).l_u_le ⊥)
    _ = ⊥ := SubmoduleSystem.Sub.subEqBot_2 s

theorem cardLeAdd_14 (e : ℕ) : (Fintype.card (Fin 1 ⊕ Fin e) : ℝ) * Real.log 2 ≤
    2 * lamBinEntropy (2 * e + 1) := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, lamBinEntropy]
  push_cast
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have two : Real.log 2 ≤ Real.log (2 * (2 * e + 1)) := Real.log_le_log two_pos (by linarith)
  have pos : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  nlinarith

end SubDegCondition_5

open SubDegCondition_5 in
theorem matrixSubmoduleSystem : SubDegCondition_5 := by
  intro A e S hS
  have hY : A.B.toGaussianGeometry.IsStepGenerated (S.map (intMatrixCast A.F (inclRightMatrix (Fin 1) (Fin e)))) := SubmoduleSystem.GeneratedBy.map _ hS
  have hX : S.map (intMatrixCast A.F (PadicValIntPureTheory.renameLeAdd e)) =
      (S.map (intMatrixCast A.F (inclRightMatrix (Fin 1) (Fin e)))).map (reindexMatrix A.F (mvPolynomialInProof_275 e)) := by
    rw [SubmoduleSystem.Sub.hIdentity, matrixIdentity_547]
  have cut := A.dg.cut _ hY
  rw [comapSubmoduleEqA_4 (matrixEqOne_69 A.F e)] at cut
  have left := A.dg.nonpos _ (SubmoduleSystem.GeneratedBy.map (intMatrixCast A.F (projLeftMatrix (Fin 1) (Fin e))) hY)
  have tau : 0 ≤ A.B.rankLeMinpoly (projLeftMatrix (Fin 1) (Fin e)) (S.map (intMatrixCast A.F (inclRightMatrix (Fin 1) (Fin e)))) :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
        ENNReal.toReal_nonneg
  have card := cardLeAdd_14 e
  rw [hX, A.dg.reindex _ _ hY]
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod ArithmeticProofFramework.BinaryForms

namespace PrimesToRealCondition

theorem finInProof_5 (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) (e : ℕ) : A.B.toGaussianGeometry.IsStepGenerated (E.sections e) :=
  (E.submoduleSystem_2 (fun v => (E.fin v).2) e e).2

theorem matrixIdentity_525 (F : Type) [Field F] (e : ℕ) : intMatrixCast F (PadicValIntPureTheory.ev 0 e) =
    monomialRow ((0 : F), 1) e := by
  ext k i
  simp [monomialRow]

theorem matrixIdentity_388 (F : Type) [Field F] (e : ℕ) : intMatrixCast F (PadicValIntPureTheory.renameLeAdd e) = linearMulMatrix (1 : F) 0 e := by
  ext i j
  simp [linearMulMatrix]

theorem subIdentity_115 (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) (h₀ : E.subalgebraMvPolynomial (0, 1)) (e : ℕ) :
    E.sections (e + 1) ⊓ (⊥ : A.M.Sub Unit).comap (intMatrixCast A.F (PadicValIntPureTheory.ev 0 (e + 1))) =
      (E.sections e).map (intMatrixCast A.F (PadicValIntPureTheory.renameLeAdd e)) := by
  have off : E.subalgebraMvPolynomial (0, -1) := ⟨by simp, fun v => by simpa [Data.natDegreeNeEval] using h₀.2 v⟩
  rw [matrixIdentity_525, matrixIdentity_388, submoduleSystemSub_2 (by simp), neg_zero, ← E.comapSubmoduleIdentity_5 off e,
      SubmoduleSystem.Sub.comapSubmoduleEqSub,
    inf_comm]

theorem addEqStepInProof_2 (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) (h₀ : E.subalgebraMvPolynomial (0, 1)) (e : ℕ) :
    (E.sections (e + 1)).map (intMatrixCast A.F (PadicValIntPureTheory.ev 0 (e + 1))) =
        (E.ringHomBound (0, 1)).step ((E.sumR : ℝ) - e) := by
  have hidx : E.sectionCoeffCountAt ((E.sumR : ℝ) - e) = e + 1 := by
    show ((E.sumR : ℤ) - ⌈(E.sumR : ℝ) - e⌉ + 1).toNat = e + 1
    have : ⌈(E.sumR : ℝ) - e⌉ = (E.sumR : ℤ) - e := by
      rw [show (E.sumR : ℝ) - e = (((E.sumR : ℤ) - e : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.stepEqComapDistinct h₀, hidx, matrixIdentity_525]

end PrimesToRealCondition

open PrimesToRealCondition in
theorem partToReal : ∀ (_ : SubDegCondition_4) (_ : SubDegCondition_5), PrimesToRealCondition := by
  intro hconstInProof_2 hMul A k E h₀ s e
  have part : ∑ ℓ ∈ s, (A.B.relGrpOver ℓ (PadicValIntPureTheory.ev 0 (e + 1)) (E.sections (e + 1))).toReal * Real.log ℓ ≤
      A.B.rankLeMinpoly (PadicValIntPureTheory.ev 0 (e + 1)) (E.sections (e + 1)) := by
    have sum := ENNReal.summable_toReal (A.dg.summable (PadicValIntPureTheory.ev 0 (e + 1)) _
        (finInProof_5 A E (e + 1)))
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at sum
    simp only [mul_comm _ (Real.log _)]
    exact sum.sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have h₁ := hconstInProof_2 A _ (finInProof_5 A E (e + 1))
  have h₂ := hMul A _ (finInProof_5 A E e)
  rw [subIdentity_115 A E h₀, addEqStepInProof_2 A E h₀] at h₁
  have h₄ : lamBinEntropy (e + 1 + 1) ≤ lamBinEntropy (2 * e + 2) := monotoneInProof_4 (by omega)
  have h₅ : lamBinEntropy (2 * e + 1) ≤ lamBinEntropy (2 * e + 2) := monotoneInProof_4 (by omega)
  unfold SubmoduleMaskElimMaskData.asIdealEqP
  linarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesLogCondition_4
variable {A : SubmoduleMaskElimMaskData} {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k)

theorem finInProof_5 (e : ℕ) : A.B.IsStepGenerated (E.sections e) :=
  (E.submoduleSystem_2 (fun v => (E.fin v).2) e e).2

theorem imageSubset (h₀ : E.subalgebraMvPolynomial (0, 1)) : A.RangeStepCondition (E.ringHomBound (0, 1)) := by
  rw [← E.stepIdentityUnusedVariablesEq h₀]
  refine ⟨(E.rangeGtIsSaturated.image (·.fiber (0, 1))).subset
      (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [BinaryForms.Data.stepIdentity_4, E.isSaturatedIdentity _ h₀.1]
  exact SubmoduleSystem.GeneratedBy.map _ (E.submoduleSystem_2 (fun v => (E.fin v).2) _ _).1

theorem onePointInfty (h₀ : E.subalgebraMvPolynomial (0, 1)) : BinaryForms.IsIntegerStepWithin (E.ringHomBound (0, 1)) E.sumR :=
  E.stepIdentityUnusedVariablesEq h₀ ▸ E.onePointInfty h₀.1

theorem oneBound_4 (hR : 1 ≤ E.sumR) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  by_contra h
  have zero : E.existsIsUnitFactorial v = 0 := by
    ext i j
    have : (E.existsIsUnitFactorial v i j).natAbs ≤ maxEntryNatAbs (E.existsIsUnitFactorial v) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.existsIsUnitFactorial v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    have := E.bound v
    exact Int.natAbs_eq_zero.1 (by omega)
  simpa [zero] using E.one v

theorem logBound_9 {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * lamBinEntropy (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * H * R) := by
  have hR' : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have hHImpl : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have h₁ : (R : ℝ) ≤ H * R := le_mul_of_one_le_left (by linarith) hHImpl
  have h₂ : (H * R : ℝ) ≤ (H * R) ^ 3 := le_self_pow₀ (hR'.trans h₁) three_ne_zero
  have log : Real.log (2 * (4 * R : ℕ)) ≤ 3 * Real.log (2 * H * R) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    rw [mul_assoc 2 (H : ℝ), mul_pow]
    push_cast
    linarith
  have := mul_le_mul_of_nonneg_left log (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)
  rw [lamBinEntropy]
  push_cast at this ⊢
  linarith

theorem rangeEqIoc (y : A.M.F) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), A.asIdealEqP (y.step ((R : ℝ) - e)) =
      ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.asIdealEqP (y.step i) := by
  refine Finset.sum_nbij' (fun e => (R : ℤ) - e) (fun i => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range] at he
    simp only [Finset.mem_Ioc]
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    simp only [Finset.mem_range]
    omega
  · intro e _
    show ((R : ℤ) - ((R : ℤ) - e)).toNat = e
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    show (R : ℤ) - ((((R : ℤ) - i).toNat : ℕ) : ℤ) = i
    omega
  · intro e _
    push_cast
    rfl

end PrimesLogCondition_4

open PrimesLogCondition_4 in
theorem imageSubsetLhs (stepsInProof : PrimesToRealCondition) (midInProof_2 : LogDegCondition_2) (hclosedInProof : IocStepCondition) :
    PrimesLogCondition_4 := by
  intro A k E h₀ s
  have hD := hclosedInProof A _ E.sumR (imageSubset E h₀) (onePointInfty E h₀)
  have lhs : ∑ ℓ ∈ s, rangeToReal A E ℓ * Real.log ℓ = ∑ e ∈ Finset.range (2 * E.sumR),
      ∑ ℓ ∈ s, (A.B.relGrpOver ℓ (PadicValIntPureTheory.ev 0 (e + 1)) (E.sections (e + 1))).toReal * Real.log ℓ := by
    simp only [rangeToReal, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, A.D (E.z v) := Finset.sum_nonneg fun v _ => A.valueNonneg_4 (E.fin v)
  rw [lhs]
  rcases Nat.eq_zero_or_pos E.sumR with hR | hR
  · have hSLeUniv : A.D (E.ringHomBound (0, 1)) = 0 := by
      rw [hD, hR]
      simp
    rw [hSLeUniv, hR]
    simp only [mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  · have one : ∀ e ∈ Finset.range (2 * E.sumR),
        ∑ ℓ ∈ s, (A.B.relGrpOver ℓ (PadicValIntPureTheory.ev 0 (e + 1)) (E.sections (e + 1))).toReal * Real.log ℓ ≤
          (A.dg.deg (E.sections e) - A.dg.deg (E.sections (e + 1))) + A.asIdealEqP
              ((E.ringHomBound (0, 1)).step ((E.sumR : ℝ) - e)) +
            4 * lamBinEntropy (4 * E.sumR) := fun e he => by
      have step := stepsInProof A E h₀ s e
      have powLeAdd : lamBinEntropy (2 * e + 2) ≤ lamBinEntropy (4 * E.sumR) :=
          monotoneInProof_4 (by have := Finset.mem_range.1 he; omega)
      linarith
    have addLeMultiplicative : ∑ e ∈ Finset.range (2 * E.sumR), (A.dg.deg (E.sections e) - A.dg.deg (E.sections (e + 1))) =
        A.dg.deg (E.sections 0) - A.dg.deg (E.sections (2 * E.sumR)) := Finset.sum_range_sub' _ _
    have steps : ∑ e ∈ Finset.range (2 * E.sumR), A.asIdealEqP ((E.ringHomBound (0, 1)).step ((E.sumR : ℝ) - e)) =
        -A.D (E.ringHomBound (0, 1)) := by
      rw [rangeEqIoc, hD, neg_neg]
    have sum := Finset.sum_le_sum one
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, addLeMultiplicative, steps, Finset.sum_const,
        Finset.card_range,
      nsmul_eq_mul] at sum
    push_cast at sum
    have gam := midInProof_2 A E (2 * E.sumR) (by omega) hR
    rw [Finset.sum_neg_distrib] at gam
    have top := A.dg.nonpos _ (finInProof_5 E 0)
    have hH := oneBound_4 E hR
    have powLeAdd := logBound_9 hR hH
    have differentiableOnEqExp : 0 ≤ Real.log (2 * E.H * E.sumR) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ E.H := Nat.one_le_cast.2 hH
      have : (1 : ℝ) ≤ E.sumR := Nat.one_le_cast.2 hR
      nlinarith)
    have hsq : 0 ≤ (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR) := mul_nonneg (by positivity) differentiableOnEqExp
    nlinarith

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

def PrimesSupportMonomialCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ},
      E.subalgebraMvPolynomial (0, 1) → u ≠ 0 →
    E.subalgebraMvPolynomial ((u : A.F), 1) → A.RangeStepCondition z → BinaryForms.IsIntegerStepWithin z R → ∀ e : ℕ,
    padicValInt ℓ u * ((E.saturatedHull e).matrixLimUnder 1 z R - z.firstMoment * E.matrixZMod e) -
        2 * R * (A.B.relGrpOver ℓ (PadicValIntPureTheory.ev 0 e) (E.sections e)).toReal ≤
      A.B.grpOverPrimes ℓ ((E.sections e).map (intMatrixCast A.F (PadicValIntPureTheory.ev u e)))
          ((A.natDegreeNeEval_2 ℓ).isUnitIffEval ((padicValInt ℓ u : ℝ≥0) • z))

def PrimesSupportMonomialCondition_7 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ},
      E.subalgebraMvPolynomial (0, 1) → u ≠ 0 →
    E.subalgebraMvPolynomial ((u : A.F), 1) → A.RangeStepCondition z → BinaryForms.IsIntegerStepWithin z R →
    padicValInt ℓ u * ((E.h A.eNNRealLeMetric).matrixLimUnder 1 z R - z.firstMoment * ∑ v, (E.z v).firstMoment) - 2 * R *
        rangeToReal A E ℓ ≤
      (A.natDegreeNeEval_2 ℓ).b (E.ringHomBound ((u : A.F), 1)) ((A.natDegreeNeEval_2 ℓ).isUnitIffEval ((padicValInt ℓ u : ℝ≥0) • z))

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

def SupportMonomialStepCondition_2 : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) (s : A.F) (j : ℕ), 2 ≤ k → E.subalgebraMvPolynomial (s, 1) →
    E.sections (j + 1) ≤ (BinaryForms.piSubspace fun i : Fin (j + 1) =>
      (E.ringHomBound (s, 1)).step ((E.sumR : ℝ) - j - (i : ℕ) * k)).map (BinaryForms.symPowMatrix !![1, -s; 0, 1] (j + 1))

def PrimesRelCondition : Prop :=
  ∀ (A : SubmoduleMaskElimMaskData) {k : ℕ} (E : A.B.SupportMonomialDataMatrixDegData k) (ℓ : Nat.Primes) (s u : A.idealMvPowerSeries) (j G : ℕ), 2 ≤ k →
      s ≠ 0 → u ∣ s →
    E.subalgebraMvPolynomial (0, 1) → E.subalgebraMvPolynomial ((s : A.F), 1) →
    (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ ((E.ringHomBound (0, 1)).step ((E.sumR : ℝ) - j)))
      (A.B.grpOver ℓ ((E.ringHomBound ((s : A.F), 1)).step ((E.sumR : ℝ) - j - G * k)) ⊔
        A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.natDegreeNeEval_2 ℓ).T.o) ≤
      A.B.relGrpOver ℓ (PadicValIntPureTheory.ev 0 (j + 1)) (E.sections (j + 1))

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.PadicValIntENNRealTheory

end

end
