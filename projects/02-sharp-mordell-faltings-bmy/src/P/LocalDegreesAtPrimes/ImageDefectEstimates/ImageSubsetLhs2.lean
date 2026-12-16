import P.LocalDegreesAtPrimes.ImageDefectEstimates.DataResCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits NumberField modularFormCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod ArithmeticProofFramework.BinaryForms

namespace PrimesBelowCondition

variable {A : SubmoduleMaskElimMaskData} {k : ℕ}

open Classical in
def integralIdentityCoeffIdentity (E : A.B.SupportMonomialDataMatrixDegData k) (π : A.PrImpl) : ℝ :=
  if h : ∃ E' : BinaryForms.Data (A.A₀.res π.1).M k, E.ResCondition π E' then
    ∑ j ∈ Finset.range (2 * E.sumR), (FiniteMassSubmoduleSystem.rank (h.choose.sections (j + 1)) - FiniteMassSubmoduleSystem.rank (E.sections (j + 1)))
  else 0

def nNeValuation (E : A.B.SupportMonomialDataMatrixDegData k) (P : Nat.Primes) (j : ℕ) : ℝ :=
  (A.B.relGrpOver P (RedDisjointEmptyLeftTheory.evalDistinctElim (RedDisjointEmptyLeftTheory.co E.existsIsUnitFactorial E.R (j + 1)))
    ((⊤ : A.M.Sub (Fin (j + 1))).directSum (RedDisjointEmptyLeftTheory.lam E.z E.R))).toReal

def imageSubsetLhs (E : A.B.SupportMonomialDataMatrixDegData k) (P : Nat.Primes) : ℝ := ∑ j ∈ Finset.range (2 * E.sumR), nNeValuation E P j

theorem finInProof_5 (E : A.B.SupportMonomialDataMatrixDegData k) (e : ℕ) : A.B.toGaussianGeometry.IsStepGenerated (E.sections e) :=
  (E.submoduleSystem_2 (fun v => (E.fin v).2) e e).2

theorem rangeIdentity_46 (E : A.B.SupportMonomialDataMatrixDegData k) {π : A.PrImpl} (h : ∃ E' : BinaryForms.Data (A.A₀.res π.1).M k, E.ResCondition π E') :
    integralIdentityCoeffIdentity E π = ∑ j ∈ Finset.range (2 * E.sumR), (FiniteMassSubmoduleSystem.rank (h.choose.sections (j + 1)) - FiniteMassSubmoduleSystem.rank (E.sections (j + 1))) := by
  rw [integralIdentityCoeffIdentity, dif_pos h]

theorem valueNonneg_65 (length : SubBigOperatorsTheory.PrimesDataCondition) (E : A.B.SupportMonomialDataMatrixDegData k) (π : A.PrImpl) : 0 ≤ integralIdentityCoeffIdentity E π := by
  by_cases h : ∃ E' : BinaryForms.Data (A.A₀.res π.1).M k, E.ResCondition π E'
  · rw [rangeIdentity_46 E h]
    refine Finset.sum_nonneg fun j _ => sub_nonneg.2 ?_
    exact (length A E π.1 {π.2} (fun _ => h.choose) (j + 1) (by simpa using h.choose_spec)).1 π.2
      (Finset.mem_singleton_self _)
  · rw [integralIdentityCoeffIdentity, dif_neg h]

theorem valueNonneg_130 (E : A.B.SupportMonomialDataMatrixDegData k) (P : Nat.Primes) : 0 ≤ imageSubsetLhs E P :=
  Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg

theorem sumLeDim (length : SubBigOperatorsTheory.PrimesDataCondition) (E : A.B.SupportMonomialDataMatrixDegData k) (P : Nat.Primes)
    (s : Finset (A.idealMvPowerSeries →+* WittVectorSubfieldCarrier P)) : ∑ τ ∈ s, integralIdentityCoeffIdentity E ⟨P, τ⟩ ≤ A.dim * imageSubsetLhs E P := by
  classical
  set t := s.filter fun τ => ∃ E' : BinaryForms.Data (A.A₀.res P).M k, E.ResCondition ⟨P, τ⟩ E'
  have split : ∑ τ ∈ s, integralIdentityCoeffIdentity E ⟨P, τ⟩ = ∑ τ ∈ t, integralIdentityCoeffIdentity E ⟨P, τ⟩ := by
    refine (Finset.sum_filter_of_ne fun τ _ hNeInProof => ?_).symm
    by_contra h
    exact hNeInProof (by rw [integralIdentityCoeffIdentity, dif_neg h])
  rw [split]
  rcases t.eq_empty_or_nonempty with ht | ⟨τ₀, isSymmInProof_32⟩
  · rw [ht, Finset.sum_empty]
    exact mul_nonneg (le_trans zero_le_one A.one_le_dim) (valueNonneg_130 E P)
  have h₀ := (Finset.mem_filter.1 isSymmInProof_32).2
  let E' : (A.idealMvPowerSeries →+* WittVectorSubfieldCarrier P) → BinaryForms.Data (A.A₀.res P).M k := fun τ =>
    if h : ∃ E' : BinaryForms.Data (A.A₀.res P).M k, E.ResCondition ⟨P, τ⟩ E' then h.choose else h₀.choose
  have red : ∀ τ ∈ t, E.ResCondition ⟨P, τ⟩ (E' τ) := fun τ hτ => by
    have h := (Finset.mem_filter.1 hτ).2
    simp only [E', dif_pos h]
    exact h.choose_spec
  have powNeZero : ∀ τ ∈ t, integralIdentityCoeffIdentity E ⟨P, τ⟩ =
      ∑ j ∈ Finset.range (2 * E.sumR), (FiniteMassSubmoduleSystem.rank ((E' τ).sections (j + 1)) - FiniteMassSubmoduleSystem.rank (E.sections (j + 1))) := fun τ hτ => by
    have h := (Finset.mem_filter.1 hτ).2
    rw [rangeIdentity_46 E h]
    simp only [E', dif_pos h]
  rw [Finset.sum_congr rfl powNeZero, Finset.sum_comm, imageSubsetLhs, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (length A E P t E' (j + 1) red).2

theorem logBound_128 (gam : SubBigOperatorsTheory.PrimesLogCondition_2) (E : A.B.SupportMonomialDataMatrixDegData k) (t : Finset Nat.Primes) :
    ∑ P ∈ t, imageSubsetLhs E P * Real.log (P : ℕ) ≤
      2 * E.sumR * (∑ v, A.D (E.z v) + 90 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) := by
  rcases Nat.eq_zero_or_pos E.sumR with h0 | hpos
  · simp [imageSubsetLhs, h0]
  have powNeZero : ∀ j ∈ Finset.range (2 * E.sumR), ∑ P ∈ t, Real.log (P : ℕ) * nNeValuation E P j ≤
      ∑ v, A.D (E.z v) + 90 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR) := fun j hj => by
    have hj' : j + 1 ≤ 2 * E.sumR + 1 := by have := Finset.mem_range.1 hj; omega
    have low := gam A E (j + 1) t hpos hj'
    have top := A.dg.nonpos _ (finInProof_5 E (j + 1))
    simp only [Finset.sum_neg_distrib] at low
    unfold nNeValuation
    linarith
  calc ∑ P ∈ t, imageSubsetLhs E P * Real.log (P : ℕ)
      = ∑ j ∈ Finset.range (2 * E.sumR), ∑ P ∈ t, Real.log (P : ℕ) * nNeValuation E P j := by
        simp only [imageSubsetLhs, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ ∑ _j ∈ Finset.range (2 * E.sumR), (∑ v, A.D (E.z v) + 90 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) :=
        Finset.sum_le_sum powNeZero
    _ = 2 * E.sumR * (∑ v, A.D (E.z v) + 90 * E.sumR ^ 2 * Real.log (2 * E.H * E.sumR)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

theorem rangeInclusionCast {R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPolynomialPolynomialConstBallData k R H N z) : C.E.sumR = k * R := by
  simp [Data.sumR, C.range]

theorem pairFinrankBound {R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPolynomialPolynomialConstBallData k R H N z) (π : A.PrImpl)
    (E' : BinaryForms.Data (A.A₀.res π.1).M k) (hE : C.E.ResCondition π E') (s : A.idealMvPowerSeries)
    (unit : ∀ v, IsUnit (π.2 s - (N v : WittVectorSubfieldCarrier π.1))) : E'.subalgebraMvPolynomial (Pair.finrankBound π s, 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have hu := ((unit v).map (WittVector.constantCoeff (p := π.1))).ne_zero
  rw [map_sub, map_intCast] at hu
  simpa [Data.natDegreeNeEval, hE.1 v, C.existsIsUnitFactorial v, PrimesMassTheory.existsIdealMvPolynomial, Pair.finrankBound, sub_eq_add_neg] using hu

end PrimesBelowCondition

open PrimesBelowCondition in
theorem valueNonnegUnit (data : SubBigOperatorsTheory.DataResCondition_3) (length : SubBigOperatorsTheory.PrimesDataCondition) (fiber : SubBigOperatorsTheory.DataResCondition)
    (powLeDist : SubBigOperatorsTheory.DataResCondition_2) (gam : SubBigOperatorsTheory.PrimesLogCondition_2) : PrimesBelowCondition := by
  intro A k R H N z C
  have rr : (C.E.sumR : ℝ) = k * R := by exact_mod_cast rangeInclusionCast C
  refine ⟨integralIdentityCoeffIdentity C.E, imageSubsetLhs C.E, ⟨valueNonneg_65 length C.E, sumLeDim length C.E⟩,
    ⟨valueNonneg_130 C.E, fun t => ?_⟩, fun P s hP unit => ?_⟩
  · refine (logBound_128 gam C.E t).trans ?_
    have hz : ∀ v, C.E.z v = z v := C.lab
    simp only [hz, C.diteEqLeftConstEq, rr, logInProof_6]
    have kroneckerMapEqTrace : (0 : ℝ) ≤ k * R := by positivity
    have L : 0 ≤ Real.log (2 * H * (k * R)) := by exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * R))
    have : 90 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) ≤ 2000 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) L
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * (k * R))
    nlinarith
  · obtain ⟨hex, inj⟩ := data A C P hP
    have off := pairFinrankBound C P hex.choose hex.choose_spec s unit
    rw [powLeDist A C P hex.choose s hex.choose_spec inj off, rangeIdentity_46 C.E hex, ← rr]
    exact fiber A C.E P hex.choose s hex.choose_spec off

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates
