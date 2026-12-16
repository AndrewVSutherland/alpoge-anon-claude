module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.NcardConditionCardConditionCondition
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.Count

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.CharPAuxiliary
open scoped ENNReal

theorem finsuppEqMul_3 (p : ℕ) {s m : ℕ} (a : Fin s × Fin (m + 1) → ℕ) :
    Finsupp.weight (analyticAtMatrix p) (Finsupp.equivFunOnFinite.symm a) = p * WittVectorDegrees.ProjectiveVarietiesCondition.wt (WittVectorDegrees.wittVector_10 p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun v c => c • analyticAtMatrix p v) (fun _ => zero_smul ℕ _), WittVectorDegrees.ProjectiveVarietiesCondition.wt,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, analyticAtMatrix, WittVectorDegrees.wittVector_10, pow_succ]
  ring

theorem finsuppEqMul_4 (p : ℕ) {s m : ℕ} (i : Fin s) (a : Fin s × Fin (m + 1) → ℕ) :
    Finsupp.weight (mvPolynomialWittVector_3 p i) (Finsupp.equivFunOnFinite.symm a) = p * WittVectorDegrees.ProjectiveVarietiesCondition.wt (WittVectorDegrees.wittVector_8 p i) a := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ (fun v c => c • mvPolynomialWittVector_3 p i v) (fun _ => zero_smul ℕ _), WittVectorDegrees.ProjectiveVarietiesCondition.wt,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul, mvPolynomialWittVector_3, WittVectorDegrees.wittVector_8]
  split_ifs <;> ring

theorem finsuppIdentity_50 (p : ℕ) [Fact p.Prime] {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin (m + 1) →₀ ℕ) → Prop) :
    eNNReal_3 p (m := m + 1) x A =
      WittVectorDegrees.eNNRealLeMetric (n := s) (m := m) (x ^ p) (WittVectorDegrees.wittVector_10 p) (fun a => A (Finsupp.equivFunOnFinite.symm a)) := by
  unfold eNNReal_3 WittVectorDegrees.eNNRealLeMetric
  rw [← (Finsupp.equivFunOnFinite (α := Fin s × Fin (m + 1)) (M := ℕ)).symm.tsum_eq]
  congr 1
  funext a
  by_cases h : A (Finsupp.equivFunOnFinite.symm a)
  · simp only [h, ↓reduceIte, finsuppEqMul_3, pow_mul]
  · simp only [h, ↓reduceIte]

theorem finsuppWeight_14 (p : ℕ) [Fact p.Prime] {s m h u K : ℕ} (hh : m + 1 ≤ 4 ^ h)
    {z : ℝ≥0∞} (hz : z ^ (2 * p ^ (m + 1)) = 2⁻¹) (i : Fin s) (hK : 2 * u * p ^ (m + 1) ≤ K) :
    2 ^ u * eNNReal_3 p (m := m + 1) (z ^ 2) (fun b => K < Finsupp.weight (mvPolynomialWittVector_3 p i) b) ≤
      2 * 2 ^ h * eNNReal_3 p (s := s) (m := m + 1) (z ^ 2) (fun _ => True) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hz' : (z ^ p) ^ (2 * p ^ m) = 2⁻¹ := by
    rw [← pow_mul, ← hz]; congr 1; ring
  rw [finsuppIdentity_50, finsuppIdentity_50, ← pow_mul, mul_comm 2 p, pow_mul]
  calc 2 ^ u * WittVectorDegrees.eNNRealLeMetric ((z ^ p) ^ 2) (WittVectorDegrees.wittVector_10 p)
        (fun a => K < Finsupp.weight (mvPolynomialWittVector_3 p i) (Finsupp.equivFunOnFinite.symm a))
      ≤ 2 ^ u * WittVectorDegrees.eNNRealLeMetric ((z ^ p) ^ 2) (WittVectorDegrees.wittVector_10 p) (fun a => 2 * u * p ^ m < a.wt (WittVectorDegrees.wittVector_8 p i)) := by
        gcongr
        refine WittVectorDegrees.CountImpl.sumLeSumOfSubsetOfNonnegLogNonnegLe _ _ fun a ha => ?_
        rw [finsuppEqMul_4] at ha
        refine Nat.lt_of_mul_lt_mul_left (a := p) ?_
        calc p * (2 * u * p ^ m) = 2 * u * p ^ (m + 1) := by ring
          _ ≤ K := hK
          _ < _ := ha
    _ ≤ _ := WittVectorDegrees.matrixIdentity_88 hp hz' hh i

theorem finsuppWeight_16 (p : ℕ) [Fact p.Prime] {s m l y : ℕ} (hm : m ≠ 0)
    (hh : m ≤ 4 ^ ((l + 1) / 2)) {x : ℝ≥0∞} (hx : x ^ p ^ m = 2⁻¹) (i : Fin s) :
    2 ^ (y / 2) * eNNReal_3 p (m := m) x (fun b => (l + y) * p ^ m < Finsupp.weight (mvPolynomialWittVector_3 p i) b) ≤
      4 * eNNReal_3 p (s := s) (m := m) x (fun _ => True) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  set z : ℝ≥0∞ := x ^ ((2 : ℝ)⁻¹) with ratFunc_83
  have hz2 : z ^ 2 = x := by
    rw [ratFunc_83, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hz : z ^ (2 * p ^ (m + 1)) = 2⁻¹ := by rw [pow_mul, hz2, hx]
  have key := finsuppWeight_14 p (s := s) (u := (l + y) / 2) (K := (l + y) * p ^ (m + 1))
    hh hz i (Nat.mul_le_mul_right _ (by omega))
  rw [hz2] at key
  set A := eNNReal_3 p (m := m + 1) x (fun b => (l + y) * p ^ (m + 1) < Finsupp.weight (mvPolynomialWittVector_3 p i) b)
  set Z := eNNReal_3 p (s := s) (m := m + 1) x (fun _ => True)
  have h2 : ((2 : ℝ≥0∞) ^ ((l + 1) / 2)) * 2 ^ (y / 2) ≤ 2 * 2 ^ ((l + y) / 2) := by
    rw [← pow_add, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hNeInProof : (2 : ℝ≥0∞) ^ ((l + 1) / 2) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hnt : (2 : ℝ≥0∞) ^ ((l + 1) / 2) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  refine (ENNReal.mul_le_mul_iff_right hNeInProof hnt).1 ?_
  calc 2 ^ ((l + 1) / 2) * (2 ^ (y / 2) * A) = (2 ^ ((l + 1) / 2) * 2 ^ (y / 2)) * A := by ring
    _ ≤ (2 * 2 ^ ((l + y) / 2)) * A := by gcongr
    _ = 2 * (2 ^ ((l + y) / 2) * A) := by ring
    _ ≤ 2 * (2 * 2 ^ ((l + 1) / 2) * Z) := by gcongr
    _ = 2 ^ ((l + 1) / 2) * (4 * Z) := by ring

end Arithmetic.WittVectorMethod.CharPAuxiliary

theorem Arithmetic.WittVectorMethod.CharPAuxiliary.primeArithmetic_3 : ∀ (p : ℕ) [Fact p.Prime], Arithmetic.WittVectorMethod.CharPAuxiliary.ENNRealENNRealCondition_3 p := by
  intro p _ s l x _ _ _ hx i y
  refine Arithmetic.WittVectorMethod.CharPAuxiliary.finsuppWeight_16 p (pow_ne_zero _ two_ne_zero) ?_ hx i
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)
