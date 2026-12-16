module
public import P.SmallPlaneModels.DifferentialsAndResidues.LogHeightLeBound

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction
open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial TruncatedWittVectorCarrier
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (TruncatedWittVectorCarrier p k) A] [CharP K p]

namespace RedCoordAlgebraMapRedData
variable (M : RedCoordAlgebraMapRedData p k K A) (E : α → A) (P : valuationSubringInProof k K)

omit [CharP K p] in
def ValuationSubringAlgebraMapCondition_2 (u : A) : Prop :=
  M.red u ≠ 0 ∧ ∀ φ : M.Lift, M.RelIndexCondition E P φ → P.1 (φ.logHeightLeFinrank_3 u / M.red u ^ p) ≤ WithZero.exp (p : ℤ)

variable {M E P} {u v : A}

private theorem valueEqZero_1174 (φ : M.Lift) : φ.logHeightLeFinrank_3 1 = 0 := by
  have h := φ.mulEqRed 1 1
  rw [mul_one, map_one, one_pow, one_mul] at h
  linear_combination -h

private theorem redIdentity_24 (φ : M.Lift) (hu : M.red u ≠ 0) (hvImpl : M.red v ≠ 0) :
    φ.logHeightLeFinrank_3 (u * v) / M.red (u * v) ^ p = φ.logHeightLeFinrank_3 u / M.red u ^ p + φ.logHeightLeFinrank_3 v / M.red v ^ p := by
  rw [φ.mulEqRed, map_mul, mul_pow]
  field_simp
  ring

theorem reverseInProof_4 : M.ValuationSubringAlgebraMapCondition_2 E P 1 := by
  refine ⟨by simp, fun φ _ => ?_⟩
  simp [valueEqZero_1174]

theorem ValuationSubringAlgebraMapCondition_2.mul (hu : M.ValuationSubringAlgebraMapCondition_2 E P u) (hvImpl : M.ValuationSubringAlgebraMapCondition_2 E P v) : M.ValuationSubringAlgebraMapCondition_2 E P (u * v) := by
  refine ⟨by rw [map_mul]; exact mul_ne_zero hu.1 hvImpl.1, fun φ hφ => ?_⟩
  rw [redIdentity_24 φ hu.1 hvImpl.1]
  exact (Valuation.map_add _ _ _).trans (max_le (hu.2 φ hφ) (hvImpl.2 φ hφ))

theorem ValuationSubringAlgebraMapCondition_2.pow (hu : M.ValuationSubringAlgebraMapCondition_2 E P u) (n : ℕ) : M.ValuationSubringAlgebraMapCondition_2 E P (u ^ n) := by
  induction n with
  | zero => simpa using reverseInProof_4
  | succ n ih => rw [pow_succ]; exact ih.mul hu

theorem prodMembership_24 {ι : Type} {s : Finset ι} {f : ι → A} (h : ∀ i ∈ s, M.ValuationSubringAlgebraMapCondition_2 E P (f i)) :
    M.ValuationSubringAlgebraMapCondition_2 E P (∏ i ∈ s, f i) :=
  Finset.prod_induction f _ (fun _ _ ha hb => ha.mul hb) reverseInProof_4 h

theorem ValuationSubringAlgebraMapCondition_2.aInProof (hvImpl : M.ValuationSubringAlgebraMapCondition_2 E P v) (h : M.ValuationSubringAlgebraMapCondition_2 E P (u * v)) : M.ValuationSubringAlgebraMapCondition_2 E P u := by
  have hu : M.red u ≠ 0 := fun h0 => h.1 (by rw [map_mul, h0, zero_mul])
  refine ⟨hu, fun φ hφ => ?_⟩
  have he := redIdentity_24 φ hu hvImpl.1
  rw [← sub_eq_iff_eq_add.2 he]
  exact (Valuation.map_sub _ _ _).trans (max_le (h.2 φ hφ) (hvImpl.2 φ hφ))

omit [CharP K p] in
theorem redBoundMapDiv (hu : u ∈ M.subalgebraInProof_27 E P) (h0 : M.red u ≠ 0) (h1 : P.valuationIdentity (M.red u) ≤ 1) :
    M.ValuationSubringAlgebraMapCondition_2 E P u := by
  refine ⟨h0, fun φ hφ => ?_⟩
  have hle := ((redBound_3.1 hu) φ hφ).2
  rw [map_div₀, map_pow, valuationSubringInProof.subtypeIdentity P h0, div_le_iff₀ (pow_pos (zero_lt_iff.2 WithZero.exp_ne_zero) _),
    ← WithZero.exp_nsmul, ← WithZero.exp_add]
  refine hle.trans ?_
  rw [← WithZero.exp_zero, WithZero.exp_le_exp]
  simp only [nsmul_eq_mul]
  have hp : (0 : ℤ) ≤ p := Int.natCast_nonneg p
  nlinarith

theorem unitSubalgebra {D N Z : A} {e : ℕ} (h : u * D = N * Z ^ e) (hD : D ∈ M.subalgebraInProof_27 E P)
    (hD1 : P.1 (M.red D) = 1) (hN : N ∈ M.subalgebraInProof_27 E P) (hN1 : P.1 (M.red N) = 1)
    (hZImpl : Z ∈ M.subalgebraInProof_27 E P) (hZ0 : M.red Z ≠ 0) (hZ1 : P.valuationIdentity (M.red Z) ≤ 1) : M.ValuationSubringAlgebraMapCondition_2 E P u := by
  have unit {w : A} (hw : w ∈ M.subalgebraInProof_27 E P) (hw1 : P.1 (M.red w) = 1) : M.ValuationSubringAlgebraMapCondition_2 E P w :=
    redBoundMapDiv hw (fun h => by simp [h] at hw1) (by simp [valuationSubringInProof.valuationIdentity, hw1])
  refine (unit hD hD1).aInProof ?_
  rw [h]
  exact (unit hN hN1).mul ((redBoundMapDiv hZImpl hZ0 hZ1).pow e)

omit [Fact p.Prime] [CharP K p] in
private theorem valuationLeOne_5 {t : K} (ht : P.1 t ≤ 1) (f : k[X]) : P.1 (aeval t f) ≤ 1 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact (Valuation.map_add _ _ _).trans (max_le hf hg)
  | monomial n a =>
    rw [aeval_monomial, map_mul, map_pow]
    have ha : P.1 (algebraMap k K a) ≤ 1 := by
      rcases eq_or_ne a 0 with rfl | ha
      · simp
      · rw [P.2.2 a ha]
    exact mul_le_one' ha (pow_le_one' ht n)

theorem aevalInProof_17 {w : A} (huw : u * w = 1) (hw : w ∈ M.subalgebraInProof_27 E P) (hw1 : P.1 (M.red w) < 1)
    (differentiableOnEqExp : M.ValuationSubringAlgebraMapCondition_2 E P w) {π : (TruncatedWittVectorCarrier p k)[X]} (hπ : π.Monic) : M.ValuationSubringAlgebraMapCondition_2 E P (aeval u π) := by
  let : Invertible u := ⟨w, by rw [mul_comm, huw], huw⟩
  have hAevalIdentity_8 : aeval u π * w ^ π.natDegree = aeval w π.reverse := by
    have h := eval₂_reverse_mul_pow (algebraMap (TruncatedWittVectorCarrier p k) A) u π
    rw [← aeval_def, ← aeval_def, show (⅟u : A) = w from rfl] at h
    rw [← h, mul_assoc, ← mul_pow, huw, one_pow, mul_one]
  obtain ⟨q, hq⟩ := X_dvd_sub_C (p := π.reverse)
  rw [coeff_zero_reverse, hπ.leadingCoeff, sub_eq_iff_eq_add] at hq
  have hR : aeval w π.reverse = 1 + w * aeval w q := by
    rw [hq, map_add, map_mul, aeval_X, map_one, map_one, add_comm]
  have hmem : aeval w π.reverse ∈ M.subalgebraInProof_27 E P :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 hw) (aeval_mem_adjoin_singleton _ _)
  have hv1 : P.1 (M.red (aeval w π.reverse)) = 1 := by
    rw [hR, map_add, map_one, map_mul]
    refine Valuation.map_one_add_of_lt _ ?_
    rw [map_mul, aevalIdentity_108]
    calc P.1 (M.red w) * P.1 (aeval (M.red w) (q.map toFunCoeff)) ≤ P.1 (M.red w) * 1 :=
          mul_le_mul_right (valuationLeOne_5 hw1.le _) _
      _ < 1 := by rwa [mul_one]
  have hLogLePow_15 : M.ValuationSubringAlgebraMapCondition_2 E P (aeval w π.reverse) :=
    redBoundMapDiv hmem (fun h => by simp [h] at hv1) (by simp [valuationSubringInProof.valuationIdentity, hv1])
  exact (differentiableOnEqExp.pow _).aInProof (hAevalIdentity_8 ▸ hLogLePow_15)

theorem ValuationSubringAlgebraMapCondition_2.countSizeCoeff [IsAlgClosed k] [submoduleInProof_4 k K] (hx : CoeffSubfieldCondition k M.algebraMapIdentity) (hu : M.ValuationSubringAlgebraMapCondition_2 E P u)
    (hordImpl : ((P.valuationIdentity (M.red u) : ℤ) : k) ≠ 0) (hex : ∃ φ : M.Lift, M.RelIndexCondition E P φ) {ψ : M.Lift}
    (hψ : ψ.logHeightLeFinrank_3 u = 0) : M.RelIndexCondition E P ψ := by
  obtain ⟨φ, hφ⟩ := hex
  have hd := withZeroIdentity_7 hx P hordImpl
  have hv0Impl : P.1 (M.red u) ≠ 0 := by simpa using hu.1
  refine hφ.redInverseSubZero hx (u := u) (fun h => ?_) ?_ hψ
  · rw [h, map_zero, eq_comm, mul_eq_zero] at hd
    exact hd.elim hv0Impl WithZero.exp_ne_zero
  · have hl := hu.2 φ hφ
    rw [map_div₀, map_pow, div_le_iff₀ (pow_pos (zero_lt_iff.2 hv0Impl) _)] at hl
    refine hl.trans (le_of_eq ?_)
    rw [hd, mul_pow, mul_comm (WithZero.exp (p : ℤ)), mul_assoc, ← WithZero.exp_nsmul, ← WithZero.exp_add]
    congr 2
    simp only [nsmul_eq_mul]
    ring

end RedCoordAlgebraMapRedData
end Arithmetic.CurveReduction
