import P.LocalDegreesAtPrimes.ImageDefectEstimates.ArithmeticAllDegreesFormCondition

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard

namespace ArithmeticAllDegreesFormCondition_74

theorem memIdeal {R : Type} [CommRing R] {ℓ : ℕ} (hℓ : ℓ.Prime) {a b : R} (h : ArithmeticAllDegreesFormCondition_45 ℓ a b) (n : ℕ) :
    ArithmeticAllDegreesFormCondition_45 ℓ (a ^ n) (b ^ n) := by
  obtain ⟨x, y, m, hm, hxy⟩ := h
  have mem : (m : R) ^ (2 * n) ∈ Ideal.span ({a ^ n, b ^ n} : Set R) := by
    rw [← hxy]
    refine Ideal.add_pow_mem_of_pow_mem_of_le _ (m := n) (n := n) ?_ ?_ (by omega)
    · rw [mul_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · rw [mul_pow]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 mem
  exact ⟨c, d, m ^ (2 * n), fun h => hm (hℓ.dvd_of_dvd_pow h), by rw [hcd, Nat.cast_pow]⟩

theorem subMemIdeal_2 {R : Type} [CommRing R] {s Q : R} (h : IsCoprime s Q) (M M' : ℤ) :
    ((M - M' : ℤ) : R) ∈ Ideal.span ({s - M * Q, s - M' * Q} : Set R) := by
  obtain ⟨x, y, hxy⟩ := h
  refine Ideal.mem_span_pair.2 ⟨(M - M') * x - (y + x * M), y + x * M, ?_⟩
  push_cast
  linear_combination ((M : R) - M') * hxy

theorem ptsLeEval {κ ι : Type} [Fintype κ] [Fintype ι] (f : κ → ι → ℝ) : ∃ c, 0 ≤ c ∧ ∀ p i, f p i ≤ c :=
  ⟨∑ p, ∑ i, |f p i|, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, fun p i =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |f p i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun p => ∑ i, |f p i|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p)))⟩

theorem comonNe {A : SubmoduleMaskElimMaskData} (comonInProof : MatrixSubCondition_2 A.dg) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι A.idealMvPowerSeries) (S : A.M.Sub ι) (hS : A.B.IsStepGenerated S) (ℓ : Nat.Primes) : A.B.relGrpOver_4 ℓ t S ≠ ∞ := by
  obtain ⟨c, hc, hle⟩ := ptsLeEval fun p i => varLocalHeight (t p i)
  exact (comonInProof t S c ∅ hS hc hle).1 ℓ

theorem matrixBound_189 (A : SubmoduleMaskElimMaskData) (ℓ : Nat.Primes) (a : A.idealMvPowerSeries) (Z : ℕ → A.M.Sub Unit) (r : ℕ) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ r) (A.natDegreeNeEval_2 ℓ).T.o ≤ subInProof_103 A ℓ a Z r :=
  le_sup_right

theorem eNNRealLeRel_4 (comonInProof_2 : PrimesSubCondition_17) (comonInProof_3 : PrimesSubCondition_8) (hVal : PrimesStepCondition_2) {A : SubmoduleMaskElimMaskData} {k R H : ℕ}
    {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.MvPolynomialPolynomialConstBallData k R H N z) (ℓ : Nat.Primes) (s : A.idealMvPowerSeries) (Q e : ℕ)
    (a : Fin k → A.idealMvPowerSeries) (U : A.M.Sub Unit) (ha : ∀ v, a v ≠ 0 ∧ ArithmeticAllDegreesFormCondition_72 ℓ (a v) (s - N v * Q))
    (hcoImpl : Pairwise fun v w => ArithmeticAllDegreesFormCondition_45 ℓ (a v) (a w)) :
    ∑ v, ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ (a v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (FiniteMassSubmoduleSystem.rank U - FiniteMassSubmoduleSystem.rank ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.natDegreeNeEval_2 ℓ).T.rel (A.B.grpOver ℓ U) (A.B.op ℓ (BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) e) (A.B.grpOver ℓ (C.E.sections e))) := by
  refine (Finset.sum_le_sum fun v _ => comonInProof_2 A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i)) (2 * R) U (ha v).1
    fun i i' h => (z v).anti (by have : (i : ℝ) ≤ i' := Nat.cast_le.2 h; linarith)).trans ?_
  exact comonInProof_3 A ℓ k (fun v => a v ^ (2 * R)) (fun v => subInProof_103 A ℓ (a v) (fun i => (z v).step ((R : ℝ) - i)) (2 * R))
    _ U (fun v w hvw => memIdeal ℓ.2 (hcoImpl hvw) (2 * R))
    fun v => ⟨matrixBound_189 _ _ _ _ _, hVal A C ℓ s (a v) Q e v (ha v).2⟩

end ArithmeticAllDegreesFormCondition_74

open ArithmeticAllDegreesFormCondition_74 in
theorem subNeZeroLog : ArithmeticAllDegreesFormCondition_74 := by
  intro comonInProof_2 comonInProof_3 hVal cardCondition_67 cardCondition_68 cardCondition A k R H N z C s Q coreInProof_99 hNeInProof hQ hSMemQ
  obtain ⟨-, comonInProof⟩ := coreInProof_99
  set u : Fin k → A.idealMvPowerSeries := fun v => s - (N v : A.idealMvPowerSeries) * (Q : A.idealMvPowerSeries)
  have hu0 : ∀ v, u v ≠ 0 := fun v => sub_ne_zero.2 (hNeInProof v)
  have hX : 0 ≤ Real.log (2 * H) := by
    rcases Nat.eq_zero_or_pos H with h | h
    · simp [h]
    · exact Real.log_nonneg (by have : (1 : ℝ) ≤ H := Nat.one_le_cast.2 h; linarith)
  have pair : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ Real.log (2 * H) ∧
      (D : A.idealMvPowerSeries) ∈ Ideal.span {u v, u w} := by
    intro v w hvw
    have hD : N v - N w ≠ 0 := sub_ne_zero.2 (C.inj.ne hvw)
    refine ⟨N v - N w, hD, ?_, subMemIdeal_2 hSMemQ _ _⟩
    have hD' : ((N v - N w : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hD
    refine Real.log_le_log (abs_pos.2 hD') ?_
    have h₁ := C.le v
    have h₂ := C.le w
    have : |N v - N w| ≤ 2 * (H : ℤ) := (abs_sub _ _).trans (by linarith)
    rw [← Int.cast_abs]
    exact_mod_cast this
  obtain ⟨𝔓, a, hdivImpl, ha, hcoImpl, hx⟩ := cardCondition_67 A.F k u (Real.log (2 * H)) hu0 hX pair
  refine ⟨𝔓, fun v => ∑ ℓ ∈ 𝔓, Real.log ℓ * (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F),
    hdivImpl, hx, ?_⟩
  obtain ⟨-, hint, -, existsSmall, -⟩ := cardCondition A C s Q hNeInProof hQ
  set y := arithmeticAllDegreesForm_2 C s Q with hy
  have hz : ∀ v, BinaryForms.IsIntegerStepWithin (z v) R := fun v => by
    have := C.E.int v
    rwa [C.lab v, C.range v] at this
  have differentiableOnEqExp : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)
  obtain ⟨-, hint, -, existsSmall, -⟩ := cardCondition A C s Q hNeInProof hQ
  have hz : ∀ v, BinaryForms.IsIntegerStepWithin (z v) R := fun v => by
    have := C.E.int v
    rwa [C.lab v, C.range v] at this
  have differentiableOnEqExp : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (Nat.one_le_cast.2 ℓ.2.one_lt.le)
  have key : ∀ j ∈ Finset.range (2 * (k * R)), ∀ ℓ ∈ 𝔓,
      ∑ v, (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (FiniteMassSubmoduleSystem.rank ((arithmeticAllDegreesForm_2 C s Q).step ((k * R : ℕ) - (j : ℝ))) - FiniteMassSubmoduleSystem.rank ((z v).step ((R : ℝ) - i))) 0) ≤
      (A.B.relGrpOver_4 ℓ (BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) (j + 1)) (C.E.sections (j + 1))).toReal := by
    intro j _ ℓ _
    have hfin := comonNe comonInProof (BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) (j + 1)) (C.E.sections (j + 1))
      (C.E.submoduleSystem_2 (fun v => (C.E.fin v).2) (j + 1) (j + 1)).2 ℓ
    have hle := eNNRealLeRel_4 comonInProof_2 comonInProof_3 hVal C ℓ s Q (j + 1) (a ℓ) ((arithmeticAllDegreesForm_2 C s Q).step ((k * R : ℕ) - (j : ℝ)))
      (ha ℓ) (hcoImpl ℓ)
    rw [← (existsSmall j).2] at hle
    rw [← ENNReal.ofReal_le_iff_le_toReal hfin, ENNReal.ofReal_sum_of_nonneg fun v _ =>
      mul_nonneg (div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans A.one_le_dim))
        (Finset.sum_nonneg fun _ _ => le_max_right _ _)]
    rw [← (existsSmall j).2]
    exact hle
  have comon : ∀ v, ((k * R : ℝ) + (arithmeticAllDegreesForm_2 C s Q).firstMoment) * (R - (z v).firstMoment) - radius (arithmeticAllDegreesForm_2 C s Q).shiftByNegFirstMoment * radius (z v).shiftByNegFirstMoment ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ i ∈ Finset.range (2 * R),
        max (FiniteMassSubmoduleSystem.rank ((arithmeticAllDegreesForm_2 C s Q).step ((k * R : ℕ) - (j : ℝ))) - FiniteMassSubmoduleSystem.rank ((z v).step ((R : ℝ) - i))) 0 := fun v => by
    have := cardCondition_68 A (arithmeticAllDegreesForm_2 C s Q) (z v) (k * R) R hint (hz v)
    push_cast at this ⊢
    exact this
  have hx0 : ∀ v, 0 ≤ ∑ ℓ ∈ 𝔓, Real.log ℓ * (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / Module.finrank ℚ A.F : ℝ) :=
    fun v => Finset.sum_nonneg fun ℓ _ => mul_nonneg (differentiableOnEqExp ℓ) (by positivity)
  have last : ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓, Real.log ℓ *
      ∑ v, (padicValInt ℓ (Algebra.norm ℤ (a ℓ v)) / A.dim * ∑ i ∈ Finset.range (2 * R),
        max (FiniteMassSubmoduleSystem.rank ((arithmeticAllDegreesForm_2 C s Q).step ((k * R : ℕ) - (j : ℝ))) - FiniteMassSubmoduleSystem.rank ((z v).step ((R : ℝ) - i))) 0) ≤
      ∑ j ∈ Finset.range (2 * (k * R)), ∑ ℓ ∈ 𝔓,
        Real.log ℓ * (A.B.relGrpOver_4 ℓ (BinaryForms.monomialRow (s, (Q : A.idealMvPowerSeries)) (j + 1)) (C.E.sections (j + 1))).toReal :=
    Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left (key j hj ℓ hℓ) (differentiableOnEqExp ℓ)
  beta_reduce
  refine le_trans (Finset.sum_le_sum (ι := Fin k) (N := ℝ) fun v _ => mul_le_mul_of_nonneg_left (comon v) (hx0 v))
    (le_of_eq_of_le ?_ last)
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [SubmoduleMaskElimMaskData.dim]
  ring

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
