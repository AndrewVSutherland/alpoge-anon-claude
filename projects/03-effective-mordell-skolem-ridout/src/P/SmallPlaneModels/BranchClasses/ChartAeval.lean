module
public import P.SmallPlaneModels.BranchClasses.AevalMonomialCoeff
public import P.SmallPlaneModels.BranchClasses.Small

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

section Valuation

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem algebraMapLeOne_12 (Q : valuationSubringInProof k K) (c : k) : Q.1 (algebraMap k K c) ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact (Q.2.2 c hc).le

private theorem valuationBound_52 {Q : valuationSubringInProof k K} {a : K} (ha : Q.1 a ≤ 1) {m : ℕ} (hm : m ≠ 0) :
    Q.1 (a ^ m) ≤ Q.1 a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [map_pow, pow_succ]
  exact mul_le_of_le_one_left' (pow_le_one' ha m)

private theorem valuationLtOne_50 {Q : valuationSubringInProof k K} {a : K} (ha : 1 < Q.1 a) : Q.1 a⁻¹ < 1 := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at ha
  refine lt_of_not_ge fun hs => ?_
  have h1 := le_mul_of_one_le_left' (b := Q.1 a⁻¹) (a := Q.1 a) hs
  rw [← map_mul, inv_mul_cancel₀ ha0, map_one] at h1
  exact absurd ha (not_lt.2 h1)

private theorem oneIdentity_386 (Q : valuationSubringInProof k K) {n : ℕ} {f : ℕ → K} {t : K}
    (hfnImpl : f n = 1) (hf : ∀ j ≤ n, Q.1 (f j) ≤ 1) (rEqZero : Q.1 (f 0) = 1)
    (ht : ∑ j ∈ Finset.range (n + 1), f j * t ^ j = 0) : Q.1 t = 1 := by
  have hle : Q.1 t ≤ 1 := by
    refine le_of_not_gt fun hlt => ?_
    have ht0Impl : t ≠ 0 := by
      rintro rfl
      simp at hlt
    have hs := valuationLtOne_50 hlt
    have e : ∑ j ∈ Finset.range n, f j * t⁻¹ ^ (n - j) = -1 := by
      have h2 := congrArg (· * t⁻¹ ^ n) ht
      simp only [zero_mul, Finset.sum_mul] at h2
      rw [Finset.sum_range_succ, hfnImpl, one_mul, ← mul_pow, mul_inv_cancel₀ ht0Impl, one_pow] at h2
      have e2 : ∑ j ∈ Finset.range n, f j * t ^ j * t⁻¹ ^ n = ∑ j ∈ Finset.range n, f j * t⁻¹ ^ (n - j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hj)
        rw [hm, show j + m + 1 - j = m + 1 by omega, show j + m + 1 = j + (m + 1) by ring, pow_add, ← mul_assoc,
          mul_assoc (f j), ← mul_pow, mul_inv_cancel₀ ht0Impl, one_pow, mul_one]
      rw [← e2]
      linear_combination h2
    have hlt1 : Q.1 (∑ j ∈ Finset.range n, f j * t⁻¹ ^ (n - j)) < 1 := by
      refine Valuation.map_sum_lt _ one_ne_zero fun j hj => ?_
      have hj := Finset.mem_range.1 hj
      rw [map_mul]
      exact (mul_le_of_le_one_left' (hf j hj.le)).trans_lt ((valuationBound_52 hs.le (by omega)).trans_lt hs)
    rw [e, Valuation.map_neg, map_one] at hlt1
    exact lt_irrefl _ hlt1
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have e : f 0 = -∑ j ∈ Finset.range n, f (j + 1) * t ^ (j + 1) := by
    rw [Finset.sum_range_succ'] at ht
    simp only [pow_zero, mul_one] at ht
    linear_combination ht
  have h0 : Q.1 (f 0) < 1 := by
    rw [e, Valuation.map_neg]
    refine Valuation.map_sum_lt _ one_ne_zero fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    rw [map_mul]
    exact (mul_le_of_le_one_left' (hf (j + 1) (by omega))).trans_lt
      ((valuationBound_52 hle (by omega)).trans_lt hlt)
  rw [rEqZero] at h0
  exact lt_irrefl _ h0

private theorem rangeEqZero_21 {n : ℕ} {f : ℕ → K} {a u W : K} (hu : u ≠ 0) (hW : W ≠ 0)
    (h : ∑ j ∈ Finset.range (n + 1), f j * a ^ j * u ^ (n - j) = 0) :
    ∑ j ∈ Finset.range (n + 1), f j / W ^ (n - j) * (a / (u * W)) ^ j = 0 := by
  have e : ∑ j ∈ Finset.range (n + 1), f j / W ^ (n - j) * (a / (u * W)) ^ j =
      (∑ j ∈ Finset.range (n + 1), f j * a ^ j * u ^ (n - j)) / (u * W) ^ n := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    rw [Nat.add_sub_cancel_left, div_pow, mul_pow, div_mul_div_comm,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hW) (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hW)))
        (pow_ne_zero _ (mul_ne_zero hu hW))]
    ring
  rw [e, h, zero_div]

private theorem aevalLtOne_7 (Q : valuationSubringInProof k K) {x : K} (hx : 1 < Q.1 x) {p : k[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) : Q.1 (aeval x p / x ^ d - algebraMap k K (p.coeff d)) < 1 := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hi := valuationLtOne_50 hx
  have e : aeval x p / x ^ d - algebraMap k K (p.coeff d) =
      ∑ i ∈ Finset.range d, algebraMap k K (p.coeff i) * x⁻¹ ^ (d - i) := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_range_succ, add_div, Finset.sum_div]
    simp only [Algebra.smul_def]
    rw [mul_div_assoc, div_self (pow_ne_zero _ hx0), mul_one, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
    rw [hm, show i + m + 1 - i = m + 1 by omega, inv_pow, ← div_eq_mul_inv,
      div_eq_div_iff (pow_ne_zero _ hx0) (pow_ne_zero _ hx0)]
    ring
  rw [e]
  refine Valuation.map_sum_lt _ one_ne_zero fun i hi' => ?_
  have := Finset.mem_range.1 hi'
  rw [map_mul]
  exact (mul_le_of_le_one_left' (algebraMapLeOne_12 Q _)).trans_lt
    ((valuationBound_52 hi.le (by omega)).trans_lt hi)

private theorem aevalLeOne_7 (Q : valuationSubringInProof k K) {x : K} (hx : 1 < Q.1 x) {p : k[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) : Q.1 (aeval x p / x ^ d) ≤ 1 := by
  rw [← sub_add_cancel (aeval x p / x ^ d) (algebraMap k K (p.coeff d))]
  exact Q.1.map_add_le (aevalLtOne_7 Q hx hp).le (algebraMapLeOne_12 Q _)

private theorem aevalEqOne_7 (Q : valuationSubringInProof k K) {x : K} (hx : 1 < Q.1 x) {p : k[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) (hc : p.coeff d ≠ 0) : Q.1 (aeval x p / x ^ d) = 1 := by
  have h1 : Q.1 (algebraMap k K (p.coeff d)) = 1 := Q.2.2 _ hc
  have h := (aevalLtOne_7 Q hx hp).trans_eq h1.symm
  rw [← sub_add_cancel (aeval x p / x ^ d) (algebraMap k K (p.coeff d)), Q.1.map_add_eq_of_lt_right h, h1]

end Valuation

private abbrev CoreBranchComputableGtBranchData.chartSizeCore_2 {s : BasisBranchData} {k : Type} [Field k] [IsAlgClosed k] (b : CoreBranchComputableGtBranchData s k)
    (C : NumberFieldMvPolynomialCondition b.core) (c : s.σ.Γ) : Fin 3 → C.K :=
  s.σ.chartSize_3 C.ξ C.υ (DepTauCardDepData.kerEqIdeal b.core) (DepTauCardDepData.chartSize_2 b.core) c

private theorem valuePos_139 (s : BasisBranchData) : 0 < s.σ.irredInProof := by
  have := s.σ.two_le
  unfold DepTauCardDepData.irredInProof
  omega

variable {s : BasisBranchData} {k : Type} [Field k] [IsAlgClosed k] {b : CoreBranchComputableGtBranchData s k} {P : ModelMvPolynomialDualIsHomogeneous k} {A B : s.σ.Γ}
  {e : ℕ} (h : P.LeadingDenominatorCondition b A B e) (C : NumberFieldMvPolynomialCondition b.core)

private theorem lamNeAevalAeval (A : s.σ.Γ) : ∃ lam : C.K, lam ≠ 0 ∧ ∀ c j,
    aevalAeval (b.toAffinePoint_7 C A) (b.toAffinePoint_20 C A) (b.polynomialMvPolynomial_4 A (s.σ.s c j)) = b.chartSizeCore_2 C c j * lam := by
  have hpc := C.cardBoundCount.toGenIndexLocRedData.chartMonic
  have hD : derivationRatFunc k C.ξ (b.toAffinePoint_7 C A) ≠ 0 := (iffMulIdentityOneIdentity (b.chartMonic_2 C)).1 (hpc.mvPolynomialInProof_17 A)
  have hg := b.aevalAevalNeZero_4 C A
  refine ⟨aevalAeval (b.toAffinePoint_7 C A) (b.toAffinePoint_20 C A) (derivative (b.kerEqIdeal A)) ^ (4 * s.σ.irredInProof) /
    derivationRatFunc k C.ξ (b.toAffinePoint_7 C A) ^ 4, div_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ hD), fun c j => ?_⟩
  have hvImpl := C.cardBoundCount.value A (s.σ.s c j)
  simp only [DepTauCardDepData.chartSize_5, s.σ.hEqInProof_3] at hvImpl
  have e : b.chartSizeCore_2 C c j = s.σ.etaInProof C.ξ C.υ (DepTauCardDepData.kerEqIdeal b.core) (DepTauCardDepData.chartSize_2 b.core) A 4
      (b.polynomialMvPolynomial_4 A (s.σ.s c j)) := hvImpl
  rw [e, DepTauCardDepData.etaInProof, aevalAevalDerivative]
  field_simp

private theorem chartUnfold {Q : valuationSubringInProof k C.K} {z : C.K} (hz : WithZeroExpCondition (((4 : ℕ) : ℤ) • supportValuationSubring k C.ξ) z Q)
    (hvImpl : Q.1 (natDegreeAevalAeval (b.chartSizeCore_2 C B) (b.kerEqIdeal B)) = Q.1 z ^ s.σ.irredInProof) :
    MvPolynomialSubtypeCondition (b.toAffinePoint_7 C B) (b.toAffinePoint_20 C B) (b.kerEqIdeal B) Q := by
  refine ((C.cardBoundCount.chartImpl B).natDegreeIff Q).1 ?_
  unfold WithZeroExpCondition at hz ⊢
  rw [hvImpl, hz, C.cardBoundCount.natDegree_eq B, ← WithZero.exp_nsmul]
  congr 1

include h

private theorem ModelMvPolynomialDualIsHomogeneous.LeadingDenominatorCondition.rangeEqZero_3 {w : C.K} (hw : w ≠ 0) :
    ∑ j ∈ Finset.range (s.σ.irredInProof + 1), aeval (b.toAffinePoint_7 C A) (P.χ.coeff j) / (w ^ s.σ.irredInProof) ^ (s.σ.irredInProof - j) *
      (natDegreeAevalAeval (b.chartSizeCore_2 C B) (b.kerEqIdeal B) / (b.chartSizeCore_2 C A 0 * w) ^ s.σ.irredInProof) ^ j = 0 := by
  obtain ⟨lam, hlam, hvalImpl⟩ := lamNeAevalAeval C A
  have hpc := C.cardBoundCount.toGenIndexLocRedData.chartMonic
  have hp := b.chartInProof_3 C A
  have hB0 : b.chartSizeCore_2 C B 0 ≠ 0 := (C.cardBoundCount.chartImpl B).lamNeZero.1
  have hA0Impl : b.chartSizeCore_2 C A 0 ≠ 0 := (C.cardBoundCount.chartImpl A).lamNeZero.1
  have hu : b.toAffinePoint_7 C B * aevalAeval (b.toAffinePoint_7 C A) (b.toAffinePoint_20 C A) (b.polynomialMvPolynomial_4 A (s.σ.s B 0)) =
      aevalAeval (b.toAffinePoint_7 C A) (b.toAffinePoint_20 C A) (b.polynomialMvPolynomial_4 A (s.σ.s B 1)) := by
    rw [hvalImpl, hvalImpl]
    change b.chartSizeCore_2 C B 1 / b.chartSizeCore_2 C B 0 * _ = _
    field_simp
  have hvImpl : b.toAffinePoint_20 C B * aevalAeval (b.toAffinePoint_7 C A) (b.toAffinePoint_20 C A) (b.polynomialMvPolynomial_4 A (s.σ.s B 0)) =
      aevalAeval (b.toAffinePoint_7 C A) (b.toAffinePoint_20 C A) (b.polynomialMvPolynomial_4 A (s.σ.s B 2)) := by
    rw [hvalImpl, hvalImpl]
    change b.chartSizeCore_2 C B 2 / b.chartSizeCore_2 C B 0 * _ = _
    field_simp
  have fMembership : aevalAeval (b.toAffinePoint_7 C A) (b.toAffinePoint_20 C A) (s.σ.derivativeInProof_3 b.kerEqIdeal (b.polynomialMvPolynomial_4 A) B) =
      aevalAeval (b.toAffinePoint_7 C A) (b.toAffinePoint_20 C A) (b.polynomialMvPolynomial_4 A (s.σ.s B 0)) ^ (s.σ.irredInProof - 1) *
        aevalAeval (b.toAffinePoint_7 C B) (b.toAffinePoint_20 C B) (derivative (b.kerEqIdeal B)) :=
    DepTauCardDepData.aevalAevalIdentity_4 hu hvImpl (hpc.coeffConditionNatDegree B).derivPowerSeries
  obtain ⟨r, hr⟩ := h.eqn
  have e0 : aevalAeval (b.toAffinePoint_7 C A) (b.toAffinePoint_20 C A) (b.kerEqIdeal A * r) = 0 := by
    rw [map_mul, hp.aeval_eq_zero, zero_mul]
  rw [← hr] at e0
  simp only [map_sum, map_mul, map_pow, aevalAeval_C, fMembership, hvalImpl, pow_mul] at e0
  have e1 := rangeEqZero_21 (W := w ^ s.σ.irredInProof) (pow_ne_zero _ (mul_ne_zero hA0Impl hlam)) (pow_ne_zero _ hw) e0
  refine (congrArg (fun t => ∑ j ∈ Finset.range (s.σ.irredInProof + 1), aeval (b.toAffinePoint_7 C A) (P.χ.coeff j) /
    (w ^ s.σ.irredInProof) ^ (s.σ.irredInProof - j) * t ^ j) ?_).trans e1
  rw [natDegreeAevalAeval, hpc.natDegree_eq B]
  obtain ⟨m, hm⟩ : ∃ m, s.σ.irredInProof = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (valuePos_139 s)).symm⟩
  rw [hm, Nat.add_sub_cancel]
  field_simp
  ring

theorem ModelMvPolynomialDualIsHomogeneous.LeadingDenominatorCondition.oneBoundMonic {Q : valuationSubringInProof k C.K} (hx : Q.1 (b.toAffinePoint_7 C A) ≤ 1)
    (hn : Q.1 (aeval (b.toAffinePoint_7 C A) P.n) = 1) : MvPolynomialSubtypeCondition (b.toAffinePoint_7 C A) (b.toAffinePoint_20 C A) (b.kerEqIdeal A) Q := by
  have hp := b.chartInProof_3 C A
  have hy : Q.1 (b.toAffinePoint_20 C A) ≤ 1 := oneBound_18 Q hp.monic hp.aeval_eq_zero hx
  obtain ⟨r, hr⟩ := h.polar
  have e0 : aevalAeval (b.toAffinePoint_7 C A) (b.toAffinePoint_20 C A) (b.kerEqIdeal A * r) = 0 := by
    rw [map_mul, hp.aeval_eq_zero, zero_mul]
  rw [← hr, map_sub, map_mul, map_pow, aevalAeval_C, sub_eq_zero] at e0
  refine ⟨hx, le_antisymm (aevalAevalLeOne Q hx hy _) (not_lt.1 fun hlt => ?_)⟩
  have h1 : Q.1 (aevalAeval (b.toAffinePoint_7 C A) (b.toAffinePoint_20 C A) (derivative (b.kerEqIdeal A)) ^ s.σ.irredInProof *
      aevalAeval (b.toAffinePoint_7 C A) (b.toAffinePoint_20 C A) P.hSizeLeN_2) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right' (aevalAevalLeOne Q hx hy _)).trans_lt
      ((valuationBound_52 hlt.le (valuePos_139 s).ne').trans_lt hlt)
  rw [e0, hn] at h1
  exact lt_irrefl _ h1

theorem ModelMvPolynomialDualIsHomogeneous.LeadingDenominatorCondition.chartAeval (he : 0 < e) {Q : valuationSubringInProof k C.K}
    (hQ : ¬(Q.1 (b.toAffinePoint_7 C A) ≤ 1 ∧ Q.1 (aeval (b.toAffinePoint_7 C A) P.n) = 1)) :
    MvPolynomialSubtypeCondition (b.toAffinePoint_7 C B) (b.toAffinePoint_20 C B) (b.kerEqIdeal B) Q := by
  have hA := C.cardBoundCount.chartImpl A
  have hA0Impl : b.chartSizeCore_2 C A 0 ≠ 0 := hA.lamNeZero.1
  have hfnImpl : aeval (b.toAffinePoint_7 C A) (P.χ.coeff s.σ.irredInProof) = 1 := by rw [h.lcInvInProof.1, map_one]
  by_cases hx : Q.1 (b.toAffinePoint_7 C A) ≤ 1
  · have hreg : ∀ p : k[X], Q.1 (aeval (b.toAffinePoint_7 C A) p) ≤ 1 := fun p => by
      simpa only [aevalAeval_C] using aevalAevalLeOne Q hx hx (Polynomial.C p)
    have hnx : Q.1 (aeval (b.toAffinePoint_7 C A) P.n) < 1 := lt_of_le_of_ne (hreg _) fun e => hQ ⟨hx, e⟩
    obtain ⟨r, hr⟩ := h.normIdentity_2
    have e1 := congrArg (aeval (b.toAffinePoint_7 C A)) hr
    rw [map_sub, map_one, map_mul, map_mul, map_pow] at e1
    have hv1 : Q.1 (1 - aeval (b.toAffinePoint_7 C A) P.a * aeval (b.toAffinePoint_7 C A) P.n) = 1 :=
      Q.1.map_one_sub_of_lt (by rw [map_mul]; exact (mul_le_of_le_one_left' (hreg _)).trans_lt hnx)
    have coprimeCard : Q.1 (aeval (b.toAffinePoint_7 C A) P.lcInvCoeff) = 1 := by
      refine le_antisymm (hreg _) (not_lt.1 fun hlt => ?_)
      rw [e1, map_mul] at hv1
      have h2 : Q.1 (aeval (b.toAffinePoint_7 C A) P.lcInvCoeff ^ e) * Q.1 (aeval (b.toAffinePoint_7 C A) r) < 1 :=
        (mul_le_of_le_one_right' (hreg _)).trans_lt ((valuationBound_52 hlt.le he.ne').trans_lt hlt)
      rw [hv1] at h2
      exact lt_irrefl _ h2
    have h0 : Q.1 (aeval (b.toAffinePoint_7 C A) (P.χ.coeff 0)) = 1 := by
      refine le_antisymm (hreg _) (not_lt.1 fun hlt => ?_)
      rw [ModelMvPolynomialDualIsHomogeneous.lcInvCoeff, map_mul, aeval_C, map_mul] at coprimeCard
      have h2 := (mul_le_of_le_one_left' (algebraMapLeOne_12 Q P.lcInv)).trans_lt hlt
      rw [coprimeCard] at h2
      exact lt_irrefl _ h2
    have oneLeExpExp := oneIdentity_386 Q
      (f := fun j => aeval (b.toAffinePoint_7 C A) (P.χ.coeff j) / ((1 : C.K) ^ s.σ.irredInProof) ^ (s.σ.irredInProof - j))
      (by simp [hfnImpl]) (fun j _ => by simpa using hreg _) (by simpa using h0) (h.rangeEqZero_3 C one_ne_zero)
    rw [mul_one, map_div₀, map_pow, div_eq_one_iff_eq (pow_ne_zero _ (Q.1.ne_zero_iff.2 hA0Impl))] at oneLeExpExp
    exact chartUnfold C ((hA.iffMaxIdentityFinsupp Q).1 hx) oneLeExpExp
  · have hx1 : 1 < Q.1 (b.toAffinePoint_7 C A) := lt_of_not_ge hx
    have hx0 : b.toAffinePoint_7 C A ≠ 0 := fun h0 => by simp [h0] at hx1
    have hs1 : WithZeroExpCondition (((4 : ℕ) : ℤ) • supportValuationSubring k C.ξ) (b.chartSizeCore_2 C A 0 * b.toAffinePoint_7 C A) Q := by
      have e2 : b.chartSizeCore_2 C A 0 * b.toAffinePoint_7 C A = b.chartSizeCore_2 C A 1 := by
        change _ * (b.chartSizeCore_2 C A 1 / b.chartSizeCore_2 C A 0) = _
        field_simp
      rw [e2]
      exact (hA.free Q).resolve_left fun h0 => hx ((hA.iffMaxIdentityFinsupp Q).2 h0)
    have hcoefImpl : ∀ j ≤ s.σ.irredInProof, Q.1 (aeval (b.toAffinePoint_7 C A) (P.χ.coeff j) /
        (b.toAffinePoint_7 C A ^ s.σ.irredInProof) ^ (s.σ.irredInProof - j)) ≤ 1 := by
      intro j _
      rw [← pow_mul, Nat.mul_comm s.σ.irredInProof]
      exact aevalLeOne_7 Q hx1 (h.hCoeffLeMul j)
    have hl : P.lcInv * (P.χ.coeff 0).coeff (s.σ.irredInProof * s.σ.irredInProof) = 1 := by
      have h2 := h.matrixDet_4.1
      rwa [ModelMvPolynomialDualIsHomogeneous.lcInvCoeff, coeff_C_mul] at h2
    have h0 : Q.1 (aeval (b.toAffinePoint_7 C A) (P.χ.coeff 0) /
        (b.toAffinePoint_7 C A ^ s.σ.irredInProof) ^ (s.σ.irredInProof - 0)) = 1 := by
      rw [Nat.sub_zero, ← pow_mul]
      exact aevalEqOne_7 Q hx1 ((h.hCoeffLeMul 0).trans_eq (by rw [Nat.sub_zero]))
        (right_ne_zero_of_mul_eq_one hl)
    have oneLeExpExp := oneIdentity_386 Q
      (f := fun j => aeval (b.toAffinePoint_7 C A) (P.χ.coeff j) / (b.toAffinePoint_7 C A ^ s.σ.irredInProof) ^ (s.σ.irredInProof - j))
      (by simp [hfnImpl]) hcoefImpl h0 (h.rangeEqZero_3 C hx0)
    rw [map_div₀, map_pow, div_eq_one_iff_eq (pow_ne_zero _ (Q.1.ne_zero_iff.2 (mul_ne_zero hA0Impl hx0)))] at oneLeExpExp
    exact chartUnfold C hs1 oneLeExpExp

end Arithmetic.CurveReduction
