import P.ArithmeticHyperbolicity.BirationalValuations.CoeffEqValuation
import P.ArithmeticHyperbolicity.BirationalValuations.CoeffEqOne
import P.ArithmeticHyperbolicity.BirationalValuations.ValuationDistinct2

noncomputable section

open Polynomial

namespace Arithmetic.BombieriLang.AevalEqSumRangeValuationSubringTheory

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem mulEqAdd_11 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) : coeffIdentity_2 k (x * y) = coeffIdentity_2 k x + coeffIdentity_2 k y := by
  simp only [coeffIdentity_2, Derivation.leibniz, smul_add, smul_smul]
  rw [add_comm]
  congr 2 <;> field_simp

theorem powEqMul_15 {x : L} (hx : x ≠ 0) (e : ℕ) : coeffIdentity_2 k (x ^ e) = (e : L) • coeffIdentity_2 k x := by
  rcases e with _ | e
  · simp [coeffIdentity_2]
  simp only [coeffIdentity_2, Derivation.leibniz_pow, smul_smul, ← Nat.cast_smul_eq_nsmul L]
  congr 1
  rw [Nat.add_sub_cancel, pow_succ]
  field_simp

theorem orderIdentity_12 {O : ValuationSubring L} {l : L → ℚ} (hl : ValuationCondition_16 O l) {x : L} (hx : x ≠ 0) (e : ℕ) :
    l (x ^ e) = e * l x := by
  induction e with
  | zero => simpa using hl.2 1 (by simp)
  | succ e ih =>
    rw [pow_succ, hl.1 _ _ (pow_ne_zero _ hx) hx, ih]
    push_cast; ring

theorem cardEqPow {O : ValuationSubring L} {l : L → ℚ} {E : Set L} {c : L} (hc : c ∈ O)
    {v : Ω[L⁄k] × L} (hvImpl : v ∈ submoduleInProof_205 k O l E) : c • v ∈ submoduleInProof_205 k O l E :=
  Submodule.smul_mem _ (⟨c, hc⟩ : O) hvImpl

theorem zeroMemMem {O : ValuationSubring L} {l : L → ℚ} {E : Set L} :
    ((0 : Ω[L⁄k]), (0 : L)) ∈ submoduleInProof_205 k O l E :=
  (submoduleInProof_205 k O l E).zero_mem

theorem oMembership_7 {O : ValuationSubring L} (hk : ∀ a : k, algebraMap k L a ∈ O) (q : ℚ) : (q : L) ∈ O := by
  rw [← map_ratCast (algebraMap k L) q]; exact hk _

theorem submoduleSubsetSpanMem_8 {O : ValuationSubring L} {l : L → ℚ} {E : Set L} {c : L} (hc : O.valuation c < 1) :
    ((0 : Ω[L⁄k]), c) ∈ submoduleInProof_205 k O l E :=
  Submodule.subset_span (Or.inr ⟨c, hc, rfl⟩)

theorem coeffIdentityMembership {O : ValuationSubring L} {l : L → ℚ} {E : Set L} {a : L} (ha : a ∈ E) (ha0 : a ≠ 0) :
    (coeffIdentity_2 k a, (l a : L)) ∈ submoduleInProof_205 k O l E :=
  Submodule.subset_span (Or.inl ⟨a, ⟨ha, ha0⟩, rfl⟩)

theorem coeffIdentityEqKaehlerDifferential {l : L → ℚ} {a : L} (ha0 : a ≠ 0) :
    a • (coeffIdentity_2 k a, (l a : L)) = (KaehlerDifferential.D k L a, a * (l a : L)) := by
  ext
  · simp [coeffIdentity_2, smul_smul, mul_inv_cancel₀ ha0]
  · simp

theorem kaehlerDifferentialMembership {O : ValuationSubring L} {l : L → ℚ} {E : Set L} (hk : ∀ a : k, algebraMap k L a ∈ O)
    (hl : ValuationCondition_16 O l) {a : L} (ha : a ∈ E) (haO : a ∈ O) :
    (KaehlerDifferential.D k L a, (0 : L)) ∈ submoduleInProof_205 k O l E := by
  by_cases ha0 : a = 0
  · subst ha0; simp only [map_zero]; exact zeroMemMem
  have h1 := cardEqPow haO (coeffIdentityMembership (k := k) (l := l) (O := O) ha ha0)
  rw [coeffIdentityEqKaehlerDifferential ha0] at h1
  have h2 : ((0 : Ω[L⁄k]), a * (l a : L)) ∈ submoduleInProof_205 k O l E := by
    rcases (O.valuation_le_one_iff a).2 haO |>.lt_or_eq with hlt | heq
    · apply submoduleSubsetSpanMem_8
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le ((O.valuation_le_one_iff _).2 (oMembership_7 hk _))).trans_lt hlt
    · rw [hl.2 a heq, Rat.cast_zero, mul_zero]; exact zeroMemMem
  have := Submodule.sub_mem _ h1 h2
  simpa using this

theorem valuationLeOneIffSubmoduleMem {O : ValuationSubring L} {l : L → ℚ} {E : Set L} (hk : ∀ a : k, algebraMap k L a ∈ O)
    {μ : L} (hμ : O.valuation μ < 1) {ω : Ω[L⁄k]} (hω : ω ∈ iffLinearIndependentSubmodule k O E) :
    (μ • ω, (0 : L)) ∈ submoduleInProof_205 k O l E := by
  have hValuationLeOneIffIdentity_10 : μ ∈ O := (O.valuation_le_one_iff _).1 hμ.le
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    by_cases ha0 : a = 0
    · subst ha0; simp only [coeffIdentity_2, map_zero, smul_zero]; exact zeroMemMem
    have h1 := cardEqPow hValuationLeOneIffIdentity_10 (coeffIdentityMembership (k := k) (l := l) (O := O) ha ha0)
    have h2 : ((0 : Ω[L⁄k]), μ * (l a : L)) ∈ submoduleInProof_205 k O l E := by
      apply submoduleSubsetSpanMem_8
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le ((O.valuation_le_one_iff _).2 (oMembership_7 hk _))).trans_lt hμ
    have := Submodule.sub_mem _ h1 h2
    convert this using 1
    ext <;> simp
  | zero => simp only [smul_zero]; exact zeroMemMem
  | add x y _ _ hx hy =>
    have := Submodule.add_mem _ hx hy
    convert this using 1
    ext <;> simp [smul_add]
  | smul r x _ hx =>
    have := Submodule.smul_mem _ r hx
    convert this using 1
    ext
    · simp only [Prod.smul_fst]
      rw [smul_comm]
    · simp

theorem kaehlerDifferentialEqAeval {E : IntermediateField k L} (Q : E[X]) (x : L) :
    KaehlerDifferential.D k L (aeval x Q) = aeval x (derivative Q) • KaehlerDifferential.D k L x +
      ∑ i ∈ Finset.range (Q.natDegree + 1), x ^ i • KaehlerDifferential.D k L (Q.coeff i : L) := by
  set P := Q.map (algebraMap E L)
  have h1 : aeval x Q = P.eval x := by rw [aeval_def, eval₂_eq_eval_map]
  have h2 : aeval x (derivative Q) = (derivative P).eval x := by
    rw [aeval_def, eval₂_eq_eval_map, derivative_map]
  have hn : P.natDegree = Q.natDegree := natDegree_map _
  have hc : ∀ i, P.coeff i = (Q.coeff i : L) := fun i => coeff_map _ _
  rw [h1, h2, eval_eq_sum_range, derivative_eval, sum_over_range _ (by simp), hn]
  simp only [map_sum, Derivation.leibniz, Derivation.leibniz_pow, hc, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Nat.cast_smul_eq_nsmul L, smul_smul, smul_smul]

theorem isAlgebraicGtElim {E : IntermediateField k L} {x : L} (hx : IsAlgebraic E x) (Q : E[X]) :
    IsAlgebraic E (aeval x Q) := by
  rw [isAlgebraic_iff_isIntegral] at hx ⊢
  have : Algebra.adjoin E {x} ≤ integralClosure E L :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 hx)
  exact this (aeval_mem_adjoin_singleton E x)

theorem valueEqZero_293 [CharZero k] [IsAlgClosed L] (alg : CharZeroIsAlgClosedCondition_27) {O : ValuationSubring L} {l : L → ℚ}
    {E : IntermediateField k L} (hk : ∀ a : k, algebraMap k L a ∈ O) (hl : ValuationCondition_16 O l) {ε : L}
    (hε : O.valuation ε = 1) (isAlgebraicInProof_153 : IsAlgebraic E ε) : (coeffIdentity_2 k ε, (0 : L)) ∈ submoduleInProof_205 k O l E := by
  obtain ⟨Q, hValuationIff_3, isMaximalInProof_12, hNatDegreeLeN_2⟩ := coeffEqOne_10 hk hε (coeffEqValuation hε isAlgebraicInProof_153)
  have hValuationLeOneIffIdentity_2 : ε ∈ O := (O.valuation_le_one_iff _).1 hε.le
  have hε0 : ε ≠ 0 := by rintro rfl; simp at hε
  have hKaehlerDifferentialEqBy_2 : (KaehlerDifferential.D k L (aeval ε Q), (0 : L)) ∈ submoduleInProof_205 k O l E := by
    by_cases hμ0 : aeval ε Q = 0
    · rw [hμ0, map_zero]; exact zeroMemMem
    have submoduleSpanInProof_52 : coeffIdentity_2 k (aeval ε Q) ∈ iffLinearIndependentSubmodule k O E := alg k L O E _ hk (isAlgebraicGtElim isAlgebraicInProof_153 Q)
    have := valuationLeOneIffSubmoduleMem (l := l) hk isMaximalInProof_12 submoduleSpanInProof_52
    convert this using 2
    simp [coeffIdentity_2, smul_smul, mul_inv_cancel₀ hμ0]
  have hsum : (∑ i ∈ Finset.range (Q.natDegree + 1),
      ε ^ i • (KaehlerDifferential.D k L (Q.coeff i : L), (0 : L))) ∈ submoduleInProof_205 k O l E :=
    Submodule.sum_mem _ fun i _ => cardEqPow (pow_mem hValuationLeOneIffIdentity_2 i) (kaehlerDifferentialMembership hk hl (Q.coeff i).2 (hValuationIff_3 i))
  have hmainImpl : (aeval ε (derivative Q) • KaehlerDifferential.D k L ε, (0 : L)) ∈ submoduleInProof_205 k O l E := by
    have := Submodule.sub_mem _ hKaehlerDifferentialEqBy_2 hsum
    convert this using 1
    rw [kaehlerDifferentialEqAeval]
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  have hu0 : aeval ε (derivative Q) ≠ 0 := by intro h; rw [h, map_zero] at hNatDegreeLeN_2; exact zero_ne_one hNatDegreeLeN_2
  have hunit : (aeval ε (derivative Q) * ε)⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, map_mul, hNatDegreeLeN_2, hε]; simp
  have := cardEqPow hunit hmainImpl
  convert this using 1
  ext
  · simp only [coeffIdentity_2, Prod.smul_fst, smul_smul]
    congr 1
    field_simp
  · simp

end Arithmetic.BombieriLang.AevalEqSumRangeValuationSubringTheory

namespace Arithmetic.BombieriLang

open AevalEqSumRangeValuationSubringTheory in
theorem algCharZero : ArithmeticCondition_528 := by
  intro alg k L _ _ _ _ _ O l E y hk hl hy isAlgebraicInProof_148
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨e, he, a, haE, ha0, hvImpl⟩ := valuationDistinct_10 (O := O) hy isAlgebraicInProof_148
  have hyeImpl : y ^ e ≠ 0 := pow_ne_zero _ hy
  set ε := y ^ e / a with univErase_21
  have hε0 : ε ≠ 0 := div_ne_zero hyeImpl ha0
  have hε : O.valuation ε = 1 := by
    rw [univErase_21, map_div₀, hvImpl, div_self]
    exact (Valuation.ne_zero_iff _).2 ha0
  have hIsAlgebraicEqIsAlgebraicAlgebraMap : IsAlgebraic E a := isAlgebraic_algebraMap (⟨a, haE⟩ : E)
  have isAlgebraicInProof_153 : IsAlgebraic E ε := by
    rw [isAlgebraic_iff_isIntegral] at isAlgebraicInProof_148 hIsAlgebraicEqIsAlgebraicAlgebraMap ⊢
    rw [univErase_21, div_eq_mul_inv]
    exact (isAlgebraicInProof_148.pow e).mul hIsAlgebraicEqIsAlgebraicAlgebraMap.inv
  have h1 := valueEqZero_293 alg hk hl hε isAlgebraicInProof_153
  have h2 : (coeffIdentity_2 k a, (l a : L)) ∈ submoduleInProof_205 k O l E := coeffIdentityMembership haE ha0
  have hPowEqMulDivCancel : y ^ e = a * ε := by rw [univErase_21, mul_div_cancel₀ _ ha0]
  have hLogBound_69 : l ε = 0 := hl.2 ε hε
  have hELeL : (e : L) ≠ 0 := Nat.cast_ne_zero.2 he.ne'
  have key : (coeffIdentity_2 k y, (l y : L)) = (e : L)⁻¹ • ((coeffIdentity_2 k a, (l a : L)) + (coeffIdentity_2 k ε, (0 : L))) := by
    have hd : coeffIdentity_2 k a + coeffIdentity_2 k ε = (e : L) • coeffIdentity_2 k y := by
      rw [← mulEqAdd_11 ha0 hε0, ← hPowEqMulDivCancel, powEqMul_15 hy]
    have hl' : (l a : L) = (e : L) * (l y : L) := by
      have := orderIdentity_12 hl hy e
      rw [hPowEqMulDivCancel, hl.1 _ _ ha0 hε0, hLogBound_69, add_zero] at this
      rw [this]; push_cast; ring
    ext
    · simp only [Prod.smul_fst, Prod.fst_add, hd, smul_smul, inv_mul_cancel₀ hELeL, one_smul]
    · simp only [Prod.smul_snd, Prod.snd_add, add_zero, hl', smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hELeL,
        one_mul]
  rw [key]
  refine cardEqPow ?_ (Submodule.add_mem _ h2 h1)
  have : (e : L)⁻¹ = algebraMap k L (e : k)⁻¹ := by simp
  rw [this]; exact hk _

end Arithmetic.BombieriLang
