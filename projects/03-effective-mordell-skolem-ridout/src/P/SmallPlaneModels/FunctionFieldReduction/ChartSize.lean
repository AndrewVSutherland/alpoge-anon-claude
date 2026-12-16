module
public import P.SmallPlaneModels.FunctionFieldReduction.ChartMonic

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [submoduleInProof_4 k K] {σ : DepTauCardDepData} {ξ υ : K}
  {x : σ.EqnNumUnitIrredCases → k}

namespace DepTauCardDepData
omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem algebraMapLeOne_23 (P : valuationSubringInProof k K) (a : k) : P.1 (algebraMap k K a) ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (P.2.2 a ha).le

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem powBoundInProof_1870 (P : valuationSubringInProof k K) {μ : ℤᵐ⁰} (d : ℕ) (q : k[X][Y]) {w u v : K}
    (hw : P.1 w ≤ μ) (hu : P.1 u ≤ μ) (hvImpl : P.1 v ≤ μ) : P.1 (rangeNatDegree_3 d q w u v) ≤ μ ^ d := by
  unfold rangeNatDegree_3
  refine Valuation.map_sum_le _ fun j hj => Valuation.map_sum_le _ fun i hi => ?_
  simp only [Finset.mem_range] at hi hj
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow]
  calc _ ≤ 1 * μ ^ i * μ ^ j * μ ^ (d - i - j) :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' (algebraMapLeOne_23 P _) (pow_le_pow_left' hu i))
          (pow_le_pow_left' hvImpl j)) (pow_le_pow_left' hw _)
    _ = μ ^ d := by rw [one_mul, ← pow_add, ← pow_add]; congr 1; omega

private theorem bIdentity_50 {a b A B : ℤᵐ⁰} (ha : a ≤ A) (hb : b ≤ B) (hA : A ≠ 0) (h : A * B ≤ a * b) :
    b = B := by
  by_contra hNeInProof
  have hlt : A * b < A * B := (mul_lt_mul_iff_of_pos_left (zero_lt_iff.2 hA)).2 (lt_of_le_of_ne hb hNeInProof)
  exact (h.trans (mul_le_mul' ha le_rfl)).not_gt hlt

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem Core.baseIdentity (h : Core x) (hc : σ.MonicMonicNatDegreeEqEtaData ξ υ (kerEqIdeal x) (chartSize_2 x)) (b : Fin 2)
    (j : Fin 3) :
    σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) (σ.base b) j ^ (4 * σ.irredInProof + 1) =
      ∑ b', rangeNatDegree_3 (3 * σ.irredInProof + 1) (arithmeticGtCover x b j b')
          (σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) (σ.base b') 0)
          (σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) (σ.base b') 1)
          (σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) (σ.base b') 2) *
        (σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) (σ.base b') 0 *
          rangeNatDegree_3 (σ.irredInProof - 1) (derivative (kerEqIdeal x (σ.base b')))
            (σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) (σ.base b') 0)
            (σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) (σ.base b') 1)
            (σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) (σ.base b') 2)) := by
  have hn : 1 ≤ σ.irredInProof := by have := σ.two_le; unfold irredInProof; omega
  have hb := hc.aevalAevalNeZero
  have key := (hb.1.subIff_23 hb.2.1 σ.irredInProof (4 * (4 * σ.irredInProof + 1)) _ _).2 (h.cover b j)
  have hF : ∀ c d q, aevalAevalDerivative ξ υ (kerEqIdeal x σ.chartSize) σ.irredInProof (4 * d) (σ.irredInProof_2 (chartSize_2 x) c d q) =
      rangeNatDegree_3 d q (σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) c 0)
        (σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) c 1) (σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) c 2) :=
    fun c d q => hc.mulIdentity_507 c d q
  rw [show 4 * (4 * σ.irredInProof + 1) = (4 * σ.irredInProof + 1) * 4 by ring, powIdentity_114] at key
  refine key.trans ?_
  rw [show (4 * σ.irredInProof + 1) * 4 = 4 * (3 * σ.irredInProof + 1) + (4 + 4 * (σ.irredInProof - 1)) by omega]
  rw [← Finset.sum_congr rfl fun b' _ => one_smul k (σ.irredInProof_2 (chartSize_2 x) (σ.base b') (3 * σ.irredInProof + 1)
    (arithmeticGtCover x b j b') * (chartSize_2 x (σ.s (σ.base b') 0) * σ.derivativeInProof_3 (kerEqIdeal x) (chartSize_2 x) (σ.base b'))),
    sumIdentity_87]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [one_smul, addEqMul_20, addEqMul_20, hF]
  exact congrArg _ (congrArg _ (hF _ _ _))

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem chartSizeIdentity_3 (hc : σ.MonicMonicNatDegreeEqEtaData ξ υ (kerEqIdeal x) (chartSize_2 x)) (c : σ.Γ) :
    σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) c 0 *
        rangeNatDegree_3 (σ.irredInProof - 1) (derivative (kerEqIdeal x c))
          (σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) c 0)
          (σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) c 1)
          (σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) c 2) =
      σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) c 0 ^ σ.irredInProof *
        aevalAeval (σ.toAffinePoint_4 ξ υ (kerEqIdeal x) (chartSize_2 x) c) (σ.toAffinePoint_5 ξ υ (kerEqIdeal x) (chartSize_2 x) c)
          (derivative (kerEqIdeal x c)) := by
  have hn : 1 ≤ σ.irredInProof := by have := σ.two_le; unfold irredInProof; omega
  have hp := hc.mulIdentity_175 c
  have hF := hc.mulIdentity_507 c (σ.irredInProof - 1) (derivative (kerEqIdeal x c))
  unfold natDegreeAevalAeval at hp
  rw [hc.natDegree_eq] at hp
  rw [← hp, ← hF]
  simp only [chartSize_4]
  rw [show 4 * σ.irredInProof = 4 + 4 * (σ.irredInProof - 1) by omega, addEqMul_20]
  rfl

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
theorem Core.baseInProof_15 (h : Core x) (hc : σ.MonicMonicNatDegreeEqEtaData ξ υ (kerEqIdeal x) (chartSize_2 x)) (P : valuationSubringInProof k K) :
    σ.EtaCondition ξ υ (kerEqIdeal x) (chartSize_2 x) (σ.base 0) P ∨
      σ.EtaCondition ξ υ (kerEqIdeal x) (chartSize_2 x) (σ.base 1) P := by
  classical
  have hn : 1 ≤ σ.irredInProof := by have := σ.two_le; unfold irredInProof; omega
  let S : Fin 2 → Fin 3 → K := fun b j => σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) (σ.base b) j
  obtain ⟨⟨b, j⟩, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 2 × Fin 3))
    (fun p => P.1 (S p.1 p.2)) Finset.univ_nonempty
  have hle : ∀ b' j', P.1 (S b' j') ≤ P.1 (S b j) := fun b' j' => hmax ⟨b', j'⟩ (Finset.mem_univ _)
  have hμ : P.1 (S b j) ≠ 0 := by
    intro h0
    have h00Impl := le_antisymm ((hle 0 0).trans h0.le) zero_le
    exact hc.ne_zero _ ((Valuation.zero_iff _).1 h00Impl)
  have hpowImpl : ∀ m, P.1 (S b j) ^ m ≠ 0 := fun m => pow_ne_zero _ hμ
  have hidImpl := h.baseIdentity hc b j
  have hex : ∃ b', P.1 (S b j) ^ (4 * σ.irredInProof + 1) ≤
      P.1 (rangeNatDegree_3 (3 * σ.irredInProof + 1) (arithmeticGtCover x b j b') (S b' 0) (S b' 1) (S b' 2) *
        (S b' 0 * rangeNatDegree_3 (σ.irredInProof - 1) (derivative (kerEqIdeal x (σ.base b'))) (S b' 0) (S b' 1) (S b' 2))) := by
    by_contra hNeInProof
    simp only [not_exists, not_le] at hNeInProof
    have hlt := Valuation.map_sum_lt (P.1) (s := Finset.univ) (hpowImpl _) fun b' _ => hNeInProof b'
    rw [← hidImpl, map_pow] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨b', hb'⟩ := hex
  have hH := powBoundInProof_1870 P (3 * σ.irredInProof + 1) (arithmeticGtCover x b j b') (hle b' 0) (hle b' 1) (hle b' 2)
  have hQ := powBoundInProof_1870 P (σ.irredInProof - 1) (derivative (kerEqIdeal x (σ.base b'))) (hle b' 0) (hle b' 1)
    (hle b' 2)
  rw [map_mul, map_mul] at hb'
  rw [show P.1 (S b j) ^ (4 * σ.irredInProof + 1) =
      P.1 (S b j) ^ (3 * σ.irredInProof + 1) * (P.1 (S b j) * P.1 (S b j) ^ (σ.irredInProof - 1)) by
    rw [← pow_succ', ← pow_add]; congr 1; omega] at hb'
  have h1 := bIdentity_50 hH (mul_le_mul' (hle b' 0) hQ) (hpowImpl _) hb'
  have h2 : P.1 (S b' 0) = P.1 (S b j) := by
    refine bIdentity_50 hQ (hle b' 0) (hpowImpl _) ?_
    rw [mul_comm _ (P.1 (S b' 0)), h1, mul_comm]
  have h3 : P.1 (rangeNatDegree_3 (σ.irredInProof - 1) (derivative (kerEqIdeal x (σ.base b'))) (S b' 0) (S b' 1) (S b' 2)) =
      P.1 (S b j) ^ (σ.irredInProof - 1) := by
    refine bIdentity_50 (hle b' 0) hQ hμ ?_
    rw [h1]
  have hS0 : S b' 0 ≠ 0 := fun h0 => hμ (by rw [← h2, h0, map_zero])
  have fMembership := chartSizeIdentity_3 hc (σ.base b')
  have hsplit : ∀ z : K, z ^ σ.irredInProof = z * z ^ (σ.irredInProof - 1) := fun z => by
    rw [← pow_succ']; congr 1; omega
  rw [hsplit, mul_assoc] at fMembership
  have hExpEqBy_27 := mul_left_cancel₀ hS0 fMembership
  have hgood : σ.EtaCondition ξ υ (kerEqIdeal x) (chartSize_2 x) (σ.base b') P := by
    refine ⟨?_, ?_⟩
    · change P.1 (S b' 1 / S b' 0) ≤ 1
      rw [map_div₀, h2]
      exact (div_le_one₀ (zero_lt_iff.2 hμ)).2 (hle b' 1)
    · have hvImpl := congrArg P.1 hExpEqBy_27
      rw [h3, map_mul, map_pow, h2] at hvImpl
      exact (mul_eq_left₀ (hpowImpl _)).1 hvImpl.symm
  fin_cases b'
  · exact Or.inl hgood
  · exact Or.inr hgood

theorem Core.chartSizeIdentity (h : Core x) (hc : σ.MonicMonicNatDegreeEqEtaData ξ υ (kerEqIdeal x) (chartSize_2 x)) (c : σ.Γ)
    (s : σ.mvPowerSeries_2) : σ.chartSize_5 ξ υ (kerEqIdeal x) (chartSize_2 x) s =
      σ.etaInProof ξ υ (kerEqIdeal x) (chartSize_2 x) c (σ.wt s) (polynomialMvPolynomial_4 x c s) :=
  (hc.iffAevalAevalDerivative c _ (coeffCondition_12 x c s)).1 (h.transition c s)

theorem Core.chartSizeMemSubmodule (h : Core x) (hc : σ.MonicMonicNatDegreeEqEtaData ξ υ (kerEqIdeal x) (chartSize_2 x)) (s : σ.mvPowerSeries_2) :
    σ.chartSize_5 ξ υ (kerEqIdeal x) (chartSize_2 x) s ∈ submoduleInProof_62 k ξ (σ.wt s) :=
  hc.keyWithZeroMem (h.baseInProof_15 hc) (h.chartSizeIdentity hc _ s)

theorem Core.chartSize_6 (h : Core x) (hc : σ.MonicMonicNatDegreeEqEtaData ξ υ (kerEqIdeal x) (chartSize_2 x)) {c : σ.Γ}
    {P : valuationSubringInProof k K} (hP : σ.EtaCondition ξ υ (kerEqIdeal x) (chartSize_2 x) c P) :
    WithZeroExpCondition (((4 : ℕ) : ℤ) • supportValuationSubring k ξ) (σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) c 0) P := by
  have hvalImpl := hc.aevalAevalIdentity_11 hP (σ.wt (σ.s c 0)) (polynomialMvPolynomial_4 x c (σ.s c 0))
  rw [← h.chartSizeIdentity hc c (σ.s c 0)] at hvalImpl
  have hsecImpl : σ.chartSize_5 ξ υ (kerEqIdeal x) (chartSize_2 x) (σ.s c 0) =
      σ.chartSize_3 ξ υ (kerEqIdeal x) (chartSize_2 x) c 0 := by
    change σ.chartSize_4 ξ υ (kerEqIdeal x) (σ.wt (σ.s c 0)) _ = σ.chartSize_4 ξ υ (kerEqIdeal x) 4 _
    rw [σ.hEqInProof_3]
  rw [hsecImpl, σ.hEqInProof_3] at hvalImpl
  unfold WithZeroExpCondition
  rw [hvalImpl]
  have hplImpl := hc.finsuppEqAdd c
  have hx := hP.1
  have hy := oneBound_18 P hplImpl.monic hplImpl.aeval_eq_zero hx
  obtain ⟨q, hq⟩ := h.unit c
  have he := congrArg (aevalAeval (σ.toAffinePoint_4 ξ υ (kerEqIdeal x) (chartSize_2 x) c)
    (σ.toAffinePoint_5 ξ υ (kerEqIdeal x) (chartSize_2 x) c)) hq
  rw [map_sub, map_mul, map_mul, hplImpl.aeval_eq_zero, zero_mul, sub_eq_zero, map_pow] at he
  have h1 : P.1 (aevalAeval (σ.toAffinePoint_4 ξ υ (kerEqIdeal x) (chartSize_2 x) c) (σ.toAffinePoint_5 ξ υ (kerEqIdeal x) (chartSize_2 x) c)
      (polynomialMvPolynomial_4 x c (σ.s c 0))) * P.1 (aevalAeval (σ.toAffinePoint_4 ξ υ (kerEqIdeal x) (chartSize_2 x) c)
      (σ.toAffinePoint_5 ξ υ (kerEqIdeal x) (chartSize_2 x) c) (arithmeticGtUnit x c)) = 1 := by
    rw [← map_mul, he, map_pow, hP.2, one_pow]
  have hN := le_antisymm (aevalAevalLeOne P hx hy _)
    (h1.symm.le.trans (mul_le_of_le_one_right' (aevalAevalLeOne P hx hy _)))
  rw [hN, one_mul]

end DepTauCardDepData

end Arithmetic.CurveReduction
