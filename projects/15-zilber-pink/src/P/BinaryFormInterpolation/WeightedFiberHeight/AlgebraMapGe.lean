module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.BinaryFormInterpolation.BinaryFormHeights.DegLeRange
public import P.BinaryFormInterpolation.BinaryFormHeights.DegBound
public import P.BinaryFormInterpolation.WeightedFiberHeight.ClogLeLog
public import P.BinaryFormInterpolation.WeightedFiberHeight.IocEqIco

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry
namespace OneLeIsGaloisTheory
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem algebraMapGe : ∃ c : ℝ, ∀ algebraMapInProof ≥ c, h.SubSupportMonomialCondition_2 algebraMapInProof := by
  classical
  obtain ⟨cF, hcF, hG⟩ := IsGaloisSubTheory.clogLeRange (h := h)
  obtain ⟨matrixInProof_11, hcR, hR⟩ := IsGaloisSubTheory.degBoundInProof_4 (h := h)
  refine ⟨5 * matrixInProof_11 + 8 * cF + 1, fun algebraMapInProof hAlgebraMapLeT => ?_⟩
  intro k E hk h₀ s W hW m hm
  have v0 : Fin k := ⟨0, hk⟩
  set sg := ∑ v, s v with hsg
  have hOneLeSqrtIdentity : 1 ≤ sg :=
    le_trans (hW.pos v0) (Finset.single_le_sum (fun v _ => Nat.zero_le (s v)) (Finset.mem_univ v0))
  have hN : ∀ v, BinaryForms.IsIntegerStepWithin (E.z v) ((m + 3) * s v) :=
    fun v => (hm v).mono (Nat.mul_le_mul_right _ (by omega))
  set F := E.ringHomBound (0, 1) with hF
  have submoduleZMod_2 : h.RangeStepCondition F := IsGaloisSubTheory.imageSubsetFin E h₀
  have fractionRingMvPolynomial_13 : BinaryForms.IsIntegerStepWithin F (m * sg) := IsGaloisSubTheory.supportMonomial_14 E h₀ hm
  set g : ℤ → ℝ := fun j => h.onePoint (F.step (j : ℝ)) with hg
  set a : ℤ → ℝ := fun n => h.onePoint (IsGaloisSubTheory.subInProof_20 E s n (3 * sg + 1)) with ha
  set b : ℤ → ℝ := fun n => h.onePoint (IsGaloisSubTheory.subInProof_20 E s n (2 * sg + 1)) with hb
  set Z : ℤ → ℝ := fun n =>
    ∑ v, ∑ i ∈ Finset.range (s v), h.onePoint ((E.z v).step ((((n + 1) * s v - i : ℤ)) : ℝ)) with hZImpl
  set w : ℤ → ℝ := fun j => FiniteMassSubmoduleSystem.rank (W j) with hw
  set c1 : ℝ := ((3 * sg + 1 : ℕ) : ℝ) * (1 + (Nat.clog 2 (3 * sg + 1) : ℝ)) * Real.log 2 with hc1
  set L2 := Real.log (2 * E.H) with hL2
  set logInProof_182 := Real.log (24 * (sg : ℝ)) with hLogEqBy_49
  have hToBlocksEqSym : ∀ n : ℤ, n ≤ ((m + 3 : ℕ) : ℤ) →
      a n - cF * c1 ≤ ∑ i ∈ Finset.range sg, g ((n - 3) * sg + i) + b n := by
    intro n hn
    have key := IsGaloisSubTheory.degLeRange hG E h₀ hW hN (((m + 3 : ℕ) : ℤ) - n).toNat
    have e : ((m + 3 : ℕ) : ℤ) - ((((m + 3 : ℕ) : ℤ) - n).toNat : ℕ) = n := by omega
    rw [e] at key
    exact key
  have hrel : ∀ n : ℤ, b n + Z n - matrixInProof_11 * (sg : ℝ) ^ 2 * L2 * (w (n - 3) - w (n + 2)) - matrixInProof_11 * sg * logInProof_182 ≤
      a (n + 1) := fun n => hR hk E h₀ hW n
  have hD : h.heightImpl F = -∑ j ∈ Finset.Ioc (-((m * sg : ℕ) : ℤ)) ((m * sg : ℕ) : ℤ), g j :=
    IsGaloisSubTheory.heightEqIoc submoduleZMod_2 fractionRingMvPolynomial_13
  have hMatrixGtElim : ∑ t ∈ Finset.range (2 * m + 4), ∑ i ∈ Finset.range sg, g ((-(m : ℤ) + t - 3) * sg + i) =
      ∑ j ∈ Finset.Ioc (-((m * sg : ℕ) : ℤ)) ((m * sg : ℕ) : ℤ), g j := by
    have h1 : ∀ t : ℕ, ∑ i ∈ Finset.range sg, g ((-(m : ℤ) + t - 3) * sg + i) =
        ∑ i ∈ Finset.range sg, g (-((m : ℤ) + 3) * sg + t * sg + i) := by
      intro t
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      ring
    rw [Finset.sum_congr rfl fun t _ => h1 t, sumEqElim_3, rangeEqIco, iocEqIco]
    symm
    apply icoIdentity_2
    · push_cast; nlinarith
    · push_cast; nlinarith
    · intro x hx
      exact IsGaloisSubTheory.stepEqZero fractionRingMvPolynomial_13 x (by push_cast at hx ⊢; omega)
  have hRangeEqHeight : ∑ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) = -∑ v, h.heightImpl (E.z v) := by
    simp only [hZImpl]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro v _
    rw [IsGaloisSubTheory.heightEqIoc (E.fin v) (hm v), neg_neg]
    set stepSub : ℤ → ℝ := fun x => h.onePoint ((E.z v).step (x : ℝ)) with hfv
    have hrefl : ∀ t : ℕ, ∑ i ∈ Finset.range (s v),
        h.onePoint ((E.z v).step ((((-(m : ℤ) + t + 1) * s v - i : ℤ)) : ℝ)) =
        ∑ i ∈ Finset.range (s v), stepSub (-((m : ℤ) * s v) + 1 + t * s v + i) := by
      intro t
      rw [← Finset.sum_range_reflect (fun i : ℕ => stepSub (-((m : ℤ) * s v) + 1 + t * s v + i)) (s v)]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      simp only [hfv]
      congr 2
      push_cast [Nat.cast_sub (show i ≤ s v - 1 by omega), Nat.cast_sub (show 1 ≤ s v by omega)]
      ring
    rw [Finset.sum_congr rfl fun t _ => hrefl t, sumEqElim_3, rangeEqIco, iocEqIco]
    symm
    apply icoIdentity_2
    · push_cast; omega
    · push_cast; nlinarith [hW.pos v]
    · intro x hx
      exact IsGaloisSubTheory.stepEqZero (hm v) x (by push_cast at hx ⊢; omega)
  have hSeqEqRange : ∑ t ∈ Finset.range (2 * m + 4), (a (-(m : ℤ) + t) - b (-(m : ℤ) + t)) =
      a (-(m : ℤ)) - b ((m + 3 : ℕ) : ℤ) +
        ∑ t ∈ Finset.range (2 * m + 3), (a (-(m : ℤ) + t + 1) - b (-(m : ℤ) + t)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_range_succ' (fun t : ℕ => a (-(m : ℤ) + t)),
      Finset.sum_range_succ (fun t : ℕ => b (-(m : ℤ) + t))]
    have e1 : ∀ t : ℕ, a (-(m : ℤ) + (t + 1 : ℕ)) = a (-(m : ℤ) + t + 1) := by
      intro t; congr 1; push_cast; ring
    have e2 : b (-(m : ℤ) + ((2 * m + 3 : ℕ) : ℤ)) = b ((m + 3 : ℕ) : ℤ) := by congr 1; push_cast; ring
    simp only [e1, e2, Nat.cast_zero, add_zero]
    ring
  have ha0 : a (-(m : ℤ)) = 0 := by
    simp only [ha]
    rw [IsGaloisSubTheory.topIdentity_17 E hm, h.subEqZero_7]
  have hb0Impl : b ((m + 3 : ℕ) : ℤ) ≤ 0 := h.valueNonpos_2 _ (IsGaloisSubTheory.submoduleSystemFin E s _ _)
  have hSumMemRange_8 : ∑ t ∈ Finset.range (2 * m + 4), (a (-(m : ℤ) + t) - b (-(m : ℤ) + t)) -
      (2 * m + 4 : ℕ) * (cF * c1) ≤ ∑ j ∈ Finset.Ioc (-((m * sg : ℕ) : ℤ)) ((m * sg : ℕ) : ℤ), g j := by
    rw [← hMatrixGtElim]
    have : ∀ t ∈ Finset.range (2 * m + 4), a (-(m : ℤ) + t) - b (-(m : ℤ) + t) - cF * c1 ≤
        ∑ i ∈ Finset.range sg, g ((-(m : ℤ) + t - 3) * sg + i) := by
      intro t ht
      rw [Finset.mem_range] at ht
      have := hToBlocksEqSym (-(m : ℤ) + t) (by push_cast; omega)
      linarith
    have hs := Finset.sum_le_sum this
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    linarith
  have hSumMemRange_5 : ∑ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) -
      matrixInProof_11 * (sg : ℝ) ^ 2 * L2 * ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) -
      (2 * m + 3 : ℕ) * (matrixInProof_11 * sg * logInProof_182) ≤
      ∑ t ∈ Finset.range (2 * m + 3), (a (-(m : ℤ) + t + 1) - b (-(m : ℤ) + t)) := by
    have : ∀ t ∈ Finset.range (2 * m + 3), Z (-(m : ℤ) + t) -
        matrixInProof_11 * (sg : ℝ) ^ 2 * L2 * (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) - matrixInProof_11 * sg * logInProof_182 ≤
        a (-(m : ℤ) + t + 1) - b (-(m : ℤ) + t) := by
      intro t _
      have := hrel (-(m : ℤ) + t)
      linarith
    have hs := Finset.sum_le_sum this
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum] at hs
    linarith
  have hRangeEqBy_10 : ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) - w (-(m : ℤ) + t + 2)) ≤ 5 := by
    have h5 := rangeBound_16 w (fun j => FiniteMassSubmoduleSystem.valueNonneg_5 _) (fun j => IsGaloisSubTheory.oneBound_106 _) (-(m : ℤ) - 3)
      (2 * m + 3)
    calc _ = ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) - 3 + t) - w (-(m : ℤ) - 3 + t + 5)) := by
          apply Finset.sum_congr rfl; intro t _; congr 2 <;> ring
      _ ≤ 5 := h5
  have hL2 : 0 ≤ L2 := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
    linarith
  have hLogEqBy_49 : 0 ≤ logInProof_182 := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ sg := by exact_mod_cast hOneLeSqrtIdentity
    linarith
  have hc1 : c1 ≤ 4 * sg * logInProof_182 := clogLeLog hOneLeSqrtIdentity
  have hMulEqMulNonneg_20 : 0 ≤ (sg : ℝ) * logInProof_182 := mul_nonneg (Nat.cast_nonneg _) hLogEqBy_49
  have hsq : 0 ≤ (sg : ℝ) ^ 2 * L2 := by positivity
  have hWithTopIdentity_4 : ((2 * m + 4 : ℕ) : ℝ) * (cF * c1) ≤ ((2 * m + 4 : ℕ) : ℝ) * (cF * (4 * sg * logInProof_182)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc1 hcF) (Nat.cast_nonneg _)
  have hWithTopIdentity_3 : matrixInProof_11 * (sg : ℝ) ^ 2 * L2 * ∑ t ∈ Finset.range (2 * m + 3), (w (-(m : ℤ) + t - 3) -
      w (-(m : ℤ) + t + 2)) ≤ matrixInProof_11 * (sg : ℝ) ^ 2 * L2 * 5 :=
    mul_le_mul_of_nonneg_left hRangeEqBy_10 (by positivity)
  have hm2Impl : (0 : ℝ) ≤ (m + 2) * ((sg : ℝ) * logInProof_182) := mul_nonneg (by positivity) hMulEqMulNonneg_20
  have hcqImpl : 5 * matrixInProof_11 * ((sg : ℝ) ^ 2 * L2) ≤ algebraMapInProof * ((sg : ℝ) ^ 2 * L2) :=
    mul_le_mul_of_nonneg_right (by linarith) hsq
  have hclImpl : (2 * matrixInProof_11 + 8 * cF) * ((m + 2) * ((sg : ℝ) * logInProof_182)) ≤ algebraMapInProof * ((m + 2) * ((sg : ℝ) * logInProof_182)) :=
    mul_le_mul_of_nonneg_right (by linarith) hm2Impl
  rw [hD]
  push_cast at hWithTopIdentity_4 hSumMemRange_8 hSumMemRange_5 ⊢
  nlinarith [hSumMemRange_8, hSumMemRange_5, hSeqEqRange, ha0, hb0Impl, hRangeEqHeight, hWithTopIdentity_4, hWithTopIdentity_3, hMulEqMulNonneg_20, hcqImpl, hclImpl]

end OneLeIsGaloisTheory
end ZeroFreeHalfPlane.Field
