import P.LocalDegreesAtPrimes.LipschitzStepBounds.PadicValIntPrimes
import P.LocalDegreesAtPrimes.LipschitzStepBounds.Shift
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.Const
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MeasureLeScalarColumnImage
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValuationSubringMvPolynomial
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry RadialMetricAction

theorem iocIdentity_7 (f : ℤ → ℝ) {m n k : ℤ} (hmn : m ≤ n) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ioc m k, f i = ∑ i ∈ Finset.Ioc m n, f i + ∑ i ∈ Finset.Ioc n k, f i := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
      Finset.Ioc_union_Ioc_eq_Ioc hmn hnk]

theorem iocIdentity_8 (f : ℤ → ℝ) (m n c : ℤ) :
    ∑ i ∈ Finset.Ioc m n, f (i + c) = ∑ j ∈ Finset.Ioc (m + c) (n + c), f j := by
  rw [← Finset.map_add_right_Ioc, Finset.sum_map]
  rfl

theorem stepIdentity_31 {A : ArithmeticGaussianGeometry} (y : A.M.F) (a i : ℤ) (L : ℕ) :
    (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ) =
      if i ≤ a then y.step (i : ℝ) else y.step ((i + L : ℤ) : ℝ) := by
  rw [Ultralimits.AddMonoidAlgebraCondition.stepIdentity_10]
  simp only [Int.cast_le, NNReal.coe_natCast, Int.cast_add, Int.cast_natCast]

theorem stepIdentity_58 {A : ArithmeticGaussianGeometry} {y : A.M.F} {R : ℕ} (hy : BinaryForms.IsIntegerStepWithin y R)
    (a : ℤ) (L : ℕ)
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ c, χ (y.step c) = (∫ c, χ ((Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y).step c)) +
      ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
  have toExtInProof_19 : BinaryForms.IsIntegerStepWithin y (R + L + a.natAbs) := hy.lamInProof_2 (by omega)
  have hrM : BinaryForms.IsIntegerStepWithin (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y) (R + L + a.natAbs) :=
    (Ultralimits.AddMonoidAlgebraCondition.supportMonomial_10 a L hy).lamInProof_2 (by omega)
  have hyI := toExtInProof_19.stepEqIoc χ h₀ h₁
  have hCircleMapIdentity_2 : ∫ c, χ ((Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y).step c) =
      ∑ i ∈ Finset.Ioc (-((R + L + a.natAbs : ℕ) : ℤ)) ((R + L + a.natAbs : ℕ) : ℤ),
        χ ((Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) := hrM.stepEqIoc χ h₀ h₁
  have hM : ((R + L + a.natAbs : ℕ) : ℤ) = R + L + |a| := by
    simp only [Nat.cast_add, Int.natCast_natAbs]
  rw [hM] at hyI hCircleMapIdentity_2
  have hR0Impl : (0 : ℤ) ≤ R := Nat.cast_nonneg R
  have hL0Impl : (0 : ℤ) ≤ L := Nat.cast_nonneg L
  have key : ∀ M : ℤ, -M ≤ a → a + L ≤ M → (R : ℤ) ≤ M →
      ∑ i ∈ Finset.Ioc (-M) M, χ (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) M, χ ((Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
    intro M low high primeCondition_23
    have zero : ∑ j ∈ Finset.Ioc M (M + L), χ (y.step (j : ℝ)) = 0 :=
        Finset.sum_eq_zero fun j hj => by
      have hj : (R : ℤ) < j := by have := (Finset.mem_Ioc.1 hj).1; omega
      have hj' : (R : ℝ) < (j : ℝ) := by exact_mod_cast hj
      rw [hy.existsComputableEffectiveCase.high _ hj', h₀]
    have hyS := iocIdentity_7 (fun i => χ (y.step (i : ℝ))) low (show a ≤ M by omega)
    have hIocIdentityIdentity_2 := iocIdentity_7 (fun i => χ (y.step (i : ℝ))) (show a ≤ a + L by omega) high
    have hIocIdentityIdentity := iocIdentity_7 (fun j => χ (y.step (j : ℝ))) high (show M ≤ M + L by omega)
    have hrS := iocIdentity_7 (fun i =>
        χ ((Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ))) low
      (show a ≤ M by omega)
    have hsh := iocIdentity_8 (fun j => χ (y.step (j : ℝ))) a M L
    have below : ∑ i ∈ Finset.Ioc (-M) a, χ ((Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) a, χ (y.step (i : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by rw [stepIdentity_31, if_pos (Finset.mem_Ioc.1 hi).2]
    have above : ∑ i ∈ Finset.Ioc a M, χ ((Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a M, χ (y.step ((i + (L : ℤ) : ℤ) : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by
        rw [stepIdentity_31, if_neg (not_le.2 (Finset.mem_Ioc.1 hi).1)]
    linarith
  calc ∫ c, χ (y.step c) = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|),
        χ (y.step (i : ℝ)) := hyI
    _ = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|),
          χ ((Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) :=
        key _ (by linarith [neg_abs_le a]) (by linarith [le_abs_self a])
            (by linarith [abs_nonneg a])
    _ = (∫ c, χ ((Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y).step c)) + ∑ i ∈ Finset.Ioc a (a + L),
        χ (y.step (i : ℝ)) :=
        (congrArg (fun t => t + ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ))) hCircleMapIdentity_2).symm

theorem constIdentity_7 {A : ArithmeticGaussianGeometry} (a c : ℝ) (k : ℝ≥0) :
    Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 a k (L2Filtration.const c : A.M.F) = L2Filtration.const (max (min c a) (c + -(k : ℝ))) := by
  ext1
  funext t
  rw [Ultralimits.AddMonoidAlgebraCondition.stepIdentity_10, L2Filtration.constEqBot, L2Filtration.constEqBot, L2Filtration.constEqBot]
  have hk : (0 : ℝ) ≤ k := NNReal.coe_nonneg _
  rcases le_or_gt t a with ht | ht
  · rw [if_pos ht]
    refine if_congr ⟨fun h => le_max_of_le_left (le_min h ht), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · exact h.trans (min_le_left _ _)
    · linarith
  · rw [if_neg (not_le.2 ht)]
    refine if_congr ⟨fun h => le_max_of_le_right (by linarith), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · linarith [min_le_right c a]
    · linarith

theorem subBoundSub : PrimesIntegralIdentityCondition := by
  intro A d q n y R L a hn hfin hlab hL
  have existsRangeAtTop : A.IsFiniteStepGenerated (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y) :=
      hfin.subBound_6 Ultralimits.AddMonoidAlgebraCondition.stepCondition_5
  have hm : ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 := A.mass
  have hStepIdentityIdentity := stepIdentity_58 hlab a L (fun S => d.deg S) d.degEqZero d.degEqZero_2
  have fEqSum := stepIdentity_58 hlab a L (fun S => A.grpOverPrimes q S n) (subEqZero_5 q n)
      (subEqZero_4 q hn)
  have hIocIdentity : ∑ i ∈ Finset.Ioc a (a + L), d.deg (y.step (i : ℝ)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => d.nonpos _ (hfin.2 _)
  refine ⟨existsRangeAtTop, Ultralimits.AddMonoidAlgebraCondition.supportMonomial_10 a L hlab, ?_, ?_, ?_, ?_⟩
  · simp only [ArakelovDegree.D]
    linarith
  · have center : dist y (L2Filtration.const (L2Filtration.firstMoment y)) = radius y.shiftByNegFirstMoment := by
      have e := L2Filtration.distEqPow_3 hm y (L2Filtration.firstMoment y)
      rw [sub_self, zero_pow two_ne_zero, add_zero] at e
      exact (pow_left_inj₀ dist_nonneg (valueNonneg _) two_ne_zero).1 e
    calc radius (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y).shiftByNegFirstMoment
        ≤ dist (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y)
            (L2Filtration.const (max (min (L2Filtration.firstMoment y) (a : ℝ)) (L2Filtration.firstMoment y + -((L : ℝ≥0) : ℝ)))) :=
          L2Filtration.distBound_72 hm _ _
      _ = dist (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y)
            (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) (L2Filtration.const (L2Filtration.firstMoment y) : A.M.F)) := by
              rw [constIdentity_7]
      _ ≤ dist y (L2Filtration.const (L2Filtration.firstMoment y)) := Ultralimits.AddMonoidAlgebraCondition.distBound_62 _ _
      _ = radius y.shiftByNegFirstMoment := center
  · intro P
    ext1
    funext c
    rw [ArithmeticGaussianGeometry.resEqRed, Ultralimits.AddMonoidAlgebraCondition.stepIdentity_10, Ultralimits.AddMonoidAlgebraCondition.stepIdentity_10]
    split_ifs <;> rfl
  · obtain ⟨c, hc, powMemO⟩ := (Finset.Ioc a (a + L)).exists_max_image
        (fun j : ℤ => polynomialInProof_2 d q n (y.step (j : ℝ)))
      ⟨a + L, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
    refine ⟨c, (Finset.mem_Ioc.1 hc).1, (Finset.mem_Ioc.1 hc).2, ?_⟩
    have hSumLeCardNsmulIdentity := Finset.sum_le_card_nsmul (Finset.Ioc a (a + L))
        (fun j : ℤ => polynomialInProof_2 d q n (y.step (j : ℝ))) _ powMemO
    rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul] at hSumLeCardNsmulIdentity
    have expand : ∑ i ∈ Finset.Ioc a (a + L), polynomialInProof_2 d q n (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a (a + L), d.deg (y.step (i : ℝ)) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.grpOverPrimes q (y.step (i : ℝ)) n := by
      simp only [polynomialInProof_2, Finset.sum_add_distrib, Finset.mul_sum]
    have hb : Real.log q * (∫ c, A.grpOverPrimes q (y.step c) n) =
        Real.log q * (∫ c, A.grpOverPrimes q ((Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y).step c) n) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.grpOverPrimes q (y.step (i : ℝ)) n := by
      rw [fEqSum, mul_add]
    simp only [logInProof_2, ArakelovDegree.D]
    rw [stepIdentity_5 q existsRangeAtTop.1 hn, stepIdentity_5 q hfin.1 hn]
    linarith

end Arithmetic.E.ValuationSubringMvPolynomial
