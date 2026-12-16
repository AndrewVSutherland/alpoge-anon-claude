import P.NumberFieldHouses.GaussianGeometryEstimates.SubStepCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SummableNeTopOfTsumNeTopTheory
open ArithmeticProofFramework RadialMetricAction Arithmetic.AllDegreesForm.GaussianGeometryMethod

private theorem iocIdentity_7 (f : ℤ → ℝ) {m n k : ℤ} (hmn : m ≤ n) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ioc m k, f i = ∑ i ∈ Finset.Ioc m n, f i + ∑ i ∈ Finset.Ioc n k, f i := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl), Finset.Ioc_union_Ioc_eq_Ioc hmn hnk]

private theorem iocIdentity_8 (f : ℤ → ℝ) (m n c : ℤ) :
    ∑ i ∈ Finset.Ioc m n, f (i + c) = ∑ j ∈ Finset.Ioc (m + c) (n + c), f j := by
  rw [← Finset.map_add_right_Ioc, Finset.sum_map]
  rfl

private theorem stepIdentity_31 {A : SubmoduleMaskElimMaskData} (y : A.M.F) (a i : ℤ) (L : ℕ) :
    (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ) =
      if i ≤ a then y.step (i : ℝ) else y.step ((i + L : ℤ) : ℝ) := by
  rw [Ultralimits.AddMonoidAlgebraCondition.stepIdentity_10]
  simp only [Int.cast_le, NNReal.coe_natCast, Int.cast_add, Int.cast_natCast]

theorem supportMonomialNatAbs : SubStepCondition := by
  intro A y R hy a L χ h₀ h₁
  have toExtInProof_19 : BinaryForms.IsIntegerStepWithin y (R + L + a.natAbs) := hy.lamInProof_2 (by omega)
  have hrM : BinaryForms.IsIntegerStepWithin (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y) (R + L + a.natAbs) :=
    (Ultralimits.AddMonoidAlgebraCondition.supportMonomial_10 a L hy).lamInProof_2 (by omega)
  have hyI := toExtInProof_19.stepEqIoc χ h₀ h₁
  have hCircleMapIdentity_2 : ∫ c, χ ((Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y).step c) =
      ∑ i ∈ Finset.Ioc (-((R + L + a.natAbs : ℕ) : ℤ)) ((R + L + a.natAbs : ℕ) : ℤ),
        χ ((Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) := hrM.stepEqIoc χ h₀ h₁
  have hM : ((R + L + a.natAbs : ℕ) : ℤ) = R + L + |a| := by simp only [Nat.cast_add, Int.natCast_natAbs]
  rw [hM] at hyI hCircleMapIdentity_2
  have key : ∀ M : ℤ, -M ≤ a → a + L ≤ M → (R : ℤ) ≤ M →
      ∑ i ∈ Finset.Ioc (-M) M, χ (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) M, χ ((Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
    intro M low high primeCondition_23
    have zero : ∑ j ∈ Finset.Ioc M (M + L), χ (y.step (j : ℝ)) = 0 := Finset.sum_eq_zero fun j hj => by
      have hj : (R : ℤ) < j := by have := (Finset.mem_Ioc.1 hj).1; omega
      have hj' : (R : ℝ) < (j : ℝ) := by exact_mod_cast hj
      rw [hy.existsComputableEffectiveCase.high _ hj', h₀]
    have hyS := iocIdentity_7 (fun i => χ (y.step (i : ℝ))) low (show a ≤ M by omega)
    have hIocIdentityIdentity_2 := iocIdentity_7 (fun i => χ (y.step (i : ℝ))) (show a ≤ a + L by omega) high
    have hIocIdentityIdentity := iocIdentity_7 (fun j => χ (y.step (j : ℝ))) high (show M ≤ M + L by omega)
    have hrS := iocIdentity_7 (fun i => χ ((Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ))) low
      (show a ≤ M by omega)
    have hsh := iocIdentity_8 (fun j => χ (y.step (j : ℝ))) a M L
    have below : ∑ i ∈ Finset.Ioc (-M) a, χ ((Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) a, χ (y.step (i : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by rw [stepIdentity_31, if_pos (Finset.mem_Ioc.1 hi).2]
    have above : ∑ i ∈ Finset.Ioc a M, χ ((Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a M, χ (y.step ((i + (L : ℤ) : ℤ) : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by rw [stepIdentity_31, if_neg (not_le.2 (Finset.mem_Ioc.1 hi).1)]
    linarith
  calc ∫ c, χ (y.step c) = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|), χ (y.step (i : ℝ)) := hyI
    _ = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|),
          χ ((Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) :=
        key _ (by linarith [neg_abs_le a]) (by linarith [le_abs_self a]) (by linarith [abs_nonneg a])
    _ = (∫ c, χ ((Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y).step c)) + ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) :=
        (congrArg (fun t => t + ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ))) hCircleMapIdentity_2).symm

end Arithmetic.AllDegreesForm.GaussianGeometryEstimates.SummableNeTopOfTsumNeTopTheory
