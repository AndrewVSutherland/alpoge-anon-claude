import P.GaussianGeometryEstimates.PrimeResidueTransfer.ArithmeticInlConditionCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlCondition.filterInProof.SubmoduleSizesCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition RadialMetricAction Arithmetic.E Arithmetic.E.InlCondition

theorem hcardInProof_2 : HeightTransferCondition_30 := by
  intro _ hW _ _ _ hK
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hclosedInProof, -⟩ := hW
  intro A d n S σ _ _ Z z π p a r hZImpl hr hcard hπ
  have hx : ∀ x : σ × Fin n, ∃ y, A.IsFiniteStepGenerated y ∧ BinaryForms.IsIntegerStepWithin y (⌈(a x : ℝ) * S.naturalInProof_4⌉₊ + 1) ∧
      d.D y ≤ a x * ((1 + S.hL) * ((x.2 : ℕ) + 1) * S.κ * z x.1 + S.reprInProof) ∧
      ∀ P ∈ S.W, ∀ E, ZModCondition ((P : ℕ) ^ n) Z E p →
        dist (A.reduceFiltration P y) (S.ζ P E (Pi.single x (a x))) ≤
            a x * (S.eL + S.binEntropyBound (S.realInProof_14 + π + p)) + 2 :=
    fun x => hK S Z z π p x.1 x.2 (a x) (hZImpl x.1).1 (hZImpl x.1).2 hπ
  choose y xEqZero ly algebraMapIdentity_8 ry using hx
  have hs : (Finset.univ : Finset (σ × Fin n)).card * r ≤ S.ratFuncSubmodule := by
    rw [Finset.card_univ]; exact hcard
  obtain ⟨Y, err, coreInProof_14, hY⟩ := existsErrSupportMonomial d y S.hA (r := r) S.one_le xEqZero
      (fun x => (ly x).lamInProof_2 (hr x))
    Finset.univ hs
  rw [Finset.card_univ] at coreInProof_14
  have hD : ∑ x ∈ (Finset.univ : Finset (σ × Fin n)), d.D (y x) +
      (Finset.univ : Finset (σ × Fin n)).card * (2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) ≤ htKImpl S z a := by
    rw [Finset.card_univ, htKImpl]
    have := Finset.sum_le_sum (s := (Finset.univ : Finset (σ × Fin n))) fun x _ => algebraMapIdentity_8 x
    linarith
  have hY0Impl := d.valueNonneg_4 hY.fin
  have hM := hclosedInProof S err (htKImpl S z a) S.η hY.valueNonneg_13 S.hValuePos_2 fun s => by
    linarith [hY.height s]
  refine ⟨Y, hY.fin, coreInProof_14, ?_, ?_⟩
  · have h0 := hY.height ∅
    simp only [Finset.sum_empty, add_zero] at h0
    linarith
  obtain ⟨B, hB, hgood⟩ := hM
  refine ⟨B, hB, fun P hP logHeightInProof_8 E hE => ?_⟩
  have hErrBound := hgood P hP logHeightInProof_8
  have hz := S.lamInProof_3 P hP
  have pairIdentity : S.ζ P E 0 = 0 := by
    have h := hz.smul E 0 0 hE.1
    rwa [zero_smul, zero_smul'] at h
  have red := hY.red P (fun w => S.ζ P E w) (fun x => Pi.single x (a x)) pairIdentity
    (fun u v => hz.add E u v hE.1)
  rw [Finset.univ_sum_single a] at red
  have htermImpl : ∑ x ∈ (Finset.univ : Finset (σ × Fin n)),
      dist (A.reduceFiltration P (y x)) (S.ζ P E (Pi.single x (a x))) ≤
      (∑ x, (a x : ℝ)) * (S.eL + S.binEntropyBound (S.realInProof_14 + π + p)) + Fintype.card (σ × Fin n) * 2 := by
    refine (Finset.sum_le_sum fun x _ => ry x P hP E hE).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsq : √(8 * (S.ratFuncSubmodule : ℝ) * err P) ≤ S.algebraicIndependentEqZero :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hErrBound (by positivity))
  have hcs := mul_le_mul_of_nonneg_left hsq
      (Nat.cast_nonneg (α := ℝ) (Finset.univ : Finset (σ × Fin n)).card)
  rw [Finset.card_univ] at hcs
  have existsBasisRepr : dist (A.reduceFiltration P Y) (S.ζ P E a) ≤
      ∑ x ∈ (Finset.univ : Finset (σ × Fin n)),
          dist (A.reduceFiltration P (y x)) (S.ζ P E (Pi.single x (a x))) +
        (Finset.univ : Finset (σ × Fin n)).card * √(8 * (S.ratFuncSubmodule : ℝ) * err P) := red
  rw [Finset.card_univ] at existsBasisRepr
  calc dist (A.reduceFiltration P Y) (S.ζ P E a) ≤ _ := existsBasisRepr
    _ ≤ _ := add_le_add htermImpl hcs
    _ = _ := by ring

end Arithmetic.E.InlCondition.filterInProof.SubmoduleSizesCondition
