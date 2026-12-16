import P.PureShimuraBounds.AlgebraicPointConditions.HImageDisjointAckConditionCondition
import P.PureShimuraBounds.AlgebraicPointConditions.CutOutInWeightContainsSpecial

set_option autoImplicit false
noncomputable section
namespace PureShimura.ProjectiveEmbedding.MapBindKerTheory
open Matrix PureShimura.L PureShimuraBounds.K
open PureShimura.AdelicGaloisAction.FiniteDimensionalMatrixCondition hiding CutOutInWeightImpl

theorem mvPolynomialIffEval {n : ℕ} (T : Set (MatrixMvPolynomialCondition n ℤ)) (h : ∀ b : MatrixMvPolynomialCondition n ℚ, (∀ t ∈ T, b ⬝ᵥ zeroLocusGt t = 0) → b = 0) : ∃ A : FlipCondition n ℤ, (∀ i, A i ∈ T) ∧ A.det ≠ 0 := by
  obtain ⟨s, a, e, i⟩ := exists_linearIndependent ℚ (zeroLocusGt '' T)
  have t : ⊤ ≤ Submodule.span ℚ (Set.range (Subtype.val : s → _)) := top_le_iff.2 (by_contra fun n => by
    obtain ⟨f, pairIdentity, l⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    rw [Subtype.range_val, e] at l
    refine pairIdentity ((Pi.basisFun ℚ _).ext (congrFun (h _ fun t m => Eq.trans ?_ (l (Submodule.subset_span ⟨t, m, rfl⟩)))))
    rw [← congrArg f ((Pi.basisFun ℚ _).sum_repr (zeroLocusGt t)), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, mul_comm]; rfl)
  let ε := (Pi.basisFun ℚ (Fin n)).indexEquiv (Module.Basis.mk i t)
  choose A m k using fun j => a (ε j).2
  have u : IsUnit ((Int.castRingHom ℚ).mapMatrix (of A)) := linearIndependent_rows_iff_isUnit.1
    ((funext k : (fun j => zeroLocusGt (A j)) = _) ▸ i.comp ε ε.injective : LinearIndependent ℚ fun j => zeroLocusGt (A j))
  exact ⟨of A, m, fun z => ((isUnit_iff_isUnit_det _).1 u).ne_zero (by rw [← RingHom.map_det, z, map_zero])⟩
theorem existsAddSubgroup : PureShimuraBounds.G.AddSubgroupMatrixCondition_2 := fun D D' E e _ R factorialBoundIdentity l G x s n => by
  obtain ⟨a, la, ha⟩ := existsCardFinTransLe factorialBoundIdentity l
  obtain ⟨S, s1, s2⟩ := ha.aevalEqRange G x s
  have dt : ∀ u v t, AdelicGaloisAction.degreeOfEqMinpoly e u v ⬝ᵥ zeroLocusGt t = u ⬝ᵥ zeroLocusGt (t ∘ e ∘ .inl) + v ⬝ᵥ zeroLocusGt (t ∘ e ∘ .inr) := fun u v t =>
    (comp_equiv_symm_dotProduct ..).trans (Fintype.sum_sum_type _)
  obtain ⟨A, a1, a2⟩ := mvPolynomialIffEval ((· ∘ e ∘ .inr) '' S) fun v h => n v ((s2 _).2 fun t m => by
    rw [dt, zero_dotProduct, zero_add]; exact h _ ⟨t, m, rfl⟩)
  refine ⟨A.det.natAbs, Int.natAbs_pos.2 a2, ?_, fun u v m => ?_⟩
  · have d := det_le (A := A) (abv := AbsoluteValue.abs) (x := (((x + 2) ^ a : ℕ) : ℤ)) fun i j => by
      obtain ⟨t, m, r⟩ := a1 i
      rw [← r]
      exact s1 t m _
    rw [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul, ← Int.natCast_natAbs] at d
    have c := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin] at c
    have : mulIdentity (starIdentity_4 0 (containsSpecialLinear_4 factorialBoundIdentity)) D'.n 0 := ⟨le_trans (by omega) (lt_ack_right 6 R).le⟩
    have : mulIdentity (starIdentity_4 0 (containsSpecialLinear_4 factorialBoundIdentity)) a 0 := ⟨la⟩
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) ((subgroupEquivEval _ (D'.n.factorial + a * D'.n) 99).trans (ackLtAckRightLe_2 factorialBoundIdentity)))
    rw [pow_add, pow_mul]
    exact le_trans (by exact_mod_cast d) (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le)
  choose r hr using fun i => show ∃ r : ℤ, v ⬝ᵥ zeroLocusGt (A i) = r by
    obtain ⟨t, p, r⟩ := a1 i
    rw [← r]
    exact ⟨-(u ⬝ᵥ t ∘ e ∘ .inl), (eq_neg_of_add_eq_zero_right ((dt ..).symm.trans ((s2 _).1 m t p))).trans (by simp [dotProduct, zeroLocusGt])⟩
  have q := congrArg (fun B => (Int.castRingHom ℚ).mapMatrix B *ᵥ v) (adjugate_mul A)
  simp only [map_mul, map_zsmul, map_one, ← mulVec_mulVec, smul_mulVec, one_mulVec] at q
  rw [show (Int.castRingHom ℚ).mapMatrix A *ᵥ v = zeroLocusGt r from funext fun i => (dotProduct_comm ..).trans (hr i)] at q
  refine ⟨A.det.sign • A.adjugate *ᵥ r, ?_⟩
  rw [← Int.cast_natCast, ← Int.sign_mul_self_eq_natAbs, Int.cast_smul_eq_zsmul, mul_smul, ← q]
  exact funext fun i => by simp [zeroLocusGt, mulVec, dotProduct]

end PureShimura.ProjectiveEmbedding.MapBindKerTheory
