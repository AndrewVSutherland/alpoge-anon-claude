import P.PureShimuraVarieties.ProjectiveEmbeddings.CutOutInWeight2
import P.PureShimuraVarieties.ProjectiveEmbeddings.CutOutInWeight

set_option autoImplicit false
noncomputable section
namespace PureShimura.ProjectiveEmbedding.LtRootMultiplicityIffIsRootIterateTheory
open Matrix PureShimura.L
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
open Polynomial in
theorem existsAddSubgroup : AddSubgroupMatrixCondition_2 := fun D D' E e _ => by
  obtain ⟨a, ha⟩ := aevalEqRange E.n
  obtain ⟨b, hb⟩ := cardEqLinearMap D'.n
  obtain ⟨κ, hk⟩ := Finite.exists_le fun p : _ × _ => (isKillingDistinct D'.L ℤ p.1 p.2).natAbs
  obtain ⟨c, hc⟩ := isPullbackSpec (C D'.n.factorial * ((X + C 2) ^ a + C D'.n * (C κ * ((X + C 2) ^ a + C 2) ^ b)) ^ D'.n)
  refine ⟨c, fun G x s n => ?_⟩
  obtain ⟨S, s1, s2⟩ := ha G x s
  have dt : ∀ u v t, AdelicGaloisAction.degreeOfEqMinpoly e u v ⬝ᵥ zeroLocusGt t = u ⬝ᵥ zeroLocusGt (t ∘ e ∘ .inl) + v ⬝ᵥ zeroLocusGt (t ∘ e ∘ .inr) := fun u v t =>
    (comp_equiv_symm_dotProduct ..).trans (Fintype.sum_sum_type _)
  let K : CoeffConstantZeroCondition D'.n := ⨅ t ∈ S, LinearMap.ker ((dotProductBilin ℚ ℚ).flip (zeroLocusGt (t ∘ e ∘ .inr)))
  have mvPolynomialInProof : ∀ z, z ∈ K ↔ ∀ t ∈ S, z ⬝ᵥ zeroLocusGt (t ∘ e ∘ .inr) = 0 := fun z => by simp only [K, Submodule.mem_iInf]; rfl
  have k1Impl : ∀ z, AdelicGaloisAction.degreeOfEqMinpoly e 0 z ∈ G ↔ z ∈ K := fun z => by simp only [s2, mvPolynomialInProof, dt, zero_dotProduct, zero_add]
  have k2Impl := hb K _ ⟨(· ∘ e ∘ .inr) '' S, Set.forall_mem_image.2 fun t m i => s1 t m _, fun z => (mvPolynomialInProof z).trans
    ⟨fun h => Set.forall_mem_image.2 h, fun h t m => h _ ⟨t, m, rfl⟩⟩⟩
  have mulLeCast : ∀ v z, v ⬝ᵥ zeroLocusGt (isKillingDistinct D'.L ℤ *ᵥ z) = AdelicGaloisAction.lamNeZero_2 D' v (zeroLocusGt z) := fun v z =>
    congrArg _ (funext fun i => (Int.castRingHom ℚ).map_mulVec _ z i)
  obtain ⟨A, a1, a2⟩ := mvPolynomialIffEval ((· ∘ e ∘ .inr) '' S ∪ (isKillingDistinct D'.L ℤ *ᵥ ·) '' {z | zeroLocusGt z ∈ K ∧ ∀ i, |z i| ≤ (((x + 2) ^ a + 2) ^ b : ℕ)}) fun v h =>
    have m := (mvPolynomialInProof v).2 fun t m => h _ (.inl ⟨t, m, rfl⟩)
    n v ((k1Impl v).2 m) (adjoinEqTop (W := (inlIdentity_2 v).comap (isKillingDistinct D'.L ℚ).mulVecLin) k2Impl (fun z p q => (mulLeCast v z).symm.trans (h _ (.inr ⟨z, ⟨p, q⟩, rfl⟩))) m)
  refine ⟨A.det.natAbs, Int.natAbs_pos.2 a2, le_trans ?_ (hc x), fun u v m o => ?_⟩
  · have := det_le (A := A) (abv := AbsoluteValue.abs) (x := (((x + 2) ^ a + D'.n * (κ * ((x + 2) ^ a + 2) ^ b) : ℕ) : ℤ)) fun i j => by
      obtain ⟨t, m, r⟩ | ⟨z, m, r⟩ := a1 i <;> rw [← r]
      · exact (s1 t m _).trans (Int.ofNat_le.2 (Nat.le_add_right ..))
      · exact (valuationLePow (fun l => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hk (j, l)))) m.2).trans (Int.ofNat_le.2 (Nat.le_add_left ..))
    simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X]
    rw [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul, ← Int.natCast_natAbs] at this
    exact_mod_cast this
  choose r hr using fun i => show ∃ r : ℤ, v ⬝ᵥ zeroLocusGt (A i) = r by
    obtain ⟨t, p, r⟩ | ⟨z, p, r⟩ := a1 i <;> rw [← r]
    · exact ⟨-(u ⬝ᵥ t ∘ e ∘ .inl), (eq_neg_of_add_eq_zero_right ((dt ..).symm.trans ((s2 _).1 m t p))).trans (by simp [dotProduct, zeroLocusGt])⟩
    · exact ⟨0, (mulLeCast v z).trans (o _ ((k1Impl _).2 p.1))⟩
  have q := congrArg (fun B => (Int.castRingHom ℚ).mapMatrix B *ᵥ v) (adjugate_mul A)
  simp only [map_mul, map_zsmul, map_one, ← mulVec_mulVec, smul_mulVec, one_mulVec] at q
  rw [show (Int.castRingHom ℚ).mapMatrix A *ᵥ v = zeroLocusGt r from funext fun i => (dotProduct_comm ..).trans (hr i)] at q
  refine ⟨A.det.sign • A.adjugate *ᵥ r, ?_⟩
  rw [← Int.cast_natCast, ← Int.sign_mul_self_eq_natAbs, Int.cast_smul_eq_zsmul, mul_smul, ← q]
  exact funext fun i => by simp [zeroLocusGt, mulVec, dotProduct]

end PureShimura.ProjectiveEmbedding.LtRootMultiplicityIffIsRootIterateTheory
