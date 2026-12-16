import P.TranscendenceValuations.CurvePlaces.PointsUniformCondition
import P.TranscendenceValuations.CurvePlaces.Count
import P.TranscendenceValuations.CurvePlaces.MinimalPrimesVanishingIdeal
set_option autoImplicit false

namespace UniformPoints.ValuationLeOneIffPowLePowLeftTheory.Y
open MvPolynomial Set UniformPoints.W UniformPoints.IsAlgebraicAdjoinSimpleLeIffTheory.W
theorem matrixAck {σ : Type} {g : ℕ} (o : 2 ≤ g) (i j : σ) : BoundedComplexity.matrixInProof_9 g (X i - X j : MvPolynomial σ FunctionFieldHeights.AlgebraicClosureCarrier) := by
  classical
  refine ⟨(totalDegree_sub _ _).trans (by simp; omega), fun m => ?_⟩
  rw [coeff_sub, coeff_X', coeff_X']
  split_ifs
  · simpa using BoundedComplexity.matrixInProof_239 (g := g) (by omega)
  · simpa using BoundedComplexity.matrixInProof_268 o
  · simpa using BoundedComplexity.matrixInProof_176 (q := -1) (g := g) (by simp; omega)
  · simpa using BoundedComplexity.matrixInProof_239 (g := g) (by omega)
theorem continuousLinearMapProj (coeffEqSign : BoundedComplexity.SubringEqvCondition) (minimalPrimesInProof : BoundedComplexity.UncountableLogDetCondition) {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (u : Uncountable k) {N M σ : ℕ} (l : N ≤ σ) (l' : M ≤ σ) (o : 0 < σ) (π : Fin M → Fin N) {X : Set (Fin N → k)}
    (c : UniformBounds.GeneralPosition.CutOutInWeight σ X) : UniformBounds.GeneralPosition.CutOutInWeight (BoundedComplexity.U 9 (BoundedComplexity.U 9 (logHeightLeFinrank_2 σ))) (isAlgClosedIsLocalRing (· ∘ π) X) := by
  obtain ⟨T, d, hX⟩ := c
  obtain ⟨n, hn, g, dualNumberModel, hg⟩ := UniformPoints.ChevalleyMvPolynomialMvPolynomialTheory.mvPolynomialLeFinrank T d
  choose a ha using fun i => aevalEqZero_4 (d _ (dualNumberModel i))
  have : Algebra.IsAlgebraic ℚ FunctionFieldHeights.AlgebraicClosureCarrier := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra FunctionFieldHeights.AlgebraicClosureCarrier k := (IsAlgClosed.lift (R := ℚ) (S := FunctionFieldHeights.AlgebraicClosureCarrier) (M := k)).toRingHom.toAlgebra
  have p : (σ + 1) ^ N ≤ (σ + 1) ^ σ := Nat.pow_le_pow_right σ.succ_pos l
  have p2 := Nat.mul_le_mul (hn.trans p) p
  have p3Impl := Nat.le_mul_self ((σ + 1) ^ σ)
  have primrecGtPair := Nat.mul_le_mul_right σ l
  have psImpl : ∀ i : Fin n, BoundedComplexity.matrixInProof_9 (logHeightLeFinrank_2 σ) (map (Int.castRingHom FunctionFieldHeights.AlgebraicClosureCarrier) (aevalIdentity N σ i)) := fun i =>
    ⟨(Finset.sup_mono (support_map_subset _ _)).trans ((aevalIdentityLeAdd i).trans (by unfold logHeightLeFinrank_2; omega)), fun m => by
      rw [coeff_map]
      exact BoundedComplexity.matrixInProof_176 ((aevalIdentityLePow i m).trans_lt (by unfold logHeightLeFinrank_2; omega))⟩
  have ev : ∀ i x, aeval (Sum.elim (fun q : Fin n × (Fin N → Fin (σ + 1)) => a q.1 q.2) x) (map (Int.castRingHom FunctionFieldHeights.AlgebraicClosureCarrier) (aevalIdentity N σ i)) = eval x (g i) := fun i x => by
    rw [ha, aevalIdentityInl_6]
    simp
  have primrecGt := Nat.le_mul_self σ
  have hEquivIdentity_8 := BoundedComplexity.xBound_3 9 (logHeightLeFinrank_2 σ)
  have cd : Fintype.card (Fin n × (Fin N → Fin (σ + 1))) + M + N + 1 ≤ logHeightLeFinrank_2 σ ∧ 2 ≤ logHeightLeFinrank_2 σ := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    unfold logHeightLeFinrank_2
    omega
  have h := (minimalPrimesInProof k (Fin M) (Fin n × (Fin N → Fin (σ + 1))) (BoundedComplexity.U 9 (logHeightLeFinrank_2 σ)) (by rw [Fintype.card_fin]; omega) inferInstance).1
    {w | ∃ z, (∀ i, aeval (Sum.elim (w ∘ .inl) z) (map (Int.castRingHom FunctionFieldHeights.AlgebraicClosureCarrier) (aevalIdentity N σ i)) = 0) ∧ ∀ j, z (π j) = w (.inr j)} (fun q => a q.1 q.2) u fun w w' s ⟨z, h, h'⟩ => by
      obtain ⟨z', t⟩ := (coeffEqSign k _ (Fin N) (logHeightLeFinrank_2 σ) (by rw [Fintype.card_sum, Fintype.card_fin M, Fintype.card_fin N]; omega) inferInstance).1 k w w' z s
      refine ⟨z', fun i => ?_, fun j => by simpa [sub_eq_zero] using (t _ (matrixAck cd.2 (.inr (π j)) (.inl (.inr j)))).1 (by simp [h' j])⟩
      have v := t _ ((psImpl i).supportEqAlgebraMap (by omega) (Sum.inl_injective.sumMap Function.injective_id))
      rw [aeval_rename, aeval_rename, Sum.elim_comp_map, Sum.elim_comp_map] at v
      exact v.1 (h i)
  have e : {y | Sum.elim (fun q : Fin n × (Fin N → Fin (σ + 1)) => a q.1 q.2) y ∈ {w : _ ⊕ Fin M → k | ∃ z, (∀ i, aeval (Sum.elim (w ∘ .inl) z) (map (Int.castRingHom FunctionFieldHeights.AlgebraicClosureCarrier) (aevalIdentity N σ i)) = 0) ∧
      ∀ j, z (π j) = w (.inr j)}} = (· ∘ π) '' X :=
    Set.ext fun y => exists_congr fun x => and_congr ⟨fun r => hX.ge (hg x fun i => (ev i x).symm.trans (r i)), fun r i => (ev i x).trans (hX.le r _ (dualNumberModel i))⟩ funext_iff.symm
  rw [e] at h
  refine ⟨{P ∈ vanishingIdeal k ((· ∘ π) '' X) | P.totalDegree ≤ _}, fun _ r => r.2, Eq.trans (Set.ext fun y => forall_congr' fun P => imp_congr_left ?_)
    ((congrArg (zeroLocus k) (h.2 _ (.inl rfl)).1).trans (zeroLocus_span _))⟩
  exact (mem_vanishingIdeal_iff.trans forall_mem_image).symm
theorem valuationSubringGtMax (coeffEqSign : BoundedComplexity.SubringEqvCondition) (factorialBound : BoundedComplexity.NumberFieldFinrankCondition_2) (minimalPrimesInProof : BoundedComplexity.UncountableLogDetCondition) : UniformPoints.Y.SubmoduleCutOutInWeightCondition := by
  refine ⟨fun s => BoundedComplexity.U 9 (BoundedComplexity.U 9 (logHeightLeFinrank_2 (s + s + 1))), fun s => (Bd.eNNRealIdentity (addBound_29 9 _) (Bd.eNNRealIdentity (rangePolynomialIdentityLe _) (Bd.succImpl (j := 1) (.add .subInProof_2 .subInProof_2)))).mono, fun s k _ _ _ N l X c => ?_⟩
  obtain ⟨K, _, _, _, u⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : IsAlgClosed K), Uncountable K := let ⟨K, a, b, e, _, _, u, _⟩ := factorialBound k k; ⟨K, a, b, e, u⟩
  have := UniformBounds.zeroLocusGt k K
  have m := BoundedComplexity.xBound_3 9 (BoundedComplexity.U 9 (logHeightLeFinrank_2 (s + s + 1)))
  exact ⟨isReducedCompleteOrthogonal (K := K) c fun Y y => (qBound_2 minimalPrimesInProof u (by omega) (cutOutInWeight_3 y (by omega))).imp fun _ p => ⟨p.1.trans (Nat.cast_le.2 m), p.2.1, fun Z z => ⟨(p.2.2 Z z).1, cutOutInWeight_3 (p.2.2 Z z).2 m⟩⟩,
    fun M l' f => proj (K := K) c f fun Y y => continuousLinearMapProj coeffEqSign minimalPrimesInProof u (by omega) (by omega) (by omega) _ (cutOutInWeight_3 y (by omega))⟩
end UniformPoints.ValuationLeOneIffPowLePowLeftTheory.Y
