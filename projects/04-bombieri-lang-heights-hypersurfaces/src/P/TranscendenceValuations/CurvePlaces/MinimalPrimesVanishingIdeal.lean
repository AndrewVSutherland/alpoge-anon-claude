import P.TranscendenceValuations.CurvePlaces.LeAddRightOfLeAck
import P.TranscendenceValuations.CurvePlaces.CutOutInWeight
import P.TranscendenceValuations.ComputableDegreeBounds.DegBoundPrimrec
import P.TranscendenceValuations.BoundedComplexityLifts.KIdeal
import P.TranscendenceValuations.BoundedComplexityLifts.PowBoundAckBound
set_option autoImplicit false

noncomputable section
namespace UniformPoints.IsAlgebraicAdjoinSimpleLeIffTheory.W
open MvPolynomial Set UniformPoints.W
variable {k : Type} [Field k] {N σ : ℕ}

theorem aevalEqZero_4 {A : MvPolynomial (Fin N) k} (h : A.totalDegree ≤ σ) : ∃ c : (Fin N → Fin (σ + 1)) → k, ∀ x, eval x A = ∑ w, c w * ∏ j, x j ^ (w j : ℕ) := by
  classical
  let e : (Fin N → Fin (σ + 1)) → Fin N →₀ ℕ := fun w => Finsupp.equivFunOnFinite.symm fun j => (w j : ℕ)
  have i : Function.Injective e := fun v w z => _root_.funext fun j => Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective z) j)
  refine ⟨fun w => A.coeff (e w), fun x => ?_⟩
  rw [eval_eq', Finset.sum_subset (s₂ := Finset.univ.image e) (fun d m => Finset.mem_image.2 ⟨fun j => ⟨d j, Nat.lt_succ_of_le
    ((monomial_le_degreeOf j m).trans ((degreeOf_le_totalDegree A j).trans h))⟩, Finset.mem_univ _, Finsupp.ext fun _ => rfl⟩)
    (fun d _ n => by rw [notMem_support_iff.1 n, zero_mul]), Finset.sum_image i.injOn]
  rfl

def aevalIdentity (N σ : ℕ) {ι : Type} (i : ι) : MvPolynomial (ι × (Fin N → Fin (σ + 1)) ⊕ Fin N) ℤ :=
  ∑ w : Fin N → Fin (σ + 1), monomial (Finsupp.single (.inl (i, w)) 1 + ∑ j, Finsupp.single (.inr j) (w j : ℕ)) 1
theorem aevalIdentityInl_6 {ι : Type} (i : ι) : aevalIdentity N σ i = ∑ w : Fin N → Fin (σ + 1), X (.inl (i, w)) * ∏ j, X (.inr j) ^ (w j : ℕ) :=
  Finset.sum_congr rfl fun w _ => by
    rw [monomial_single_add, pow_one, monomial_sum_one]
    simp only [X_pow_eq_monomial]
theorem aevalIdentityLeAdd {ι : Type} (i : ι) : (aevalIdentity N σ i).totalDegree ≤ 1 + N * σ := by
  rw [aevalIdentityInl_6]
  refine totalDegree_finsetSum_le fun w _ => (totalDegree_mul _ _).trans (add_le_add (totalDegree_X _).le ((totalDegree_finset_prod _ _).trans ?_))
  exact (Finset.sum_le_card_nsmul _ _ σ fun j _ => (totalDegree_X_pow _ _).trans_le (w j).is_le).trans (by simp)
theorem aevalIdentityLePow {ι : Type} (i : ι) (m) : ((aevalIdentity N σ i).coeff m).natAbs ≤ (σ + 1) ^ N := by
  classical
  rw [aevalIdentity, coeff_sum]
  refine (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun w _ => ?_).trans (by simp))
  rw [coeff_monomial]
  split_ifs <;> simp

theorem comp [IsAlgClosed k] {T : Set (MvPolynomial (Fin N) k)} {X : Set (Fin N → k)} (hX : X = {x | ∀ A ∈ T, eval x A = 0}) {B : ℕ}
    (h1 : (vanishingIdeal k X).minimalPrimes.ncard ≤ B) (h2 : ∀ q ∈ (vanishingIdeal k X).minimalPrimes, q = Ideal.span {P ∈ q | P.totalDegree ≤ B}) :
    ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, DynamicalSetting.Irred X Z ∧ UniformBounds.GeneralPosition.CutOutInWeight B Z := by
  have f := Ideal.finite_minimalPrimes_of_isNoetherianRing _ (vanishingIdeal k X)
  have s : ∀ q ∈ (vanishingIdeal k X).minimalPrimes, zeroLocus k q ⊆ X := fun q m x p => hX.ge fun A a => p A (m.1.2 fun y r => hX.le r A a)
  refine ⟨zeroLocus k '' (vanishingIdeal k X).minimalPrimes, (encard_image_le _ _).trans (f.cast_ncard_eq.ge.trans (Nat.cast_le.2 h1)),
    (sUnion_subset (forall_mem_image.2 s)).antisymm fun x m => ?_, forall_mem_image.2 fun q m => ?_⟩
  · obtain ⟨q, a, b⟩ := Ideal.exists_minimalPrimes_le (vanishingIdeal_anti_mono (k := k) (singleton_subset_iff.2 m))
    exact ⟨_, ⟨q, a, rfl⟩, fun p r => b r x rfl⟩
  have p := m.1.1
  have e := IsPrime.vanishingIdeal_zeroLocus (K := k) q
  refine ⟨⟨⟨q, Set.ext fun x => ⟨fun r => ⟨s q m r, r⟩, fun r => r.2⟩⟩, nonempty_iff_ne_empty.2 fun z => p.ne_top ?_, fun A A' r =>
    (p.mem_or_mem (e.le r)).imp (fun a x r => r A a) fun a x r => r A' a⟩, {P ∈ q | P.totalDegree ≤ B}, fun _ r => r.2, ?_⟩
  · rw [← e, z, vanishingIdeal_empty]
  · exact (congrArg (zeroLocus k) (h2 q m)).trans (zeroLocus_span _)

def logHeightLeFinrank_2 (σ : ℕ) : ℕ := (σ + 1) ^ σ * (σ + 1) ^ σ + σ * σ + σ + 1
theorem mulLeAck (y : ℕ) : GrpLeadingCoeffNeZeroTheory.A 3 y ≤ ackIterateSuccApply 7 (20 + 1) y :=
  ((GrpLeadingCoeffNeZeroTheory.AckStrictMonoRightAckSuccZeroTheory.rangeEqIdeal 3 y).trans (ack_mono_right 7 (((GrpLeadingCoeffNeZeroTheory.AckStrictMonoRightAckSuccZeroTheory.natDegreeNeEval y).trans_eq (ackIdentity_2 (k := 3) (j := 20)).symm).trans (ackMonoRightIterateLeOfLeLe (by omega) le_rfl le_rfl)))).trans_eq addEqAck_2.symm
theorem addBound_29 (i g : ℕ) : BoundedComplexity.U i g ≤ ackIterateSuccApply 7 ((20 + 1) * i) g := by
  unfold BoundedComplexity.U
  exact Bd.oInclusion (fun i => (GrpLeadingCoeffNeZeroTheory.A 3)^[i] g) (fun i => (Function.iterate_succ_apply' _ i g).trans_le (mulLeAck _)) i
theorem rangePolynomialIdentityLe (σ : ℕ) : BoundedComplexity.U 9 (logHeightLeFinrank_2 σ) ≤ E (100 ^ 2) σ := by
  have m : Bd 7 2 σ ((σ + 1) ^ σ) := .pow (.succImpl .subInProof_2) .subInProof_2
  have g : Bd 7 6 σ (logHeightLeFinrank_2 σ) := .succImpl (.add (.add (.mul m m) (.mul .subInProof_2 .subInProof_2)) .subInProof_2)
  exact (Bd.eNNRealIdentity (addBound_29 9 _) g).mono

theorem qBound_2 (minimalPrimesInProof : BoundedComplexity.UncountableLogDetCondition) [IsAlgClosed k] [CharZero k] (u : Uncountable k) (l : N ≤ σ) {X : Set (Fin N → k)} (c : UniformBounds.GeneralPosition.CutOutInWeight σ X) :
    ∃ 𝒵 : Set (Set (Fin N → k)), 𝒵.encard ≤ BoundedComplexity.U 9 (logHeightLeFinrank_2 σ) ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, DynamicalSetting.Irred X Z ∧ UniformBounds.GeneralPosition.CutOutInWeight (BoundedComplexity.U 9 (logHeightLeFinrank_2 σ)) Z := by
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
  have h := (minimalPrimesInProof k (Fin N) (Fin n × (Fin N → Fin (σ + 1))) (logHeightLeFinrank_2 σ) (by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    unfold logHeightLeFinrank_2
    omega) inferInstance).1 {z | ∀ i, aeval z (map (Int.castRingHom FunctionFieldHeights.AlgebraicClosureCarrier) (aevalIdentity N σ i)) = 0} (fun q => a q.1 q.2) u fun z z' s h i => (s _ (psImpl i)).1 (h i)
  have e : {x | Sum.elim (fun q : Fin n × (Fin N → Fin (σ + 1)) => a q.1 q.2) x ∈ {z | ∀ i, aeval z (map (Int.castRingHom FunctionFieldHeights.AlgebraicClosureCarrier) (aevalIdentity N σ i)) = 0}} = X :=
    Set.ext fun x => ⟨fun r => hX.ge (hg x fun i => (ev i x).symm.trans (r i)), fun r i => (ev i x).trans (hX.le r _ (dualNumberModel i))⟩
  rw [e] at h
  exact comp hX h.1 fun q m => (h.2 q (.inr m)).1

end UniformPoints.IsAlgebraicAdjoinSimpleLeIffTheory.W
