import P.PureShimuraBounds.ZariskiClosureBounds.IntermediateField
import P.PureShimuraBounds.ZariskiClosureBounds.Polynomial

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.primePadicAlgCl_2
open Set AckLeAckLtAckRightTheory MvPolynomial
attribute [local irreducible] finrankEqSubmodule
variable {K : Type} [Field K] [CharZero K] {R : ℕ} {T : intermediateFieldInProof K} {α β : Type} [LstSubgroupCondition K α] [LstSubgroupCondition K β] {w : T.W} (a : α)
variable (ρ : ∀ w, subalgebraInProof_9 (T.r w)) (c : ∀ w w', Core (T.r w) (T.r w'))
include ρ c
theorem lift (o : 2 ≤ R) (p : contDiffAtEqFderiv K α ≤ R) (q : contDiffAtEqFderiv K β ≤ R) (b : β) (j) {z : K}
    (h : Eqv T ((ack 4)^[7 * contDiffAtEqFderiv K β + 14] R) w (a, LstSubgroupCondition.e (K := K) b j) w (a, z)) : ∃ b' : β, Eqv T R w (a, b) w (a, b') ∧
      LstSubgroupCondition.e b' j = z ∧ ∀ i, LstSubgroupCondition.e (K := K) b i ∈ cardEqNatDegree (polynomialInProof_4 R a) → LstSubgroupCondition.e (K := K) b' i ∈ cardEqNatDegree (polynomialInProof_4 R a) := by
  have l : contDiffAtEqFderiv K (α × K) ≤ 2 * R := Fintype.card_sum.trans_le ((add_le_add p (show contDiffAtEqFderiv K K ≤ R from
    Fintype.card_unit.trans_le (by omega))).trans (two_mul R).ge)
  rw [show 7 * contDiffAtEqFderiv K β + 14 = 9 + (7 * contDiffAtEqFderiv K β + 5) by omega, Function.iterate_add_apply] at h
  have := logInProof_31 ρ o (a4Impl le_rfl _) (a4Impl (y := ack 4 R) (l.trans (le_trans (by omega) (hasDerivAtGtAeval le_rfl))) (7 * contDiffAtEqFderiv K β + 4)) h
  rw [Function.iterate_add_apply] at this
  obtain ⟨b', t⟩ := finiteDimensionalLeDegree (ρ w) (ρ w) (c w w) (((polynomialBUnionRootsFinite R).image _).union (finite_range _)) (LstSubgroupCondition.e b) Finset.univ _ this
  obtain ⟨b', rfl⟩ := (LstSubgroupCondition.e (K := K) (α := β)).surjective b'
  refine ⟨b', eqvInProof_5 ((Fintype.card_sum.trans_le (add_le_add p q)).trans (two_mul R).ge) (t.mono (impMonoSubset ?_)), sub_eq_zero.1
    ((t.z (ρ w) (ρ w) coeffEqF _ (up (intermediateFieldGt (k := 0) (algebraMapIdentity (.inr ⟨j, by simp, rfl⟩)) (algebraMapIdentity (.inl (.inr ⟨.inr (), rfl⟩)))) (a4Impl o _))).1 (sub_self _)),
    fun i ⟨_, ⟨P, u, e⟩, v, s⟩ => ⟨_, ⟨P, u, e⟩, v, ?_⟩⟩
  · rintro _ (m | ⟨i | i, rfl⟩)
    exacts [.inl (.inl m), .inl (.inr ⟨.inl i, rfl⟩), .inr ⟨i, by simp, rfl⟩]
  have g : Eqv T R w (a, LstSubgroupCondition.e (K := K) b i) w (a, LstSubgroupCondition.e (K := K) b' i) := eqvInProof_5 l (t.mono (impMonoSubset (by
    rintro _ (m | ⟨i | _, rfl⟩)
    exacts [.inl (.inl m), .inl (.inr ⟨.inl i, rfl⟩), .inr ⟨i, by simp, rfl⟩])))
  have z := matrixMvPolynomial_4 (σ := LstSubgroupCondition.ι K (α × K)) (subringCard (K := K) (show 1 ≤ R by omega))
  have := (g P _ u z).and (g _ P z u)
  simp only [PureShimuraBounds.ev, eval_C, ← (ρ w).zero] at this
  rw [← e, aevalIdentityIdentity_67] at s ⊢
  exact this.1 s
theorem replaceAckMembership (o : ∀ w, One (T.r w)) : PureShimuraBounds.K.SubringCountableCondition T := fun α β _ _ R l p q S d w a b h => by
  classical
  replace l : 65536 ≤ R := l
  have on := fun R' (u : R ≤ R') => ackMembership (x := (ack 4)^[7 * contDiffAtEqFderiv K β + 14] R') a (o w) (a4Impl (by omega) _)
    (a4Impl (x := contDiffAtEqFderiv K α + 1) (y := ack 4 R') (le_trans (by omega) (hasDerivAtGtAeval u)) (7 * contDiffAtEqFderiv K β + 13))
  have e' : ∀ k R', ack 4 (ack 4 ((ack 4)^[k] R')) = (ack 4)^[k + 2] R' := fun k R' =>
    (Function.iterate_add_apply _ 2 k R').symm.trans (by rw [add_comm])
  have e : ∀ R', ack 4 (ack 4 ((ack 4)^[7 * contDiffAtEqFderiv K β + 14] R')) = (ack 4)^[7 * contDiffAtEqFderiv K β + 16] R' := e' _
  have rr := Nat.le_mul_self R
  have n : ∀ k, k ≤ 99 * (R * R) → (ack 4)^[k] R ≤ A 2 R := fun k u =>
    have := (mulLeAck (le_refl R) le_rfl).trans (ackBound_3 (R := R) (c := 2) (by omega) (by omega))
    have := lt_ack_right 6 R
    ((ack_mono_right 4).iterate k this.le).trans (ackBound_3 (by omega) (by omega))
  simp only [e] at on
  refine ⟨?_, fun f => ?_⟩
  · suffices ∀ s : Finset (LstSubgroupCondition.ι K β), ∃ b', S w (a, b') ∧ ∀ j ∈ s, LstSubgroupCondition.e (K := K) b' j ∈ cardEqNatDegree (polynomialInProof_4 ((ack 4)^[(7 * contDiffAtEqFderiv K β + 16) * s.card] R) a)
      from (this .univ).imp fun b' t => ⟨t.1, polynomialNotForall a fun j => polynomialMatrix (n _ ((Nat.mul_le_mul (show _ ≤ 99 * R by omega) q).trans
        (mul_assoc _ _ _).le)) (t.2 j (by simp))⟩
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨b, h, by simp⟩
    | insert j s m t =>
      obtain ⟨b, h, t⟩ := t
      obtain ⟨z, u, v⟩ := (on _ (a4Impl le_rfl ((7 * contDiffAtEqFderiv K β + 16) * s.card)) (LstSubgroupCondition.e b j)).2
      obtain ⟨b', v1, rfl, v3⟩ := lift a ρ c (a4Impl (by omega) _) (a4Impl p _) (a4Impl q _) b j v
      rw [Finset.card_insert_of_notMem m, mul_add_one, add_comm (_ * _), Function.iterate_add_apply]
      exact ⟨b', d _ _ _ _ (eqvInProof_10 v1 (a4Impl le_rfl _)) h, Finset.forall_mem_insert _ _ _ |>.2
        ⟨u, fun i r => polynomialMatrix (a4Impl le_rfl _) (v3 i (t i r))⟩⟩
  have t : ∀ b ∈ {b' | S w (a, b')}, ∀ j, LstSubgroupCondition.e (K := K) b j ∈ cardEqNatDegree (polynomialInProof_4 ((ack 4)^[7 * contDiffAtEqFderiv K β + 16] R) a) := fun b h j =>
    (on R le_rfl _).1.resolve_right (not_not.2 ((f.image fun b => LstSubgroupCondition.e (K := K) b j).mono fun z v =>
      (lift a ρ c (by omega) p q b j v).imp fun b' v => ⟨d _ _ _ _ v.1 h, v.2.1⟩))
  obtain ⟨u, v⟩ := polynomialInProof_59 (K := K) a (a4Impl p (7 * contDiffAtEqFderiv K β + 16))
  have g := a4Impl l (7 * contDiffAtEqFderiv K β + 16)
  exact ⟨polynomialNotForall a fun j => polynomialMatrix (n _ (by omega)) (t b h j), (logLeFinrank (ncardBound_5 u).1 _ t (LstSubgroupCondition.e (K := K) (α := β)).injective.injOn).2.trans
    ((derivIdealSheafIterate_pow_le (v.trans (Nat.le_add_right _ 2)) ((a4Impl q _).trans ((xLePow_2 5 _).trans (Nat.le_add_right _ 2)))).trans ((powLeAck_4 6 _).trans
      ((ack_mono_right 4 (le_trans (by omega) (hasDerivAtGtAeval (le_refl ((ack 4)^[7 * contDiffAtEqFderiv K β + 16] R))))).trans
        ((e' _ R).trans_le (n _ (by omega))))))⟩
omit ρ c in
theorem intermediateFieldInProof_10 : PureShimuraBounds.K.ContainsSpecialLinearElimCard := replaceAckMembership (T := intermediateFieldInProof_2) (fun _ => subalgebraEqY) (fun _ _ => coreEqY) fun _ => oneEqY
end PureShimuraBounds.primePadicAlgCl_2
