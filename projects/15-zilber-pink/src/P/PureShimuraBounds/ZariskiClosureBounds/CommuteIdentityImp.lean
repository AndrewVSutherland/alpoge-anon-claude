import P.PureShimuraBounds.ZariskiClosureBounds.Vright
import P.PureShimuraBounds.ZariskiClosureBounds.Range
import P.PureShimuraBounds.ZariskiClosureBounds.AckAckMonoRight

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.primePadicAlgCl_2
open Set AckLeAckLtAckRightTheory
variable {K : Type} [Field K] {R k : ℕ}
theorem polynomialBUnionRootsFinite [CharZero K] (R : ℕ) : {z : K | IsAlgebraicSubringCondition R z}.Finite := by
  classical
  refine (Polynomial.bUnion_roots_finite (algebraMap ℤ K) R (finite_Icc (-R : ℤ) R)).subset fun z ⟨P, o, d, c, e⟩ => ?_
  exact mem_biUnion (show P ∈ {f : Polynomial ℤ | _ ∧ ∀ i, _} from ⟨d, fun i => abs_le.1 (c i)⟩) (Multiset.mem_toFinset.2
    (Polynomial.mem_aroots.2 ⟨o, e⟩))
theorem mvPolynomialGtPow (h : 2 ≤ R) : mvPolynomialInProof_96 fun c => {z : K | IsAlgebraicSubringCondition (finrankEqSubmodule^[4 * c] R) z} := by
  have i : ∀ c, ∀ z : ℤ, |z| ≤ 1 → IsAlgebraicSubringCondition (finrankEqSubmodule^[c] R) (z : K) := fun c z a =>
    have := h.trans (xLePow_2 c R); subringInProof_14 (a.trans (by omega)) (by omega)
  refine ⟨⟨by simpa using i 0 0 (by simp), by simpa using i 0 1 (by simp)⟩, fun c a p => ?_⟩
  simp only [mul_add, add_comm (4 * c), mul_one, Function.iterate_add_apply, mem_setOf_eq]
  exact ⟨subringMono p (xLePow_2 4 _), by simpa only [Int.cast_neg, Int.cast_one, neg_one_mul] using subringCard_2 (i _ (-1) (by simp)) p (h.trans (xLePow_2 _ R)),
    fun b q => ⟨subringCard_3 p q (h.trans (xLePow_2 _ R)), subringCard_2 p q (h.trans (xLePow_2 _ R))⟩⟩
variable {T : intermediateFieldInProof K} {α β : Type} [LstSubgroupCondition K α] [LstSubgroupCondition K β] {w w' : T.W} {a a' : α}
theorem eqvInProof_10 {R' : ℕ} (h : Eqv T R' w a w' a') (l : R ≤ R') : Eqv T R w a w' a' := fun P Q p q => h P Q (matrixInProof_46 p l) (matrixInProof_46 q l)
theorem eqvInProof_5 (c : contDiffAtEqFderiv K α ≤ 2 * R) (h : SubringLamCondition (T.r w) (T.r w') (isAlgClosedIsLocalRing ((ack 4)^[5] R) (asIdealLeFinrank {z | IsAlgebraicSubringCondition R z} (LstSubgroupCondition.e a) (LstSubgroupCondition.e a')))) :
    Eqv T R w a w' a' := fun P Q p q => by
  have l : R + contDiffAtEqFderiv K α + 1 + (R + 1) ^ contDiffAtEqFderiv K α ≤ ack 4 (ack 4 (ack 4 (ack 4 (ack 4 R)))) := by
    have b := hasDerivAtGtAeval (le_refl R)
    have := (Nat.pow_le_pow_left (Nat.succ_le_of_lt (@Nat.lt_two_pow_self R)) (contDiffAtEqFderiv K α)).trans ((pow_mul 2 _ _).ge.trans
      (arrIdentity (mulLeAck (y := ack 4 R) (by omega) (by omega))))
    have := hasDerivAtGtAeval (hasDerivAtGtAeval (hasDerivAtGtAeval b))
    have := hasDerivAtGtAeval (le_refl (ack 4 (ack 4 (ack 4 (ack 4 R)))))
    simp only [Nat.succ_eq_add_one] at *
    omega
  exact h _ (up (evalMemCard _ _ p.1 p.2) l) _ (up (evalMemCard _ _ q.1 q.2) l)
variable (ρ : ∀ w, subalgebraInProof_9 (T.r w))
include ρ
theorem logInProof_31 (o : 2 ≤ R) (l : R ≤ k) (c : contDiffAtEqFderiv K α ≤ k) (h : Eqv T ((ack 4)^[9] k) w a w' a') :
    SubringLamCondition (T.r w) (T.r w') (isAlgClosedIsLocalRing k (asIdealLeFinrank {z | IsAlgebraicSubringCondition R z} (LstSubgroupCondition.e a) (LstSubgroupCondition.e a'))) := by
  have b := hasDerivAtGtAeval (le_refl k)
  have e := arrIdentity (mulLeAck (x := 2 * k + 2 + 1) (z := contDiffAtEqFderiv K α + 2) b (by omega))
  have t : ∀ P : MvPolynomial (LstSubgroupCondition.ι K α) K, P.totalDegree ≤ 2 ^ (2 * k + 2) ∧ (∀ m, IsAlgebraicSubringCondition (finrankEqSubmodule^[4 * 2 ^ ((2 * k + 2 + 1) * (contDiffAtEqFderiv K α + 2))] R)
      (P.coeff m)) → matrixInProof_9 ((ack 4)^[9] k) P := fun P p => ⟨p.1.trans (a4Impl (arrIdentity (y := ack 4 k) (by omega)) 7), fun m => subringMono (p.2 m)
        ((powLeAck_4 _ R).trans (ack_mono_right 4 (le_trans (by
          have : _ ≤ ack 4 (ack 4 (ack 4 (ack 4 k))) := a4Impl l 4
          omega) (hasDerivAtGtAeval (hasDerivAtGtAeval (hasDerivAtGtAeval (hasDerivAtGtAeval (le_refl (ack 4 (ack 4 (ack 4 (ack 4 k))))))))))))⟩
  refine cardZeroLe _ _ (ρ w) (ρ w') (mvPolynomialGtPow o) ?_
  rintro _ ⟨P, p, rfl⟩ _ ⟨Q, q, rfl⟩
  exact h P Q (t P p) (t Q q)
variable [CharZero K] (c : ∀ w w', Core (T.r w) (T.r w'))
include c
theorem existsEqv_2 (o : 2 ≤ R) (p : contDiffAtEqFderiv K α ≤ R) (q : contDiffAtEqFderiv K β ≤ R) (h : Eqv T ((ack 4)^[7 * contDiffAtEqFderiv K β + 14] R) w a w' a') (b : β) :
    ∃ b', Eqv T R w (a, b) w' (a', b') := by
  rw [show 7 * contDiffAtEqFderiv K β + 14 = 9 + (7 * contDiffAtEqFderiv K β + 5) by omega, Function.iterate_add_apply] at h
  have := logInProof_31 ρ o (a4Impl le_rfl _) (a4Impl p _) h
  rw [Function.iterate_add_apply] at this
  obtain ⟨b', t⟩ := finiteDimensionalLeDegree (ρ w) (ρ w') (c w w') (((polynomialBUnionRootsFinite R).image _).union (finite_range _)) (LstSubgroupCondition.e b) Finset.univ _ this
  refine ⟨LstSubgroupCondition.e.symm b', eqvInProof_5 ((Fintype.card_sum.trans_le (add_le_add p q)).trans (two_mul R).ge) (t.mono (impMonoSubset ?_))⟩
  rintro _ (m | ⟨i | i, rfl⟩)
  exacts [.inl (.inl m), .inl (.inr ⟨i, rfl⟩), .inr ⟨i, by simp, Prod.ext rfl (congrFun (LstSubgroupCondition.e.apply_symm_apply b').symm i)⟩]
theorem commuteIdentityImp : PureShimuraBounds.K.SubringEqvCondition T := fun _ _ _ _ R o p q _ _ _ _ h =>
  have : 65536 ≤ R := o
  existsEqv_2 ρ c (by omega) p q (eqvInProof_10 h (ackBound_3 (by omega) (by omega)))
end PureShimuraBounds.primePadicAlgCl_2
