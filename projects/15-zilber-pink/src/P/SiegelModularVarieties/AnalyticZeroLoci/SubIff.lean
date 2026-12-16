import P.SiegelModularVarieties.AnalyticZeroLoci.SubmoduleCompletionCondition
import P.PureShimuraBounds.ZariskiClosureBounds.Range
import P.SiegelModularVarieties.TangentSpaceHeights.SepWithReducibleAndInstances

set_option autoImplicit false
namespace PureShimuraBounds.Z.MaxSizeSynthInstanceTheory
open SiegelModularVarieties.IntegralClosureBounds MvPolynomial MixedSiegelBounds.ThetaHeightBounds
open SiegelOptimalBounds (iteratedTower)

theorem sNeMass {x : ℕ} (h : 5 ≤ x) : x + x * x ≤ 2 ^ x := by
  induction x, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; nlinarith
theorem coeffEqSupport {σ F : Type} [Field F] [CharZero F] {t : σ → F} {f : MvPolynomial σ ℤ} {c : ℤ} (d : f = C c) (e : aeval t f = 0) :
    f = 0 := by
  subst d
  rw [show c = 0 by simpa using e, map_zero]
theorem iterateSuccApplyXBound : ContainsSpecialLinearCardCondition_42 := fun ι _ x f s b g => by
  classical
  have up : ∀ n, f^[n] s ≤ f^[n + 1] s := fun n => by
    rw [Function.iterate_succ_apply']; exact (SiegelOptimalBounds.xBound 3 _).trans (g _)
  have factorialBoundIdentity : ∀ n, 5 ≤ f^[n] s := fun n => le_trans (le_trans (by norm_num) b) (monotone_nat_of_le_succ up n.zero_le)
  have l1 : ∀ n, 1 ≤ f^[n] s := fun n => le_trans (by norm_num) (factorialBoundIdentity n)
  obtain ⟨i, l, st⟩ : ∃ i ≤ 2 ^ Fintype.card ι, Stab (f^[i] s) (f^[i + 1] s) x := by
    by_contra hn
    obtain ⟨B, mem⟩ : ∃ B : ℕ → Finset (Set ι), ∀ n t, t ∈ B n ↔ Indep (x ∘ (Subtype.val : t → ι)) (f^[n] s) :=
      ⟨fun n => Finset.univ.filter fun t => Indep (x ∘ (Subtype.val : t → ι)) (f^[n] s), fun n t => by
        rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]⟩
    have key : ∀ n ≤ 2 ^ Fintype.card ι + 1, (B n).card + n ≤ 2 ^ Fintype.card ι := fun n => by
      induction n with
      | zero => exact fun _ => (Finset.card_le_univ _).trans_eq Fintype.card_set
      | succ n ih =>
        intro h
        have : (B (n + 1)).card < (B n).card := Finset.card_lt_card ⟨fun t u => (mem _ _).2 (indepInProof_19 ((mem _ _).1 u) (up n)),
          fun sub => hn ⟨n, by omega, stabInProof_19 (l1 n) fun t u => (mem _ _).1 (sub ((mem _ _).2 u))⟩⟩
        have := ih (by omega)
        omega
    have := key _ le_rfl
    omega
  obtain ⟨I, a, valuationBound⟩ := Set.exists_max_image {I : Finset ι | Indep (x ∘ (Subtype.val : I → ι)) (f^[i] s)} Finset.card
    (Set.toFinite _) ⟨∅, fun q _ => coeffEqSupport (eq_C_of_isEmpty q)⟩
  obtain ⟨P, c⟩ := existsSubringAeval st (l1 i) a fun j h => by
    choose e he using fun a : Finset.univ.map ⟨_, injectiveInProof_55 h (l1 i)⟩ => Finset.mem_map.1 a.2
    have := valuationBound _ (indepInProof_5 (indepInProof_27 h (e := e) fun u v z => Subtype.ext ((he u).2.symm.trans (z ▸ (he v).2)))
      fun a => congrArg x (he a).2.symm)
    simp at this
  refine ⟨i, l, I, P, c.ind, fun j => (c.sz j).mono (sNeMass (factorialBoundIdentity i)), fun j => ?_, c.free, by simp⟩
  rw [show (fun o : Option I => o.elim (x j) fun i => x i) = x ∘ elimIdentity_3 Subtype.val j from funext fun o => by cases o <;> rfl]
  exact ⟨c.root j, c.sep j⟩
theorem ackBound_9 (k R : ℕ) : iteratedTower k (R + 1) ≤ AckLeAckLtAckRightTheory.finrankEqSubmodule^[k + 1] R := by
  induction k with
  | zero => exact (pow_one (R + 1)).ge.trans (AckLeAckLtAckRightTheory.derivIdealSheafIterate_pow_le (x := R) (by omega) (by omega))
  | succ k ih => rw [Function.iterate_succ_apply']; exact AckLeAckLtAckRightTheory.derivIdealSheafIterate_pow_le (Nat.le_add_left _ _) (ih.trans (Nat.le_add_right _ _))
theorem subIff_4 : SubringValuationConditionCondition := fun k _ s R w z b l ⟨Q, q1Impl, q2Impl, q3Impl⟩ => by
  rw [← show (fun o : Option (Fin s) => o.elim z w) ∘ elimIdentity_3 some none = fun o => o.elim z w from
    funext fun o => by cases o <;> rfl] at q2Impl q3Impl
  have c : HasDerivAtCondition (R + 1) 0 (fun o : Option (Fin s) => o.elim z w) some fun o => o.elim Q fun a => X none - X (some a) :=
    ⟨fun f p => coeffEqSupport (totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (subgroupInProof_6.valuationEqOne_3 _ _ _ _ p).1)),
      Option.rec (subringInProof_5.mono q1Impl R.le_succ) fun a => (subringInProof_67 none (some a)).mono (by omega),
      Option.rec q2Impl fun a => by simp [elimIdentity_3], Option.rec q3Impl fun a => by simp, fun _ => rfl⟩
  have := (OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition.decreasingByBound _ none).trans ((c.ht (le_trans b R.le_succ) (by simpa) (by simp; omega)).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 ((ackBound_9 12 R).trans (AckLeAckLtAckRightTheory.powBoundUnfold b))) (add_nonneg (ht0Impl _) zero_le_one)))
  rw [OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition.decreasingByInProof, div_le_iff₀ finrankStrictBound_2, OptimalSubvarieties.ThetaGaloisOrbits.ht, mul_assoc, add_mul, one_mul, div_mul_cancel₀ _ finrankStrictBound_2.ne'] at this
  exact this

end PureShimuraBounds.Z.MaxSizeSynthInstanceTheory
