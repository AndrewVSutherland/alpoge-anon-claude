import P.PureShimuraBounds.ZariskiClosureBounds.AckAckMonoRight

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.primePadicAlgCl_2
open Polynomial Set
variable {K K' : Type} [Field K] [Field K'] {S : Set (K × K')} {d : ℕ}
abbrev E1Impl (b : K) : (K × K')[X] →+* K := eval₂RingHom (.fst K K') b
abbrev AlgebraicNumbersCondition (b : K') : (K × K')[X] →+* K' := eval₂RingHom (.snd K K') b
theorem ev (f : (K × K')[X]) (b : K) (b' : K') : f.eval (b, b') = (E1Impl b f, AlgebraicNumbersCondition b' f) :=
  Prod.ext (eval₂_hom (p := f) (.fst K K') (b, b')).symm (eval₂_hom (p := f) (.snd K K') (b, b')).symm
theorem Z.up {j k : ℕ} (z : Z (isAlgClosedIsLocalRing k S)) (l : j ≤ k := by omega) : Z (isAlgClosedIsLocalRing j S) := fun u a => z u (primePadicAlgCl_2.up a l)
theorem Z.idealEqLog {k : ℕ} (z : Z (isAlgClosedIsLocalRing k S)) {f} (p : f ∈ AddSubmonoidSubmoduleCarrier d (isAlgClosedIsLocalRing k S)) (o : f ≠ 0) : ∃ g ∈ AddSubmonoidSubmoduleCarrier d (isAlgClosedIsLocalRing (k + 2) S), g.Monic ∧ g.degree ≤ f.degree ∧
    ∀ {L : Type} [Field L] (φ : (K × K')[X] →+* L), φ g = 0 ↔ φ f = 0 :=
  ⟨_, AddSubmonoidSubmoduleCarrier.comapIffValuation_2 (AddSubmonoidSubmoduleCarrier.up p) (primePadicAlgCl_2.fderivIdentity (p.2 f.natDegree)), z.orderEqLeadingCoeff p o, C_mul' _ f ▸ degree_smul_le _ f, fun φ => by
    rw [map_mul]
    exact (((IsUnit.of_mul_eq_one _ (z.fderivIdentity (p.2 _) (leadingCoeff_ne_zero.2 o))).map C).map φ).mul_right_eq_zero⟩
theorem finrankBound_5 {L : Type} [Field L] {φ : (K × K')[X] →+* L} {g} (m : g.Monic) (e : φ g = 0) : 0 < g.degree :=
  m.degree_pos.2 fun o => by simp [o] at e
theorem AddSubmonoidSubmoduleCarrier.asIdealEqP {f : (K × K')[X]} (p : f ∈ AddSubmonoidSubmoduleCarrier d S) : f.degree < (d + 1 : ℕ) :=
  (degree_le_of_natDegree_le p.1).trans_lt (by exact_mod_cast d.lt_succ_self)
variable [IsAlgClosed K']
theorem pNeNatDegree (b : K) (e : ℕ) : ∀ k, ∀ h ∈ AddSubmonoidSubmoduleCarrier d (isAlgClosedIsLocalRing k S), h ≠ 0 → h.degree < e → E1Impl b h = 0 → Z (isAlgClosedIsLocalRing (k + (4 * d + 6) * (d + 1) * e) S) →
    ∃ b' : K', Z (eval (b, b') '' AddSubmonoidSubmoduleCarrier d (isAlgClosedIsLocalRing 0 S)) := by
  induction e with
  | zero => exact fun k h _ o l => absurd l (zero_le_degree_iff.2 o).not_gt
  | succ e t =>
    intro k h p o l r z
    rw [mul_add_one, add_comm (_ * e), ← add_assoc] at z
    by_cases c : ∃ h' ∈ AddSubmonoidSubmoduleCarrier d (isAlgClosedIsLocalRing (k + (4 * d + 6) * (d + 1)) S), h' ≠ 0 ∧ h'.degree < h.degree ∧ E1Impl b h' = 0
    · obtain ⟨h', p, o, l', r⟩ := c
      exact t _ h' p o (l'.trans_le (Order.le_of_lt_succ (by exact_mod_cast l))) r z
    obtain ⟨g, p, m, l, a⟩ := z.up.idealEqLog p o
    replace r := (a _).2 r
    replace c : ∀ j, j ≤ k + (4 * d + 6) * (d + 1) → ∀ f ∈ AddSubmonoidSubmoduleCarrier d (isAlgClosedIsLocalRing j S), f.degree < g.degree → E1Impl b f = 0 → f = 0 :=
      fun j u f p v r => by_contra fun o => c ⟨f, AddSubmonoidSubmoduleCarrier.up p, o, v.trans_le l, r⟩
    obtain ⟨b', r' : AlgebraicNumbersCondition b' g = 0⟩ := (IsAlgClosed.exists_root _ ((m.degree_map (.snd K K')).trans_ne (finrankBound_5 m r).ne')).imp
      fun _ a => (eval_map _ _).symm.trans a
    have euImpl : ∀ (n : ℕ) j, k ≤ j → j + (4 * d + 6) * n ≤ k + (4 * d + 6) * (d + 1) → ∀ u ∈ AddSubmonoidSubmoduleCarrier d (isAlgClosedIsLocalRing j S), u.degree < n →
        u.degree < g.degree → AlgebraicNumbersCondition b' u = 0 → E1Impl b u = 0 := fun n => by
      induction n with
      | zero => exact fun j _ _ u _ l _ _ => by rw [degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 l), map_zero]
      | succ n t =>
        intro j j0Impl j1Impl u p' l1 l2Impl s
        rw [mul_add_one] at j1Impl
        by_contra s'
        obtain ⟨v, p', m', l', a⟩ := z.up.idealEqLog p' fun o => s' (by rw [o, map_zero])
        obtain ⟨q, q1Impl, x, x1, f, expLeNorm⟩ := AddSubmonoidSubmoduleCarrier.evalLePow m' _ _ g p' (AddSubmonoidSubmoduleCarrier.up p) (AddSubmonoidSubmoduleCarrier.asIdealEqP p)
        have x0 := t _ (by omega) (by omega) x x1 ((expLeNorm.trans_le l').trans_le (Order.le_of_lt_succ (by exact_mod_cast l1)))
          ((expLeNorm.trans_le l').trans l2Impl) (by rwa [f, map_add, map_mul, (a _).2 s, zero_mul, zero_add] at r')
        have := c _ (by omega) q q1Impl ((div_modByMonic_unique q x m' ⟨(add_comm _ _).trans f.symm, expLeNorm⟩).1 ▸
          degree_divByMonic_lt g v m.ne_zero (finrankBound_5 m' ((a _).2 s))) (by
            rw [f, map_add, map_mul, x0, add_zero] at r; exact (mul_eq_zero.1 r).resolve_left (mt (a _).1 s'))
        rw [this, mul_zero, zero_add] at f
        exact ((expLeNorm.trans_le l').trans l2Impl).ne (congrArg _ f.symm)
    refine ⟨b', ?_⟩
    rintro _ ⟨f, p', rfl⟩
    obtain ⟨q, -, x, x1, rfl, expLeNorm⟩ := AddSubmonoidSubmoduleCarrier.evalLePow m _ _ f p (AddSubmonoidSubmoduleCarrier.up p') (AddSubmonoidSubmoduleCarrier.asIdealEqP p')
    simp only [ev, map_add, map_mul, r, r', zero_mul, zero_add]
    rw [mul_add_one] at c euImpl
    exact ⟨fun s => by rw [c _ (by omega) x x1 expLeNorm s, map_zero], euImpl d _ (by omega) (by omega) x x1
      (expLeNorm.trans_le (degree_le_of_natDegree_le p.1)) expLeNorm⟩
theorem existsEval_3 (f : S.Finite) (z : Z (isAlgClosedIsLocalRing (6 * (d + 1) ^ 3) S)) (b : K) : ∃ b' : K', Z (eval (b, b') '' AddSubmonoidSubmoduleCarrier d (isAlgClosedIsLocalRing 0 S)) := by
  by_cases c : ∃ h ∈ AddSubmonoidSubmoduleCarrier d (isAlgClosedIsLocalRing 0 S), h ≠ 0 ∧ E1Impl b h = 0
  · obtain ⟨h, p, o, r⟩ := c
    exact pNeNatDegree b _ 0 h p o (AddSubmonoidSubmoduleCarrier.asIdealEqP p) r (z.up (by nlinarith [Nat.zero_le (d * (d + 1) ^ 2)]))
  obtain ⟨b', n⟩ := ((AddSubmonoidSubmoduleCarrier.fin (d := d) (insertSucc (k := 2) f)).biUnion fun g _ => (g.map (.snd K K')).rootSet_finite K').exists_notMem
  refine ⟨b', ?_⟩
  rintro _ ⟨h, p, rfl⟩
  obtain rfl | o := eq_or_ne h 0
  · simp
  obtain ⟨g, p', m, -, a⟩ := z.up.idealEqLog p o
  rw [ev]
  exact iff_of_false (fun r => c ⟨h, p, o, r⟩) fun r => n (mem_biUnion p' (mem_rootSet.2 ⟨(m.map _).ne_zero,
    (eval_map _ _).trans ((a _).2 r)⟩))
omit [IsAlgClosed K'] in
theorem subalgebraEqY : subalgebraInProof_9 fun x y : K => x = y := ⟨fun _ => by simp [eq_comm], fun _ _ _ o => mul_left_inj' (pow_ne_zero 2 o)⟩
theorem coreEqY : Core (fun x y : K => x = y) fun x y : K' => x = y := fun d S f h b => by
  have l : 2 + 6 * (d + 1) ^ 3 ≤ ack 4 (ack 4 d) := by
    have := Nat.pow_le_pow_left (Nat.succ_le_of_lt (@Nat.lt_two_pow_self d)) 3
    have := Nat.two_pow_pos (d * 3)
    have := (pow_add 2 (d * 3) 3).ge.trans ((p3Impl _).trans ((ack_mono_right 3 (show d * 3 + 3 ≤ ack 3 (2 * d) by
      rw [ack_three, pow_add]; have := @Nat.lt_two_pow_self (2 * d); omega)).trans ((ackIdentity 3 2 _).trans
        (ack_mono_right 4 (le_trans (by omega) (hasDerivAtGtAeval (le_refl d)))))))
    simp only [← pow_mul, Nat.succ_eq_add_one] at *
    omega
  refine (existsEval_3 (d := d) (insertSucc (k := 2) f) (fun u a => h u (up (mBound_2 subset_rfl a) l) 0 coeffEqF) b).imp fun b' z => ?_
  rintro _ ⟨p, a, rfl⟩ _ ⟨q, a', rfl⟩
  simpa [sub_eq_zero] using z _ ⟨_, AddSubmonoidSubmoduleCarrier.mono (AddSubmonoidSubmoduleCarrier.intermediateFieldGt a a') (fun _ => algebraMapIdentity) le_rfl, rfl⟩
end PureShimuraBounds.primePadicAlgCl_2
