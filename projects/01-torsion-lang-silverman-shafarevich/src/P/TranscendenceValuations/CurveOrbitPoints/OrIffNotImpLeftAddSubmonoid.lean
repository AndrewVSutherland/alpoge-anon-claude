import P.TranscendenceValuations.CurveOrbitPoints.PullIsRelPrime
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveDynamics.CurveOrbitUltraproduct
open MvPolynomial FunctionFieldHeights
variable {κ : Type} [Field κ]

theorem pullIdentity_25 (f : EncPrimrecCondition κ 2) (m n : ℕ) (A : addSubmonoidInProof κ 2) : (f.pow (m + n)).pull A = (f.pow m).pull ((f.pow n).pull A) := by
  rw [EncPrimrecCondition.addEqPullDPos, EncPrimrecCondition.pullDPosEqPull]
theorem existsAssociated {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] {q A : R} (A0Impl : A ≠ 0)
    (h : ∀ p, Prime p → p ∣ A → Associated p q) : ∃ k, Associated A (q ^ k) := by
  induction A using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl A0Impl
  | h₂ u hu => exact ⟨0, by rwa [pow_zero, associated_one_iff_isUnit]⟩
  | h₃ a p a0 hp ih =>
    obtain ⟨k, hk⟩ := ih a0 fun p' b c => h p' b (c.mul_left _)
    exact ⟨k + 1, pow_succ' q k ▸ (h p hp (dvd_mul_right _ _)).mul_mul hk⟩
theorem totalDegreePos_3 {E : addSubmonoidInProof κ 2} (h : Prime E) : 0 < E.totalDegree := Nat.pos_of_ne_zero fun z => by
  rw [totalDegree_eq_zero_iff_eq_C] at z
  exact h.not_isUnit (z ▸ (Ne.isUnit fun e => h.ne_zero (z.trans (by simp [e]))).map C)
theorem qDvdPull {f : EncPrimrecCondition κ 2} {q : addSubmonoidInProof κ 2} {l : ℕ} (h : q ∣ (f.pow l).pull q) (n : ℕ) : q ∣ (f.pow (l * n)).pull q := by
  induction n with
  | zero => rw [mul_zero, EncPrimrecCondition.ackMembershipIdentity_2, EncPrimrecCondition.ackMembershipEqA]
  | succ n ih => rw [Nat.mul_succ, pullIdentity_25]; exact ih.trans (map_dvd _ h)
variable [IsAlgClosed κ]
theorem cNePull (g : EncPrimrecCondition κ 2) {E : addSubmonoidInProof κ 2} (hE : Prime E) (submoduleZMod : SubfieldWittVectorCondition E) (h : ∀ p, Prime p → p ∣ g.pull E → Associated p E) :
    ∃ c, c ≠ 0 ∧ g.pull E = C c * E ^ g.d := by
  have F := g.pullEqTotalDegree submoduleZMod
  obtain ⟨k, u, hu⟩ := (existsAssociated F.1.1 h).imp fun _ => Associated.symm
  obtain ⟨c, c0, hc⟩ := isUnit_iff_eq_C_of_isReduced.1 u.isUnit
  rw [hc, mul_comm] at hu
  have := (hu ▸ (submoduleZMod.2.pow k).C_mul c :).totalDegree F.1.1
  rw [F.2, mul_comm] at this
  exact ⟨c, c0.ne_zero, by rw [← hu, Nat.eq_of_mul_eq_mul_left (totalDegreePos_3 hE) this]⟩

theorem orIffNotImpLeftAddSubmonoid (isRelPrimeBind : IsAlgClosedPrimeCondition_6) (one : submoduleMatrix_10 fun _ _ f => ∀ q c k, Prime q → SubfieldWittVectorCondition q → f.pull q = C c * q ^ f.d →
    ¬ Associated f.arithmeticEqMvPolynomial (q ^ k)) : SubmoduleMatrixMvPolynomialCondition := fun κ _ _ _ f d2 hj => or_iff_not_imp_left.2 fun nm => by
  classical
  obtain ⟨G, EvalEvalCondition, hG⟩ : ∃ G : addSubmonoidInProof κ 2, G ≠ 0 ∧ ∀ E, Prime E → SubElimCondition f E → E ∣ G := by
    by_contra! c
    exact nm c
  have up : ∀ E l p, Prime E → SubElimCondition f E → p ∣ (f.pow l).pull E → SubElimCondition f p := fun E l p a b c => by
    obtain ⟨q, m, h1, h2⟩ := b.2 E a dvd_rfl
    exact ⟨((f.pow l).pullEqTotalDegree b.1).1.actionInProof c, fun E' _ d => ⟨q, l + m, h1, by
      rw [pullIdentity_25]; exact (d.trans c).trans (map_dvd _ h2)⟩⟩
  have cp : ∀ l (p A E : addSubmonoidInProof κ 2), Prime p → Prime E → p ∣ (f.pow l).pull E → p ∣ (f.pow l).pull A → E ∣ A := fun l p A E a b c d =>
    by_contra fun n => a.not_isUnit ((isRelPrimeBind.1 κ 2 _).2 _ _ (b.irreducible.isRelPrime_iff_not_dvd.2 n) c d)
  have ex : ∀ A : addSubmonoidInProof κ 2, A ≠ 0 → 0 < A.totalDegree → ∃ p, Prime p ∧ p ∣ A := fun A a b =>
    (WfDvdMonoid.exists_irreducible_factor (fun u => b.ne' (isUnit_iff_totalDegree_of_isReduced.1 u).2) a).imp
      fun _ h => ⟨h.1.prime, h.2⟩
  have mapsToIdentity : ∀ E, Prime E → SubElimCondition f E → ∃ l, 0 < l ∧ E ∣ (f.pow l).pull E := fun E a b => by
    choose p p1 p2 using fun n => ex _ ((f.pow n).pullEqTotalDegree b.1).1.1 
      ((mul_pos (f.pow n).d_pos (totalDegreePos_3 a)).trans_eq ((f.pow n).pullEqTotalDegree b.1).2.symm)
    choose t t1 t2 using fun n => UniqueFactorizationMonoid.exists_mem_factors_of_dvd EvalEvalCondition (p1 n).irreducible
      (hG _ (p1 n) (up E n _ a b (p2 n)))
    obtain ⟨i, j, ijImpl, e⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := t) t1 (Multiset.finite_toSet _)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt ijImpl
    exact ⟨k + 1, k.succ_pos, cp i (p i) _ E (p1 i) a (p2 i) (by
      rw [← pullIdentity_25, ← add_assoc]; exact ((t2 i).trans ((Associated.of_eq e).trans (t2 _).symm)).dvd.trans (p2 _))⟩
  have fx : ∀ E l, Prime E → SubElimCondition f E → E ∣ (f.pow l).pull E → ∃ c, c ≠ 0 ∧ (f.pow l).pull E = C c * E ^ (f.pow l).d :=
    fun E l a b h => cNePull _ a b.1 fun p c d => by
      obtain ⟨l', analyticAtInProof, h'⟩ := mapsToIdentity p c (up E l p a b d)
      obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_lt analyticAtInProof
      refine (a.associated_of_dvd c (cp (l + l * l') p p E c a (by
        rw [pullIdentity_25]; exact d.trans (map_dvd _ (qDvdPull h l'))) ?_)).symm
      rw [show l + l * l' = (0 + l' + 1) * l by ring]
      exact qDvdPull h' l
  have jp : ∀ p, p ∣ f.arithmeticEqMvPolynomial → SubElimCondition f p := fun p h => ⟨hj.1.actionInProof h, fun E a b => hj.2 E a (b.trans h)⟩
  obtain ⟨q, hq, dq⟩ := ex _ hj.1.1 (by rw [f.isHomogeneousInProof_2.totalDegree hj.1.1]; omega)
  by_cases u : ∀ p, Prime p → SubElimCondition f p → Associated p q
  · obtain ⟨c, -, hc⟩ := cNePull f hq (jp q dq).1 fun p a b => u p a (up q 1 p hq (jp q dq) (by rwa [f.fIdentity_7]))
    obtain ⟨k, hk⟩ := existsAssociated hj.1.1 fun p a b => u p a (jp p b)
    exact absurd hk (one κ f d2 q c k hq (jp q dq).1 hc)
  obtain ⟨p, hp, pp, sumLeMul⟩ : ∃ p, Prime p ∧ SubElimCondition f p ∧ ¬ Associated p q := by
    by_contra! c
    exact u c
  obtain ⟨l, analyticAtInProof, h⟩ := mapsToIdentity p hp pp
  obtain ⟨l', hValueNeZero_32, h'⟩ := mapsToIdentity q hq (jp q dq)
  obtain ⟨c, c0, hc⟩ := fx p _ hp pp (qDvdPull h l')
  obtain ⟨c', hValueNonneg_32, hc'⟩ := fx q (l * l') hq (jp q dq) (by rw [mul_comm l]; exact qDvdPull h' l)
  have D0Impl := (f.pow (l * l')).d_pos
  refine ⟨l * l', p.totalDegree * q.totalDegree, ![p ^ q.totalDegree, q ^ p.totalDegree], ⟨fun i => C (![c ^ q.totalDegree,
    c' ^ p.totalDegree] i) * X i ^ (f.pow (l * l')).d, _, D0Impl, fun i => (isHomogeneous_X_pow i _).C_mul _, fun y hy => funext fun i => ?_⟩,
    mul_pos analyticAtInProof hValueNeZero_32, (d2.trans (Nat.le_self_pow (mul_pos analyticAtInProof hValueNeZero_32).ne' _)).trans_eq (f.powIdentity_24 _).symm, Fin.forall_fin_two.2 (by
      simp only [Matrix.cons_val]
      exact ⟨pp.1.2.pow _, by rw [mul_comm]; exact (jp q dq).1.2.pow _⟩), (LinearIndependent.pair_iff' (pow_ne_zero _ hp.ne_zero)).2 fun a e => sumLeMul
        (hp.associated_of_dvd hq (hp.dvd_of_dvd_pow (n := p.totalDegree) ?_)), Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · have := hy i
    rw [map_mul, map_pow, eval_C, eval_X] at this
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 this).resolve_left (by fin_cases i <;> simp [c0, hValueNonneg_32]))
  · rw [← e, smul_eq_C_mul]
    exact (dvd_pow_self p (totalDegreePos_3 hq).ne').mul_left _
  all_goals
    simp only [Matrix.cons_val, map_pow, map_mul, hc, hc', bind₁_C_right, bind₁_X_right]
    rw [mul_pow, pow_right_comm]

end ProjectiveDynamics.CurveOrbitUltraproduct
