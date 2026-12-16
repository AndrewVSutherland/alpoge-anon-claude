import P.PureShimuraBounds.AlgebraicPointConditions.ExplicitConstantsFormCondition
import P.PureShimuraBounds.AlgebraicPointConditions.AbcStatementUniform
import P.PureShimuraBounds.EffectiveWitnesses.AckAckSuccSucc

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.F.T2Impl
open PureShimura PureShimura.Dt
variable {a b k t x κ : ℕ}

theorem xBound (k x : ℕ) : x ≤ iteratedTower k x := k.rec le_rfl fun _ h => h.trans Nat.lt_two_pow_self.le
theorem addIdentity_15 (j k x : ℕ) : iteratedTower (j + k) x = iteratedTower k (iteratedTower j x) := k.rec rfl fun _ h => congrArg (2 ^ ·) h
theorem recPowLePowRightLe (k : ℕ) (l : a ≤ b) : iteratedTower k a ≤ iteratedTower k b := k.rec l fun _ => Nat.pow_le_pow_right two_pos
theorem ackBound_9 (l : k ≤ t) (h : a ≤ b) : iteratedTower k a ≤ iteratedTower t b := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le l
  exact (recPowLePowRightLe k h).trans ((xBound j _).trans_eq (addIdentity_15 ..).symm)
theorem powBoundInProof_29 (h : 4 ≤ t) (l : k ≤ t) : t ^ k ≤ iteratedTower 2 t := by
  refine (Nat.pow_le_pow_left Nat.lt_two_pow_self.le k).trans ((pow_mul ..).ge.trans
    (Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ l).trans ?_)))
  clear l
  change _ ≤ 2 ^ t
  induction t, h using Nat.le_induction with
  | base => decide
  | succ t u v => rw [pow_succ]; nlinarith
theorem ackBound (n δ e : ℕ) (h : 16 ≤ b) (l : 8 * b ≤ κ) (l' : a < κ) :
    (a + 1) * (iteratedTower 3 b * (pderivDivisibility n b (a * δ + 1) (16 * b * e) + 1)) ^ 8 ≤ towerBound n κ δ e := by
  unfold pderivDivisibility towerBound
  have u : a * δ + 1 + 16 * b * e + b ≤ (δ + e + κ) ^ 3 := by
    have := Nat.mul_le_mul_right δ l'.le
    have := Nat.mul_le_mul_right e l
    have : 2 * (δ + e + κ) ^ 2 ≤ (δ + e + κ) ^ 3 := by rw [pow_succ' _ 2]; exact Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have k : κ ≤ δ + e + κ := le_add_self
  generalize δ + e + κ = x at *
  have v := (ackBound_9 (le_refl (n ^ 2 + 60)) (u.trans (powBoundInProof_29 (by omega) (by omega)))).trans_eq (addIdentity_15 ..).symm
  have w : iteratedTower 3 b ≤ iteratedTower (2 + (n ^ 2 + 60)) x := ackBound_9 (by omega) (by omega)
  have z := xBound (2 + (n ^ 2 + 60)) x
  refine le_trans ?_ (((powBoundInProof_29 (k := 25) (by omega) (by omega)).trans_eq (addIdentity_15 (2 + (n ^ 2 + 60)) 2 x).symm).trans (ackBound_9 (by omega) le_rfl))
  generalize iteratedTower (2 + (n ^ 2 + 60)) x = y at *
  exact (Nat.mul_le_mul (by omega : _ ≤ y) (Nat.pow_le_pow_left (Nat.mul_le_mul w ((Nat.succ_le_succ v).trans
    (by nlinarith : y + 1 ≤ y * y))) 8)).trans_eq (by ring)
variable {n r M : ℕ} {L : LieLattice n} {J : Fin n → ℝ} {θ : Fin r → FrameMatrix L J → ℂ} {ζ : ℂ}
theorem modelInProof_11 (h : ModelInProof L J θ M a ζ) (l : a ≤ b) : ModelInProof L J θ M b ζ :=
  have s : ∀ {σ} {P : MvPolynomial σ ℤ}, TotalDegreeCondition a P → TotalDegreeCondition b P := fun u => ⟨u.1.trans l, fun m => (u.2 m).trans (Nat.cast_le.2 l)⟩
  ⟨h.card.trans l, h.form.imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩, h.ne, h.sep, h.alg.imp fun _ u => ⟨u.1, s u.2.1, u.2.2⟩,
    h.eqn.imp fun _ u => u.imp fun _ u => ⟨fun P m => s (u.1 P m), u.2⟩⟩
theorem impCastMul_2 {C} (h : NumberFieldFinrankCondition_5 L J θ M ζ C a) (p : 0 < a) (l : a ≤ b) : NumberFieldFinrankCondition_5 L J θ M ζ C b := fun Γ u v V w =>
  ⟨(h Γ u v V w).1, fun δ d e K e0 k z c => let ⟨a1, a2, a3⟩ := (h Γ u v V w).2 δ d e K e0 k z c
    ⟨a1, a2, fun W o => ⟨(a3 W o).1, (a3 W o).2.imp fun _ s => ⟨s.1, s.2.imp fun _ q => ⟨fun x m i => (q.1 x m i).trans (by
      rw [← Nat.cast_mul]
      rcases (C δ 1 * d).eq_zero_or_pos with y | y
      · rw [y, Nat.cast_zero, zero_pow p.ne']; positivity
      · exact pow_le_pow_right₀ (Nat.one_le_cast.2 y) l), q.2⟩⟩⟩⟩⟩
theorem fin (sp : IntermediateFieldAdjoinCondition_6) (fr : SequenceOfBlowupsSubmoduleCondition) {S : EvenAevalIdentityValuationData} {D : Dt} {θ : Fin r → FrameMatrix D.L D.y₀ → ℂ} (M0 : 0 < M) (M3Impl : 3 ∣ M)
    (z : (S.C D).ζ M ∈ IntermediateField.adjoin ℚ {ζ}) (finsuppAntidiagIffDegree : ModelInProof D.L D.y₀ θ M t ζ) (w : subgroupInProof D ((S.C D).θ M) θ ζ a)
    (d : CardSubMembershipCondition D M ((S.C D).θ M) b (pderivDivisibility D.n b)) (c : SubMembershipUnivCondition D M ((S.C D).θ M) b) (h : 16 ≤ b) (q : (S.C D).r M ≤ b) (l : 8 * b ≤ κ)
    (l' : a < κ) : NumberFieldFinrankCondition_5 D.L D.y₀ θ M ζ (towerBound D.n κ) κ := by
  refine impCastMul_2 (singleMembershipCastMul w (fr D M _ _ _ M0 M3Impl ((S.C D).base M M0 M3Impl).1 ζ b _ ?_ (sp S D M M0 M3Impl ζ z) d c h
    ((Fintype.card_fin _).trans_le q)) fun δ e => ackBound _ δ e h l l') (by omega) l
  obtain ⟨P, p0, -, p⟩ := finsuppAntidiagIffDegree.alg
  by_contra k
  exact p0 (algebraicIndependent_iff.1 (algebraicIndependent_unique_type_iff.2
    fun a => k ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 a)) P p)

theorem minpolyIdentityMulIdentity : ExplicitConstantsFormCondition_4 := fun sp fr ofRealIdentity minpolyIdentity ⟨S, h⟩ mulIdentity_9 n L J M _ m _ M0 M3Impl _ => by
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : Dt, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J := ⟨⟨n, L, J, m⟩, rfl, .rfl, .rfl⟩
  subst e e'
  obtain ⟨B, z⟩ := (S.C D).base M M0 M3Impl
  have s₀ := sp S D M M0 M3Impl _ (IntermediateField.mem_adjoin_simple_self ℚ _)
  obtain ⟨R, r, a, θ, ζ, z', finsuppAntidiagIffDegree, t⟩ := minpolyIdentity D M _ _ _ M0 M3Impl B (s₀.sub _ s₀.top).2 _ z
  obtain ⟨b₀, c⟩ := ofRealIdentity S h D M M0 M3Impl
  obtain ⟨b₁, d⟩ := mulIdentity_9 D (S.C D) M M0 M3Impl
  obtain ⟨b, hb⟩ : ∃ b, 16 + b₀ + b₁ + R + a + (S.C D).r M ≤ b := ⟨_, le_rfl⟩
  exact ⟨8 * b, r, θ, ζ, modelInProof_11 finsuppAntidiagIffDegree (by omega), fin sp fr M0 M3Impl z' finsuppAntidiagIffDegree t (d b (by omega)) (c b (by omega)) (by omega) (by omega)
    le_rfl (by omega)⟩

theorem mvPolynomialIff {F : ℕ → ℕ} (g : submoduleCompletion F) (h : ∀ R, ContainsSpecialLinearImpl R → F R ≤ ack 18 R) (s : ℕ) : 8 * F (F (s + 65536)) ≤ ackermannBound s := by
  have b : ContainsSpecialLinearImpl (s + 65536) := le_add_self
  have b1Impl : ContainsSpecialLinearImpl (F (s + 65536)) := b.trans (PureShimuraBounds.J.idLeG g _)
  have u : s + 65536 ≤ ack 20 (s + 5) := by
    have := PureShimuraBounds.J.powLeAck_2 (m := 19) (i := 3) (by decide) (by decide) (s + 4)
    have := lt_ack_right (19 + 1) (s + 4)
    rw [ack_succ_succ]
    refine le_trans ?_ (ack_mono_left _ (show 2 ≤ 19 by decide))
    simp only [ack_two]
    omega
  have k : ∀ {x y}, x ≤ ack 20 y → ack 18 x ≤ ack 20 (y + 1) := fun l =>
    (ack_le_ack (by decide) l).trans_eq (ack_succ_succ 19 _).symm
  exact (ValInvImpTheory.evalGtIdentity (j := 0) (b1Impl.trans (PureShimuraBounds.J.idLeG g _)) (le_trans (by decide) (b1Impl.trans (PureShimuraBounds.J.idLeG g _))) le_rfl).trans
    ((ack_mono_left _ (show 6 ≤ 18 by decide)).trans ((k ((h _ b1Impl).trans (k ((h _ b).trans (k u))))).trans (PureShimuraBounds.J.polynomialEqMatrix 20 (by omega))))
theorem adjoinEqTop_6 : ExplicitConstantsFormCondition := fun sp fr mv F ok matrixIdentity_5 => by
  suffices h : ForAllData fun {n} L J M s => ∃ (r : ℕ) (θ : Fin r → FrameMatrix L J → ℂ), ∃ ζ, ModelInProof L J θ M (ackermannBound s) ζ ∧
      NumberFieldFinrankCondition_5 L J θ M ζ (towerBound n (ackermannBound (ackermannBound s))) (ackermannBound (ackermannBound s)) from
    ⟨h, fun n L J M s a b c d e => let ⟨r, θ, ζ, u, _⟩ := h n L J M s a b c d e; ⟨r, θ, ζ, u⟩⟩
  intro n L J M s m smImpl M0 M3Impl l
  have g := ok.grImpl.1.tosubmoduleCompletion
  have b : ContainsSpecialLinearImpl (s + 65536) := le_add_self
  have r := PureShimuraBounds.J.idLeG g
  have subgroupZMod_6 : ∀ {x}, s ≤ x → MatrixDerivationCondition L x := fun o => ⟨smImpl.1.trans o, fun a j k => (smImpl.2 a j k).trans (Int.ofNat_le.2 o)⟩
  obtain ⟨J', j1Impl, j2Impl⟩ := ok.y0Impl n L _ b (subgroupZMod_6 le_self_add) J m
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : Dt, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ j1Impl⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : mvPowerSeries_3 D (F (s + 65536)) := ⟨b.trans (r _), subgroupZMod_6 (le_self_add.trans (r _)), j2Impl⟩
  have l : subringInProof M (F (s + 65536)) := ⟨M0, M3Impl, l.trans (le_self_add.trans (r _))⟩
  obtain ⟨S, N, notBallCountable⟩ := existsExplicitInequalitiesSubfield ok.minpolyIdentity
  obtain ⟨a, a1, q, θ, ζ, z, finsuppAntidiagIffDegree, t⟩ := matrixIdentity_5 D _ M _ sd (notBallCountable D) l
  have k := mvPolynomialIff g ok.grImpl.2 s
  have k' := sBound_7 (ackermannBound s)
  have b' : 65536 ≤ F (F (s + 65536)) := sd.1.trans (r _)
  obtain ⟨θ', u⟩ := (mv _ _ J m _ j1Impl).2 M (ackermannBound s) q θ ζ _ _ (modelInProof_11 finsuppAntidiagIffDegree (by omega)) (fin sp fr M0 M3Impl z finsuppAntidiagIffDegree t (ok.existsMvPolynomialIdeal D _ M _ sd (notBallCountable D) l)
    (ok.ofRealIdentity D _ M _ sd (notBallCountable D) l) (by omega) ((N.nm D M _ sd l).r.trans (ok.grImpl.1.pairIdentity _)) (k.trans k') (by omega))
  exact ⟨q, θ', ζ, u⟩

end PureShimuraBounds.F.T2Impl
