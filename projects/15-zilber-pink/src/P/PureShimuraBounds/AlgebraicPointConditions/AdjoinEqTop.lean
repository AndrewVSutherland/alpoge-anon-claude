import P.PureShimuraBounds.AlgebraicPointConditions.AckSuccSuccAck

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds.U
open PureShimura PureShimura.mvPolynomialInProof_2 Matrix Set PureShimuraBounds.U.polynomialInProof_3 PureShimuraBounds.K

theorem cardCarrierSubMembership (lv : F.CanonicalHeightsImpl) (D : Dt) {i : ℕ} (l : 3 ^ (D.n * D.n) ≤ i) : Index D.L D.y₀ (congruenceSubgroup D.L D.y₀ 3) i := by
  classical
  refine ⟨fun γ g => subgroupEquiv_2 lv (M := 3) g, Finset.univ.image fun m : Fin D.n × Fin D.n → ZMod 3 => Classical.epsilon fun t : memPts D.n =>
    ArithmeticActionCondition_2 D.L D.y₀ t ∧ (fun p : Fin D.n × Fin D.n => (t.1 p.1 p.2 : ZMod 3)) = m, Finset.card_image_le.trans (by simpa using l),
    fun γ g => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ fun p => (γ.1 p.1 p.2 : ZMod 3)), ?_⟩⟩
  suffices k : ∀ t : memPts D.n, (ArithmeticActionCondition_2 D.L D.y₀ t ∧ (fun p : Fin D.n × Fin D.n => (t.1 p.1 p.2 : ZMod 3)) =
      fun p => (γ.1 p.1 p.2 : ZMod 3)) → t⁻¹ * γ ∈ D.subMembership 3 from k _ (Classical.epsilon_spec (p := fun t : memPts D.n => ArithmeticActionCondition_2 D.L D.y₀ t ∧
        (fun p : Fin D.n × Fin D.n => (t.1 p.1 p.2 : ZMod 3)) = fun p => (γ.1 p.1 p.2 : ZMod 3)) ⟨γ, g, rfl⟩)
  rintro t ⟨a, b⟩
  refine ((lv D 3).1 _).2 ⟨subgroupEquiv_2 lv (mul_mem (inv_mem (subMembershipMembership lv a)) (subMembershipMembership lv g)), fun i j => ?_⟩
  rw [Units.val_mul, ← t.inv_mul, ← Matrix.mul_sub, Matrix.mul_apply]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 3).1 (congrFun b (k, j))) _
theorem impAck {n : ℕ} {L : LieLattice n} {J Γ} {c c' : ℕ → ℕ} (h : OptimalBound L J Γ c) (l : ∀ δ, c δ ≤ c' δ) : OptimalBound L J Γ c' :=
  fun V v => ⟨(h V v).1, fun δ u => let ⟨a, b, d⟩ := (h V v).2 δ u; ⟨a, b.trans (l δ), fun W w => (d W w).imp fun _ z =>
    ⟨z.1.imp fun _ t => ⟨fun f i => (t.1 f i).imp fun _ k => ⟨k.1.trans (l δ), k.2⟩, t.2⟩, z.2⟩⟩⟩
theorem addLeAck_5 {b t x : ℕ} (h : b ≤ t) (l : x ≤ ack 21 t) : A 1 (x + b) ≤ ack 21 (t + 2) := by
  have := lt_ack_right 21 t
  refine (ack_le_ack (show 6 ≤ 20 by omega) (le_trans ?_ ((ack_mono_left _ (show 2 ≤ 20 by omega)).trans_eq
    (ack_succ_succ 20 t).symm))).trans_eq (ack_succ_succ 20 (t + 1)).symm
  simp only [ack_two]
  change _ ≤ 2 * ack 21 t + 3
  omega
theorem powLeAck_3 {F : ℕ → ℕ} (g : submoduleCompletion F) (h : ∀ R, ContainsSpecialLinearImpl R → F R ≤ ack 18 R) {a y : ℕ} (b : ContainsSpecialLinearImpl a) (l : a + 99 ≤ y) (m : ℕ) :
    (fun d => casesZero F (d + a))^[m] y ≤ ack 21 (y + m) := by
  induction m with
  | zero => exact (lt_ack_right _ _).le
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have := lt_ack_right 21 (y + m)
    obtain ⟨z, e⟩ : ∃ z, ack 21 (y + m) = z + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
    have b' : ContainsSpecialLinearImpl (z + 1 + a) := b.trans le_add_self
    have k : ∀ j, (monoMvPolynomial g b').mvPolynomialInProof_3 j ≤ ack 19 (z + 1 + a + j) := fun j => j.rec (lt_ack_right _ _).le fun j i =>
      ((monoMvPolynomial g b').succImpl j).trans_le ((h _ ((monoMvPolynomial g b').factorialBoundIdentity j)).trans ((ack_mono_right 18 i).trans_eq (ack_succ_succ 18 _).symm))
    refine (g.mono.iterate 99 (Nat.add_le_add_right (ih.trans_eq e) a)).trans ((k 99).trans (((ack_mono_right 19 (le_trans ?_
      (ack_mono_left z (show 2 ≤ 20 by omega)))).trans_eq (ack_succ_succ 19 z).symm).trans_eq
        ((congrArg (ack 20) e.symm).trans (ack_succ_succ 20 _).symm)))
    simp only [ack_two]
    omega

theorem adjoinEqTop_6 (fx : SiegelOptimalBounds.subgroupRingAut) (lv : F.CanonicalHeightsImpl) (sp : IsDomainFiniteTypeCondition) (colLeSpan : ContainsSpecialLinearCardCondition) (coeffEqSign : SubringAddSubmonoidCondition) : U.ExplicitConstantsFormCondition := fun mulIdentity_5 traceIdentity_3 expLeNorm ixImpl mv F ok matrixIdentity_5 n L J Γ s m smImpl i => by
  have g := ok.grImpl.1.tosubmoduleCompletion
  have b : ContainsSpecialLinearImpl (s + 65536) := le_add_self
  have o : ∀ i, s ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 i := fun i => le_self_add.trans ((monoMvPolynomial g b).up (Nat.zero_le i))
  have subgroupZMod_6 : ∀ i, MatrixDerivationCondition L ((monoMvPolynomial g b).mvPolynomialInProof_3 i) := fun i => ⟨smImpl.1.trans (o i), fun a j k => (smImpl.2 a j k).trans (Int.ofNat_le.2 (o i))⟩
  obtain ⟨J', j1Impl, j2Impl⟩ := ok.y0Impl n L _ b (subgroupZMod_6 0) J m
  obtain ⟨D, rfl, e, e'⟩ : ∃ D : Dt, D.n = n ∧ D.L ≍ L ∧ D.y₀ ≍ J' := ⟨⟨n, L, J', connectedComponentIn_subset _ _ j1Impl⟩, rfl, .rfl, .rfl⟩
  subst e e'
  have sd : mvPowerSeries_3 D ((monoMvPolynomial g b).mvPolynomialInProof_3 1) := ⟨(monoMvPolynomial g b).factorialBoundIdentity 1, subgroupZMod_6 1, j2Impl⟩
  have l : subringInProof 3 ((monoMvPolynomial g b).mvPolynomialInProof_3 1) := ⟨three_pos, dvd_rfl, le_trans (by decide) sd.1⟩
  obtain ⟨S, N, notBallCountable⟩ := existsExplicitInequalitiesSubfield ok.minpolyIdentity
  have up : ∀ j, F ((monoMvPolynomial g b).mvPolynomialInProof_3 1) ≤ (monoMvPolynomial g b).mvPolynomialInProof_3 (2 + j) := fun j => ((monoMvPolynomial g b).succImpl 1).ge.trans (monoMvPolynomial g b).up
  have u0 := fun j => (ok.grImpl.1.pairIdentity _).trans (up j)
  obtain ⟨n1, n2Impl, toNNRealSubmodule, powBoundInProof_3, addLePow⟩ := N.nm D 3 _ sd l
  have : mulIdentity (monoMvPolynomial g b) ((S.C D).r 3) 2 := ⟨n1.trans (u0 0)⟩
  have : mulIdentity (monoMvPolynomial g b) D.n 0 := ⟨(subgroupZMod_6 0).1⟩
  have : mulIdentity (monoMvPolynomial g b) (A 27 ((monoMvPolynomial g b).mvPolynomialInProof_3 2)) 5 := ⟨specialisesElim g b 2 3 le_rfl⟩
  have finsuppAntidiagIffDegree := ((S.C D).base 3 three_pos dvd_rfl).1.model
  obtain ⟨α, a1, a2, a3⟩ := G.subalgebraIdentity_3 (D := D) (E := D) (fun i => i) (fun _ _ => rfl) (fun _ u => u) sd.1
  have gp := N.grImpl D D α 0 3 3 _ sd sd l l a1 (fun _ => leTransPolynomial sd.1 (mul_zero (0 : ℝ))) a2
  simp only [a3] at gp
  have dg := MixedSiegelBounds.A.MvPolynomialUnivCondition.mono ((MixedSiegelBounds.A.ncardCard_2 fx finsuppAntidiagIffDegree (δ := (monoMvPolynomial g b).mvPolynomialInProof_3 6) (aevalNeEval ((monoMvPolynomial g b).factorialBoundIdentity 2) (subgroupEquivEval _ _ _) (subgroupEquivEval _ _ _) colLeSpan coeffEqSign
    (PureShimuraBounds.K.P.eqvAddSubmonoid gp (u0 0)) finsuppAntidiagIffDegree) (subgroupEquivEval _ _ _) (subgroupEquivEval _ _ _) (V := D.X) ⟨∅, nofun, by simp⟩).2 _
      ⟨⟨((sp S D).sub _ (sp S D).top).1, subset_rfl⟩, fun _ u _ => u.2⟩) (ω' := (monoMvPolynomial g b).mvPolynomialInProof_3 15) (by rw [MixedSiegelBounds.A.kkImpl]; exact subgroupEquivEval _ _ _)
  have f1 : Monotone fun d => casesZero F (d + (monoMvPolynomial g b).mvPolynomialInProof_3 1) := fun _ _ h => g.mono.iterate 99 (Nat.add_le_add_right h _)
  have f2 : Monotone fun δ => (fun d => casesZero F (d + (monoMvPolynomial g b).mvPolynomialInProof_3 1))^[3 * (monoMvPolynomial g b).mvPolynomialInProof_3 15 + 9] (δ + (monoMvPolynomial g b).mvPolynomialInProof_3 15) :=
    fun _ _ h => f1.iterate _ (Nat.add_le_add_right h _)
  obtain ⟨a, x1, r, θ, ζ, -, x2Impl, powBoundInProof_2⟩ := matrixIdentity_5 D _ 3 _ sd (notBallCountable D) l
  obtain ⟨y1Impl, T, y2, hRLeY⟩ := ((mv _ _ J m _ j1Impl).1 Γ s id).1 i
  refine ((mv _ _ J m _ j1Impl).1 Γ s _).2 (impAck (ixImpl _ _ _ D.mem _ Γ _ _ ((monoMvPolynomial g b).factorialBoundIdentity 15) (cardCarrierSubMembership lv D (subgroupEquivEval _ _ _)) ⟨y1Impl, T, y2.trans (o 15), hRLeY⟩
    (fun _ _ h => ack_mono_right 6 (Nat.add_le_add_right (f2 h) _)) (expLeNorm D _ _ _ r θ ζ a ((monoMvPolynomial g b).factorialBoundIdentity 15)
      ⟨n1.trans (u0 13), n2Impl.imp fun _ k => ⟨k.1.trans (u0 13), k.2⟩, toNNRealSubmodule, impOfNatLe_2 powBoundInProof_3 (u0 13), addLePow⟩ (x1.trans (up 13)) f2 (G.modelInProof_19 x2Impl (up 13)) powBoundInProof_2
      (traceIdentity_3 D _ _ _ ((monoMvPolynomial g b).factorialBoundIdentity 15) (subgroupEquivEval _ _ _) dg f1 (fun x => (powBoundInProof_5 g (by omega) x).trans (g.mono.iterate 99 le_self_add))
        (mulIdentity_5 F ok D _ _ sd (notBallCountable D))))) fun δ => ?_)
  have b' : ContainsSpecialLinearImpl (δ + s + 65536) := le_add_self
  have : mulIdentity (monoMvPolynomial g b') ((monoMvPolynomial g b).mvPolynomialInProof_3 15) 15 := ⟨g.mono.iterate 15 (Nat.add_le_add_right le_add_self _)⟩
  have : mulIdentity (monoMvPolynomial g b') δ 0 := ⟨le_self_add.trans le_self_add⟩
  have : mulIdentity (monoMvPolynomial g b') (A 1 (δ + (monoMvPolynomial g b).mvPolynomialInProof_3 15)) 17 := ⟨specialisesElim g b' 16 1 (subgroupEquivEval _ _ _)⟩
  refine (addLeAck_5 (by omega) (addLeAck_5 (by omega) (powLeAck_3 g ok.grImpl.2 ((monoMvPolynomial g b).factorialBoundIdentity 1) ((subgroupEquivEval (monoMvPolynomial g b) _ 15).trans le_add_self) _))).trans
    ((ack_mono_right 21 (((subgroupEquivEval (monoMvPolynomial g b') _ 99).trans (G.mvPolynomialBound_9 g ok.grImpl.2 _ b')).trans ?_)).trans_eq (ack_succ_succ 21 _).symm)
  exact ((ack_mono_right 20 (le_trans (by omega) (add_add_one_le_ack 21 (δ + s)))).trans_eq (ack_succ_succ 20 _).symm).trans
    (ack_succ_right_le_ack_succ_left 21 _)

end PureShimuraBounds.U
