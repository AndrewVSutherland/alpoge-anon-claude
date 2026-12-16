import P.PureShimuraVarieties.PolydiscPointCounting.EventuallyAllEventuallyGeAtTop
import P.PureShimuraVarieties.PolydiscPointCounting.Monotone
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.FintypeLinearCombinationInjectiveHasDerivAt

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds.AppendBijTheory.PiNormLeIffOfNonnegAppendRightTheory
open Matrix PureShimura PureShimura.Dt MvPolynomial PureShimuraBounds.K
variable {D : Dt} {R a b k r r' M M' : ℕ} {F : ℕ → ℕ}

theorem matrixInProof_743 {c : GaloisActionOnPoints.HasDerivAtCondition D} (h : PolydiscPointCounting.matrixInProof_61 D c a) (l : a ≤ b) : PolydiscPointCounting.matrixInProof_61 D c b :=
  have l' : (a : ℝ) ≤ b := Nat.cast_le.2 l
  ⟨⟨h.sz.1.trans l', fun i p => (h.sz.2 i p).imp (·.trans l') (·.trans l')⟩, fun y u => ⟨(h.fromBlocksIdentity y u).1.trans l', fun v w => (h.fromBlocksIdentity y u).2 v
    (Metric.closedBall_subset_closedBall (inv_anti₀ (SiegelSetBounds.valuePos_23 (b := a) (y := y)) (SiegelSetBounds.normBoundPowOneLe l)) w)⟩,
    let ⟨e, Ψ, p, q, s, t, u⟩ := h.mid; ⟨e, Ψ, p, q, s, t, fun i j => (u i j).imp (·.trans l') (·.trans l')⟩⟩
theorem wt {η : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} (h : GaloisActionOnPoints.BsImpl M k η) : mvPolynomialInProof_2.submoduleInProof_3 D M η k := ⟨h.2.1, fun j f => ⟨h.2.2.2.2 j f, fun ⟨_, p, q⟩ =>
  AlgebraicCoordinates.K.subringInProof_61 (AlgebraicCoordinates.K.subringGtEval (wt := 1) (fun o => (mul_one k).symm ▸ h.2.2.1 o) p) q⟩⟩
theorem matrixEqOne_31 (D : Dt) : submoduleInProof_31 D D 1 0 := ⟨fun x => by simp, ⟨by ext i j; simp [ad, Matrix.mul_apply],
  le_bot_iff.1 (Submodule.span_le.2 (by
    rintro _ ⟨x, -, y, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 ((show D.subDep 0 ≤ ⊥ from sInf_le ⟨fun x _ z u => by
      rw [(Submodule.mem_bot ℚ).1 u, Matrix.mulVec_zero]; exact zero_mem _, zero_mem _⟩) h), Matrix.mulVec_zero]
    exact zero_mem _))⟩, fun y u => by rwa [matrixInProof_4, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec, add_zero]⟩
theorem transLeMatrix {S : EvenAevalIdentityValuationData} (nm : ExplicitInequalitiesImpl F S) (h : mvPowerSeries_3 D R) (l : subringInProof M R) (l' : subringInProof M' R) : ElimCardValuationSubringCondition (F R) (MatrixCardCondition D.X ((S.C D).θ M) ((S.C D).θ M')) := by
  have R1Impl : 1 ≤ R := l.1.trans_le l.2.2
  have d := nm.grImpl D D 1 0 M M' R h h l l' (fun i j => by
    rw [Matrix.one_apply]
    split_ifs
    exacts [by simpa using AckLeAckLtAckRightTheory.subringInProof_14 (K := ℚ) (c := 1) (by simpa using R1Impl) R1Impl, AckLeAckLtAckRightTheory.subringCard R1Impl]) (fun _ => AckLeAckLtAckRightTheory.subringCard R1Impl) (matrixEqOne_31 D)
  simpa only [matrixInProof_4, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec, add_zero] using d
theorem appendIdentity_3 (B : ContainsSpecialLinearImpl R) {T : (Fin r → ℂ) × (Fin r' → ℂ) → Prop} (h : ElimCardValuationSubringCondition a T) (l : a ≤ R) (u : r ≤ R) (u' : r' ≤ R) :
    ElimCardValuationSubringCondition (A 9 R) (· ∈ {p : Fin (r + r') → ℂ | ∃ x x', T (x, x') ∧ p = Fin.append x x'}) := by
  have : mulIdentity (sAImpl B) a 0 := ⟨l⟩
  have : mulIdentity (sAImpl B) r 0 := ⟨u⟩
  have : mulIdentity (sAImpl B) r' 0 := ⟨u'⟩
  have d := (logDet.subringLinearMap (s := sAImpl B) h).comp (Fin (r + r') → ℂ) (fun p => (p ∘ Fin.castAdd r', p ∘ Fin.natAdd r)) _
  refine ((d.up (j := 9)).continuousAtGt fun _ p => ⟨?_, fun t => ⟨_, _, t, Fin.append_castAdd_natAdd.symm⟩⟩).h
  rintro ⟨x, x', t, rfl⟩
  exact (congrArg T (Prod.ext (_root_.funext (Fin.append_left x x')) (_root_.funext (Fin.append_right x x')))).mpr t

theorem matrixIdentityEval (F : ℕ → ℕ) (S : EvenAevalIdentityValuationData) : SpanCondition_5 F S := fun zp tendstoGtCoeff g nm wr ge fractionRingAlgebraMap nu matrixIdentity_5 evalInProof lo D M R h valueEqZero_22 => by
  obtain ⟨-, c, hB, matrixValuationSubring⟩ := ge D R _ h le_rfl
  have expLeNorm : ∀ x, ContainsSpecialLinearImpl x → subringInProof 3 x := fun x u => ⟨by decide, dvd_rfl, le_trans (by decide) u⟩
  have toNNRealSubmodule := nm.nm D 3 R h (expLeNorm R h.1)
  have powBoundInProof_57 := nm.nm D M R h valueEqZero_22
  obtain ⟨k, k1Impl, bs⟩ := toNNRealSubmodule.bs
  have r1 := J.idLeG g R
  have r2 := J.idLeG g (F R)
  have h1 := SiegelSetBounds.castLeMatrix h r1
  have B := (SiegelSetBounds.castLeMatrix h1 r2).1
  obtain ⟨t, Q, -, hQ⟩ := wr D 3 _ h1 (expLeNorm _ h1.1) c.toMatrixIsOpenConvexIsConnectedData k k1Impl bs
  have psImpl : ∀ J, ∀ x, F (F R) ≤ x → matrixInProof_9 x (Q J) := fun J x u => ⟨((hQ J).1.totalDegree_le.trans ((ValInvImpTheory.ad h1.1 (ValInvImpTheory.evalGtIdentity h1.1 (ValInvImpTheory.powIdentity_2 k1Impl) (ValInvImpTheory.ad h1.1
    (ValInvImpTheory.powIdentity_2 ((expBound_3 c.toMatrixIsOpenConvexIsConnectedData).trans h1.2.1.1)) (ValInvImpTheory.coeffEqSupport h1.1 (by decide)))) (ValInvImpTheory.coeffEqSupport h1.1 (by decide))).trans (g.le _))).trans u,
    fun m => AckLeAckLtAckRightTheory.subringMono ((hQ J).2.1 m) u⟩
  have t1 := tendstoGtCoeff D _ c.toMatrixIsOpenConvexIsConnectedData _ _ k t Q h1.1 r2 (toNNRealSubmodule.r.trans r2) (k1Impl.trans r2) matrixValuationSubring.sz.1 hB toNNRealSubmodule.sc (evalInProof D _ _ h1 le_rfl) (lo D _ _ h1 le_rfl)
    fun J => ⟨psImpl J _ le_rfl, (hQ J).2.2 _ AutomorphicForms.P.mvPolynomialEqSum⟩
  obtain ⟨ζ, N, z, inlInr_2, submoduleMatrix, isAlgebraicIff, pt⟩ := zp _ (ValInvImpTheory.factorialBound (j := 9) B)
  have pa := pt _ _ (appendIdentity_3 B (transLeMatrix nm h (expLeNorm R h.1) valueEqZero_22) r2 (toNNRealSubmodule.r.trans r2) (powBoundInProof_57.r.trans r2))
  rw [ValInvImpTheory.addIdentity_4] at z submoduleMatrix isAlgebraicIff pa
  have L : A 12 (F (F R)) ≤ casesZero F R := SiegelSetBounds.powBoundInProof_22 g R (i := 2) (k := 99)
  have addBound : F R ≤ A 12 (F (F R)) := ValInvImpTheory.powIdentity_2 r2
  have constantCoeffEqAdd := SiegelSetBounds.castLeMatrix h1 addBound
  have n0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 inlInr_2.ne'
  refine ⟨c, ζ, AckLeAckLtAckRightTheory.subringMono z ((ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide)).trans L), _, L, ⟨constantCoeffEqAdd.1, constantCoeffEqAdd.2.1, ⟨valueEqZero_22.1, valueEqZero_22.2.1, valueEqZero_22.2.2.trans (r1.trans addBound)⟩, toNNRealSubmodule.r.trans addBound,
    powBoundInProof_57.r.trans addBound, matrixInProof_743 matrixValuationSubring addBound⟩, ⟨k, k1Impl.trans addBound, wt bs, t / N, fun J => (N : ℂ) • Q J, t1.trans ?_, fun J =>
      ⟨(homogeneousSubmodule _ ℂ _).smul_mem _ (hQ J).1, powLePowRightCastNonneg (isAlgebraicIff _ _ (psImpl J _ (ValInvImpTheory.powIdentity_2 le_rfl))) (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide)), fun y u => ?_⟩⟩,
    ⟨nu D R _ h addBound, matrixIdentity_5 D R _ h addBound⟩, fun γ u => ?_, pa⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (ValInvImpTheory.evalGtIdentity B (ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (j := 6) (by decide)) submoduleMatrix)) (norm_nonneg _))
    rw [norm_div, Complex.norm_natCast, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 inlInr_2.ne')]
  · rw [(hQ J).2.2 y u, smul_eval, ← mul_assoc, div_mul_cancel₀ _ n0]
  · obtain ⟨x, p, -, q⟩ := ((fractionRingAlgebraMap D R h).2.2 M valueEqZero_22.1 valueEqZero_22.2.2).2 γ ((show D.subMembership 3 ≤ D.subMembership 1 from
      Subgroup.closure_mono fun _ v => And.intro v.1 fun _ _ => one_dvd _) u)
    exact ⟨x, SiegelSetBounds.impCastLe p addBound, q⟩

end PureShimuraBounds.AppendBijTheory.PiNormLeIffOfNonnegAppendRightTheory
