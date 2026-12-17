import P.PureShimuraBounds.CongruenceSpans.WithReducibleMaxLtIff
import P.SiegelModularVarieties.AnalyticZeroLoci.SubmoduleCompletionCondition
import P.PureShimuraBounds.CongruenceSpans.Tower

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.MBImpl
open PureShimura.AdelicGaloisAction hiding k
open Matrix PureShimura.L PureShimura.AdelicGaloisAction.ShimuraDatumOperations PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate PureShimura.distLeAdd.T
open PureShimura.matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero ActValidCondition valuationSubringInProof MvPolynomialIsHomogeneousCondition_4 HasDerivAtCondition)
variable {Fs : ℕ → ℕ} {IsSymmSubCondition : EvenAevalIdentityValuationData} {T : subgroupInProof} {m : T.AlgebraicNumbersMatrixIntermediate} {j l : ℕ} {f f' : T.R}

section
open MvPolynomial (aeval monomial)
def IntermediateFieldBaseSubmoduleSum (m : T.AlgebraicNumbersMatrixIntermediate) (j : ℕ) (f : T.R) : Prop := ∃ μ : m.κ →₀ ℕ, (μ.sum fun _ e => e) ≤ j ∧ f = aeval m.z (monomial μ (1 : AlgebraicNumbersImpl))
theorem singleMvPolynomial (i : m.κ) : IntermediateFieldBaseSubmoduleSum m 1 (m.z i) := ⟨.single i 1, by simp, (MvPolynomial.aeval_X _ _).symm⟩
theorem finsuppEqProd_2 : IntermediateFieldBaseSubmoduleSum m 0 1 := ⟨0, by simp, by simp⟩
theorem IntermediateFieldBaseSubmoduleSum.mul : IntermediateFieldBaseSubmoduleSum m j f → IntermediateFieldBaseSubmoduleSum m l f' → IntermediateFieldBaseSubmoduleSum m (j + l) (f * f') := fun ⟨μ, a, b⟩ ⟨ν, c, d⟩ =>
  ⟨μ + ν, (Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl).trans_le (add_le_add a c), by
    rw [b, d, ← map_mul, MvPolynomial.monomial_mul, one_mul]⟩
theorem IntermediateFieldBaseSubmoduleSum.pow (h : IntermediateFieldBaseSubmoduleSum m j f) (n : ℕ) : IntermediateFieldBaseSubmoduleSum m (j * n) (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact finsuppEqProd_2
  | succ n i => rw [pow_succ]; exact i.mul h
theorem cardAckMembership {a r : ℕ} (e : m.κ ≃ (Fin (a + 1) → Fin r)) (A : Finset (Fin r)) (i : Fin r) : IntermediateFieldBaseSubmoduleSum m r (evalGtIdentity e A i) := by
  have : IntermediateFieldBaseSubmoduleSum m A.card (∏ l ∈ A, m.z (ackMembership e l i)) := by
    induction A using Finset.cons_induction with
    | empty => exact finsuppEqProd_2
    | cons a A h u => rw [Finset.prod_cons, Finset.card_cons, mul_comm]; exact u.mul (singleMvPolynomial _)
  have := this.mul ((singleMvPolynomial (ackMembership e i i)).pow (r - A.card))
  rwa [one_mul, Nat.add_sub_cancel' ((Finset.card_le_univ A).trans_eq (Fintype.card_fin r))] at this
theorem submoduleMonomial {σ K : Type} [Field K] {R : ℕ} (b : 65536 ≤ R) {c : ℤ} (u : |c| ≤ 1) {μ : σ →₀ ℕ} (l : (μ.sum fun _ e => e) ≤ R) :
    PureShimuraBounds.matrixInProof_9 R (monomial μ (c : K)) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_monomial_le _ _).trans l, fun ν => ?_⟩
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  exacts [PureShimuraBounds.M.subringStarIdentity b u, PureShimuraBounds.AckLeAckLtAckRightTheory.subringCard (PureShimuraBounds.K.P.starIdentity b)]
theorem IntermediateFieldBaseSubmoduleSum.aevalIdentity_2 (h : IntermediateFieldBaseSubmoduleSum m j f) {R : ℕ} (l : j ≤ R) (b : 65536 ≤ R) (c : ℤ) (u : |c| ≤ 1) (e : f' = c * f) : PureShimuraBounds.M.submoduleAddSubmonoid m R f' := by
  obtain ⟨μ, v, w⟩ := h
  refine ⟨_, submoduleMonomial b u (v.trans l), ?_⟩
  rw [e, w, MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, map_one, one_mul, map_intCast]
theorem IntermediateFieldBaseSubmoduleSum.sf (h : IntermediateFieldBaseSubmoduleSum m j f) {R : ℕ} (l : j ≤ R) (b : 65536 ≤ R) : PureShimuraBounds.M.SubringMonoCondition m R f := by
  refine ⟨_, Polynomial.monic_X_sub_C f, (Polynomial.natDegree_X_sub_C_le f).trans (by omega), fun i => ?_, by simp⟩
  rcases i with _ | _ | i
  · exact h.aevalIdentity_2 l b (-1) (by simp) (by simp)
  · exact finsuppEqProd_2.aevalIdentity_2 R.zero_le b 1 (by simp) (by simp)
  · exact h.aevalIdentity_2 l b 0 (by simp) (by simp [Polynomial.coeff_X])
end

theorem submoduleDetMatrix (grImpl : PureShimuraBounds.submoduleCompletion Fs) (logHeightBound : IsAlgClosedMvPolynomialCondition) (colIdentity : AlgRationalPointCondition) (detMatrix : PureShimuraBounds.M.SubgroupMvPolynomialCondition Fs IsSymmSubCondition) (dep : PureShimuraBounds.SiegelSetBounds.TotalDegreeIdealCondition Fs IsSymmSubCondition) (fin : PureShimuraBounds.Z.MvPolynomialEvalCondition_4 Fs)
    (mulIdentity_8 : PureShimuraBounds.M.SubsemiringDepMatrixCondition_3 Fs IsSymmSubCondition) (subtypeEqIdeal : PureShimuraBounds.M.FullCondition_2 Fs) (normIff : PureShimuraBounds.M.IsAlgClosedMvPolynomialCondition Fs) : PureShimuraBounds.M.PolynomialValuationCondition (PureShimuraBounds.casesZero Fs) IsSymmSubCondition := by
  intro D C submoduleInProof_30 eCImpl s0
  have ch := grImpl.subMemSubmodule s0.1
  obtain ⟨T, o, m, z⟩ := detMatrix.mapDomainEqDegree eCImpl s0 PureShimuraBounds.M.subringInProof_30
  have is := z.is
  have m0 := z.mvPolynomialIdentity_20.1
  obtain ⟨b1Impl, b2Impl, b3Impl, b4Impl, -⟩ := colIdentity T D D o 1 C m (hk1Impl D) is
  obtain ⟨a, e, v, -⟩ := is.aevalIdentity_18
  replace v : ∀ x, ∃ s : ℂ, ∀ i, T.ev x (m.z i) = s * ∏ j, C.θ 3 (mvPolynomialEqAeval o 1 x) (e i j) := v
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨q, ql, q0, hd⟩ : PureShimuraBounds.SiegelSetBounds.MvPolynomialCondition_30 submoduleInProof_30 (Fs submoduleInProof_30) C := by rw [eCImpl]; exact dep D submoduleInProof_30 _ s0 le_rfl
  obtain ⟨c, c0, hd⟩ : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ D.X, ∃ α, H.SubalgebraEndFilterRelData D q α ∧
      c * H.castSubsemiringDep D (C.θ 3) (C.𝒯 3) y ≤ H.castSubsemiringDep D (C.θ 3) (C.𝒯 3) (H.valuationStrictBound D α y) ^ 2 := by
    have p : (0 : ℝ) < Fs submoduleInProof_30 := Nat.cast_pos.2 (by omega)
    exact ⟨_, inv_pos.2 p, fun y h => (hd 2 (by omega) y h).imp fun _ k => ⟨k.1, (inv_mul_le_iff₀ p).2 k.2⟩⟩
  obtain ⟨M, n, 𝒜, nlImpl, -, f1, sq, f2⟩ := fin D (Fs submoduleInProof_30) _ z.sd le_rfl q ql q0
  choose d hk using fun i => existsExistsImpMulIdentity (f1.2.1.choose_spec.2 i).1.1
  choose g hg using fun i => b3Impl _ _ (hk i)
  choose c₁ c1 c2 using fun t : Fin (n + 1) × m.κ => normNonneg_3 m (matrixInProof_130 (g := g t.1) (m.z1Impl t.2))
  have y0Impl : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨j₀, -⟩ := Function.ne_iff.1 (B.model.ne _ y0Impl)
  obtain ⟨A₀, a0, -⟩ := B.model.aevalIdentity_3 _ y0Impl
  haveI : Nonempty (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) := ⟨0, ⟨A₀, a0⟩, j₀⟩
  have key := fun t : C.𝒯 3 × Fin (C.r 3) => logHeightBound T m (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) _ _ (fun i => T.ρ (g i.1)⁻¹ (evalGtIdentity e i.2.1 i.2.2) ^ 2)
    ((∑ t, c₁ t) ^ (C.r 3 * 2) * (C.𝒯 3).card ^ 2 / c) (Nat.mul_pos j₀.pos two_pos) (by
      simpa only [one_mul, mul_two] using totalDegreeLeC (matrixInProof_554 e t.1 t.2) (diagonalIdentity (m.z1Impl (ackMembership e t.2 t.2)) (C.r 3)))
    (fun i => diagonalIdentity (matrixInProof_130 (matrixInProof_554 _ _ _)) 2) fun x => by
      obtain ⟨β, k, l⟩ := hd _ (b2Impl x).1
      obtain ⟨i, δ, dl, rfl⟩ := f2 β k
      obtain ⟨j, n, u⟩ := existsNeIffValuationBound nnnormHom (B.model.ne _ (b2Impl x).1)
      obtain ⟨j', n', u'⟩ := existsNeIffValuationBound nnnormHom (B.model.ne _ (b2Impl (g i • x)).1)
      obtain ⟨A, k', valuationBound⟩ := (C.𝒯 3).exists_max_image (fun A => ‖∏ l ∈ A, C.θ 3 (mvPolynomialEqAeval o 1 (g i • x)) l / C.θ 3 (mvPolynomialEqAeval o 1 (g i • x)) j'‖) ⟨_, a0⟩
      rw [sumIdentity_340 _ ⟨1, one_ne_zero, (one_smul _ _).symm⟩ n u] at l
      replace l := l.trans_eq (congrArg (· ^ 2) (sumIdentity_340 _ ((B.sep _ (b2Impl (g i • x)).1 _ (k.1.2.2.2 _ (b2Impl x).1)).2
        ⟨δ, dl, (mulIdentity_6 _ _ _).trans (by rw [b4Impl _ _ x (hg i)]; exact arithmeticActionMulIdentity _ _)⟩) n' u'))
      have l1 := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun _ _ => norm_nonneg _) t.1.2) c0.le).trans (l.trans
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.sum_le_card_nsmul _ _ _ valuationBound) 2))
      have l2Impl := (c2 (i, ackMembership e j j) (g i • x) _ (mulLeDim (v _) n' nnnormHom u').1).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun t _ => c1 t) (Finset.mem_univ _)) (norm_nonneg _))
      have expLeNorm : ‖T.ev x (evalGtIdentity e t.1 t.2)‖ ≤ ‖T.ev x (m.z (ackMembership e j j))‖ ^ C.r 3 * ‖∏ k ∈ t.1.1, C.θ 3 (mvPolynomialEqAeval o 1 x) k / C.θ 3 (mvPolynomialEqAeval o 1 x) j‖ := by
        exact_mod_cast (mulLeDim (v x) n nnnormHom u).2 t.1 t.2
      have logLeMul : ‖_‖ ≤ ‖T.ev x (m.z (ackMembership e j j))‖ := (mulLeDim (v x) n nnnormHom u).1 (ackMembership e t.2 t.2)
      have s0 := Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) => c1 t
      refine .trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ (i, ⟨A, k'⟩, j')) (by positivity))
      rw [T.algebraicNumbersIdentity] at l2Impl
      rw [← le_div_iff₀' c0, nsmul_eq_mul] at l1
      rw [map_mul, map_pow, map_pow, smulInvSmulMulIdentityEq, inv_inv, finsuppIdentity_13 (v _) n', div_self n', one_pow, mul_one, norm_mul, norm_pow, norm_pow, norm_mul,
        norm_pow]
      refine (mul_le_mul (expLeNorm.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) l2Impl _) l1 (norm_nonneg _) (by positivity)))
        (pow_le_pow_left₀ (norm_nonneg _) (logLeMul.trans l2Impl) _) (by positivity) (by positivity)).trans_eq ?_
      ring
  have valuationLtIsAlgebraic := fun i => (subtypeEqIdeal T m (Fs (Fs (Fs submoduleInProof_30))) m0.up).1 m (g i) m0.up
    ((mulIdentity_8 (Fs (Fs submoduleInProof_30)) T D D o 1 3 m z.withLpEqStar.up).1 D 1 3 m (g i) _ z.withLpEqStar.up (sq i) (hg i).symm)
  have tendstoGtAtTop := f1.1
  have r1 : C.r 3 ≤ Fs submoduleInProof_30 := le_trans (by
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact Nat.le_self_pow a.succ_ne_zero _) m0.2.1
  have r2 := ((Finset.card_le_univ (C.𝒯 3)).trans_eq (by rw [Fintype.card_finset, Fintype.card_fin])).trans
    (grImpl.pow (Fs submoduleInProof_30) (a := 2) (c := C.r 3))
  have addBound := grImpl.mul (Fs submoduleInProof_30) (a := C.r 3) (c := 2)
  have zMod_4 := grImpl.mul (Fs (Fs (Fs submoduleInProof_30))) (a := n + 1) (by omega) (grImpl.mul (Fs (Fs submoduleInProof_30)) r2 (c := C.r 3))
  have hboundaryEq := grImpl.cardEqAlgebraMap (Fs (Fs (Fs submoduleInProof_30))) (a := (Fs (Fs (Fs submoduleInProof_30))))
  replace key := fun t : C.𝒯 3 × Fin (C.r 3) => normIff T m (Fs (Fs (Fs (Fs submoduleInProof_30)))) m0.up (Fin (n + 1) × C.𝒯 3 × Fin (C.r 3)) _
    (fun i => T.ρ (g i.1)⁻¹ (evalGtIdentity e i.2.1 i.2.2) ^ 2) (by simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] using zMod_4)
    (((cardAckMembership e t.1 t.2).mul ((singleMvPolynomial (ackMembership e t.2 t.2)).pow (C.r 3))).sf (by omega) (by omega))
    (fun i => by rw [← map_pow]; exact (valuationLtIsAlgebraic i.1).2.1 _ (((cardAckMembership e _ _).pow 2).sf (by omega) (by omega))) _ rfl (key t)
  refine ⟨(Fs (Fs (Fs submoduleInProof_30))).factorial, by omega, Nat.factorial_pos _, PureShimuraBounds.M.impOnePos (PureShimuraBounds.M.maxGt_3 (PureShimuraBounds.M.haveIOfFiniteGt key) (PureShimuraBounds.M.haveIOfFiniteGt fun i => (valuationLtIsAlgebraic i).2.2.2)) ?_⟩
  rintro p V - - ⟨k, iso⟩ h y hy _ ⟨j, n, u, A, hA, rfl⟩
  obtain ⟨x, rfl, z1Impl⟩ : ∃ x, mvPolynomialEqAeval o 1 x = y ∧ T.ev x (m.z (ackMembership e j j)) = 1 := by
    obtain ⟨x, rfl, -⟩ := b1Impl y hy
    exact ⟨(Units.mk0 _ (ackMembershipNeZero (v x) n))⁻¹ • x, depIdentityEq _ _, by simp [renameEqAeval, ackMembershipNeZero (v x) n]⟩
  obtain ⟨⟨i, A', l⟩, k⟩ := k (⟨A, hA⟩, j) x
  obtain ⟨j', n', u'⟩ := existsNeIffValuationBound V.valuation.toMonoidWithZeroHom (B.model.ne _ (b2Impl (g i • x)).1)
  refine ⟨𝒜 i, ∏ l ∈ A'.1, C.θ 3 (mvPolynomialEqAeval o 1 (g i • x)) l / C.θ 3 (mvPolynomialEqAeval o 1 (g i • x)) j', PureShimuraBounds.M.factorialInProof_2 grImpl (PureShimuraBounds.M.castLeMatrix s0) (sq i) (hk i), ?_⟩
  rw [← b4Impl _ _ x (hg i), ← (b2Impl _).2.2.2, ← (b2Impl _).2.2.2]
  refine ⟨⟨j', n', fun l => (V.valuation_le_one_iff _).1 (u' l), _, A'.2, rfl⟩, ?_, fun ⟨s, t⟩ => ⟨s, ((iso i).2 _).1 (T.mvPolynomialNeAeval _ _ _ ▸ t)⟩⟩
  have toSubmoduleInProof := (V.valuation_le_one_iff _).2 (vMembership_2 (fun i => by rw [ackMembershipIdentity_4 (v x) n, z1Impl, one_mul]; exact prod_mem fun _ _ => u _)
    (((iso i).1 (T.ρ (g i)⁻¹ (m.z (ackMembership e j' j')))).1 (by rw [fIdentity_3]; exact m.topBound bot_le (m.lamMembership V _))))
  rw [smulInvSmulMulIdentityEq, inv_inv] at toSubmoduleInProof
  rw [map_mul, map_pow, finsuppIdentity_13 (v x) n, z1Impl, div_self n, one_pow, one_pow, one_mul, mul_one, mul_one, map_pow, map_pow, smulInvSmulMulIdentityEq, inv_inv] at k
  exact k.trans (pow_le_pow_left₀ zero_le (((mulLeDim (v _) n' V.valuation.toMonoidWithZeroHom u').2 _ _).trans
    (mul_le_of_le_one_left' (pow_le_one' toSubmoduleInProof _))) 2)
end PureShimura.MBImpl
