import P.PureShimuraVarieties.LieLattices.MatrixMapMatrix
import P.PureShimuraVarieties.GeneralPosition.ClosedConditionSubmoduleMatrix

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.IdealMvPolynomialCondition_12
open Matrix Module Complex PureShimura.L PureShimura.Top.U IntermediateField
open SpecialPointFrobenius (valuationSubringArithmeticAction rtImpl)
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction)
open matrixInProof_3 (DenEqvCondition)
open SiegelModularVarieties (IdealIndRenameBindData)
open AdelicGaloisAction.CountGeneralPositionCondition (addLePow_3 powBoundInProof_68)

def FinrankAbsoluteValueCondition (S : EvenAevalIdentityValuationData) : Prop := ∀ D, Top.CastAddCondition D → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ ∀ p (v : MatrixSubmoduleArithmeticAction p) x δ, c < p → ToMonoidHomUnderTheory.affineHeightIdeal v → v.σ ζ = ζ →
  D.FiniteDimensionalStarCondition x → subringPadicAlgCl D v x δ → ∀ x' u, (S.C D).SrcTgtCoreConditionToRData v.σ x x' u → ∃ α, (∃ j, DenEqvCondition D D (p ^ j) α) ∧ matrixInProof_3.algebraicIndependentEqZero α x = x' ∧
    ∀ d β, Nat.Coprime d p → DenEqvCondition D D d β → matrixInProof_3.algebraicIndependentEqZero β x' = x → ∀ (z : MatrixMvPolynomialCondition D.n ℂ) (k : ℤ) (a : ℂ), z ≠ 0 →
      ad D.L ℂ (I • comapIdentity x) *ᵥ z = (k : ℂ) • z → matrixInProof_3.idealEqFinrank (β * α) *ᵥ z = a • z → v.ν a = v.ν p ^ k
def DetMatrixCondition_4 : Prop := ∀ (D : Dt), ∀ x ∈ D.X, ∀ δ, D.Hom D δ → δ.det ≠ 0 → matrixInProof_4 δ *ᵥ x = x → (minpoly ℚ δ).Separable ∧ ∀ b ∈ rtImpl δ, ‖b‖ = 1

theorem ValuationSubringIdealCondition.mvPolynomialNeAeval_2 {Y Y' M M' T} (h : ValuationSubringIdealCondition Y M) (h' : ValuationSubringIdealCondition Y' M') (a : M ∣ T) (b : M' ∣ T) (t : 0 < T) : ValuationSubringIdealCondition (Y ∪ Y') T :=
  ⟨t, fun l O σ p v i d x m => m.elim (h.2 l O σ p v i (fun e => d (e.trans a)) x) (h'.2 l O σ p v i (fun e => d (e.trans b)) x)⟩
theorem lamInProof_9 {κ : Type} {x : κ → ℂ} (h : x ≠ 0) {σ τ : valuationSubringArithmeticAction} (e : ∀ i j, σ (x i / x j) = τ (x i / x j)) :
    IdealIndRenameBindData (fun i => σ (x i)) fun i => τ (x i) := by
  obtain ⟨j, a : x j ≠ 0⟩ := Function.ne_iff.1 h
  have b := (map_ne_zero τ).2 a
  exact ⟨τ (x j) / σ (x j), div_ne_zero b ((map_ne_zero σ).2 a), funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, ← map_div₀, e, map_div₀, div_mul_cancel₀ _ b]⟩
theorem ackBound (C C₀ c n : ℕ) (c0 : 0 < C₀) : ∃ a : ℕ, ∀ d N q E : ℕ, 0 < d → 0 < N → N ≤ C * E ^ 2 → E ≤ ((q * 2) ^ n) ^ n →
    q ≤ (⌈Real.log (C₀ * N : ℕ)⌉₊ + d + 2) ^ c → (N : ℝ) ≤ (d * Real.log (3 * N) + 2) ^ a := by
  refine ⟨C + ((C₀ + 1 + 1 + 1 + 1) * c + 1) * n * n * 2, fun d N q E d0 inlInr_2 h1 h2 h3 => ?_⟩
  obtain ⟨l1, l2Impl⟩ := oneLeLog_6 inlInr_2
  have d1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 d0
  have t := (Nat.ceil_lt_add_one (Real.log_natCast_nonneg (C₀ * N))).le
  generalize ⌈Real.log (C₀ * N : ℕ)⌉₊ = m at t h3
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 c0.ne') (Nat.cast_ne_zero.2 inlInr_2.ne')] at t
  have expLeNorm := Real.log_le_sub_one_of_pos (Nat.cast_pos.2 c0)
  have x1 : Real.log N ≤ (d * Real.log (3 * N) + 2) ^ 1 := by nlinarith
  have x2Impl : (d : ℝ) + 2 ≤ (d * Real.log (3 * N) + 2) ^ 1 := by nlinarith
  have x0 : 2 ≤ d * Real.log (3 * N) + 2 := by nlinarith
  generalize d * Real.log (3 * N) + 2 = X at *
  have y1Impl : (q : ℝ) ≤ _ := (show (q : ℝ) ≤ (m + d + 2 : ℝ) ^ c by exact_mod_cast h3).trans (powBoundInProof_68 (by positivity)
    (le_trans (by linarith) (addLePow_3 x0 (addLePow_3 x0 (cardLeM x0 C₀) x1) x2Impl)) c)
  have y2 : (E : ℝ) ≤ _ := (show (E : ℝ) ≤ ((q * 2 : ℝ) ^ n) ^ n by exact_mod_cast h2).trans (powBoundInProof_68 (by positivity)
    (powBoundInProof_68 (by positivity) ((mul_le_mul y1Impl x0 zero_le_two (by positivity)).trans_eq (pow_succ X _).symm) n) n)
  rw [pow_add]
  exact (show (N : ℝ) ≤ C * (E : ℝ) ^ 2 by exact_mod_cast h1).trans
    (mul_le_mul (cardLeM x0 C) (powBoundInProof_68 (by positivity) y2 2) (by positivity) (by positivity))
theorem sqrtBound_5 {p : ℕ} (v : MatrixSubmoduleArithmeticAction p) {k : ℤ} (h : |k| ≤ 1) {a : ℂ} (e : v.ν a = v.ν p ^ k) : v.ν (p * a) ≤ 1 := by
  have := v.ν.pos (Nat.cast_ne_zero.2 v.hp.1.ne_zero)
  rw [map_mul, e, ← zpow_one_add₀ this.ne']
  exact zpow_le_one₀ this (SpecialPointFrobenius.valuationLePow_4 v).le (by have := abs_le.1 h; omega)
theorem mulIdentity_6 {D : Dt} (α β : FlipCondition D.n ℚ) (x) : matrixInProof_3.algebraicIndependentEqZero (α * β) x = matrixInProof_3.algebraicIndependentEqZero α (matrixInProof_3.algebraicIndependentEqZero β x) :=
  (congrArg (· *ᵥ x) (mulIdentity_4 α β)).trans (mulVec_mulVec _ _ _).symm
theorem transcendentalInProof_9 {D : Dt} {α β : FlipCondition D.n ℚ} (h : α * β = 1) (x) : matrixInProof_3.algebraicIndependentEqZero α (matrixInProof_3.algebraicIndependentEqZero β x) = x :=
  (mulIdentity_6 α β x).symm.trans (h ▸ (congrArg (· *ᵥ x) matrixEqOne).trans (one_mulVec x))

theorem selBase (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (finrankPosTransLe : SiegelModularVarieties.MumfordTateBounds.AddValuationWithTopCondition) (f1 : ThetaFunctions.hcoordEach) (morSubalgebraEndGt : SiegelModularVarieties.GaloisOrbitLemmas.IntermediateFieldIsAlgClosed) (zMod_10 : SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldPrimeCondition) (ch : E.EqvSymCondition) (pl : ToMonoidHomUnderTheory.ValuationSubringComapCondition)
    (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (auImpl : DetMatrixCondition_4) (S : EvenAevalIdentityValuationData) (fr : FinrankAbsoluteValueCondition S) {D : Dt} (selImpl : Top.CastAddCondition D) : SubalgebraFinrankCondition_5 S D := by
  classical
  obtain ⟨c₀, ζ, analyticAtInProof_77, fr⟩ := fr D selImpl
  obtain ⟨B, a3⟩ := (S.C D).base 3 three_pos dvd_rfl
  obtain ⟨f, pairIdentity, infinitePlaceInProof_42, hPrimeIdentity, f3Impl⟩ : ∃ f : Polynomial ℚ, f ≠ 0 ∧ I ∈ f.rootSet ℂ ∧ ζ ∈ f.rootSet ℂ ∧ (S.C D).ζ 3 ∈ f.rootSet ℂ := by
    obtain ⟨f, a, b⟩ : IsAlgebraic ℚ I := (IsIntegral.of_pow two_pos ((congrArg _ I_sq).mpr isIntegral_one.neg)).isAlgebraic
    obtain ⟨⟨g, a', b'⟩, h, a'', b''⟩ := And.intro analyticAtInProof_77 a3
    have := mul_ne_zero (mul_ne_zero a a') a''
    exact ⟨_, this, by simp only [Polynomial.mem_rootSet_of_ne this, map_mul, b, b', b'', mul_zero, zero_mul, and_self]⟩
  obtain ⟨M₀, u0⟩ := valuationIdentity_50 (f.rootSet_finite ℂ) (fun σ _ => SpecialPointFrobenius.onePointSubfield_5 σ) fun a m => ⟨f, pairIdentity, (Polynomial.mem_rootSet.1 m).2⟩
  obtain ⟨c, two⟩ := starIdentity finrankPosTransLe f1 morSubalgebraEndGt zMod_10 ch pl ((f.rootSet ℂ).ncard + (2 * D.n + 1) ^ D.n * D.n)
  have C0 : 0 < M₀ * (6 * c₀.factorial) * ((2 * D.n).factorial * (isKillingDistinct D.L ℤ).det.natAbs) := by
    have := u0.1; have := Int.natAbs_pos.2 (matrixNeZero_6 D); positivity
  obtain ⟨a, nm⟩ := ackBound (D.n.factorial * (D.n + 1) ^ D.n * (isKillingDistinct D.L ℤ).det.natAbs) _ c D.n C0
  obtain ⟨b, g⟩ := finrankPosTransLe.2 a
  refine ⟨b, fun x k hk cm => ?_⟩
  have ex := (addBound_3 D _ x (submoduleSpanInduction (subDep_2 cm.1))).1
  have totalDegreeIffEval := Nat.find_spec ex
  have aevalEqZero := fun N' => Nat.find_min' ex (m := N')
  generalize Nat.find ex = N at totalDegreeIffEval aevalEqZero
  refine ⟨N, ⟨_, subDep_2 cm.1, (subDep_2 cm.1).2.1, totalDegreeIffEval⟩, g _ _ ?_⟩
  have mvPolynomialInProof_12 : {a | ∃ σ i, prodMemF x σ i = a} = (fun q : MatrixMvPolynomialCondition D.n ℂ × Fin D.n => q.1 q.2) ''
      (Set.range (prodMemF x) ×ˢ Set.univ) := Set.ext fun a => by simp
  have submoduleZMod_11 := (rangeLePow_2 cm).1.prod (Set.finite_univ (α := Fin D.n))
  have sumSubDistribSubEqAddNegGt : (2 * D.n).factorial * (N * (isKillingDistinct D.L ℤ).det).natAbs ∣
      M₀ * (6 * c₀.factorial) * ((2 * D.n).factorial * (isKillingDistinct D.L ℤ).det.natAbs) * N :=
    ⟨M₀ * (6 * c₀.factorial), by rw [Int.natAbs_mul, Int.natAbs_natCast]; ring⟩
  obtain ⟨_, _, two⟩ := two _ _ ((f.rootSet_finite ℂ).union (mvPolynomialInProof_12.symm ▸ submoduleZMod_11.image _ : {a | ∃ σ i, prodMemF x σ i = a}.Finite))
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left ((congrArg Set.ncard mvPolynomialInProof_12).trans_le ((Set.ncard_image_le submoduleZMod_11).trans
      (Set.ncard_prod.trans_le (Nat.mul_le_mul (rangeLePow_2 cm).2 (by simp))))) _))
    (fun σ a m => m.imp (SpecialPointFrobenius.onePointSubfield_5 σ) fun ⟨ρ, i, e⟩ => ⟨ρ.trans σ, i, congrArg σ e⟩)
    (u0.mvPolynomialNeAeval_2 (factorialIdentity_11 cm totalDegreeIffEval) (((dvd_mul_right _ _).mul_right _).mul_right N) sumSubDistribSubEqAddNegGt (mul_pos C0 totalDegreeIffEval.1))
  have submoduleMatrix_6 := subset_adjoin ℚ (f.rootSet ℂ ∪ {a | ∃ σ i, prodMemF x σ i = a})
  generalize adjoin ℚ (f.rootSet ℂ ∪ {a | ∃ σ i, prodMemF x σ i = a}) = K at *
  have cardBound_4 : ∀ i, comapIdentity x i ∈ K := fun i => (congrArg (· ∈ K) (inv_mul_cancel_left₀ I_ne_zero _)).mp
    (mul_mem (inv_mem (submoduleMatrix_6 (.inl infinitePlaceInProof_42))) (submoduleMatrix_6 (.inr ⟨.refl ℂ, i, rfl⟩)))
  have step := fun p (v : MatrixSubmoduleArithmeticAction p) (h : ¬ p ∣ _ * N ∧ SpecialPointFrobenius.One v K) =>
    have t : ¬ p ∣ 6 * c₀.factorial := fun z => h.1 (((z.mul_left M₀).mul_right _).mul_right N)
    have e := (S.C D).ex 3 v.σ three_pos dvd_rfl (h.2.aevalEqU _ (submoduleMatrix_6 (.inl f3Impl)))
    (e.1 x cm.1).imp fun x' m => And.intro (e.2 _ _ _ m.choose_spec.1 m.choose_spec.2)
      (fr p v x _ (not_le.1 fun z => t ((v.hp.1.dvd_factorial.2 z).mul_left 6)) h.2.1 (h.2.aevalEqU _ (submoduleMatrix_6 (.inl hPrimeIdentity))) cm
        (idealMemAdjoin cm totalDegreeIffEval v (fun z => t (z.mul_right _)) (fun z => h.1 (((Int.natCast_dvd.1 z).mul_left _).trans sumSubDistribSubEqAddNegGt)) K
          (submoduleMatrix_6 (.inl infinitePlaceInProof_42)) cardBound_4 h.2).choose_spec x' _ m.choose_spec.1)
  obtain ⟨p, p', v, v', pp, h, h', e, le⟩ := two k hk.2.1
  obtain ⟨_, cjImpl, α, ⟨j, hα⟩, rfl, fα⟩ := step p v h
  obtain ⟨_, coreCondition_6, α', ⟨j', hα'⟩, rfl, hCoreConditionStep⟩ := step p' v' h'
  obtain ⟨γ, hγ, eγ⟩ := (B.sep _ cjImpl.2.1 _ coreCondition_6.2.1).1 (mulNeZeroSmulSmul (mulNeZeroSmulSmul (invNeZeroSmulSmul cjImpl.2.2)
    (lamInProof_9 (B.model.ne x cm.1) fun i j => e _ (hk.2.2.2 i j))) coreCondition_6.2.2)
  replace eγ : matrixInProof_3.algebraicIndependentEqZero α' x = matrixInProof_3.algebraicIndependentEqZero (algebraMapIffMul γ) (matrixInProof_3.algebraicIndependentEqZero α x) := eγ.trans (congrFun (TorCondition.matrixEqArithmeticAction γ) _).symm
  obtain ⟨β, hβ, hAlgebraicIndependentEqOfComp⟩ := addIff hα
  obtain ⟨β', hβ', hAddIff_2⟩ := addIff hα'
  have co := (Nat.coprime_primes v.hp.1 v'.hp.1).2 pp
  have e1 : matrixInProof_3.algebraicIndependentEqZero (β' * algebraMapIffMul γ) (matrixInProof_3.algebraicIndependentEqZero α x) = x := by rw [mulIdentity_6, ← eγ, transcendentalInProof_9 hAddIff_2]
  have rootChainTop : algebraMapIffMul γ⁻¹ * algebraMapIffMul γ = 1 := (idealIdentityIdentity γ).2
  replace fα := fα _ _ (by simpa using co.symm.pow_left j') (mulApplyOfRealAdd hβ' (subMembershipOnePos lv hγ)) e1
  replace hCoreConditionStep := hCoreConditionStep _ _ (by simpa using co.pow_left j) (mulApplyOfRealAdd hβ (subMembershipOnePos lv (inv_mem hγ)))
    (by rw [mulIdentity_6, eγ, transcendentalInProof_9 rootChainTop, transcendentalInProof_9 hAlgebraicIndependentEqOfComp])
  have hη := mulApplyOfRealAdd (mulApplyOfRealAdd hβ' (subMembershipOnePos lv hγ)) hα
  have hIsIntegralIdentity_11 : β * algebraMapIffMul γ⁻¹ * α' * (β' * algebraMapIffMul γ * α) = 1 := by
    rw [mul_assoc β', mul_assoc, ← mul_assoc α', mul_eq_one_comm.1 hAddIff_2, one_mul, mul_assoc, ← mul_assoc _ (algebraMapIffMul γ), rootChainTop, one_mul, hAlgebraicIndependentEqOfComp]
  rw [← mulIdentity_6] at e1
  generalize β' * algebraMapIffMul γ * α = η, β * algebraMapIffMul γ⁻¹ * α' = η' at *
  obtain ⟨s, finrankEqProd⟩ := auImpl D x cm.1 η hη.2.1 (isUnit_det_of_left_inverse hIsIntegralIdentity_11).ne_zero e1
  have valuationBound_23 := mvPolynomialIdentity_219 hη.2.1 e1 (.refl ℂ)
  have ev := fun a (m : a ∈ rtImpl η) => (iffMinpolyRootSet.1 m).elim fun z w => uDistinct (mulIdentity_400 cm.1 _) (mulVecMulVecMulVecSmulMem_5 valuationBound_23 a) w.2 w.1
  obtain ⟨A, hA⟩ := isIntegralIffPolynomial.1 fun i j => (hη.2.2.choose_spec.2.2.2 i j).1
  obtain ⟨E, subalgebraInProof_4, E1Impl, E2⟩ := metricStrictBound a2 s finrankEqProd v v' (fun a m => let ⟨u, u1, u0, k, k1Impl, k2Impl⟩ := ev a m; sqrtBound_5 v k1Impl (fα u k a u0 k2Impl u1))
    (fun a m => by
      obtain ⟨u, u1 : mvPolynomialInProof_5 ℂ η *ᵥ u = a • u, u0, k, k1Impl, k2Impl⟩ := ev a m
      have t := congrArg (mvPolynomialInProof_5 ℂ η' *ᵥ ·) u1
      simp only [mulVec_mulVec, ← mvPolynomialIdentity_15, hIsIntegralIdentity_11, mvPolynomialEqOne, one_mulVec, mulVec_smul] at t
      have := hCoreConditionStep u k a⁻¹ u0 k2Impl ((eq_inv_smul_iff₀ (norm_ne_zero_iff.1 ((finrankEqProd a m).trans_ne one_ne_zero))).2 t.symm)
      exact sqrtBound_5 v' (k := -k) (by rwa [abs_neg]) (by rw [_root_.zpow_neg, ← this, map_inv₀, inv_inv]))
    (j := j + j') (A := (p ^ j' * p' ^ j : ℤ) • A) (Matrix.ext fun i l => by
      have : ((A i l : ℚ) : ℂ) = (((p' ^ j' * 1 * p ^ j : ℕ) * η i l : ℚ) : ℂ) := congrArg _ (congrFun₂ hA i l)
      simp only [map_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast at this ⊢
      rw [this]; ring)
    (κ := fun a => Classical.epsilon fun k : ℤ => v.ν a = v.ν p ^ k) fun a z => wt (mulIdentity_400 cm.1 (.refl ℂ)) valuationBound_23
      fun u k u0 _ u1 primrecGtUnpair => zpow_right_injective₀ (v.ν.pos (Nat.cast_ne_zero.2 v.hp.1.ne_zero)) (SpecialPointFrobenius.valuationLePow_4 v).ne
        ((fα u k a u0 primrecGtUnpair u1).symm.trans (Classical.epsilon_spec (p := fun k : ℤ => v.ν a = v.ν p ^ k) ⟨k, fα u k a u0 primrecGtUnpair u1⟩))
  obtain ⟨N', n1, n2Impl⟩ := den cm totalDegreeIffEval (((v.hp.1.coprime_iff_not_dvd.2 fun z => h.1 (z.mul_left _)).mul_left
    (v'.hp.1.coprime_iff_not_dvd.2 fun z => h'.1 (z.mul_left _))).symm) subalgebraInProof_4 (by rw [homogeneousComponentEqBind, ← matrixMapSmulEq]; exact E2)
  have := hk.2.1
  exact nm _ _ _ _ finrank_pos totalDegreeIffEval.1 ((aevalEqZero N' n2Impl).trans n1) E1Impl le

theorem existsMvPolynomialMonic {D : Dt} (C : D.BaseBaseIsAlgebraicYData) {k y} (h : C.subalgebraInProof k y) : ∃ η, C.DerivationMvPolynomialCondition k y η := by
  obtain ⟨j, a : C.θ 3 y j ≠ 0⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y h.1)
  have := h.2.1
  obtain ⟨M, M0, e⟩ := isIntegralPos_5 (Set.finite_range fun i => C.θ 3 y i / C.θ 3 y j) (Set.forall_mem_range.2 fun i =>
    (Algebra.IsAlgebraic.isAlgebraic (⟨_, h.2.2.2 i j⟩ : k)).algHom k.val)
  have m := fun i => mul_mem (k.natCast_mem M) (h.2.2.2 i j)
  obtain ⟨B, hB⟩ := (Set.finite_range fun q : (k →ₐ[ℚ] ℂ) × _ => ‖q.1 ⟨_, m q.2⟩‖).bddAbove
  refine ⟨|B|, abs_nonneg B, M / C.θ 3 y j, div_ne_zero (Nat.cast_ne_zero.2 M0.ne') a, fun i => ?_⟩
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact ⟨m i, e _ ⟨i, rfl⟩, fun σ => (hB ⟨(σ.toRingHom.toRatAlgHom.comp k.val, i), rfl⟩).trans
    (by linarith [le_abs_self B, Real.add_one_le_exp |B|])⟩
theorem rootSetInProof (en : Top.MatrixSubmoduleCondition_3) (dg : Top.SubalgebraFinrankCondition) (cd : Top.MatrixSubgroupCondition) (S : EvenAevalIdentityValuationData) (h : ∀ D, Top.CastAddCondition D → SubalgebraFinrankCondition_5 S D) (D : Dt) : SubalgebraFinrankCondition_5 S D := by
  obtain ⟨D', α, z, U, l, ⟨-, E, p, s, -⟩, -⟩ := en D
  obtain ⟨a, h⟩ := h D' ⟨E, p, s⟩
  obtain ⟨b, dg⟩ := dg D D' (S.C D) (S.C D') α z l
  obtain ⟨c, cd⟩ := cd D D' α z l
  refine ⟨((b + 1 + 1 + 1) * a + 1 + 1) * c, fun y k i cm => ?_⟩
  obtain ⟨η, hη⟩ := existsMvPolynomialMonic _ i
  obtain ⟨k', -, d, i', -⟩ := dg y k η i hη
  obtain ⟨N', x', n'⟩ := h _ k' i' ⟨i'.1, subDepIff_2.2 fun φ ψ => by
    have c : ∀ (ψ : ℝ →ₗ[ℚ] ℚ) x, ad D'.L ℚ (ψ ∘ z) *ᵥ α *ᵥ x = 0 := fun ψ x => by
      rw [← matrixIdentityMapNegEq, ← matrixIdentity_8, mulVec_mulVec, l.cenImpl.1, zero_mulVec, matrixPolynomial]
    have d : ∀ ψ : ℝ →ₗ[ℚ] ℚ, ψ ∘ (matrixInProof_4 α *ᵥ y + z) = α *ᵥ (ψ ∘ y) + ψ ∘ z := fun ψ => by
      rw [← matrixIdentity_24]; exact funext fun _ => ψ.map_add _ _
    rw [d, d, addIdentity_2, add_mulVec, mulVec_add, mulVec_add, c, ← SubalgebraMatrixCondition_2.colIdentity l.lie, subDepIff_2.1 cm.2, subDepIff_2.1 l.cenImpl.2, mulVecDotProductEq, c]
    simp⟩
  obtain ⟨N, x, n⟩ := cd y i.1 N' x'
  refine ⟨N, x, ?_⟩
  have mvPolynomialInProof : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have x0 : (2 : ℝ) ≤ finrank ℚ k + 2 := by linarith
  have x1 := x0.trans_eq (pow_one _).symm
  have y1Impl : (finrank ℚ k' : ℝ) ≤ _ := (show (finrank ℚ k' : ℝ) ≤ b * finrank ℚ k by exact_mod_cast d).trans
    ((mul_le_mul (cardLeM x0 b) (le_add_of_nonneg_right zero_le_two) mvPolynomialInProof (by positivity)).trans_eq (pow_succ _ _).symm)
  have y2 : (N' : ℝ) ≤ _ := (show (N' : ℝ) ≤ (finrank ℚ k' + 2 : ℝ) ^ a by exact_mod_cast n').trans
    (powBoundInProof_68 (by positivity) (addLePow_3 x0 y1Impl x1) a)
  exact_mod_cast (show (N : ℝ) ≤ (N' + 2 : ℝ) ^ c by exact_mod_cast n).trans (powBoundInProof_68 (by positivity) (addLePow_3 x0 y2 x1) c)
end PureShimura.IdealMvPolynomialCondition_12
