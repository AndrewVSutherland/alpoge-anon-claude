import P.SiegelSubdomainBounds.MumfordTateBounds.SubmoduleContainsSpecialLinear
import P.PureShimuraVarieties.GeneralPosition.BaseRed
import P.SiegelSubdomainBounds.MumfordTateBounds.ExistsIsPrimitiveRootPowEqOneIffDvd
import P.PureShimuraBounds.AlgebraicPointConditions.FinrankBaseLeRfl

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.AdelicGaloisAction.CountGeneralPositionCondition
open Matrix Module PureShimura.L PureShimura.Dt
open SiegelModularVarieties (IdealIndRenameBindData)
attribute [local irreducible] PureShimuraBounds.A SiegelOptimalBounds.E
theorem existsSubmodule_29 {submoduleInProof_30 : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl submoduleInProof_30) {D : Dt} (z : PureShimuraBounds.ValInvImpTheory.TotalDegreeCondition D submoduleInProof_30) {t : MatrixMvPolynomialCondition D.n ℤ} (l : ∀ i, |t i| ≤ submoduleInProof_30) : ∃ B ≤ PureShimuraBounds.A 9 submoduleInProof_30, ∀ (v : FlipCondition D.n ℤ) (s : ℕ), (∀ i j, |v i j| ≤ s) →
    |lamNeZero_2 D (v *ᵥ t) (v *ᵥ t)| ≤ (B * s ^ 2 : ℕ) := by
  obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ => abs_nonneg (t i))
  obtain ⟨K, hK⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ =>
    Finset.sum_nonneg (s := .univ) fun j _ => abs_nonneg (isKillingDistinct D.L ℤ i j))
  have u : ∀ {f : Fin D.n → ℤ} {a : ℕ}, (∀ i, f i ≤ a) → ∑ i, f i ≤ (D.n * a : ℕ) := fun h =>
    (Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans_eq (by simp)
  have := z.1
  have : submoduleInProof_30 ≤ submoduleInProof_30 := le_rfl
  have : T ≤ PureShimuraBounds.A 1 submoduleInProof_30 := (Int.ofNat_le.1 (hT.ge.trans (u l))).trans (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
  have : K ≤ PureShimuraBounds.A 6 submoduleInProof_30 := (Int.ofNat_le.1 (hK.ge.trans (u fun i => u (PureShimuraBounds.MatrixNatCastNatAbsTheory.detBound_3 z i)))).trans (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
  refine ⟨T ^ 2 * K, by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity, fun v s h => ?_⟩
  have a : ∀ i, |(v *ᵥ t) i| ≤ s * T := fun i => hT ▸ normBoundInProof_4 (v i) t (h i)
  generalize v *ᵥ t = w at a
  have b : ∑ i, |(isKillingDistinct D.L ℤ *ᵥ w) i| ≤ s * T * K := by
    rw [← hK, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (congrArg abs (dotProduct_comm _ w)).trans_le (normBoundInProof_4 w _ a)
  refine (normBoundInProof_4 w _ a).trans ((mul_le_mul_of_nonneg_left b (by positivity)).trans_eq ?_)
  push_cast
  ring
theorem addBound_354 (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (oneLtLog : MvPolynomialSubgroupCondition) (m0 : modelInProof_2) (t1 : LieCastCondition) (t2 : T2Impl) (univPiFinset : ArithmeticActionSpanBoundCondition)
    (ltOfLeOfNeSubAddCancel : PrimesIntegralIdentityCondition) : PureShimuraBounds.MatrixNatCastNatAbsTheory.ContainsSpecialLinearCondition_10 := by
  classical
  intro D addSubgroupLam A factorialBoundIdentity s fractionRingAlgebraMap ⟨t, tb, pt⟩
  have powBoundInProof_10 := LeAddOneMapMonoTheory.submoduleInProof_512 factorialBoundIdentity lv dimInProof_3 mulVecLinArithmeticAction ltOfLeOfNeSubAddCancel s fractionRingAlgebraMap
  obtain ⟨c, PP, ⟨c0, re⟩, _, leCiSupBddAboveRangeLe⟩ := fractionRingAlgebraMap
  have t3Impl := fun P a P' b => LeAddOneMapMonoTheory.submoduleInProof_299 factorialBoundIdentity lv addBound_3 dimInProof_3 dimInProof_2 mulVecLinArithmeticAction oneLtLog s (leCiSupBddAboveRangeLe P a).1 (leCiSupBddAboveRangeLe P' b).1 ((leCiSupBddAboveRangeLe P a).2 P' b) ((leCiSupBddAboveRangeLe P' b).2 P' b)
  obtain ⟨B, _, hB⟩ := existsSubmodule_29 factorialBoundIdentity s tb
  have : A ≤ A := le_rfl
  have : PureShimuraBounds.A 50 A ≤ PureShimuraBounds.A 50 A := le_rfl
  have : PP.card + (B * A ^ 2 + 4 + 1) * PureShimuraBounds.A 50 A + PureShimuraBounds.A 50 A ≤ PureShimuraBounds.A 99 A := by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity
  generalize PureShimuraBounds.A 50 A = K at *
  intro y₀ k U₀ X hk₀ hUnfoldIdentity_5 hLe_70 hMulNeZero cardInProof_148
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y₀ hk₀.1
  have auImpl := (((lv D 3).1 γ).1 hγ).1
  have hk := (univPiFinset D _ k y₀ hk₀).1 γ hγ
  obtain ⟨-, -, -, cm, tiImpl⟩ := mulVecLinArithmeticAction D D _ U₀ y₀ ((lv D 3).2 γ auImpl) hUnfoldIdentity_5.1
  rw [TorCondition.matrixEqArithmeticAction] at cm tiImpl
  replace tiImpl := tiImpl hUnfoldIdentity_5
  have de := TorCondition.mulVecLinInProof auImpl cardInProof_148
  have le : U₀.map (algebraMapIffMul γ).mulVecLin ≤ D.subDep (arithmeticAction γ y₀) := (Submodule.map_mono hLe_70).trans cm.ge
  have isHomogeneousIdentity : finrank ℚ (D.subDep (arithmeticAction γ y₀)) ≤ finrank ℚ (D.subDep y₀) := cm ▸ Submodule.finrank_map_le _ _
  have ne : U₀.map (algebraMapIffMul γ).mulVecLin ≠ ⊥ := fun e => hMulNeZero (le_bot_iff.1 fun a ha => by
    have z : idealIdentity ℚ γ *ᵥ a = 0 := e.le ⟨a, ha, rfl⟩
    rw [← one_mulVec a, ← (idealIdentityIdentity γ).2, ← mulVec_mulVec, z, mulVec_zero]
    exact zero_mem _)
  have back : ∀ N, D.EncArrTopEncData (arithmeticAction γ y₀) N → D.EncArrTopEncData y₀ N := fun N h => by
    have := (((ltOfLeOfNeSubAddCancel D).2 _ hr.1).2 N h).1 γ⁻¹ (inv_mem hγ)
    rwa [← TorCondition.arithmeticActionIdentity, inv_mul_cancel, TorCondition.arithmeticActionEqEval] at this
  generalize U₀.map (algebraMapIffMul γ).mulVecLin = U at tiImpl de le ne
  clear cm
  generalize arithmeticAction γ y₀ = y at hr hk tiImpl le isHomogeneousIdentity back
  obtain ⟨v, hvImpl, idealSpan⟩ := (leCiSupBddAboveRangeLe P hP).1 U y X hr tiImpl.1 de
  obtain ⟨y₁, w, fullEqSingle⟩ := t1 D t U y X v pt tiImpl.1 ⟨de.1, idealSpan⟩
  choose! Q countableAlgebraicNumbers hQ using fun P' b => t3Impl P hP P' b y U X (B * (A * X ^ 2) ^ 2) hr tiImpl de
  have tr := hB v (A * X ^ 2) fun p q => by
    exact_mod_cast hvImpl p q
  obtain ⟨k₁, i₁, d₁⟩ := (univPiFinset D _ k y hk).2.2 y₁ (PP.biUnion Q) fun σ hσ => by
    obtain ⟨u, mk⟩ := (univPiFinset D _ k y hk).2.1 σ hσ
    obtain ⟨t', x, u', a1, a2, a3, a4Impl⟩ := t2 D _ σ y u U _ y₁ mk tiImpl w fullEqSingle
    obtain ⟨δ, hδ, P', hP', r'⟩ := re x a1.1
    exact ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' hP' t' x a1 δ hδ a3 (a4Impl ▸ tr) r'⟩, _,
      ((m0 D (linExpSym addSubgroupLam) σ y₁ x u' a2).2.2.1 δ hδ).1⟩
  have cd : (PP.biUnion Q).card ≤ PP.card * (X + B * (A * X ^ 2) ^ 2 + 2) ^ K := Finset.card_biUnion_le_card_mul _ _ _
    countableAlgebraicNumbers
  refine ⟨y₁, k₁, i₁, d₁.trans (Nat.mul_le_mul_left _ (cd.trans ((finrankLeNcard le_rfl).trans
    (Nat.pow_le_pow_right (by omega) (by omega))))),
      (Submodule.finrank_lt_finrank_of_lt ((ltOfLeOfNeSubAddCancel D).1 U _ y y₁ tiImpl le ne w fullEqSingle)).trans_le isHomogeneousIdentity, fun N₁ h => ?_⟩
  obtain ⟨N, cN, hN⟩ := powBoundInProof_10 U y y₁ X N₁ tiImpl.1 le w de h
  exact ⟨N, back N cN, hN.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩
open IntermediateField in
theorem intermediateFieldPos_3 {κ : Type} {ζ : ℂ} (hζ : IsAlgebraic ℚ ζ) : ∀ d (x : κ → ℂ), SiegelModularVarieties.F.IntermediateFieldFiniteDimensional ⊥ d x → 0 < d ∧
    ∃ k : IntermediateField ℚ ℂ, FiniteDimensional ℚ k ∧ ζ ∈ k ∧ (∀ i j, x i / x j ∈ k) ∧ finrank ℚ k ≤ finrank ℚ ℚ⟮ζ⟯ * d := by
  refine fun d x ⟨L, fL, matrixIdentityToLieHom, hL⟩ => ⟨Module.finrank_pos.trans_le matrixIdentityToLieHom, ?_⟩
  let k : IntermediateField ℚ ℂ := L.toSubfield.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q
  have e : finrank ℚ k = finrank (⊥ : Subfield ℂ) L := Algebra.finrank_eq_of_equiv_equiv
    (.ofBijective (Rat.castHom (⊥ : Subfield ℂ)) ⟨RingHom.injective _, fun x => by
      obtain ⟨q, hq⟩ := (bot_le (a := (Rat.castHom ℂ).fieldRange)) x.2
      exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩) (.refl _) (Subsingleton.elim _ _)
  have : FiniteDimensional ℚ k := Module.finite_of_finrank_pos (e ▸ Module.finrank_pos)
  have := adjoin.finiteDimensional hζ.isIntegral
  exact ⟨ℚ⟮ζ⟯ ⊔ k, inferInstance, le_sup_left (b := k) (mem_adjoin_simple_self _ _),
    fun i j => le_sup_right (b := k) (hL j i), (finrank_sup_le _ _).trans (Nat.mul_le_mul le_rfl (e ▸ matrixIdentityToLieHom))⟩
theorem replaceKey (t0 : F.LieArithmeticActionCondition) (ltOfLeOfNeSubAddCancel : PrimesIntegralIdentityCondition) : PureShimuraBounds.MatrixNatCastNatAbsTheory.ContainsSpecialLinearCondition_3 := by
  intro D C c₁ factorialBoundIdentity nb az evalMemMul ht lt
  replace ltOfLeOfNeSubAddCancel := (ltOfLeOfNeSubAddCancel D).2
  have key : ∀ r : ℕ, ∃ b ≤ SiegelOptimalBounds.iteratedTower (99 * r) c₁, ∀ y k, C.subalgebraInProof k y → finrank ℚ (D.subDep y) < r →
      ∃ N, D.EncArrTopEncData y N ∧ N ≤ (finrank ℚ k + 2) ^ b := by
    classical
    intro r
    induction r with
    | zero => exact ⟨0, Nat.zero_le _, fun _ _ _ h => absurd h (by omega)⟩
    | succ r ih =>
      obtain ⟨b, β, ih⟩ := ih
      obtain ⟨a, singleIdentity⟩ : ∃ a, a = (1 + c₁ + 1 + 1 + 1) * c₁ + (c₁ + (1 + (c₁ + 1 + 1) * c₁ + 1 + 1) * b + 1 + 1 + 1) * c₁ := ⟨_, rfl⟩
      have hb := SiegelModularVarieties.MumfordTateBounds.nLePow_5 a
      refine ⟨(2 + (2 * (a + 1) + 1) * (a + 1)) * 2, SiegelOptimalBounds.aLeAdd_2 factorialBoundIdentity (by
        rw [singleIdentity]; have := SiegelOptimalBounds.xBound (99 * r) c₁
        repeat' first | exact .subInProof_2 (by with_reducible assumption) | exact .mvPolynomialOfNat (by decide) | with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul),
        fun y k hk hr => ?_⟩
      clear β
      have e := (ltOfLeOfNeSubAddCancel y hk.1).1
      have hN := Nat.find_spec e
      refine ⟨_, hN, hb _ _ ?_⟩
      have h0 : (1 : ℝ) ≤ Nat.find e := by exact_mod_cast hN.choose_spec.2.2.1
      have h1 : 1 ≤ Real.log (3 * Nat.find e) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        linarith [Real.exp_one_lt_three]
      have H := ht y k _ hk hN
      have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
      have p2 : 2 ≤ finrank ℚ k * Real.log (3 * Nat.find e) + 2 := by nlinarith
      have pd : (finrank ℚ k : ℝ) ≤ (finrank ℚ k * Real.log (3 * Nat.find e) + 2) ^ 1 := by
        nlinarith
      generalize finrank ℚ k * Real.log (3 * Nat.find e) + 2 = p at H p2 pd ⊢
      have p1 : 2 ≤ p ^ 1 := by simpa
      obtain h | ⟨U, X, n0, tiImpl, nm, nd, hX⟩ := H
      · obtain ⟨N, cN, hN'⟩ := evalMemMul y k _ hk h
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans (hN'.trans ((powBoundInProof_68 (by positivity)
          (addLePow_3 p2 (addLePow_3 p2 pd le_rfl) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
      · obtain ⟨y₁, k₁, i₁, d₁, r₁, up⟩ := lt y k U X hk tiImpl nm n0 nd
        obtain ⟨N₁, c1, b1Impl⟩ := ih y₁ k₁ i₁ (by omega)
        obtain ⟨N, cN, hN'⟩ := up N₁ c1
        have e1 : (finrank ℚ k₁ : ℝ) ≤ p ^ (1 + (c₁ + 1 + 1) * c₁) := by
          refine (show _ ≤ (finrank ℚ k : ℝ) * (X + 2) ^ c₁ by exact_mod_cast d₁).trans ?_
          rw [pow_add]
          exact mul_le_mul pd (powBoundInProof_68 (by positivity) (addLePow_3 p2 hX p1) _) (by positivity) (by positivity)
        have e2 : (N₁ : ℝ) ≤ _ := (show _ ≤ (finrank ℚ k₁ + 2 : ℝ) ^ b by exact_mod_cast b1Impl).trans
          (powBoundInProof_68 (by positivity) (addLePow_3 p2 e1 p1) _)
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans
          ((show _ ≤ (X + N₁ + 2 : ℝ) ^ c₁ by exact_mod_cast hN').trans ((powBoundInProof_68 (by positivity)
          (addLePow_3 p2 (addLePow_3 p2 hX e2) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
  obtain ⟨b, β, key⟩ := key (finrank ℚ (MatrixMvPolynomialCondition D.n ℚ) + 1)
  replace β := PureShimuraBounds.MatrixNatCastNatAbsTheory.submoduleSubfield_2 factorialBoundIdentity (β.trans (SiegelOptimalBounds.valuationConditionContainsSpecialLe (SiegelOptimalBounds.integralBoundEqMin factorialBoundIdentity (by
    rw [finrank_fin_fun]; exact .mul .ackBound (.add (.subInProof_2 nb) .ackBound)))))
  obtain ⟨B, hζ⟩ := C.base 3 three_pos dvd_rfl
  have fl := intermediateFieldPos_3 (κ := Fin (C.r 3)) hζ
  have := PureShimuraBounds.MatrixNatCastNatAbsTheory.finrankLeR az
  generalize finrank ℚ (IntermediateField.adjoin ℚ {C.ζ 3}) = e at *
  have u : (e + 2) ^ b ≤ PureShimuraBounds.A 9 c₁ := by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity
  intro d y hy hd
  obtain ⟨d0, k, k1Impl, k2Impl, k3, derivationMvPolynomial⟩ := fl d _ hd
  obtain ⟨N, cN, hN⟩ := key y k ⟨hy, k1Impl, k2Impl, k3⟩ (Nat.lt_succ_of_le (Submodule.finrank_le (D.subDep y)))
  refine ⟨N, hN.trans (le_trans ?_ (Nat.mul_le_mul u (Nat.pow_le_pow_right d0 (PureShimuraBounds.ValInvImpTheory.up β)))), (((t0 D 3 _ _ _ three_pos dvd_rfl B rfl).2 y hy).2.2 N).2 ((ltOfLeOfNeSubAddCancel y hy).2 N cN).2⟩
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) b
theorem containsSpecialLinearSuccHG (f1 : ThetaFunctions.hcoordEach) (t0 : PureShimuraBounds.F.SubMembershipIsLeastCondition) (ofRealIdentity : PureShimuraBounds.MatrixNatCastNatAbsTheory.ContainsSpecialLinearCondition_3) : PureShimuraBounds.FrameIntermediateFieldCondition := fun F g ar D C M R s n l => by
  obtain ⟨S, nm, rfl, -⟩ := n.linearIndependentEqInl n
  have factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl (F R) := s.1.trans (PureShimuraBounds.MatrixNatCastNatAbsTheory.succHG g.tosubmoduleCompletion R)
  have z := fun M l => PureShimuraBounds.ValInvImpTheory.coeffGtLePow (nm.nm D M R s l).ζ (g.pairIdentity R)
  have powMemAddSubmonoid := z 3 ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  obtain ⟨a, b, c⟩ := ar D _ M R s n l
  have : F R ≤ F R := le_rfl
  have : PureShimuraBounds.A 9 (F R) ≤ PureShimuraBounds.A 9 (F R) := le_rfl
  exact PureShimuraBounds.F.NcardLeNcardElimNoneTheory.finrankBase f1 t0 _ l.1 l.2.1 (ofRealIdentity D _ _ factorialBoundIdentity (s.2.1.1.trans (PureShimuraBounds.MatrixNatCastNatAbsTheory.succHG g.tosubmoduleCompletion R)) powMemAddSubmonoid a b c)
    (Nat.mul_le_mul (PureShimuraBounds.MatrixNatCastNatAbsTheory.finrankLeR (z M l)) (PureShimuraBounds.MatrixNatCastNatAbsTheory.finrankLeR powMemAddSubmonoid)) (PureShimuraBounds.MatrixNatCastNatAbsTheory.matrixAckMembership g.tosubmoduleCompletion (i := 1) (j := 15) (by rw [Function.iterate_one]; exact by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity))
theorem succHGLeRfl : PureShimuraBounds.MatrixNatCastNatAbsTheory.CanonicalHeightsModelCondition := fun lt F S g re pt D R s => by
  have s' := PureShimuraBounds.MatrixNatCastNatAbsTheory.castLeMatrix s (PureShimuraBounds.MatrixNatCastNatAbsTheory.succHG g R)
  intro y k U X a b c d e
  obtain ⟨y₁, k₁, a, b, c, d⟩ := lt D _ _ s'.1 (PureShimuraBounds.MatrixNatCastNatAbsTheory.ofNatLeNatCastNatAbs s') (re D R _ s le_rfl) (pt D R _ s le_rfl) y k U X a b c d e
  have l := PureShimuraBounds.MatrixNatCastNatAbsTheory.matrixAckMembership g (i := 1) (j := 99) (R := R) le_rfl
  exact ⟨y₁, k₁, a, b.trans (Nat.mul_le_mul_left _ (PureShimuraBounds.MatrixNatCastNatAbsTheory.aLePow le_rfl l)), c, fun N h => (d N h).imp fun _ h => ⟨h.1, PureShimuraBounds.MatrixNatCastNatAbsTheory.aLePow h.2 l⟩⟩
end PureShimura.AdelicGaloisAction.CountGeneralPositionCondition
