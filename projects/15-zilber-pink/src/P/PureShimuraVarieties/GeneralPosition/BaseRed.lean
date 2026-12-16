import P.PureShimuraVarieties.GeneralPosition.YU
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdelicGaloisAction.CountGeneralPositionCondition
open Matrix Module PureShimura.L PureShimura.Dt
open SiegelModularVarieties (IdealIndRenameBindData)

theorem addLePow_3 {p x y : ℝ} (hp : 2 ≤ p) {a b : ℕ} (hx : x ≤ p ^ a) (hy : y ≤ p ^ b) :
    x + y ≤ p ^ (a + b + 1) := by
  have h1 : p ^ a ≤ p ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h2 : p ^ b ≤ p ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h3 : 0 < p ^ (a + b) := by positivity
  rw [pow_succ]
  nlinarith

theorem powBoundInProof_68 {p x : ℝ} (h : 0 ≤ x) {a : ℕ} (hx : x ≤ p ^ a) (c : ℕ) : x ^ c ≤ p ^ (a * c) :=
  (pow_le_pow_left₀ h hx c).trans_eq (pow_mul p a c).symm

open IntermediateField in
theorem detIdentity_2 {κ : Type} {ζ : ℂ} (hζ : IsAlgebraic ℚ ζ) : ∃ e : ℕ, ∀ d (x : κ → ℂ), SiegelModularVarieties.F.IntermediateFieldFiniteDimensional ⊥ d x → 0 < d ∧
    ∃ k : IntermediateField ℚ ℂ, FiniteDimensional ℚ k ∧ ζ ∈ k ∧ (∀ i j, x i / x j ∈ k) ∧ finrank ℚ k ≤ e * d := by
  refine ⟨finrank ℚ ℚ⟮ζ⟯, fun d x ⟨L, fL, matrixIdentityToLieHom, hL⟩ => ⟨Module.finrank_pos.trans_le matrixIdentityToLieHom, ?_⟩⟩
  let k : IntermediateField ℚ ℂ := L.toSubfield.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q
  have e : finrank ℚ k = finrank (⊥ : Subfield ℂ) L := Algebra.finrank_eq_of_equiv_equiv
    (.ofBijective (Rat.castHom (⊥ : Subfield ℂ)) ⟨RingHom.injective _, fun x => by
      obtain ⟨q, hq⟩ := (bot_le (a := (Rat.castHom ℂ).fieldRange)) x.2
      exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩) (.refl _) (Subsingleton.elim _ _)
  have : FiniteDimensional ℚ k := Module.finite_of_finrank_pos (e ▸ Module.finrank_pos)
  have := adjoin.finiteDimensional hζ.isIntegral
  exact ⟨ℚ⟮ζ⟯ ⊔ k, inferInstance, le_sup_left (b := k) (mem_adjoin_simple_self _ _),
    fun i j => le_sup_right (b := k) (hL j i), (finrank_sup_le _ _).trans (Nat.mul_le_mul le_rfl (e ▸ matrixIdentityToLieHom))⟩

theorem mulVecIdentity : SubIffCondition := by
  intro finrankPosTransLe t0 ltOfLeOfNeSubAddCancel S evalMemMul ht lt D
  obtain ⟨c₁, evalMemMul⟩ := evalMemMul D
  obtain ⟨c₂, lt⟩ := lt D
  obtain ⟨c₃, ht⟩ := ht D
  replace ltOfLeOfNeSubAddCancel := (ltOfLeOfNeSubAddCancel D).2
  have key : ∀ r : ℕ, ∃ b : ℕ, ∀ y k, (S.C D).subalgebraInProof k y → finrank ℚ (D.subDep y) < r →
      ∃ N, D.EncArrTopEncData y N ∧ N ≤ (finrank ℚ k + 2) ^ b := by
    classical
    intro r
    induction r with
    | zero => exact ⟨0, fun _ _ _ h => absurd h (by omega)⟩
    | succ r ih =>
      obtain ⟨b, ih⟩ := ih
      obtain ⟨b', hb⟩ := finrankPosTransLe.2 ((1 + c₃ + 1 + 1 + 1) * c₁ +
        (c₃ + (1 + (c₃ + 1 + 1) * c₂ + 1 + 1) * b + 1 + 1 + 1) * c₂)
      refine ⟨b', fun y k hk hr => ?_⟩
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
        have e1 : (finrank ℚ k₁ : ℝ) ≤ p ^ (1 + (c₃ + 1 + 1) * c₂) := by
          refine (show _ ≤ (finrank ℚ k : ℝ) * (X + 2) ^ c₂ by exact_mod_cast d₁).trans ?_
          rw [pow_add]
          exact mul_le_mul pd (powBoundInProof_68 (by positivity) (addLePow_3 p2 hX p1) _) (by positivity) (by positivity)
        have e2 : (N₁ : ℝ) ≤ _ := (show _ ≤ (finrank ℚ k₁ + 2 : ℝ) ^ b by exact_mod_cast b1Impl).trans
          (powBoundInProof_68 (by positivity) (addLePow_3 p2 e1 p1) _)
        refine (Nat.cast_le.2 (Nat.find_min' e cN)).trans
          ((show _ ≤ (X + N₁ + 2 : ℝ) ^ c₂ by exact_mod_cast hN').trans ((powBoundInProof_68 (by positivity)
          (addLePow_3 p2 (addLePow_3 p2 hX e2) p1) _).trans (pow_le_pow_right₀ (by linarith) (by omega))))
  obtain ⟨b, key⟩ := key (finrank ℚ (MatrixMvPolynomialCondition D.n ℚ) + 1)
  obtain ⟨B, hζ⟩ := (S.C D).base 3 three_pos dvd_rfl
  obtain ⟨e, fl⟩ := detIdentity_2 (κ := Fin ((S.C D).r 3)) hζ
  refine ⟨(e + 2) ^ b, b, fun d y hy hd => ?_⟩
  obtain ⟨d0, k, k1Impl, k2Impl, k3, derivationMvPolynomial⟩ := fl d _ hd
  obtain ⟨N, cN, hN⟩ := key y k ⟨hy, k1Impl, k2Impl, k3⟩ (Nat.lt_succ_of_le (Submodule.finrank_le (D.subDep y)))
  refine ⟨N, hN.trans ?_, (((t0 D 3 _ _ _ three_pos dvd_rfl B rfl).2 y hy).2.2 N).2 ((ltOfLeOfNeSubAddCancel y hy).2 N cN).2⟩
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) b

theorem finrankLeNcard {X A B C κ s : ℕ} (h : s ≤ (X + B * (A * X ^ 2) ^ 2 + 2) ^ κ) :
    C * s ≤ (X + 2) ^ (C + (B * A ^ 2 + 4 + 1) * κ) := by
  have k : ∀ n : ℕ, n < (X + 2) ^ n := fun n => Nat.lt_pow_self (by omega)
  rw [pow_add, pow_mul]
  refine Nat.mul_le_mul (k C).le (h.trans (Nat.pow_le_pow_left ?_ κ))
  have h1 : B * (A * X ^ 2) ^ 2 ≤ (X + 2) ^ (B * A ^ 2 + 4) := by
    rw [pow_add, show B * (A * X ^ 2) ^ 2 = B * A ^ 2 * X ^ 4 by ring]
    exact Nat.mul_le_mul (k _).le (Nat.pow_le_pow_left (by omega) 4)
  have h2 : X + 2 ≤ (X + 2) ^ (B * A ^ 2 + 4) := Nat.le_self_pow (by omega) _
  rw [pow_succ (X + 2)]
  nlinarith

theorem normBoundInProof_4 {n : ℕ} (a b : MatrixMvPolynomialCondition n ℤ) {s : ℤ} (h : ∀ i, |a i| ≤ s) : |a ⬝ᵥ b| ≤ s * ∑ i, |b i| := by
  rw [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)))

theorem existsEqOfNatOfZeroLeSumNonneg (D : Dt) (t : MatrixMvPolynomialCondition D.n ℤ) : ∃ B : ℕ, ∀ (v : FlipCondition D.n ℤ) (s : ℕ), (∀ i j, |v i j| ≤ s) →
    |lamNeZero_2 D (v *ᵥ t) (v *ᵥ t)| ≤ (B * s ^ 2 : ℕ) := by
  obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ => abs_nonneg (t i))
  obtain ⟨K, hK⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ =>
    Finset.sum_nonneg (s := .univ) fun j _ => abs_nonneg (isKillingDistinct D.L ℤ i j))
  refine ⟨T ^ 2 * K, fun v s h => ?_⟩
  have a : ∀ i, |(v *ᵥ t) i| ≤ s * T := fun i => hT ▸ normBoundInProof_4 (v i) t (h i)
  generalize v *ᵥ t = w at a
  have b : ∑ i, |(isKillingDistinct D.L ℤ *ᵥ w) i| ≤ s * T * K := by
    rw [← hK, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (congrArg abs (dotProduct_comm _ w)).trans_le (normBoundInProof_4 w _ a)
  refine (normBoundInProof_4 w _ a).trans ((mul_le_mul_of_nonneg_left b (by positivity)).trans_eq ?_)
  push_cast
  ring

theorem baseRed : CanonicalHeightsModelCondition := by
  classical
  intro re leCiSupBddAboveRangeLe lv mulVecLinArithmeticAction m0 pt t1 t2 t3Impl univPiFinset ltOfLeOfNeSubAddCancel powBoundInProof_10 S D
  obtain ⟨c, PP, c0, re⟩ := re D
  choose C leCiSupBddAboveRangeLe using fun P => leCiSupBddAboveRangeLe D P c c0
  choose κ t3Impl using fun P P' => t3Impl D P P' c c0
  obtain ⟨t, pt⟩ := pt D
  obtain ⟨B, hB⟩ := existsEqOfNatOfZeroLeSumNonneg D t
  obtain ⟨κ', powBoundInProof_10⟩ := powBoundInProof_10 D
  obtain ⟨A, hA⟩ : ∃ A : ℕ, ∀ P ∈ PP, C P ≤ A := ⟨PP.sup fun P => ⌈C P⌉₊, fun P h =>
    Nat.ceil_le.1 (Finset.le_sup (f := fun P => ⌈C P⌉₊) h)⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ∀ P ∈ PP, ∀ P' ∈ PP, κ P P' ≤ K := ⟨PP.sup fun P => PP.sup (κ P), fun P h P' h' =>
    (Finset.le_sup h').trans (Finset.le_sup (f := fun P => PP.sup (κ P)) h)⟩
  refine ⟨PP.card + (B * A ^ 2 + 4 + 1) * K + κ', fun y₀ k U₀ X hk₀ hUnfoldIdentity_5 hLe_70 hMulNeZero cardInProof_148 => ?_⟩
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
  obtain ⟨v, hvImpl, idealSpan⟩ := leCiSupBddAboveRangeLe P U y X hr tiImpl.1 de
  obtain ⟨y₁, w, fullEqSingle⟩ := t1 D t U y X v pt tiImpl.1 ⟨de.1, idealSpan⟩
  choose Q countableAlgebraicNumbers hQ using fun P' => t3Impl P P' y U X (B * (A * X ^ 2) ^ 2) hr tiImpl de
  have tr := hB v (A * X ^ 2) fun p q => by
    exact_mod_cast (hvImpl p q).trans (mul_le_mul_of_nonneg_right (hA P hP) (by positivity))
  obtain ⟨k₁, i₁, d₁⟩ := (univPiFinset D _ k y hk).2.2 y₁ (PP.biUnion Q) fun σ hσ => by
    obtain ⟨u, mk⟩ := (univPiFinset D _ k y hk).2.1 σ hσ
    obtain ⟨t', x, u', a1, a2, a3, a4Impl⟩ := t2 D _ σ y u U _ y₁ mk tiImpl w fullEqSingle
    obtain ⟨δ, hδ, P', hP', r'⟩ := re x a1.1
    exact ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' t' x a1 δ hδ a3 (a4Impl ▸ tr) r'⟩, _,
      ((m0 D (linExpSym (S.C D)) σ y₁ x u' a2).2.2.1 δ hδ).1⟩
  have cd : (PP.biUnion Q).card ≤ PP.card * (X + B * (A * X ^ 2) ^ 2 + 2) ^ K := Finset.card_biUnion_le_card_mul _ _ _
    fun P' h => (countableAlgebraicNumbers P').trans (Nat.pow_le_pow_right (by omega) (hK P hP P' h))
  refine ⟨y₁, k₁, i₁, d₁.trans (Nat.mul_le_mul_left _ (cd.trans ((finrankLeNcard le_rfl).trans
    (Nat.pow_le_pow_right (by omega) (by omega))))),
      (Submodule.finrank_lt_finrank_of_lt ((ltOfLeOfNeSubAddCancel D).1 U _ y y₁ tiImpl le ne w fullEqSingle)).trans_le isHomogeneousIdentity, fun N₁ h => ?_⟩
  obtain ⟨N, cN, hN⟩ := powBoundInProof_10 U y y₁ X N₁ tiImpl.1 le w de h
  exact ⟨N, back N cN, hN.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩

end PureShimura.AdelicGaloisAction.CountGeneralPositionCondition
