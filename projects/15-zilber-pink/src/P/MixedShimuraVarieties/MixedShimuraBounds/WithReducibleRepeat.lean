import P.MixedShimuraVarieties.MixedShimuraBounds.LamCondition
import P.MixedShimuraVarieties.CutOutByForms.SubmoduleCompletion
import P.MixedShimuraVarieties.MixedShimuraBounds.OfModuleFiniteEqSymmApply
import P.MixedShimuraVarieties.MixedShimuraData.SubgroupZModSpanIdentityDerivation
import P.SiegelSubdomainBounds.MumfordTateBounds.SuccHGLeRfl

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MixedShimura.PosSubmoduleEquivTendstoLocallyData
open Matrix Module PureShimura PureShimura.L PureShimura.Dt PureShimura.AdelicGaloisAction
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast rtImpl ht logDiscr_2 submoduleInProof_3 NotInPrimeSubalgebraCondition IsAlgebraicValuationCondition numberFieldHeight kroneckerMapTraceEnd submoduleField)
open CountGeneralPositionCondition (addLePow_3 powBoundInProof_68)
section
variable {D : Dt} (C : D.BaseBaseIsAlgebraicYData)
def NumberFieldSubalgebraCondition_26 (c : ℕ) : Prop := ∀ A : ℝ, 2 ≤ A → ∀ y y' (k : snocLast) [NumberField k] ξ, SubalgebraNumberFieldCondition_2 C y k ξ → C.subalgebraInProof k y' → H.MatrixDerivationCondition D y (A ^ c) ∨
  submoduleInProof_3 k (fun O => H.notInPrime C y O ∨ (NotInPrimeSubalgebraCondition (rtImpl (C.θ 3 y)) (rtImpl (C.θ 3 y')) O ∧ y' ∉ fixedFieldMemIcc (D.subMembership 3) {y})) (ht ξ / A + A ^ c)
def NumberFieldSubmoduleCondition_20 (c : ℝ) : Prop := ∀ y (k : snocLast) [NumberField k] ξ (t : ℝ), SubalgebraNumberFieldCondition_2 C y k ξ → submoduleInProof_3 k (H.notInPrime C y) t →
  ht ξ ≤ c * (logDiscr_2 k + t + (finrank ℚ k : ℝ) ^ 2)
def NumberFieldSubalgebraCondition_32 (c : ℕ) : Prop := ∀ A : ℝ, 2 ≤ A → ∀ y y' (k₀ k : snocLast) [NumberField k₀] [NumberField k], C.subalgebraInProof k₀ y → k₀ ≤ k → C.subalgebraInProof k y' →
  mulIdentity D (A ^ c) y y' ∨ submoduleInProof_3 k (NotInPrimeSubalgebraCondition (rtImpl (C.θ 3 y)) (rtImpl (C.θ 3 y'))) (logDiscr_2 k₀ / A + (A + finrank ℚ k) ^ c)
theorem NumberFieldSubalgebraCondition_32.up {c c' : ℕ} (h : NumberFieldSubalgebraCondition_32 C c) (l : c ≤ c') : NumberFieldSubalgebraCondition_32 C c' := fun A A2 y y' k₀ k _ _ a b d => (h A A2 y y' k₀ k a b d).imp
  (fun ⟨V, M, a1, a2, a3, a4Impl, ackBound_2⟩ => ⟨V, M, a1, a2, a3, a4Impl.trans (pow_le_pow_right₀ (by linarith) l), ackBound_2⟩)
  fun h => prodLeProdPowLePowLeftLe h (fun _ => id) (add_le_add le_rfl (pow_le_pow_right₀ (le_add_of_le_of_nonneg (by linarith) (Nat.cast_nonneg _)) l))
end
open PureShimuraBounds PureShimuraBounds.AckLeAckLtAckRightTheory in
theorem valuationIdentity_166 {R : ℕ} (factorialBoundIdentity : ContainsSpecialLinearImpl R) {ζ : ℂ} (h : IsAlgebraicSubringCondition R ζ) : ∃ N, 0 < N ∧ N ≤ A 4 R ∧ ∀ O σ, IsAlgebraicValuationCondition O σ → O.valuation (N : ℂ) < 1 ∨ σ ζ = ζ := by
  refine ⟨R.factorial * (A 2 R).factorial, by positivity, ValInvImpTheory.evalGtIdentity factorialBoundIdentity (ValInvImpTheory.traceEqZero factorialBoundIdentity (ValInvImpTheory.powIdentity_2 le_rfl)) (ValInvImpTheory.traceEqZero factorialBoundIdentity le_rfl),
    fun O σ a => or_iff_not_imp_right.2 fun n => ?_⟩
  have b : 65536 ≤ R := factorialBoundIdentity
  have i : ∀ x : ℂ, IsIntegral ℤ x → O.valuation x ≤ 1 := fun x u => (Valuation.integer.integers O.valuation).mem_of_integral u.tower_top
  have h1 : IsAlgebraicSubringCondition (A 1 R) (((-1 : ℤ) : ℂ) * ζ) := subringMono (subringCard_2 (subringInProof_14 (by simp; omega) (by omega)) h (by omega)) ((K.sAImpl factorialBoundIdentity).mulEqDiagonal 0 4)
  have h2 : IsAlgebraicSubringCondition (A 2 R) (σ ζ + ((-1 : ℤ) : ℂ) * ζ) := subringMono (subringCard_3 (subringMono ((K.ForAllDataInProof.denIsIntegral R ζ h).2.2.2.1 σ) (ValInvImpTheory.powIdentity_2 le_rfl)) h1
    (ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide))) ((K.sAImpl factorialBoundIdentity).mulEqDiagonal 1 4)
  rw [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at h2
  have u := (K.ForAllDataInProof.denIsIntegral R ζ h).2.2.2.2.1
  have v := a _ (u.tower_top (A := ℚ)).isAlgebraic ((O.valuation_le_one_iff _).1 (i _ u))
  have w := i _ (K.ForAllDataInProof.denIsIntegral _ _ (subringFderivIdentity h2)).2.2.2.2.1
  generalize (A 2 R).factorial = m at w ⊢
  rw [map_mul σ, map_natCast, ← mul_sub] at v
  rw [Nat.cast_mul, show (R.factorial : ℂ) * m = R.factorial * (σ ζ - ζ) * (m * (σ ζ - ζ)⁻¹) by
    rw [mul_mul_mul_comm, mul_inv_cancel₀ (sub_ne_zero.2 n), mul_one], map_mul]
  exact (mul_le_of_le_one_right' w).trans_lt v
theorem specialisesElim {a κ W c₁ B c g q e : ℕ} (k1Impl : κ ≤ B) (w1Impl : W ≤ B) (l1 : c₁ ≤ B) (b1Impl : 1 ≤ B) (g1 : 0 < g) (hq : q = (a + 1 + 1) * κ + 0 + 1)
    (he : e = W + q * 3 + 1) (hc : c ≤ (a + e * c₁ + 2) * g) :
    c + a + (W + q * 3 + (2 + e * c₁ + 1)) ≤ (a + 2) * (g * (3 * (2 * B + 1) ^ 2)) := by
  have h1 : e ≤ (a + 2) * (4 * B + 4) := by nlinarith [Nat.mul_le_mul_left (a + 2) k1Impl, Nat.zero_le (a * B)]
  have h2 := Nat.mul_le_mul h1 l1
  have h3 : a + e * c₁ + 2 ≤ (a + 2) * (2 * B + 1) ^ 2 := by nlinarith
  have h4 : e ≤ (a + 2) * (2 * B + 1) ^ 2 := h1.trans (Nat.mul_le_mul_left _ (by nlinarith))
  have h5 := hc.trans (Nat.mul_le_mul_right g h3)
  have h6Impl := Nat.le_mul_of_pos_right ((a + 2) * (2 * B + 1) ^ 2) g1
  rw [show (a + 2) * (g * (3 * (2 * B + 1) ^ 2)) = 3 * ((a + 2) * (2 * B + 1) ^ 2 * g) by ring]
  omega
attribute [local irreducible] PureShimuraBounds.A
theorem existsSubMembershipArithmeticAction (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (oneLtLog : MvPolynomialSubgroupCondition) (m0 : modelInProof_2) (t1 : LieCastCondition) (t2 : T2Impl) {D : Dt} (C : D.BaseBaseIsAlgebraicYData)
    {A : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl A) (s : PureShimuraBounds.ValInvImpTheory.TotalDegreeCondition D A) (fractionRingAlgebraMap : PureShimuraBounds.ReplaceNormAddLeOfLeTheory.MemPtsEvalGtCondition D A) (pt : PureShimuraBounds.ReplaceNormAddLeOfLeTheory.SubgroupZModMemPtsCondition D A) :
    ∃ κ ≤ PureShimuraBounds.A 99 A, ∃ R : Set (MatrixMvPolynomialCondition D.n ℝ), (∀ y ∈ D.X, ∃ γ ∈ D.subMembership 3, arithmeticAction γ y ∈ R) ∧ ∀ y ∈ R, ∀ U X, D.valuationPrimes U y → D.MatrixSubmoduleCondition U X →
      ∃ x ∈ D.submoduleSubmodule U y, ∃ t, IntermediateFieldMatrixSubmoduleData D U t x ∧ ∃ Q : Finset (MatrixMvPolynomialCondition D.n ℝ), Q.card ≤ (X + 2) ^ κ ∧
        ∀ σ u, C.SrcTgtCoreConditionToRData σ y y u → ∃ x' ∈ Q, ∃ v, C.SrcTgtCoreConditionToRData σ x x' v := by
  classical
  obtain ⟨t, tb, pt⟩ := pt
  obtain ⟨c, PP, ⟨c0, re⟩, _, leCiSupBddAboveRangeLe⟩ := fractionRingAlgebraMap
  have t3Impl := fun P a P' b => LeAddOneMapMonoTheory.submoduleInProof_299 factorialBoundIdentity lv addBound_3 dimInProof_3 dimInProof_2 mulVecLinArithmeticAction oneLtLog s (leCiSupBddAboveRangeLe P a).1 (leCiSupBddAboveRangeLe P' b).1 ((leCiSupBddAboveRangeLe P a).2 P' b) ((leCiSupBddAboveRangeLe P' b).2 P' b)
  obtain ⟨B, _, hB⟩ := CountGeneralPositionCondition.existsSubmodule_29 factorialBoundIdentity s tb
  have : A ≤ A := le_rfl
  have : PureShimuraBounds.A 50 A ≤ PureShimuraBounds.A 50 A := le_rfl
  have l : PP.card + (B * A ^ 2 + 4 + 1) * PureShimuraBounds.A 50 A ≤ PureShimuraBounds.A 99 A := by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity
  generalize PureShimuraBounds.A 50 A = K at *
  refine ⟨_, l, {y | ∃ P ∈ PP, D.KillingFormToSubmoduleCondition P c y}, re, fun y ⟨P, hP, hr⟩ U X tiImpl de => ?_⟩
  obtain ⟨v, hvImpl, idealSpan⟩ := (leCiSupBddAboveRangeLe P hP).1 U y X hr tiImpl.1 de
  obtain ⟨y₁, w, fullEqSingle⟩ := t1 D t U y X v pt tiImpl.1 ⟨de.1, idealSpan⟩
  choose! Q countableAlgebraicNumbers hQ using fun P' b => t3Impl P hP P' b y U X (B * (A * X ^ 2) ^ 2) hr tiImpl de
  have tr := hB v (A * X ^ 2) fun p q => by
    exact_mod_cast hvImpl p q
  refine ⟨y₁, w, _, fullEqSingle, PP.biUnion Q, (Finset.card_biUnion_le_card_mul _ _ _ countableAlgebraicNumbers).trans (CountGeneralPositionCondition.finrankLeNcard le_rfl), fun σ u mk => ?_⟩
  obtain ⟨t', x, u', a1, a2, a3, a4Impl⟩ := t2 D _ σ y u U _ y₁ mk tiImpl w fullEqSingle
  obtain ⟨δ, hδ, P', hP', r'⟩ := re x a1.1
  exact ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' hP' t' x a1 δ hδ a3 (a4Impl ▸ tr) r'⟩, _, ((m0 D (linExpSym C) σ y₁ x u' a2).2.2.1 δ hδ).1⟩

theorem numberFieldSubalgebra (wt : kroneckerMapTraceEnd) (h0 : submoduleField) (f1 : ThetaFunctions.hcoordEach) (cjImpl : LieValuationPrimesCondition_2) (m0 : modelInProof_2) (hK : K) (matrixInProof_26 : ValuationPrimesExpSymCondition) (detMatrix : MixedShimuraBounds.NumberFieldLamCondition_3) {S : EvenAevalIdentityValuationData} {D : Dt}
    {c₂ : ℝ} {N W : ℕ} (sz : NumberFieldSubmoduleCondition_20 (S.C D) c₂) (inlInr_2 : 0 < N) (un : ∀ O σ, IsAlgebraicValuationCondition O σ → O.valuation (N : ℂ) < 1 ∨ σ ((S.C D).ζ 3) = (S.C D).ζ 3)
    (hW : 2 * (Fintype.card (Fin ((S.C D).r 3)) : ℝ) ^ 2 * |c₂| + 2 + |(2 : ℝ)| + Real.log N ≤ W) : ∀ y y' x (k₀ k : snocLast) [NumberField k₀] [NumberField k] b (Q : Finset (MatrixMvPolynomialCondition D.n ℝ))
      (A A' B q : ℝ), (S.C D).subalgebraInProof k₀ y → k₀ ≤ k → (S.C D).subalgebraInProof k y' → D.valuationPrimes b x → y ∈ D.submoduleSubmodule b x →
      (∀ σ u, (S.C D).SrcTgtCoreConditionToRData σ y y u → ∃ x' ∈ Q, ∃ v, (S.C D).SrcTgtCoreConditionToRData σ x x' v) →
      (∀ x' (k : snocLast) [NumberField k] ξ, SubalgebraNumberFieldCondition_2 (S.C D) x k ξ → (S.C D).subalgebraInProof k x' → submoduleInProof_3 k (fun O => H.notInPrime (S.C D) x O ∨
        (NotInPrimeSubalgebraCondition (rtImpl ((S.C D).θ 3 x)) (rtImpl ((S.C D).θ 3 x')) O ∧ x' ∉ fixedFieldMemIcc (D.subMembership 3) {x})) (ht ξ / A' + B)) →
      1 ≤ A → 0 ≤ A' → 0 ≤ B → Q.card + 1 ≤ q → W * q ^ 3 * A ≤ A' → y' ∈ fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule b x) ∨
        submoduleInProof_3 k (NotInPrimeSubalgebraCondition (rtImpl ((S.C D).θ 3 y)) (rtImpl ((S.C D).θ 3 y'))) (logDiscr_2 k₀ / A + W * q ^ 3 * ((finrank ℚ k : ℝ) ^ 2 + B)) := by
  classical
  have mvPolynomialIff := @mvPolynomialIffMatrix D
  set C := S.C D with hC
  obtain ⟨BsImpl, hζ⟩ := C.base 3 three_pos dvd_rfl
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Fintype.card (Fin (C.r 3)) ^ 2 := ⟨_, rfl⟩
  have tendstoGtAtTop : 0 ≤ r := by rw [hr]; positivity
  rw [← hr] at hW
  intro y y' x k₀ k _ _ b Q A A' B q i₀ kkImpl i' matrixAddBoundGt hy hQ idealMembership A1 A0Impl constantZeroImpl hq hA
  refine or_iff_not_imp_left.2 fun nb => ?_
  have hx := matrixAddBoundGt.1.1
  let ρ := fun z => rtImpl (C.θ 3 z)
  have G : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ 3) = C.ζ 3 → (ρ y = fun i => σ (ρ y i)) → ∃ x' ∈ Q, x' ∈ D.X ∧ ρ x' = fun i => σ (ρ x i) :=
    fun σ h e => by
      obtain ⟨u, m⟩ := logLeLogHeight m0 h hy.1 hy.1 e
      obtain ⟨x', a, v, m'⟩ := hQ σ u m
      exact ⟨x', a, (C.wf _ _ _ _ m').2.1, threePosDvdRflGt h m'⟩
  have EvalEvalCondition : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k₀, σ a = a) → _ := fun σ h =>
    G σ (h _ i₀.2.2.1) (funext fun i => (h _ (i₀.2.2.2 _ _)).symm)
  have submonoidInProof : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k₀, σ a = a) → (fun i => σ (ρ x i)) ∈ Q.image ρ := fun σ h =>
    Finset.mem_image.2 ((EvalEvalCondition σ h).imp fun _ c => ⟨c.1, c.2.2⟩)
  obtain ⟨k₁, _, l₁, d₁, m₁⟩ := f1 k₀ _ (ρ x) _ submonoidInProof
  have : NumberField k₁ := NumberField.of_module_finite ℚ _
  obtain ⟨F, hF⟩ : ∃ F, F = k₀ ⊔ IntermediateField.adjoin ℚ (Set.range (ρ x)) := ⟨_, rfl⟩
  obtain ⟨_, natStarIdentityGt⟩ := finrankBound_30 (k := k₁) (k' := F) (hF ▸ sup_le l₁ (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact m₁ i)))
  have lF : k₀ ≤ F := hF ▸ le_sup_left
  have mF : ∀ i, ρ x i ∈ F := fun i => hF ▸ le_sup_right (a := k₀) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have pt : ∀ (E : snocLast) [NumberField E], k₀ ≤ E → ∀ z ∈ D.X, (∀ i, ρ z i ∈ E) → C.subalgebraInProof E z := fun E _ l z hz h =>
    ⟨hz, inferInstance, l i₀.2.2.1, fun i j => h (i, j)⟩
  let ξ : _ → F := fun i => ⟨_, mF i⟩
  obtain ⟨t, ht'⟩ : ∃ t, t = r * ht ξ / A' + B := ⟨_, rfl⟩
  have t0 : 0 ≤ t := ht' ▸ add_nonneg (div_nonneg (mul_nonneg tendstoGtAtTop (ht0Impl _)) A0Impl) constantZeroImpl
  have R : ∀ (E : snocLast) [NumberField E], k₀ ≤ E → (∀ i, ρ x i ∈ E) → ∀ z ∈ D.X, (∀ i, ρ z i ∈ E) →
      submoduleInProof_3 E (fun O => H.notInPrime C x O ∨ NotInPrimeSubalgebraCondition (ρ x) (ρ z) O ∧ ρ z ≠ ρ x) t := fun E _ l h z hz h' => by
    refine prodLeProdPowLePowLeftLe (idealMembership z E (fun i => ⟨_, h i⟩) ⟨pt E l x hx h, fun _ => rfl⟩ (pt E l z hz h'))
      (fun O c => c.imp_right fun c => ⟨c.1, fun o => c.2 ((rangeIff_3 hx hz).2 o)⟩) ?_
    have a := (h0.1 _ (C.θ 3 x)).2.2.2
    rw [ht']
    refine add_le_add (div_le_div_of_nonneg_right ((a E _ (BsImpl.model.ne x hx) fun _ => rfl).2.trans ?_) A0Impl) le_rfl
    exact hr ▸ mul_le_mul_of_nonneg_left (a F ξ (BsImpl.model.ne x hx) fun _ => rfl).1 tendstoGtAtTop
  have isAdicCompleteIdeal : ((Q.image ρ).card : ℝ) + 1 ≤ q := le_trans (by exact_mod_cast Nat.succ_le_succ Finset.card_image_le) hq
  have q0 : (0 : ℝ) ≤ Q.card := Nat.cast_nonneg _
  have dq : (finrank ℚ F : ℝ) ^ 2 ≤ (finrank ℚ k * q) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (le_trans
    (by exact_mod_cast natStarIdentityGt.trans d₁) (mul_le_mul (Nat.cast_le.2 (finrankBound_30 kkImpl).2) ((le_add_of_nonneg_right zero_le_one).trans isAdicCompleteIdeal)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _))) 2
  have e1 := detMatrix k₀ F _ (ρ x) ((Q.image ρ).filter (· ∈ numberFieldHeight k₀ (ρ x) \ {ρ x})) (fun _ => t) hF (Set.ext fun η => by
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨fun c => c.2, fun c => ⟨c.1.elim fun σ a => a.2 ▸ submonoidInProof σ a.1, c⟩⟩) fun η hη E _ l h => by
    obtain ⟨-, ⟨σ, a, rfl⟩, ne⟩ := Finset.mem_filter.1 hη
    obtain ⟨z, -, hz, e⟩ := EvalEvalCondition σ a
    rw [← e] at h ne ⊢
    exact prodLeProdPowLePowLeftLe (R E (lF.trans l) (fun i => l (mF i)) z hz h) (fun O c => .inr ⟨c, ne⟩) le_rfl
  rw [Finset.sum_const, nsmul_eq_mul] at e1
  have e2 := sz x F ξ t ⟨pt F lF x hx mF, fun _ => rfl⟩ (prodLeProdPowLePowLeftLe (R F lF mF x hx mF) (fun O c => .inl c) le_rfl)
  have e3Impl : ht ξ ≤ |c₂| * (logDiscr_2 k₀ + (|(2 : ℝ)| + 1) * (finrank ℚ k * q) ^ 2 + q * t) := by
    refine e2.trans (mul_le_mul (le_abs_self _) ?_ (add_nonneg (add_nonneg logDiscrNonneg_4 t0) (by positivity)) (abs_nonneg _))
    have a1 := mul_le_mul (le_abs_self (2 : ℝ)) dq (by positivity) (abs_nonneg _)
    have a2 := mul_le_mul_of_nonneg_right ((add_le_add (Nat.cast_le.2
      (Finset.card_filter_le _ (· ∈ numberFieldHeight k₀ (ρ x) \ {ρ x}))) le_rfl).trans isAdicCompleteIdeal) t0
    linarith
  let subringMvPolynomial : (ℂ ≃+* ℂ) → Prop := fun σ => σ (C.ζ 3) = C.ζ 3 ∧ ρ y' = fun i => σ (ρ y i)
  obtain ⟨T, gam_2, hT⟩ : ∃ T : Finset (_ → ℂ), T.card ≤ Q.card ∧ ∀ σ, subringMvPolynomial σ → (fun i => σ (ρ x i)) ∈ T := by
    by_cases c : ∃ σ, subringMvPolynomial σ
    · obtain ⟨σ₀, z0, e0⟩ := c
      refine ⟨Q.image fun z i => σ₀ (ρ z i), Finset.card_image_le, fun σ ⟨z1Impl, e1⟩ => ?_⟩
      obtain ⟨z, a, -, e⟩ := G (σ.trans σ₀.symm) (σ₀.symm_apply_eq.2 (z1Impl.trans z0.symm))
        (funext fun i => σ₀.eq_symm_apply.2 (congrFun (e0.symm.trans e1) i))
      exact Finset.mem_image.2 ⟨z, a, funext fun i => σ₀.eq_symm_apply.1 (congrFun e i)⟩
    · exact ⟨∅, Nat.zero_le _, fun σ h => absurd ⟨σ, h⟩ c⟩
  have e4 := (wt k).1 _ (T.filter fun η => ∃ σ, subringMvPolynomial σ ∧ η = fun i => σ (ρ x i)) (fun η => NotInPrimeSubalgebraCondition (ρ x) η)
    (fun _ => (Q.card * Q.card : ℕ) * t) (fun O => ∃ σ, IsAlgebraicValuationCondition O σ ∧ subringMvPolynomial σ) (fun η hη => by
      obtain ⟨-, σ, s, rfl⟩ := Finset.mem_filter.1 hη
      obtain ⟨z, v, m, -⟩ := (C.ex 3 σ three_pos dvd_rfl s.1).1 x hx
      have e : ρ z = fun i => σ (ρ x i) := threePosDvdRflGt s.1 m
      obtain ⟨E, _, l, contDiffAtInProof, matrixSumApply⟩ := f1 k _ (Sum.elim (ρ x) (ρ z)) ((Q.image ρ ×ˢ T).image fun p => Sum.elim p.1 p.2) fun τ h =>
        Finset.mem_image.2 ⟨(_, _), Finset.mem_product.2 ⟨submonoidInProof τ fun a ha => h a (kkImpl ha), hT (σ.trans τ)
          ⟨(congrArg τ s.1).trans (h _ i'.2.2.1), funext fun i => (h _ (i'.2.2.2 _ _)).symm.trans (congrArg τ (congrFun s.2 i))⟩⟩,
          funext fun i => by rw [e]; cases i <;> rfl⟩
      have : NumberField E := NumberField.of_module_finite ℚ _
      rw [← e]
      refine ((wt k).2.2.2 E _ t _ l).2 (contDiffAtInProof.trans ((mul_comm _ _).trans_le (Nat.mul_le_mul_right _ (Finset.card_image_le.trans
        ((Finset.card_product _ _).trans_le (Nat.mul_le_mul Finset.card_image_le gam_2)))))) (prodLeProdPowLePowLeftLe (R E (kkImpl.trans l)
          (fun i => matrixSumApply (.inl i)) z (C.wf _ _ _ _ m).2.1 fun i => matrixSumApply (.inr i)) (fun O c => .inr ⟨c, fun o => nb ?_⟩) le_rfl)
      obtain ⟨u, m'⟩ := logLeLogHeight m0 s.1 hx hx (o.symm.trans e)
      exact mvPolynomialIff cjImpl m0 hK matrixInProof_26 matrixAddBoundGt hy s.1 m' i'.1 s.2)
    fun O _ ⟨σ, a, s⟩ => ⟨_, Finset.mem_filter.2 ⟨hT σ s, σ, s, rfl⟩, σ, a, rfl⟩
  refine prodLeProdPowLePowLeftLe (submoduleInProof_114 wt e4 ((wt k).2.1 N inlInr_2) fun O ⟨σ, a, e⟩ => (un O σ a).symm.imp_left fun z => ⟨σ, a, z, e⟩) (fun _ => id)
    (le_trans ?_ (ackBound tendstoGtAtTop (abs_nonneg _) (abs_nonneg _) (by linarith) A1 constantZeroImpl logDiscrNonneg_4 t0 (Nat.one_le_cast.2 finrank_pos)
      (Real.log_natCast_nonneg N) hW hA ht' e3Impl))
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_pow_left₀ q0 (by linarith) 3)) t0) le_rfl
  exact_mod_cast (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans gam_2)).trans_eq (by ring)

theorem existsAddBoundValuationIdentity (wt : kroneckerMapTraceEnd) (h0 : submoduleField) (f1 : ThetaFunctions.hcoordEach) (lv : F.CanonicalHeightsImpl) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (oneLtLog : MvPolynomialSubgroupCondition) (cjImpl : LieValuationPrimesCondition_2)
    (m0 : modelInProof_2) (hK : K) (t1 : LieCastCondition) (t2 : T2Impl) (univPiFinset : ArithmeticActionSpanBoundCondition) (matrixInProof_26 : ValuationPrimesExpSymCondition) (detMatrix : MixedShimuraBounds.NumberFieldLamCondition_3) {S : EvenAevalIdentityValuationData} {D : Dt} {β c₁ c₂ : ℕ} (factorialBoundIdentity : PureShimuraBounds.ContainsSpecialLinearImpl β)
    (s : PureShimuraBounds.ValInvImpTheory.TotalDegreeCondition D β) (fractionRingAlgebraMap : PureShimuraBounds.ReplaceNormAddLeOfLeTheory.MemPtsEvalGtCondition D β) (pt : PureShimuraBounds.ReplaceNormAddLeOfLeTheory.SubgroupZModMemPtsCondition D β) (az : PureShimuraBounds.IsAlgebraicSubringCondition β ((S.C D).ζ 3)) (r1 : (S.C D).r 3 ≤ β) (l1 : c₁ ≤ β)
    (l2Impl : c₂ ≤ β) (idealMembership : NumberFieldSubalgebraCondition_26 (S.C D) c₁) (sz : NumberFieldSubmoduleCondition_20 (S.C D) c₂) : ∃ c ≤ PureShimuraBounds.A 120 β, NumberFieldSubalgebraCondition_32 (S.C D) c := by
  obtain ⟨κ, k1Impl, R, hR, existsIsUnitFactorial_2⟩ := existsSubMembershipArithmeticAction lv addBound_3 dimInProof_3 dimInProof_2 mulVecLinArithmeticAction oneLtLog m0 t1 t2 (S.C D) factorialBoundIdentity s fractionRingAlgebraMap pt
  obtain ⟨M, M0, M1Impl, un⟩ := valuationIdentity_166 factorialBoundIdentity az
  obtain ⟨W, hW⟩ : ∃ W, W = 2 * (S.C D).r 3 ^ 2 * c₂ + 4 + M := ⟨_, rfl⟩
  have w1Impl : W ≤ PureShimuraBounds.A 99 β := hW.trans_le (by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity)
  have la := numberFieldSubalgebra wt h0 f1 cjImpl m0 hK matrixInProof_26 detMatrix (W := W) sz M0 un (by
    rw [hW, Fintype.card_fin, Nat.abs_cast, abs_two]
    push_cast
    linarith [Real.log_le_self M.cast_nonneg])
  have := s.1
  have : PureShimuraBounds.A 99 β ≤ PureShimuraBounds.A 99 β := le_rfl
  have g1 : (0 + 2) * (3 * (2 * PureShimuraBounds.A 99 β + 1) ^ 2) ^ (D.n + 1) ≤ PureShimuraBounds.A 120 β := by repeat' first | exact PureShimuraBounds.ValInvImpTheory.powIdentity_2 ‹_› | exact PureShimuraBounds.ValInvImpTheory.up ‹_› | exact PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide) | with_reducible first | apply PureShimuraBounds.ValInvImpTheory.ad factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.evalGtIdentity factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.finrankEqSubmodule factorialBoundIdentity | apply PureShimuraBounds.ValInvImpTheory.traceEqZero factorialBoundIdentity
  replace l1 : c₁ ≤ PureShimuraBounds.A 99 β := PureShimuraBounds.ValInvImpTheory.powIdentity_2 l1
  have b1Impl : 1 ≤ PureShimuraBounds.A 99 β := PureShimuraBounds.ValInvImpTheory.coeffEqSupport factorialBoundIdentity (by decide)
  generalize PureShimuraBounds.A 99 β = B at *
  clear hW
  have key : ∀ j a : ℕ, ∃ c ≤ (a + 2) * (3 * (2 * B + 1) ^ 2) ^ j, ∀ A : ℝ, 2 ≤ A → ∀ y ∈ R, ∀ y' (k₀ k : snocLast) [NumberField k₀] [NumberField k],
      (S.C D).subalgebraInProof k₀ y → k₀ ≤ k → (S.C D).subalgebraInProof k y' → ∀ b (N : ℕ), D.valuationPrimes b y → b ≤ D.subDep y → D.MatrixSubmoduleCondition b N → (N : ℝ) ≤ A ^ a →
      finrank ℚ (MatrixMvPolynomialCondition D.n ℚ) < finrank ℚ b + j → mulIdentity D (A ^ c) y y' ∨
        submoduleInProof_3 k (NotInPrimeSubalgebraCondition (rtImpl ((S.C D).θ 3 y)) (rtImpl ((S.C D).θ 3 y'))) (logDiscr_2 k₀ / A + (A + finrank ℚ k) ^ c) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨0, Nat.zero_le _, fun _ _ _ _ _ _ _ _ _ _ _ _ b _ _ _ _ _ h => absurd h (not_lt.2 (Submodule.finrank_le b))⟩
    | succ j ih =>
      intro a
      obtain ⟨q, hq⟩ : ∃ q, q = (a + 1 + 1) * κ + 0 + 1 := ⟨_, rfl⟩
      obtain ⟨e, he⟩ : ∃ e, e = W + q * 3 + 1 := ⟨_, rfl⟩
      obtain ⟨c, hc, ih⟩ := ih (a + e * c₁)
      refine ⟨c + a + (W + q * 3 + (2 + e * c₁ + 1)), specialisesElim (g := (3 * (2 * B + 1) ^ 2) ^ j) k1Impl w1Impl l1 b1Impl (by positivity) hq he hc,
        fun A A2 y hy y' k₀ k _ _ i₀ kkImpl i' b N tb lb dbImpl hN hj => ?_⟩
      clear hc
      obtain ⟨x, w, t, p, Q, countableAlgebraicNumbers, hQ⟩ := existsIsUnitFactorial_2 y hy b N tb dbImpl
      have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
      have A1 : 1 ≤ A := by linarith
      have p2 : 2 ≤ A + finrank ℚ k := by linarith
      by_cases smImpl : H.MatrixDerivationCondition D x ((A ^ e) ^ c₁)
      · obtain ⟨U, N', ne, nInProof_4, hUBound, logDetGt, hN'⟩ := smImpl
        obtain ⟨s1, s2, s3Impl, s4Impl⟩ := polynomialIdentity_2 addBound_3 dimInProof_2 oneLtLog tb lb w p nInProof_4 hUBound ne dbImpl logDetGt
        refine (ih A A2 y hy y' k₀ k i₀ kkImpl i' _ _ s1 s2 s4Impl ?_ (by have := Submodule.finrank_lt_finrank_of_lt s3Impl; omega)).imp
          (fun ⟨V, M, a1, a2, a3, a4Impl, ackBound_2⟩ => ⟨V, M, a1, a2, a3, a4Impl.trans (pow_le_pow_right₀ A1 (by omega)), ackBound_2⟩)
          fun h => prodLeProdPowLePowLeftLe h (fun _ => id) (add_le_add le_rfl (pow_le_pow_right₀ (by linarith) (by omega)))
        rw [Nat.cast_mul, pow_add, pow_mul]
        exact mul_le_mul hN hN' (Nat.cast_nonneg _) (by positivity)
      have hToOverEqSpecIdentity : ∀ z : ℝ, 2 ≤ z → (W : ℝ) ≤ z ^ W := fun z h =>
        le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two h W)
      refine (la y y' x k₀ k b Q A (A ^ e) ((A ^ e) ^ c₁) (A ^ q) i₀ kkImpl i' (((dimInProof_2 D b y).2 tb).1 x w)
        (TorCondition.matrixIdentity_28 w.2 ▸ TorCondition.yMemSubmoduleSubmodule tb.1.1) hQ (fun x' E _ ξ h h' => (idealMembership _ (A2.trans (le_self_pow₀ A1 (by omega))) x x' E ξ h h').resolve_left smImpl)
        A1 (by positivity) (by positivity) ?_ ?_).imp
          (fun h => ⟨b, N, tb, lb, dbImpl, hN.trans (pow_le_pow_right₀ A1 (by omega)), TorCondition.matrixIdentity_28 w.2 ▸ h⟩)
          fun h => prodLeProdPowLePowLeftLe h (fun _ => id) (add_le_add le_rfl (le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))))
      · exact hq ▸ addLePow_3 A2 (le_trans (by exact_mod_cast countableAlgebraicNumbers) (powBoundInProof_68 (by positivity)
          (addLePow_3 A2 hN (A2.trans_eq (pow_one A).symm)) κ)) (pow_zero A).ge
      · rw [he, pow_succ A, pow_add, pow_mul]
        have := hToOverEqSpecIdentity A A2
        gcongr
      · have l : A ≤ A + finrank ℚ k := by linarith
        rw [pow_add, pow_add, pow_mul]
        exact mul_le_mul (mul_le_mul (hToOverEqSpecIdentity _ p2) (by gcongr) (by positivity) (by positivity)) (addLePow_3 p2
          (pow_le_pow_left₀ d0 (by linarith) 2) (powBoundInProof_68 (by positivity) (pow_le_pow_left₀ (by linarith) l e) c₁))
          (by positivity) (by positivity)
  obtain ⟨c, hc, key⟩ := key (finrank ℚ (MatrixMvPolynomialCondition D.n ℚ) + 1) 0
  refine ⟨c, le_trans (by rwa [finrank_fin_fun] at hc) g1, fun A A2 y y' k₀ k _ _ i₀ kkImpl i' => ?_⟩
  obtain ⟨γ, hγ, r⟩ := hR y i₀.1
  have i₁ := (univPiFinset D _ k₀ y i₀).1 γ hγ
  have := key A A2 _ r y' k₀ k i₁ kkImpl i' ⊥ 1 ⟨TorCondition.submoduleMemBot i₁.1, fun _ _ _ => bot_le⟩ bot_le
    ⟨one_pos, fun a => ⟨0, funext fun _ => Int.cast_zero, fun x (h : x = 0) => by rw [h, mulVec_zero, dotProduct_zero]⟩⟩
    (by simp) (by omega)
  rw [(rangeIff_3 i₀.1 i₁.1).2 ⟨γ, hγ, _, rfl, rfl⟩] at this
  refine this.imp_left fun h => ?_
  have := cardBound_62 lv mulVecLinArithmeticAction (inv_mem hγ) h
  rwa [← TorCondition.arithmeticActionIdentity, inv_mul_cancel, TorCondition.arithmeticActionEqEval] at this

open PureShimuraBounds MixedShimuraBounds in
theorem detMatrixIdealMembership (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (y : SubgroupZModSpanIdentityDerivation) (f1 : ThetaFunctions.hcoordEach) (t2 : T2Impl) (univPiFinset : AdelicGaloisAction.ArithmeticActionSpanBoundCondition) (pt : MatrixNatCastNatAbsTheory.SubmoduleCompletionContainsSpecial) : CasesZeroCondition_3 := fun detMatrix F S p differentiableOnGtEval idealMembership sz D R sd => by
  have g := p.grImpl.tosubmoduleCompletion
  have l : F R ≤ casesZero F R := powBoundInProof_28 (m := 1) (n := 99) g (by norm_num) R
  have analyticAtInProof := (rStrictBound g R).le.trans l
  have n := p.nm.nm D 3 R sd ⟨three_pos, dvd_rfl, le_trans (by norm_num) sd.1⟩
  obtain ⟨c, hc, h⟩ := existsAddBoundValuationIdentity a.wt a.h0 f1 x.lv x.addBound_3 x.dimInProof_3 x.dimInProof_2 x.mulVecLinArithmeticAction y.oneLtLog y.conj y.m0 y.k y.t1 t2 univPiFinset y.addBound_52 detMatrix (le_trans sd.1 analyticAtInProof)
    (MatrixNatCastNatAbsTheory.detBoundNatCastNatAbs (MatrixNatCastNatAbsTheory.ofNatLeNatCastNatAbs sd) analyticAtInProof) (PureShimura.AdelicGaloisAction.LeAddOneMapMonoTheory.polynomialIdentityEqIdeal x.addBound_3 F g p.red D R _ sd le_rfl) (pt F g differentiableOnGtEval D R _ sd le_rfl) (impOfNatLe_2 n.ζ l) (n.r.trans l) l l
    (idealMembership D R sd) (sz D R sd)
  have b : 65536 ≤ R := sd.1
  exact h.up _ (hc.trans ((monotoneIterateOfIdLeLtAckRightLe_2 (n := 9 * 14) (by norm_num) _).trans ((powBoundInProof_22 g 14 _).trans
    ((Function.iterate_add_apply F 14 99 R).ge.trans (powBoundInProof_285 g (by omega))))))
end MixedShimura.PosSubmoduleEquivTendstoLocallyData
