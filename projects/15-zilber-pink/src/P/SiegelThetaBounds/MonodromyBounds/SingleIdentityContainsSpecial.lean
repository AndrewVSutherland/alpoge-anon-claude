import P.SiegelThetaBounds.MonodromyBounds.ProofCondition
import P.SiegelThetaBounds.MonodromyBounds.IsNoetherianRingIsAlgebraicCondition
import P.SiegelThetaBounds.ThetaMapImages.WithReducibleLtAckRight

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.H.U.addCasesSym
open Matrix Complex SiegelModularVarieties.IntegralClosureBounds SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition
open MvPolynomial (aeval)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open SiegelModularVarieties.GaloisOrbitLemmas (IsAlgebraicValuationCondition)
open OptimalSubvarieties.ThetaGaloisOrbits (ht submoduleInProof_3)
open MixedShimura.R (valuationSubringInProof)
open NumberField PureShimura.H.MonicScaleRootsIffCoeffScaleRootsTheory Height Module
attribute [local irreducible] PureShimuraBounds.A SiegelOptimalBounds.E
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {ζ : ℂ} {m m₀ c : ℕ}
theorem subalgebraIdentity_25 (uniformPoints_3 : SubringSpanBoundCondition) (fr : PureShimuraBounds.IdealMvPolynomialCondition_6.ValuationSubringValuationCondition_3 C ζ m₀ c) (z : IsIntegralSubgroupCondition C ζ) : ∀ (I : CardZModCondition C m) x S X σ₁ u₁, RelativeInequalityAt I ζ x S → Is I X S →
    I.t → (∀ i, IsAlgebraic ℚ (S i)) → C.SrcTgtCoreConditionToRData σ₁ (x false) (x true) u₁ → ∀ l Y (Λ : Ls C ζ m₀ l Y), 0 < l → 2 ≤ Y →
    ∃ M : ℕ, 0 < M ∧ M ≤ 2 ^ Y ^ c ∧ ∀ v, MixedShimura.TwoNegPosLieSubalgebraData C (x false) v → ∃ v', ∀ (O : ValuationSubring ℂ) σ,
      O.valuation (M : ℂ) = 1 → (∀ i, S i ∈ O) → IsAlgebraicValuationCondition O σ → σ ζ = ζ → (∀ c, σ (S (I.u false c)) = S (I.u true c)) →
      subalgebraInProof_6 I Λ (fractionRingAlgebraMap l v) v' X x S O true := by
  intro I x S X σ₁ u₁ hat his t alg m1 l Y Λ analyticAtInProof hMap_6
  obtain ⟨M, M0, M1Impl, fr⟩ := fr l Y Λ hMap_6 _ (hat.2 true).1 _ (hat.2 true).2.1
  obtain ⟨u', m', i⟩ := C.inv _ _ _ _ m1
  refine ⟨M, M0, M1Impl, fun v aevalIff_3 => ⟨fractionRingAlgebraMap l (u₁ l) * fractionRingAlgebraMap l v * fractionRingAlgebraMap l (u' l), fun O σ valuationInProof_88 hO valuationLtOne_6 e f g rel => ?_⟩⟩
  obtain ⟨a1, a2, a3⟩ := hat.2 false
  obtain ⟨b1Impl, b2Impl, b3Impl⟩ := hat.2 true
  obtain ⟨u, mk⟩ := uniformPoints_3 D C ζ z σ I.c₀ _ a1 _ b1Impl a2 e fun c => by rw [← a3, ← b3Impl, f]
  obtain ⟨g', r, h⟩ := Λ.overSpec σ _ _ u e mk
  obtain ⟨T, q, A, -, A0Impl, hT⟩ := his.1
  obtain rfl : g' = g := Subtype.ext (Equiv.ext fun ω => fr O valuationInProof_88 (fun c => b3Impl c ▸ hO _) ⟨T, q, by
      simp only [← b3Impl]
      exact SiegelModularVarieties.InrInlCondition.oneIdentity_33 _ ((O.valuation_le_one_iff _).2 (prod_mem fun c _ => hO _)) ((O.valuation_le_one_iff _).2 (hO (I.χ true)))
        (by rw [mul_comm, hT, A0Impl t, pow_zero, map_one])⟩ _ _ fun a => by
    have b := subringMembership_18 (Λ := Λ) hat false (a, ω)
    have := O.valuation.map_add_lt (valuationLtOne_6 _ (isAlgebraicInProof_19 alg b) (aMemO.1 b O hO)) (rel (a, ω))
    rwa [sub_add_sub_cancel, show σ (Λ.U I.c₀ (x false) (a, ω)) = Λ.U I.c₀ (x true) (a, g'.1 ω) from h _ _ _] at this)
  have i1Impl := matrixSubEqZeroEq_2 (i l analyticAtInProof)
  have i2Impl := matrixSubEqZeroEq_2 (aevalIff_3 _ _ (C.mul _ _ _ _ _ _ _ mk m') l analyticAtInProof)
  simp only [mulIdentity_25] at i1Impl i2Impl
  rw [r, mul_assoc, mul_assoc, ← i2Impl, ← mul_assoc, ← mul_assoc,
    mul_eq_one_comm.1 (i1Impl.trans (Matrix.map_one _ Int.cast_zero Int.cast_one)), one_mul]
theorem numberFieldValuationSubring (uniformPoints_3 : SubringSpanBoundCondition) (fr : PureShimuraBounds.IdealMvPolynomialCondition_6.ValuationSubringValuationCondition_3 C ζ m₀ c) (hJImpl : SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldValuationSubringCondition) (z : IsIntegralSubgroupCondition C ζ) (e : submoduleSubmoduleZMod (C.r 3) Empty ↪ Fin m) {a : ℕ} (ho : IsOpenAnalyticOnNhdCondition a ζ) :
    ∀ y x' (k k' : snocLast) [NumberField k'] (η : ℝ) c₀ T c₁ (s : valuationSubringInProof) (B : ℕ), C.subalgebraInProof k y → C.subalgebraInProof k x' → 0 ≤ η →
    (∀ c (σ : ℂ ≃+* ℂ), CoeffWeightedHomogeneousComponent η (σ (totalDegreeEqAeval (C.θ 3) c₀ y c))) → k ≤ k' → ζ ∈ k' → finrank ℚ k' ≤ B * finrank ℚ k → C.θ 3 y c₀ ≠ 0 →
    T ∈ C.𝒯 3 → m * ((C.r 3 + 6) * (a + 1)) ≤ B → (∃ O, s O) →
    (∀ O, s O → IsNoetherianRingIsAlgebraicCondition ζ (totalDegreeEqAeval (C.θ 3) c₀ y) (totalDegreeEqAeval (C.θ 3) c₀ x') T c₁ O) → submoduleResidueField C ζ m₀ m c B η k y s := by
  have subalgebraIdentity_2 := subalgebraIdentity_25 (m := m) uniformPoints_3 fr z
  rintro y x' k k' _ η c₀ T c₁ s B hinImpl hin' hValuePos_3 hs le aevalIdentity_14 rk n0 hT hB ⟨O₁, hp₁⟩ hQ
  obtain ⟨τ, -, f1, f2, f3Impl, f4, -⟩ := hQ O₁ hp₁
  obtain ⟨u₁, m1⟩ := uniformPoints_3 D C ζ z τ c₀ y hinImpl.1 x' hin'.1 n0 f1 f2
  have hPowIdentity_18 : ∀ c, totalDegreeEqAeval (C.θ 3) c₀ y c ∈ k' := fun c => le (hinImpl.2.2.2 c c₀)
  have hHinIdentity : ∀ c, totalDegreeEqAeval (C.θ 3) c₀ x' c ∈ k' := fun c => le (hin'.2.2.2 c c₀)
  obtain ⟨u, u1, primrecGtUnpair⟩ : ∃ u : Bool → Fin (C.r 3) → k', (∀ c, (u false c : ℂ) = totalDegreeEqAeval (C.θ 3) c₀ y c) ∧
      ∀ c, (u true c : ℂ) = totalDegreeEqAeval (C.θ 3) c₀ x' c := ⟨fun j c => cond j ⟨_, hHinIdentity c⟩ ⟨_, hPowIdentity_18 c⟩, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨y', yz, hOrd_3, hOrd_4, hLogBound_4, hOrd_5, -, -, hallImpl⟩ := imLmEqReLm e c₀ true (u false c₁ - u true c₁) ⟨ζ, aevalIdentity_14⟩
    (fun j => (∏ c ∈ T, u j c)⁻¹) u (fun c => (u false c - u true c) / (u false c₁ - u true c₁)) (fun _ => 0) Empty.elim
  have z0 : u false c₁ - u true c₁ ≠ 0 := sub_ne_zero.2 fun e => f3Impl (by rw [← primrecGtUnpair, ← e, u1])
  have p1 : ((∏ c ∈ T, u false c : k') : ℂ) = ∏ c ∈ T, totalDegreeEqAeval (C.θ 3) c₀ y c := by simp [u1]
  have p2 : ∀ σ : ℂ ≃+* ℂ, (∀ c, σ (totalDegreeEqAeval (C.θ 3) c₀ y c) = totalDegreeEqAeval (C.θ 3) c₀ x' c) →
      ((∏ c ∈ T, u true c : k') : ℂ) = σ (∏ c ∈ T, totalDegreeEqAeval (C.θ 3) c₀ y c) := fun σ h => by simp [primrecGtUnpair, h]
  have p0 : ∏ c ∈ T, totalDegreeEqAeval (C.θ 3) c₀ y c ≠ 0 := fun e => by simp [e] at f4
  have hat : RelativeInequalityAt (elimCond e c₀ true) ζ (cond · x' y) fun i => y' i := ⟨by simp only [hOrd_3], Bool.forall_bool.2
    ⟨⟨hinImpl.1, n0, fun c => by simp only [hLogBound_4, u1]; rfl⟩, hin'.1, (PowFstPowSndTheory.iffThreePosDvdRfl z f1 m1 c₀).1.1 n0, fun c => by simp only [hLogBound_4, primrecGtUnpair]; rfl⟩⟩
  have his : ∀ X, Is (elimCond e c₀ true) X y' := fun X => ⟨⟨T, hT, 0, Nat.zero_le _, fun _ => rfl, fun j => by
      simp only [hOrd_4, hLogBound_4, pow_zero]
      refine inv_mul_cancel₀ fun h => p0 ?_
      cases j
      exacts [p1.symm.trans (congrArg Subtype.val h), (map_eq_zero τ).1 ((p2 τ f2).symm.trans (congrArg Subtype.val h))]⟩,
    fun _ => ⟨⟨c₁, by rw [yz, hLogBound_4, hLogBound_4]⟩, fun c => by rw [yz, hLogBound_4, hLogBound_4, hOrd_5, mul_div_cancel₀ _ z0]⟩, fun h => absurd rfl h⟩
  have d0 := Nat.cast_nonneg (α := ℝ) (finrank ℚ k')
  obtain ⟨H, expInProof_149, hH2⟩ : ∃ H : ℝ, finrank ℚ k' * (η + a + 1) ≤ H ∧ m * ((C.r 3 + 6) * H) ≤ finrank ℚ k' * (B * (η + 1)) :=
    ⟨finrank ℚ k' * ((a + 1) * (η + 1)), mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg a.cast_nonneg hValuePos_3]) d0, by
      have : ((m * ((C.r 3 + 6) * (a + 1)) : ℕ) : ℝ) ≤ B := Nat.cast_le.2 hB
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (by positivity)) d0)
      push_cast; ring⟩
  have d1 := mul_nonneg d0 hValuePos_3
  have d2 := mul_nonneg d0 a.cast_nonneg
  have hu : ∀ j c, logHeight₁ (u j c) ≤ H := Bool.forall_bool.2 ⟨fun c => (hs c (.refl ℂ) k' _ (u1 c)).trans (by linarith),
    fun c => (hs c τ k' _ ((primrecGtUnpair c).trans (f2 c).symm)).trans (by linarith)⟩
  have hd : ∀ c, logHeight₁ (u false c - u true c) ≤ 3 * H := fun c => by
    have a := haddImpl (H := H) (by linarith) (u false c) (-u true c)
    rw [logHeight₁_neg, ← sub_eq_add_neg] at a
    linarith [hu false c, hu true c]
  have H0 : 0 ≤ H := by linarith
  have H1 := mul_nonneg (C.r 3).cast_nonneg H0
  choose σ valuationLtOne_6 g1 g2 _ un mem valuationBound using hQ
  have lt : ∀ (O : ValuationSubring ℂ) h, ∀ b ∈ k', b ∈ O → O.valuation (b - σ O h b) < 1 := fun O h b c d => by
    rw [Valuation.map_sub_swap]; exact valuationLtOne_6 O h b (SiegelModularVarieties.hPowIdentity_8.isAlgebraicInProof _ c) d
  have nonnegativeLtOne : ∀ O, s O → ∀ c, O.valuation (totalDegreeEqAeval (C.θ 3) c₀ y c - totalDegreeEqAeval (C.θ 3) c₀ x' c) < 1 := fun O h c =>
    g2 O h c ▸ lt O h _ (hPowIdentity_18 c) (mem O h c)
  have wyImpl : ∀ O, s O → ∀ i, (y' i : ℂ) ∈ O := fun O h => by
    have zilberPinkConjectureEqToL := fun c => (O.valuation_le_one_iff _).1 (nonnegativeLtOne O h c).le
    refine hallImpl (fun x => (x : ℂ) ∈ O) (zero_mem _) (by simpa [u1, primrecGtUnpair] using zilberPinkConjectureEqToL c₁) (SiegelModularVarieties.hPowIdentity_8.isIntegralGtPow _ z.1) (fun j => ?_)
      (Bool.forall_bool.2 ⟨fun c => u1 c ▸ mem O h c, fun c => by simpa [primrecGtUnpair] using sub_mem (mem O h c) (zilberPinkConjectureEqToL c)⟩) (fun c => ?_)
      (fun _ => zero_mem _) (·.elim) <;> rw [← ValuationSubring.valuation_le_one_iff]
    · have := lt O h _ (prod_mem fun c _ => hPowIdentity_18 c) (prod_mem (t := T) fun c _ => mem O h c)
      cases j <;> rw [IntermediateField.coe_inv, map_inv₀]
      · rw [p1, un O h, inv_one]
      · rw [p2 _ (g2 O h), ← sub_sub_cancel (∏ c ∈ T, totalDegreeEqAeval (C.θ 3) c₀ y c) (σ O h _),
          Valuation.map_sub_eq_of_lt_left _ (this.trans_eq (un O h).symm), un O h, inv_one]
    · simpa [u1, primrecGtUnpair] using div_le_one_of_le₀ (valuationBound O h c) zero_le
  refine ⟨elimCond e c₀ true, (cond · x' y), k', ‹_›, y', le, rfl, hat, by rwa [yz], rk, heightLogHeight (hallImpl (logHeight₁ · ≤ (C.r 3 + 6) * H)
      (by rw [logHeight₁_zero]; linarith) (by linarith [hd c₁])
      ((heightLeFinrank_5 _ (one_mem _) one_ne_zero (isIntegralOneNumberField.mono a.cast_nonneg) (by rwa [one_mul])).trans (by linarith))
      (fun j => by rw [logHeight₁_inv]; linarith [heightLeMul (hu j) H0 T]) (fun j c => by linarith [hu j c])
      (fun c => by linarith [hd c, hd c₁, heightBound_4 (u false c - u true c) (u false c₁ - u true c₁)])
      (fun _ => by rw [logHeight₁_zero]; linarith) (·.elim)) hH2, fun P _ => ⟨his P, fun O h => ⟨wyImpl O h,
      by simpa [yz, u1, primrecGtUnpair] using nonnegativeLtOne O h c₁⟩, fun l Y Λ lp _ hMap_6 => ?_⟩⟩
  obtain ⟨M, M0, M1Impl, hM⟩ := subalgebraIdentity_2 _ _ _ P τ u₁ hat (impGt (algebraMap k' ℂ) (his P) le_rfl) rfl
    (fun i => SiegelModularVarieties.hPowIdentity_8.isAlgebraicInProof _ (y' i).2) m1 l Y Λ lp.pos hMap_6
  refine ⟨M, M0, M1Impl.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)),
    fun v aevalIff_3 => (hM v aevalIff_3).imp fun v' hM O O' h _ n e' => ?_⟩
  obtain ⟨σ', hOrd_6, hσ'⟩ := hJImpl k' O O' (σ O h) e'.symm (valuationLtOne_6 O h)
  exact hM O' σ' (comapIffValuation_3 e' n) (fun i => (e'.ge (wyImpl O h i) : y' i ∈ O'.comap (algebraMap k' ℂ))) hOrd_6
    ((hσ' _ aevalIdentity_14 ((g1 O h).symm ▸ aevalIdentity_14)).trans (g1 O h)) fun c => by
      simp only [hLogBound_4, u1, primrecGtUnpair, hσ' _ (hPowIdentity_18 c) ((g2 O h c).symm ▸ hHinIdentity c), g2 O h c]
theorem singleIdentityContainsSpecial (wt : OptimalSubvarieties.ThetaGaloisOrbits.kroneckerMapTraceEnd) (h0 : OptimalSubvarieties.ThetaGaloisOrbits.submoduleField) (zeta : PureShimuraBounds.IdealMvPolynomialCondition_6.ContainsSpecialLinearIsIntegral) (fr : PureShimuraBounds.IdealMvPolynomialCondition_6.RangeGenCondition) (uniformPoints_3 : SubringSpanBoundCondition) (hJImpl : SiegelModularVarieties.GaloisOrbitLemmas.NumberFieldValuationSubringCondition) : MixedShimuraBounds.R.ProofCondition true := by
  intro D C ζ z m₀ R zeroLocusGt b0Impl
  have singleIdentity := PureShimuraBounds.IdealMvPolynomialCondition_6.singleIdentity
  classical
  have factorialBoundIdentity : SiegelOptimalBounds.ContainsSpecialLinearImpl R := zeroLocusGt.1
  have colIdentity := zeroLocusGt.2.1
  obtain ⟨a, matrixInProof_10, a0, ho, fx, detIdentity_2⟩ := zeta ζ R factorialBoundIdentity z.1 zeroLocusGt.2.2.1
  have cl := numberFieldValuationSubring uniformPoints_3 (fr D C ζ z m₀ R zeroLocusGt b0Impl) hJImpl z (Fintype.equivFin _).toEmbedding ho
  have idealSpan_2 : Fintype.card (submoduleSubmoduleZMod (C.r 3) Empty) ≤ PureShimuraBounds.A 3 R := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, Fintype.card_bool, Fintype.card_empty]
    exact (PureShimuraBounds.IdealMvPolynomialCondition_6.expIdentity_5 factorialBoundIdentity).trans (singleIdentity 1 R factorialBoundIdentity (PureShimuraBounds.IdealMvPolynomialCondition_6.expIdentity_5 factorialBoundIdentity))
  replace matrixInProof_10 := matrixInProof_10.trans (singleIdentity 5 R factorialBoundIdentity (PureShimuraBounds.IdealMvPolynomialCondition_6.expIdentity_5 factorialBoundIdentity))
  have u : ∀ {x}, x ≤ SiegelOptimalBounds.E 2 (PureShimuraBounds.A 3 R) → x ≤ PureShimuraBounds.A 9 R := fun h => h.trans
    ((singleIdentity 2 _ (PureShimuraBounds.ValInvImpTheory.factorialBound factorialBoundIdentity) (PureShimuraBounds.IdealMvPolynomialCondition_6.expIdentity_5 (PureShimuraBounds.ValInvImpTheory.factorialBound factorialBoundIdentity))).trans (PureShimuraBounds.ValInvImpTheory.addIdentity_4.le.trans (PureShimuraBounds.ValInvImpTheory.monotoneIterateOfIdLeLtAckRightLe (by decide))))
  replace colIdentity := (le_self_add.trans colIdentity).trans (PureShimuraBounds.IdealMvPolynomialCondition_6.rBound_3 3 R)
  replace factorialBoundIdentity : SiegelOptimalBounds.ContainsSpecialLinearImpl (PureShimuraBounds.A 3 R) := PureShimuraBounds.ValInvImpTheory.factorialBound factorialBoundIdentity
  generalize PureShimuraBounds.A 3 R = c at cl idealSpan_2 matrixInProof_10 u colIdentity factorialBoundIdentity
  generalize Fintype.card (submoduleSubmoduleZMod (C.r 3) Empty) = m at cl idealSpan_2
  obtain ⟨d, fderivGt, hd⟩ := SiegelOptimalBounds.addSubgroupInProof_6.ex <| SiegelOptimalBounds.addSubgroupInProof_6.const (m * ((C.r 3 + 6) * (a + 1)) + C.r 3 * (2 ^ C.r 3 * C.r 3) + a)
  refine ⟨m, d + c, u (SiegelOptimalBounds.cardLeMinpoly 2 idealSpan_2), u (SiegelOptimalBounds.up (by rw [fderivGt]; exact PureShimuraBounds.IdealMvPolynomialCondition_6.expIdentity_5 factorialBoundIdentity : _ ≤ SiegelOptimalBounds.E 1 c)), fun y y' k _ ξ P pt hin' BinaryPolynomialImpl => ?_⟩
  clear fderivGt idealSpan_2 matrixInProof_10 colIdentity b0Impl u
  obtain ⟨k₁, _, le, aevalIdentity_14, r⟩ := detIdentity_2 k
  replace hd := (hd P BinaryPolynomialImpl).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d c))
  beta_reduce at hd
  rw [← Nat.cast_pow]
  generalize P ^ (d + c) = B at hd ⊢
  have hValuePos_3 := valueNonneg_97 ξ
  have key : PostCarrier k (submoduleResidueField C ζ m₀ m (d + c) B (ht ξ) k y) B (ht ξ / P + B) fun O => ¬ notInPrime C y O ∧
      OptimalSubvarieties.ThetaGaloisOrbits.NotInPrimeSubalgebraCondition (OptimalSubvarieties.ThetaGaloisOrbits.rtImpl (C.θ 3 y)) (OptimalSubvarieties.ThetaGaloisOrbits.rtImpl (C.θ 3 y')) O ∧ y' ∉ fixedFieldMemIcc (D.subMembership 3) {y} := by
    refine (PostCarrier.instLogDetMax_2 (W := submoduleResidueField C ζ m₀ m c B (ht ξ) k y) wt (submoduleGtValuation wt a0) (PostCarrier.mvPolynomialNeAeval_2 wt
      (ι := Fin (C.r 3) × Finset (Fin (C.r 3)) × Fin (C.r 3)) (fun i O => C.θ 3 y i.1 ≠ 0 ∧ i.2.1 ∈ C.𝒯 3 ∧
        IsNoetherianRingIsAlgebraicCondition ζ (totalDegreeEqAeval (C.θ 3) i.1 y) (totalDegreeEqAeval (C.θ 3) i.1 y') i.2.1 i.2.2 O) le_rfl (fun O _ b => ?_) fun i ⟨O, b⟩ => .ackMembership wt
      (cl y y' k k₁ _ _ _ _ _ B pt.1 hin' hValuePos_3 (factorialInProof_85 h0 pt _) le aevalIdentity_14 (r.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)))
        b.1 b.2.1 (by omega) ⟨O, b⟩ fun O b => b.2.2))).mono (fun s h => h.mono hValuePos_3 le_rfl (Nat.le_add_left _ _)) ?_ ?_
    · obtain ⟨⟨supportLeLog, ⟨σ, valuationLtOne_6, mv⟩, no⟩, va⟩ := b
      obtain ⟨c₀, n0, mem⟩ := chartImpl C pt.1.1 O
      obtain ⟨T, hT, un⟩ : ∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, totalDegreeEqAeval (C.θ 3) c₀ y c) = 1 := by
        by_contra! q
        exact supportLeLog ⟨c₀, mem, n0, fun T t => ((O.valuation_le_one_iff _).2 (prod_mem fun c _ => mem c)).lt_of_ne (q T t)⟩
      have : Nonempty (Fin (C.r 3)) := ⟨c₀⟩
      obtain ⟨c₁, valuationBound⟩ := Finite.exists_max fun c => O.valuation (totalDegreeEqAeval (C.θ 3) c₀ y c - totalDegreeEqAeval (C.θ 3) c₀ y' c)
      refine ⟨(c₀, T, c₁), n0, hT, σ, valuationLtOne_6, fx O σ (mvPolynomialIdentity va) valuationLtOne_6, fun c => (congrFun mv (c, c₀)).symm, fun e => no ?_, un, mem, valuationBound⟩
      have q : ∀ c, C.θ 3 y c / C.θ 3 y c₀ = C.θ 3 y' c / C.θ 3 y' c₀ := fun c => by
        have := valuationBound c
        rwa [e, sub_self, map_zero, le_zero_iff, map_eq_zero, sub_eq_zero] at this
      have n1 : C.θ 3 y' c₀ ≠ 0 := fun h => one_ne_zero ((div_self n0).symm.trans ((q c₀).trans (by rw [h, div_zero])))
      obtain ⟨γ, g, h⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y pt.1.1 y' hin'.1).1 ⟨C.θ 3 y' c₀ / C.θ 3 y c₀, div_ne_zero n1 n0,
        funext fun c => by rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, q c, div_mul_cancel₀ _ n1]⟩
      exact ⟨γ, g, y, rfl, h⟩
    · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset, mul_one]
      omega
    · have : (a : ℝ) ≤ B := Nat.cast_le.2 (by omega)
      have := div_nonneg hValuePos_3 P.cast_nonneg
      linarith
  obtain ⟨F, f1, f2, f3Impl⟩ := key
  exact ⟨F, f1, prodLeProdPowLePowLeftLe f2 (fun O b => ⟨⟨fun q => b.1.1 q rfl, b.2.1 rfl⟩, b.2.2⟩) le_rfl, f3Impl⟩
end PureShimura.H.U.addCasesSym
