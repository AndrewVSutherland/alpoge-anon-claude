module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.SpecialiseLeTotalDegree
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.AevalIdentity3
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.NormLeEval
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.LogHeightLeFinrank
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.DepIndep
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.UnivFilter

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GCondition_6
open NumberField Height Module MvPolynomial GeneratedCotangent Arithmetic.V.EffectiveForm

theorem sumEqRange {g r e n g₂ Gg TwoFamGenSymData A B d : ℕ} (hr : r + 1 ≤ g) (h1 : (g + 1) * (g + 1) ≤ g₂ + 1)
    (h2 : (g + 2) * n ≤ A) (h3 : (g + 1) * (n * Gg * d + TwoFamGenSymData) ≤ B) {hz hs toAffinePoint L polynomialMvPolynomial hTMembership hMaxIdentity_3 modularFormEta : ℝ}
    (hz0Impl : 0 ≤ hz) (hbc : 0 ≤ toAffinePoint) (hL : 1 ≤ L) (intermediateFieldAdjoin_53 : polynomialMvPolynomial ≤ d * Gg) (hValueNonneg_62 : 0 ≤ polynomialMvPolynomial) (hsTImpl : hTMembership ≤ toAffinePoint)
    (hAddBound_28 : hMaxIdentity_3 ≤ n * hTMembership + (1 / (g₂ + 1 : ℝ) * hz + n * (toAffinePoint + polynomialMvPolynomial) + TwoFamGenSymData * L))
    (hS : modularFormEta ≤ (r + 1) * (1 / (g₂ + 1 : ℝ) * hz + n * (toAffinePoint + polynomialMvPolynomial) + TwoFamGenSymData * L))
    (hsplit : e * hz - hs ≤ hMaxIdentity_3 + modularFormEta) :
    (e - 1 / (g + 1) : ℝ) * hz ≤ hs + A * toAffinePoint + B * L := by
  have hg1 : (0 : ℝ) < g + 1 := by positivity
  have hg2 : (0 : ℝ) < g₂ + 1 := by positivity
  have hR : (r : ℝ) + 2 ≤ g + 1 := by exact_mod_cast (by omega : r + 2 ≤ g + 1)
  have h1Impl : ((g : ℝ) + 1) * (g + 1) ≤ g₂ + 1 := by exact_mod_cast h1
  have h2' : ((g : ℝ) + 2) * n ≤ A := by exact_mod_cast h2
  have h3Impl : ((g : ℝ) + 1) * (n * Gg * d + TwoFamGenSymData) ≤ B := by exact_mod_cast h3
  have hL0Impl : (0 : ℝ) ≤ L := by linarith
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hPowerSeries_4 : 0 ≤ 1 / (g₂ + 1 : ℝ) * hz + n * (toAffinePoint + polynomialMvPolynomial) + TwoFamGenSymData * L :=
    add_nonneg (add_nonneg (mul_nonneg (by positivity) hz0Impl) (mul_nonneg hn0Impl (add_nonneg hbc hValueNonneg_62)))
      (mul_nonneg (Nat.cast_nonneg _) hL0Impl)
  have f2 : (n : ℝ) * hTMembership ≤ n * toAffinePoint := mul_le_mul_of_nonneg_left hsTImpl hn0Impl
  have f3Impl : (r + 2 : ℝ) * (1 / (g₂ + 1 : ℝ) * hz + n * (toAffinePoint + polynomialMvPolynomial) + TwoFamGenSymData * L) ≤
      (g + 1) * (1 / (g₂ + 1 : ℝ) * hz + n * (toAffinePoint + polynomialMvPolynomial) + TwoFamGenSymData * L) := mul_le_mul_of_nonneg_right hR hPowerSeries_4
  have f5 : ((g : ℝ) + 1) / (g₂ + 1) * hz ≤ 1 / (g + 1) * hz := by
    refine mul_le_mul_of_nonneg_right ?_ hz0Impl
    rw [div_le_div_iff₀ hg2 hg1]
    linarith
  have pairIdentity_2 : ((g : ℝ) + 2) * n * toAffinePoint ≤ A * toAffinePoint := mul_le_mul_of_nonneg_right h2' hbc
  have k3 : polynomialMvPolynomial ≤ d * Gg * L := intermediateFieldAdjoin_53.trans (le_mul_of_one_le_right (by positivity) hL)
  have hAddIdentity_442 : ((g : ℝ) + 1) * n * polynomialMvPolynomial ≤ (g + 1) * n * (d * Gg * L) :=
    mul_le_mul_of_nonneg_left k3 (mul_nonneg hg1.le hn0Impl)
  have hAddEqMulLeMulOfNonnegRight_3 : ((g : ℝ) + 1) * (n * Gg * d + TwoFamGenSymData) * L ≤ B * L := mul_le_mul_of_nonneg_right h3Impl hL0Impl
  have e1 : (e - 1 / (g + 1) : ℝ) * hz = e * hz - 1 / (g + 1) * hz := by ring
  have e2 : (g + 1 : ℝ) * (1 / (g₂ + 1 : ℝ) * hz + n * (toAffinePoint + polynomialMvPolynomial) + TwoFamGenSymData * L) =
      (g + 1) / (g₂ + 1) * hz + (g + 1) * n * toAffinePoint + (g + 1) * n * polynomialMvPolynomial + (g + 1) * TwoFamGenSymData * L := by ring
  have e3Impl : (r + 2 : ℝ) * (1 / (g₂ + 1 : ℝ) * hz + n * (toAffinePoint + polynomialMvPolynomial) + TwoFamGenSymData * L) =
      (1 / (g₂ + 1 : ℝ) * hz + n * (toAffinePoint + polynomialMvPolynomial) + TwoFamGenSymData * L) + (r + 1) * (1 / (g₂ + 1 : ℝ) * hz + n * (toAffinePoint + polynomialMvPolynomial) + TwoFamGenSymData * L) := by
    ring
  have e4 : ((g : ℝ) + 2) * n * toAffinePoint = n * toAffinePoint + (g + 1) * n * toAffinePoint := by ring
  have e5 : ((g : ℝ) + 1) * n * (d * Gg * L) + (g + 1) * TwoFamGenSymData * L = (g + 1) * (n * Gg * d + TwoFamGenSymData) * L := by ring
  rw [e1]
  linarith

theorem submoduleCompletionHdata_2 {G G' : ℕ → ℕ} (hJImpl : ClosedConditionDimCondition 1 G G') (hT : BallEtaleSizedIteratesData G) (ihxInProof_2 : FamGenCondition_3 G)
    (errInProof_14 : NumberFieldMvPolynomialCondition_106 G) (hqhomInProof_2 : CharZeroMvPolynomialCondition_20 G) (hqhomInProof_4 : CharZeroMvPolynomialCondition_48 G)
    (hqhomInProof_3 : NumberFieldMvPolynomialCondition_39 G (atSum G)) : NumberFieldMvPolynomialCondition_55 G' (atSum G') := by
  intro g k _ _ θ r ι _ ρ hρ ω submoduleCompletion hspImpl hclImpl hdata K _ _ o ξ hg hEqImpl ι' _ σ e hσ hcard sizedInProof_31 hcod hno
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have filterInProof_55 : ValuationCondition G := hJImpl.1
  have hlt : ∀ b, b < G b := (iterateSuccPos G filterInProof_55).1
  obtain ⟨hb1, hb2, coeffInProof_53, -, hBernoulliEqBernoulli'EqZeroOfOdd, hVAddEqB, hPowEqPowLeOfLeOne_2, hPowIdentity_15, hPowEqBy_20, hCoeffEqCoeffIdentity, -, -⟩ := normLeEval hJImpl g 0
  have hrgImpl : r + 1 ≤ g := hdata.2.2.2.1
  have hCardEqMulLeMulRight : Fintype.card ι ≤ g := hdata.2.2.1
  have applyNonneg_2 : ξ o = 1 := hg.1.2.1
  have e4 : G (G^[3] g) = G^[4] g := (Function.iterate_succ_apply' G 3 g).symm
  have e5 : G (G^[4] g) = G^[5] g := (Function.iterate_succ_apply' G 4 g).symm
  have e7Impl : G (G^[6] g) = G^[7] g := (Function.iterate_succ_apply' G 6 g).symm
  have subgroupInProof_2 : g + 1 ≤ G^[4] g := hBernoulliEqBernoulli'EqZeroOfOdd
  have continuousLinearMapInProof : g ≤ G^[3] g := hb1.trans hb2
  have liftExistsNatGe : G^[6] g ≤ G' g := by
    have := hlt (G^[6] g)
    rw [e7Impl] at this
    exact this.le.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans hCoeffEqCoeffIdentity)
  obtain ⟨Φ, T, hΦ₁⟩ := errInProof_14 g k θ r ι ρ hρ ω submoduleCompletion hspImpl hclImpl hdata K o ξ hg
  have hΦ : Φ.GenCardCondition (G^[3] g) (fun _ : Unit => θ) ∅ T := monoHp hΦ₁ hb2
  set y := depInProof_14 (fun _ : Unit => θ) ∅ ξ T with hy
  choose σ' hqhomInProof_5 hσ' using sizedInProof_31
  have hValuationLeOneIffIdentity : ∀ i, MvPolynomialBoundedDegreeCondition_7 (G^[3] g) (fun _ : Unit => θ) (σ i) := fun i => by
    obtain ⟨p, hp, he⟩ := renameElimGt ⟨σ' i, hqhomInProof_5 i, hσ' i⟩
    exact ⟨p, boundedDegree continuousLinearMapInProof hp, he⟩
  obtain ⟨i₀, hi₀⟩ := SubgroupOfCondition_3.aevalNeZero_8 ω hno applyNonneg_2
  have he : e ≤ g := by
    have hNeInProof : σ i₀ ≠ 0 := fun h0 => hi₀ (by rw [h0, map_zero])
    rw [← (hσ i₀).totalDegree hNeInProof, ← hσ' i₀]
    exact (specialiseLeTotalDegree θ _).trans (hqhomInProof_5 i₀).1
  have hcardTImpl : Fintype.card (↥(∅ : Finset Unit) ⊕ ↥T) ≤ G^[4] g := by
    have : T.card ≤ r + 1 := (Finset.card_le_univ T).trans (by simp)
    simp only [Fintype.card_sum, Finset.coe_sort_coe, Fintype.card_coe, Finset.card_empty, zero_add]
    omega
  obtain ⟨h, hh, listHeightLog, hptImpl⟩ := mvPolynomialIdentity_10 ihxInProof_2 hdata.1 hg.2.1 y hΦ.2.2.2.2.1 (G^[4] g) hcardTImpl (by omega)
    (algOfSize (by omega) (algOfSizeAlgebraMap_2 hdata.2.1 y))
    (fun l => algOfSize coeffInProof_53 (hΦ.2.2.2.2.2.2 l).1)
  obtain ⟨H, m, boundedDegree_138, hAevalIdentity_235, hSumElim⟩ := aevalIdentity_230 o h hh
  rw [e5] at boundedDegree_138
  set q' : MvPolynomial (Option (Fin (r + 1))) ℤ := X (some o) * H with hq'
  have hBoundedDegreeIdentity_8 : Bounded (G^[6] g) q' :=
    boundedDegree hPowEqPowLeOfLeOne_2 (boundedDegree_3 (boundedDegreeMvPolynomial (some o)) boundedDegree_138)
  set q : MvPolynomial (Fin (r + 1)) k := specialise θ q' with rangePolynomial_2
  have hqe : q = X o * specialise θ H := by
    simp only [rangePolynomial_2, hq', specialise, map_mul, aeval_X, Option.elim]
  have hqhom : q.IsHomogeneous (1 + m) := by
    rw [hqe]
    exact (isHomogeneous_X k o).mul (hAevalIdentity_235 k θ)
  have hAevalIdentity_21 : aeval ξ q ≠ 0 := by
    rw [hqe, map_mul, aeval_X, applyNonneg_2, one_mul, aevalIdentity_37, hSumElim K _ ξ applyNonneg_2]
    exact listHeightLog
  have hcos := hqhomInProof_3 (G^[6] g) k θ r ι Unit ρ hρ ω submoduleCompletion hspImpl hclImpl (boundedDegree_44 hdata (by omega)) (fun _ => q)
    (fun _ => ⟨_, hqhom⟩) (by simp only [Fintype.card_unit]; omega) (fun _ => ⟨q', hBoundedDegreeIdentity_8, rfl⟩)
  refine ⟨q, 1 + m, ⟨q', boundedDegree liftExistsNatGe hBoundedDegreeIdentity_8, rfl⟩, hqhom, hAevalIdentity_21, ?_⟩
  intro F E _ _ _ _ _ _ _ _ z P hP
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hFinrank_5, hPowEqBy_22⟩ := normLeEval hJImpl g (finrank ℚ F)
  have hbc := ω.valueNonneg_45 z
  have hL := LogForms.oneLeLog_2 F
  have botInProof_2 := logHeight_nonneg z
  have hLogHeightNonnegIdentity := logHeight_nonneg fun i => aeval z (σ i)
  by_cases hqz : aeval z q = 0
  · have hon : P.subringInProof_3 fun _ : Unit => q := (LogForms.Point.SrcCompatAevalIffTgtData.subringIffEval (fun _ => ⟨_, hqhom⟩) hP).2 fun _ =>
      (aeval_algebraMap_eq_zero_iff_of_injective (B := E) (h := (algebraMap F E).injective)).2 hqz
    rcases hcos F E z P hP hon with h' | h'
    · exact Or.inl h'
    · right
      unfold atSum at h' ⊢
      rw [e7Impl] at h'
      have k1Impl : (e : ℝ) * logHeight z ≤ (g : ℝ) * (G^[7] g * ω.heightOneSpectrumValuation_2 z +
          G (G^[6] g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)) :=
        mul_le_mul (by exact_mod_cast he) h' botInProof_2 (Nat.cast_nonneg _)
      have c1 : ((g * G^[7] g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hCoeffEqCoeffIdentity
      have c2 : ((g * G (G^[6] g + finrank ℚ F) : ℕ) : ℝ) ≤ G' (g + finrank ℚ F) := by exact_mod_cast hPowEqBy_22
      push_cast at c1 c2
      have k2Impl : (g : ℝ) * (G^[7] g * ω.heightOneSpectrumValuation_2 z + G (G^[6] g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|))
          ≤ G' g * ω.heightOneSpectrumValuation_2 z + G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
        rw [mul_add, ← mul_assoc, ← mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_right c1 hbc) (mul_le_mul_of_nonneg_right c2 (by linarith))
      have k3 : 0 ≤ 1 / (g + 1 : ℝ) * logHeight z := mul_nonneg (by positivity) botInProof_2
      nlinarith
  · right
    have hzo : z o ≠ 0 := fun h0 => hqz (by rw [hqe]; simp only [map_mul, aeval_X, h0, zero_mul])
    have hzρ : ∀ i, aeval z (ρ i) = 0 := fun i =>
      (aeval_algebraMap_eq_zero_iff_of_injective (B := E) (h := (algebraMap F E).injective)).1
        (LogForms.Point.SrcCompatAevalIffTgtData.aevalIffEval hρ hP i)
    obtain ⟨x, hx⟩ : ∃ x : Fin (r + 1) → F, x = fun l => z l / z o := ⟨_, rfl⟩
    have hxs : x = (z o)⁻¹ • z := by
      rw [hx]
      funext l
      simp [div_eq_inv_mul]
    have hxo : x o = 1 := by rw [hx]; exact div_self hzo
    have hspec : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval ξ p = 0 → aeval x p = 0 := by
      rw [hx]
      exact SubgroupOfCondition_3.aevalEqZero_13 ω hρ hg z hzρ hzo
    have hxq : aeval x q ≠ 0 := by
      rw [hxs, SubgroupOfCondition_3.aevalEqAlgebraMap_2 hqhom]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hzo)) hqz
    have hxh : aeval (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k F θ) x) h ≠ 0 := by
      rw [← hSumElim F _ x hxo, ← aevalIdentity_37]
      intro h0
      exact hxq (by rw [hqe, map_mul, h0, mul_zero])
    obtain ⟨aevalIdentityAeval, hD, algebraMapInProof_168, hToPairIdentity⟩ := hptImpl F x hspec hxh
    have hD' : TendstoHeightPushCondition (G (G^[3] g)) y aevalIdentityAeval := by rw [e4]; exact hD
    have hmem : ∀ a, AlgOfSize (G^[4] g) y a → a ∈ aevalIdentityAeval.A := fun a ha => (hD a ha).1
    have hLamMembership_3 : algebraMap k K θ ∈ aevalIdentityAeval.A := hmem _ (algOfSize (by omega) (algOfSizeAlgebraMap_2 hdata.2.1 y))
    have hAMembership_2 : ∀ l, ξ l ∈ aevalIdentityAeval.A := fun l => hmem _ (algOfSize coeffInProof_53 (hΦ.2.2.2.2.2.2 l).1)
    have hAevalIdentity_70 : ∀ i, aevalIdentityAeval.val (aeval ξ (σ i)) = aeval x (σ i) := fun i => by
      rw [← hσ' i, (aevalIdentity_208 aevalIdentityAeval hLamMembership_3 algebraMapInProof_168 ξ hAMembership_2 (σ' i)).2]
      exact congrArg (fun f => aeval f (specialise θ (σ' i))) (funext hToPairIdentity)
    have hsize : ∀ b, ξ b ≠ 0 → ∀ p, MvPolynomialBoundedDegreeCondition_7 g (fun _ : Unit => θ) p →
        AlgOfSize (G^[3] g) y (aeval (fun l => ξ l / ξ b) p) := fun b hb p hp =>
      AlgebraMapCondition_3.algOfSizeAeval hT filterInProof_55 hΦ₁ hb (boundedDegree_56 hb1 hp)
    have hAevalNeMapMul_2 : aeval x (σ i₀) ≠ 0 := by
      have hs := hsize o (by rw [applyNonneg_2]; exact one_ne_zero) _ (renameElimGt ⟨σ' i₀, hqhomInProof_5 i₀, hσ' i₀⟩)
      have hAevalIffEval : (fun l => ξ l / ξ o) = ξ := funext fun l => by rw [applyNonneg_2, div_one]
      rw [hAevalIffEval] at hs
      rw [← hAevalIdentity_70]
      exact (hD _ (algOfSize coeffInProof_53 hs)).2 hi₀
    have hchart : ∀ b, x b ≠ 0 → ξ b ≠ 0 ∧ ∀ l, ξ l / ξ b ∈ aevalIdentityAeval.A ∧ aevalIdentityAeval.val (ξ l / ξ b) = x l / x b := by
      intro b hxb
      have hValueNeZero_22 : ξ b ≠ 0 := fun h0 => hxb (by simpa using hspec (X b) (by simpa using h0))
      refine ⟨hValueNeZero_22, fun l => ?_⟩
      have hA : ξ l / ξ b ∈ aevalIdentityAeval.A := hmem _ (by rw [← e4]; exact AlgebraMapCondition_3.algOfSizeDep_2 hT hΦ hValueNeZero_22 l)
      refine ⟨hA, ?_⟩
      have hm := SubgroupOfCondition_3.algebraMapInProof_2 aevalIdentityAeval hA (hAMembership_2 b)
      rw [div_mul_cancel₀ _ hValueNeZero_22, hToPairIdentity, hToPairIdentity] at hm
      rw [eq_div_iff hxb]
      exact hm.symm
    have hAevalIdentity_85 : ∀ b, x b ≠ 0 → ∀ i, aevalIdentityAeval.val (aeval (fun l => ξ l / ξ b) (σ i)) =
        aeval (fun l => x l / x b) (σ i) := fun b hxb i => by
      obtain ⟨-, hc⟩ := hchart b hxb
      rw [← hσ' i, (aevalIdentity_208 aevalIdentityAeval hLamMembership_3 algebraMapInProof_168 _ (fun l => (hc l).1) (σ' i)).2]
      exact congrArg (fun f => aeval f (specialise θ (σ' i))) (funext fun l => (hc l).2)
    obtain ⟨T₀, S, padicIntDistinct, hT₀, hS, hsplit⟩ := SubgroupOfCondition_3.unionEqNumberField ω σ hσ x hxo i₀ hAevalNeMapMul_2
    have hAddBound_28 := hqhomInProof_2 (G^[3] g) Unit k (fun _ => θ) r ι ρ hρ ω K o ξ Φ ∅ T hΦ hEqImpl ι' σ e hσ (hcard.trans continuousLinearMapInProof) hValuationLeOneIffIdentity
      hno F aevalIdentityAeval hD' T₀
    have hhx : logHeight x = logHeight z := by
      rw [hxs]
      exact logHeight_smul_eq_logHeight z (inv_ne_zero hzo)
    have hLogHeightIdentity_14 : logHeight (fun i => aeval x (σ i)) = logHeight (fun i => aeval z (σ i)) := by
      have : (fun i => aeval x (σ i)) = ((z o)⁻¹ ^ e) • fun i => aeval z (σ i) := by
        funext i
        rw [hxs, SubgroupOfCondition_3.aevalEqAlgebraMap_2 (hσ i)]
        rfl
      rw [this]
      exact logHeight_smul_eq_logHeight _ (pow_ne_zero _ (inv_ne_zero hzo))
    have hbcxImpl : ω.heightOneSpectrumValuation_2 x = ω.heightOneSpectrumValuation_2 z := by
      rw [hxs]
      exact SubgroupOfCondition_3.finsumCongrFinitePlaceEq ω z (inv_ne_zero hzo)
    have hbnd : ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ ω.heightOneSpectrumValuation_2 z := by
      have h := AevalMvPowerSeriesTheory.finitePlaceBound ω x o hxo hg.1.1 (· ∈ T₀) hT₀
      have e1 : (∑ᶠ w : FinitePlace F, if w ∈ T₀ then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) =
          ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        rw [finsum_eq_sum_of_support_subset _ (s := T₀) ?_]
        · exact Finset.sum_congr rfl fun w hw => if_pos hw
        · intro w hw
          by_contra h'
          exact (Function.mem_support.1 hw) (if_neg h')
      rw [← hbcxImpl]
      exact e1.symm.le.trans (by convert h)
    simp only [placeFinrank, LogForms.logHeightFinrank_6, hToPairIdentity, hAevalIdentity_70, algebraMapInProof_168, e4, Fintype.sum_unique] at hAddBound_28
    rw [hhx, hbcxImpl] at hAddBound_28
    rw [hhx, hLogHeightIdentity_14] at hsplit
    set BsImpl : Finset (Fin (r + 1)) := Finset.univ.filter fun b => ω.Λ b = ∅ ∧ x b ≠ 0 with hBs
    have hCBound_2 : ∀ w ∈ S, padicIntDistinct w ∈ BsImpl := fun w hw => by
      obtain ⟨h1, h2, -⟩ := hS w hw
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩
    set ElimInrBindCondition : ℝ := ω.logHeightFinrank_6 G (G^[3] g) (fun _ : Unit => aevalIdentityAeval.val (algebraMap k K θ)) fun l => aevalIdentityAeval.val (ξ l) with hIndepGt_2
    have hint : ∀ b ∈ BsImpl, ∑ w ∈ S.filter (fun w => padicIntDistinct w = b),
        -Real.log (⨆ i, w (aeval (fun l => x l / x (padicIntDistinct w)) (σ i))) ≤ ElimInrBindCondition := by
      intro b hb
      obtain ⟨hΛ, hxb⟩ := (Finset.mem_filter.1 hb).2
      obtain ⟨hValueNeZero_22, hc⟩ := hchart b hxb
      have hI := hqhomInProof_4 (G^[3] g) Unit k (fun _ => θ) r ι ρ hρ ω K o ξ Φ ∅ T hΦ b hΛ hValueNeZero_22 ι' σ (hcard.trans continuousLinearMapInProof)
        (fun i => hsize b hValueNeZero_22 _ (renameElimGt ⟨σ' i, hqhomInProof_5 i, hσ' i⟩))
        (SubgroupOfCondition_3.trdegBound ω hρ hg.1 Φ hcod hΛ hValueNeZero_22) F aevalIdentityAeval hD' (S.filter fun w => padicIntDistinct w = b)
        (fun w hw l => by
          obtain ⟨hwS, algebraMapInProof_149⟩ := Finset.mem_filter.1 hw
          rw [(hc l).2, ← algebraMapInProof_149]
          exact (hS w hwS).2.2.1 l)
      refine le_of_eq_of_le (Finset.sum_congr rfl fun w hw => ?_) hI
      rw [(Finset.mem_filter.1 hw).2]
      simp only [hAevalIdentity_85 b hxb]
    have hLogIdentity_10 : ∑ w ∈ S, -Real.log (⨆ i, w (aeval (fun l => x l / x (padicIntDistinct w)) (σ i))) ≤ (r + 1) * ElimInrBindCondition := by
      rw [← Finset.sum_fiberwise_of_maps_to hCBound_2]
      refine (Finset.sum_le_sum hint).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hPowerSeries_4 : 0 ≤ ElimInrBindCondition := by
        have a1 := logHeight_nonneg (fun l => aevalIdentityAeval.val (ξ l))
        have a2 := ω.valueNonneg_45 (fun l => aevalIdentityAeval.val (ξ l))
        have a3 : 0 ≤ ∑ _j : Unit, logHeight₁ (aevalIdentityAeval.val (algebraMap k K θ)) :=
          Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
        have hL' := LogForms.oneLeLog_2 F
        simp only [hIndepGt_2, LogForms.logHeightFinrank_6]
        exact add_nonneg (add_nonneg (mul_nonneg (by positivity) a1) (mul_nonneg (Nat.cast_nonneg _)
          (add_nonneg a2 a3))) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      have hcardB : (BsImpl.card : ℝ) ≤ r + 1 := by
        have : BsImpl.card ≤ r + 1 := (Finset.card_le_univ BsImpl).trans (by simp)
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_right hcardB hPowerSeries_4
    have hLogHeightIdentity_15 : ElimInrBindCondition = 1 / ((G^[3] g : ℕ) + 1 : ℝ) * logHeight z +
        (G^[4] g : ℕ) * (ω.heightOneSpectrumValuation_2 z + logHeight₁ (algebraMap k F θ)) +
        (G (G^[3] g + finrank ℚ F) : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
      simp only [hIndepGt_2, LogForms.logHeightFinrank_6, hToPairIdentity, algebraMapInProof_168, e4, Fintype.sum_unique]
      rw [hhx, hbcxImpl]
    rw [hLogHeightIdentity_15] at hLogIdentity_10
    exact sumEqRange (n := G^[4] g) (g₂ := G^[3] g) (Gg := G g) (TwoFamGenSymData := G (G^[3] g + finrank ℚ F)) (A := G' g)
      (B := atSum G' g (finrank ℚ F)) (d := finrank ℚ F) hrgImpl hVAddEqB hPowEqBy_20 (by unfold atSum; exact hFinrank_5) botInProof_2 hbc hL
      (logHeightLeFinrank_5 hT hdata.2.1 F) (zero_le_logHeight₁ _) hbnd hAddBound_28 hLogIdentity_10 hsplit

end Corollaries.LogCotangent.GCondition_6
