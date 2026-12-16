module

public import P.ResidueBoxFamilies.ProductApproximation.PowBound
public import P.ResidueBoxFamilies.ProductApproximation.ULeLog
public import P.ResidueBoxFamilies.OrderReduction.ExistsMatrixDiagonal
public import P.ResidueBoxFamilies.ProductApproximation.ArtinLSeriesEqLog
public import P.ResidueBoxFamilies.ProductApproximation.Matrix2
public import P.ResidueBoxFamilies.ProductApproximation.FamGtSqrt
public import P.ResidueBoxFamilies.ProductApproximation.MulBound
public import P.ResidueBoxFamilies.ProductApproximation.InlAbsurd
public import P.BoxTileEstimates.TiledBoxFamilies.DistIdentity

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

theorem existsMatrixCard_3 (hH : NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c : ℕ, ∀ {B x carrierInProof_13 Θ : ℝ} {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {θ : ℝ≥0} {K P : σ → MatrixInProof} {m e ex e₃ : ℕ} {D R o ε Λ e₀ U δ δ₁ : ℝ} (N : ℕ),
    1 ≤ x → MetricSpaceCountablePolynomialDep ce c C₀ B x carrierInProof_13 Θ sc h η (2 * Fintype.card σ) →
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → m ≤ sc.n → (e : ℝ) * Real.log 2 ≤ carrierInProof_13 →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 → 0 ≤ ε → ε ≤ 1 / 2 →
    (∀ α, (K α).SubringLamCondition m 0 (FilterExpCondition.logInProof_3 η)) → (∀ α, (P α).SubringLamCondition m 0 (FilterExpCondition.logInProof_3 η)) →
    0 ≤ Λ → Λ ≤ Θ → 0 ≤ e₀ → e₀ ≤ sc.T ^ (-(1 / 2 : ℝ)) → ex ≤ e →
    3 * sc.n * Real.log sc.Y ≤ ex * Real.log 2 → Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    MatrixMvPolynomialElimPowLeData w sc h η σ θ K P e ex e₃ D R o ε (sc.T ^ (1 / 1000 : ℝ)) Λ e₀ (3 * sc.n * Real.log sc.Y) U δ δ₁ →
    ∃ v : FamImpl w (Box fun _ : σ × Fin N => 2 ^ ex),
      RationalPointInProof v (Θ ^ 13 * Real.sqrt N)
        (N * (D - h * (∑ α, MatrixInProof.wt (matrixInProof_131 θ K α) η m 0 (FilterExpCondition.logInProof_3 η)) * e * Real.log 2) +
          C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2))
        (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) ∧
      distLeAdd v (sc.T ^ (1 / 1000 : ℝ)) (Θ ^ 11 * N) (2 * N * e₀) ∧
      ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η fun p : σ × Fin N => P p.1) v (3 * sc.n * Real.log sc.Y) U δ ∧
      ∀ ζ : ∀ p : σ × Fin N, NeZeroFamZModCellData w sc (2 ^ e₃) (ofApply h η (fun p : σ × Fin N => P p.1) p),
        (∀ p, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ p)) →
        Le zMod_2 v (FamImpl.productSubmodules fun p => (ζ p).toFamImpl) (δ₁ * Real.sqrt (Fintype.card (σ × Fin N))) := by
  obtain ⟨cr, hdr⟩ := existsNeZeroFrame hH
  obtain ⟨hMatrixIdentity_241, hLeMaxIff_13, hmid⟩ := logArtinLSeries cr
  obtain ⟨hSubringConditionPowBound, hfr⟩ := matrixLog_9 cr
  obtain ⟨hPowBound_160, hLeMaxIff_8, hbig⟩ := zLeLog hH cr
  obtain ⟨hHcomap_2, hLeMaxIff_10, hcop⟩ := EnvRpowLeOneOfOneLeOfNonposTheory.mvPolynomialBound_14 hH
  obtain ⟨hMaxInProof_3, hHcomapMulBound, C, hcomapImpl, hnum⟩ := ToExtBigOperatorsTheory.mulBoundInProof_96 cr
  obtain ⟨hHjj_5, realInProof_138, hsup⟩ := uLeLog hH
  obtain ⟨hPowBound_179, hfac⟩ := powBoundInProof_55 0
  refine ⟨max (max (max hMatrixIdentity_241 hSubringConditionPowBound) (max hPowBound_160 hHcomap_2)) (max (max hMaxInProof_3 hHjj_5) hPowBound_179),
    max (max (max hLeMaxIff_13 cr) (max hLeMaxIff_8 hLeMaxIff_10)) (max hHcomapMulBound realInProof_138), C, hcomapImpl, ?_⟩
  intro ce hce
  simp only [max_le_iff] at hce
  obtain ⟨⟨⟨hLeTransIdentity_38, hLeTransIdentity_41⟩, hLeTransIdentity_79, hLeMaxIff_17⟩, ⟨hLeMaxIff_2, hLeMaxIff_6⟩, hLeMaxIff_20⟩ := hce
  obtain ⟨countableMvPolynomial, hM⟩ := hmid ce hLeTransIdentity_38
  obtain ⟨cF, hF⟩ := hfr ce hLeTransIdentity_41
  obtain ⟨cBImpl, hB⟩ := hbig ce hLeTransIdentity_79
  obtain ⟨mvPolynomialBound, hAddIdentity_11⟩ := hcop ce hLeMaxIff_17
  obtain ⟨cN, hN⟩ := hnum ce hLeMaxIff_2
  obtain ⟨cS, hS⟩ := hsup ce hLeMaxIff_6
  obtain ⟨gam_2, supportInProof_11⟩ := hfac ce hLeMaxIff_20
  refine ⟨max (max (max countableMvPolynomial cF) (max cBImpl mvPolynomialBound)) (max (max cN cS) gam_2), ?_⟩
  intro B x carrierInProof_13 Θ w sc h η σ _ _ _ θ K P m e ex e₃ D R o ε Λ e₀ U δ δ₁ N hx hst extInProof hU2Impl hR0Impl hRBound_2 hD0 hDLeMul_2
    hONonneg_2 hOLePow hm he hValueNonneg hδ1 hValueNonneg_65 hMulEqBy_4 hε0 hSubMemPow hK hP hValueNonneg_23 heInProof_2 hValueNonneg_51 hPowBound_116 hex hlo hN1 hN2 topIdentity_2
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hh1Impl : (1 : ℝ) ≤ h := (one_le_pow₀ coefficientNormInProof).trans hst.isDedekindDomainNeIsIntegral.hPowLeH
  have hh : 0 < h := by linarith
  have hη : 0 < η := hst.hValuePos_2
  have existsCongr : η ≤ 1 / 50 := hst.step.arithmeticPos.trans (by norm_num)
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hst.step.ge
  have hcard : Fintype.card (σ ⊕ σ) ≤ 2 * Fintype.card σ := by rw [Fintype.card_sum]; omega
  have sM := hst.mono (c' := countableMvPolynomial) (C₀' := hLeMaxIff_13) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have sF := hst.mono (c' := cF) (C₀' := cr) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have sBImpl := hst.mono (c' := cBImpl) (C₀' := hLeMaxIff_8) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have intermediateFieldSubmatrix := hst.mono (c' := mvPolynomialBound) (C₀' := hLeMaxIff_10) hx (by simp [le_max_iff]) (by simp [le_max_iff]) hcard
  have spanToList := hst.mono (c' := cN) (C₀' := hHcomapMulBound) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have modularFormEta := hst.mono (c' := cS) (C₀' := realInProof_138) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have hTMembership := hst.mono (c' := gam_2) (C₀' := 0) hx (by simp [le_max_iff]) (Nat.zero_le _) le_rfl
  obtain ⟨-, -, -, -, -, -, hAddLeFoldl, -⟩ := supportInProof_11 hx hTMembership
  set matrixInProof_55 : σ ⊕ σ → MatrixInProof := Sum.elim P (matrixInProof_131 θ K) with matrixMatrix_20
  have hEqInProof_35 : ∀ α, (matrixInProof_55 α).SubringLamCondition m 0 (FilterExpCondition.logInProof_3 η) := by
    rintro (i | i)
    · exact hP i
    · exact minLeMinRightMinLeLeft θ hK i
  set W : σ → ℝ := fun i => MatrixInProof.wt (matrixInProof_131 θ K i) η m 0 (FilterExpCondition.logInProof_3 η) with spaceInProof_39
  have hW : ∀ i, 0 ≤ W i ∧ W i ≤ sc.n := by
    intro i
    obtain ⟨h0, h1⟩ := logLeM (P := matrixInProof_131 θ K i) (m := m) hη (hst.step.arithmeticPos.trans (by norm_num))
      (minLeMinRightMinLeLeft θ hK i).2.1
    exact ⟨h0, h1.trans (by exact_mod_cast hm)⟩
  obtain ⟨hLeMaxIff_16, hLeMaxIff_14, hLeMaxIff_5, hLeMaxIff_15, hLeMaxIff_18, hLeMaxIff_19, hLeMaxIff_4, hLeMaxIff, hLeMaxIff_7, hLeMaxIff_9, hLeMaxIff_3, hLeMaxIff_12, hLeMaxIff_11, hLeMaxIff_26, hLeMaxIff_25, hLeMaxIff_23, hLeMaxIff_21, hIdealMatrix,
    leMaxIff_3, leMaxIff_2, leMaxIff⟩ := hN (W := W) hx spanToList hD0 hDLeMul_2 hONonneg_2 hOLePow hε0 hSubMemPow hValueNonneg_23 heInProof_2 hex hlo he hN1 hN2 hW
  obtain ⟨s, hTopIdentity_61, hLeadDistinct, hupImpl⟩ := ToExtBigOperatorsTheory.famGtSqrt topIdentity_2 N
  have hEInProof_7 : carrierInProof_13 ≤ Θ := hst.hLe_14
  have hl2Impl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogIdentity_135 : (ex : ℝ) * Real.log 2 ≤ e * Real.log 2 := by
    have : (ex : ℝ) ≤ e := by exact_mod_cast hex
    exact mul_le_mul_of_nonneg_right this hl2Impl.le
  have hLogIdentity_3 : ∀ k : ℕ, Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
    intro k; push_cast; exact Real.log_pow 2 k
  have logInProof_150 : ∀ α, Real.log ((Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) α : ℕ) : ℝ) ≤ e * Real.log 2 := by
    rintro (i | i)
    · simp only [Sum.elim_inl]; rw [hLogIdentity_3]; linarith
    · simp only [Sum.elim_inr]; rw [hLogIdentity_3]
  have hPowEqPowLePowRight_8 : Θ ^ 2 ≤ (N : ℝ) := (pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)).trans hN1
  obtain ⟨logHeightLeNum, valuationAlgebraMap_5, hLeMaxIff_24⟩ := hAddIdentity_11 N hx intermediateFieldSubmatrix hm hEqInProof_35 (fun α => (logInProof_150 α).trans (he.trans hEInProof_7)) hR0Impl hRBound_2 hD0
    hDLeMul_2 hONonneg_2 hOLePow hε0 (by linarith) hPowEqPowLePowRight_8 hN2 s
  obtain ⟨hsupp, -⟩ := hS (U := sc.T / 4) hx modularFormEta hm le_rfl
  have sinInProof_4 : ∀ α, Nonempty (w.AtTopMeasureCondition sc (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) α)
      ((matrixInProof_55 α).of_applyInProof h η)) := by
    intro α
    refine (hsupp (matrixInProof_55 α) (hEqInProof_35 α)).1 _ ?_ ?_
    · rcases α with i | i
      · simp only [Sum.elim_inl]; rw [hLogIdentity_3]; exact hlo
      · simp only [Sum.elim_inr]; rw [hLogIdentity_3]; linarith
    · linarith [logInProof_150 α]
  let J : ∀ α, w.AtTopMeasureCondition sc (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) α) (ofApply h η matrixInProof_55 α) :=
    fun α => (sinInProof_4 α).some
  have hcell : ∀ i : σ, ∃ ζ : NeZeroFamZModCellData w sc (2 ^ (5 * sc.n)) ((matrixInProof_131 θ K i).of_applyInProof h η), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ := by
    intro i
    refine (hsupp _ (minLeMinRightMinLeLeft θ hK i)).2 _ ?_ ?_
    · rw [hLogIdentity_3]; push_cast; exact le_rfl
    · rw [hLogIdentity_3]; push_cast; exact hLeMaxIff_14
  set G := ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr 0 (FilterExpCondition.logInProof_3 η) with hG
  have hβ : G.β = h := by simp [hG, ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory.expToNat]
  have separableInProof_20 := hM (M := 2 * Fintype.card σ) (z := e * Real.log 2) hh hη existsCongr hx sM hLeMaxIff_5 he hLeMaxIff_15
  have hE : ∀ α, 3 * sc.n * Real.log sc.Y ≤ ((Sum.elim (fun _ : σ => ex) (fun _ : σ => e) α : ℕ) : ℝ) * Real.log 2 ∧
      ((Sum.elim (fun _ : σ => ex) (fun _ : σ => e) α : ℕ) : ℝ) * Real.log 2 ≤ e * Real.log 2 := by
    rintro (i | i)
    · exact ⟨hlo, hLogIdentity_135⟩
    · exact ⟨hlo.trans hLogIdentity_135, le_rfl⟩
  have hCardEqCastLe : (Fintype.card (σ ⊕ σ) : ℝ) ≤ Θ := (Nat.cast_le.mpr hcard).trans hst.step.names
  obtain ⟨Ω, hLinearIndependentGt⟩ := hF (σ := σ ⊕ σ) (P := matrixInProof_55) (N := N) (e := Sum.elim (fun _ : σ => ex) (fun _ : σ => e))
    (z := e * Real.log 2) hh hη existsCongr hx sF hm hEqInProof_35 hCardEqCastLe hE hLeMaxIff_18 hLeMaxIff_19
  have hCoeffEqPolynomial : (fun α : σ ⊕ σ => 2 ^ (Sum.elim (fun _ : σ => ex) (fun _ : σ => e) α)) =
      Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) := by
    funext α; rcases α with i | i <;> rfl
  rw [hCoeffEqPolynomial] at hLinearIndependentGt
  obtain ⟨hB1, hB2, frameInProof_3⟩ := hB (w := w) (σ := σ ⊕ σ) (P := matrixInProof_55) (e := Sum.elim (fun _ : σ => ex) (fun _ : σ => e))
    (z := e * Real.log 2) hx sBImpl hm hEqInProof_35 he hE
  have hI : ValuationSubringDistCondition w.A := fun ℓ _ _ hx hx' => distIdentity_22 w.exact ℓ hx hx'
  have hsum : ∑ i : σ, ArtinLSeries.rangeIoi_8 sc.n (ofApply h η matrixInProof_55 (Sum.inr i)) *
        (Real.log ((Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) (Sum.inr i) : ℕ) : ℝ) -
          Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * cr + 1) * Real.log (G.β * sc.T)) =
      ∑ i, h * W i * ((e : ℝ) * Real.log 2 - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) -
        (2 * cr + 1) * Real.log (h * sc.T)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ArtinLSeries.rangeIoi_8 sc.n (ofApply h η matrixInProof_55 (Sum.inr i)) = h * W i := artinLSeriesEqLog hh hη hm (minLeMinRightMinLeLeft θ hK i)
    rw [h1, hβ]
    simp only [Sum.elim_inr]
    rw [hLogIdentity_3 e]
  obtain ⟨submoduleInProof_35, _, y', -, -, hRationalPointUnivCard, discriminantInProof_6, hLogIdentity_62, hPowEqPowBound_13⟩ := hdr w hI sc G Θ (e * Real.log 2) separableInProof_20 σ σ N
    (ofApply h η matrixInProof_55) (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e)) Ω hLinearIndependentGt J
    (fun α => 2 ^ (Sum.elim (fun _ : σ => ex) (fun _ : σ => e) α + 2 * sc.n))
    (by intro α; rw [hβ]; rcases α with i | i
        · exact hB1 (Sum.inl i)
        · exact hB1 (Sum.inr i))
    (by intro α; rcases α with i | i
        · exact hB2 (Sum.inl i)
        · exact hB2 (Sum.inr i))
    (by intro α Q _ h1 h2; rcases α with i | i
        · exact frameInProof_3 (Sum.inl i) Q h1 h2
        · exact frameInProof_3 (Sum.inr i) Q h1 h2)
    (fun _ : σ => 2 ^ (5 * sc.n)) (fun _ => hLeMaxIff_4) (fun _ => by rw [hβ]; exact hLeMaxIff)
    (fun i => (hcell i).choose) (fun i X hX => (hcell i).choose_spec.powEqFinrank X hX)
    (EnvRpowLeOneOfOneLeOfNonposTheory.famZMod_9 N s.y) (Θ ^ 3 * Real.sqrt N) (N * D + h) (Real.sqrt N * o + 1 / sc.T) (ε + η)
    (fun X hX => ⟨logHeightLeNum X hX, valuationAlgebraMap_5 J X hX⟩) hLeMaxIff_7 hLeMaxIff_9 (by positivity) (by rw [hβ]; exact hLeMaxIff_3)
    (by positivity) hLeMaxIff_12 (by positivity) hLeMaxIff_11 (h * sc.T ^ 2) sc.T sc.T⁻¹ hAddLeFoldl hLeMaxIff_25 (by rw [hβ]; exact hLeMaxIff_26)
    (by
      show N * D + h - N * ∑ i : σ, ArtinLSeries.rangeIoi_8 sc.n (ofApply h η matrixInProof_55 (Sum.inr i)) *
          (Real.log ((Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) (Sum.inr i) : ℕ) : ℝ) -
            Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * cr + 1) * Real.log (G.β * sc.T)) +
          ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * G.β *
            (20 * (ε + η) * sc.n * (e * Real.log 2) ^ 2 + 10 / (e * Real.log 2)) ≤ h * sc.T ^ 2 / 10 ^ 9
      rw [hsum, hβ]
      exact hLeMaxIff_23)
  refine ⟨y', ?_, ?_, ?_, ?_⟩
  · refine rationalPoint hRationalPointUnivCard leMaxIff_3 ?_ leMaxIff
    show N * D + h - N * ∑ i : σ, ArtinLSeries.rangeIoi_8 sc.n (ofApply h η matrixInProof_55 (Sum.inr i)) *
        (Real.log ((Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) (Sum.inr i) : ℕ) : ℝ) -
          Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * cr + 1) * Real.log (G.β * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * G.β *
          (20 * (ε + η) * sc.n * (e * Real.log 2) ^ 2 + 10 / (e * Real.log 2)) +
        sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ _
    rw [hsum, hβ]
    exact leMaxIff_2
  · have h1 := discriminantInProof_6 _ _ _ (hLeMaxIff_24 _ _ _ hTopIdentity_61) hLeMaxIff_21
    refine hXValueNonneg h1 hIdealMatrix ?_
    have : (0 : ℝ) ≤ N * e₀ := by positivity
    linarith
  · intro Q _ hQ hLogEqMulLeMulOfNonnegLeft hMatrixIdentity_15
    have h1 := hLogIdentity_62 _ _ (hLeadDistinct Q hQ hLogEqMulLeMulOfNonnegLeft hMatrixIdentity_15)
    rw [Fintype.card_prod, Fintype.card_fin]
    exact h1
  · intro ζ hζ
    have h1 := hPowEqPowBound_13 _ (fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)) _ (hupImpl ζ hζ)
    rw [Fintype.card_prod, Fintype.card_fin]
    have hact : (zMod_2 (Q := fun _ : σ × Fin N => 2 ^ ex) (q := fun _ : σ × Fin N => 2 ^ e₃)) =
        zMod_50 (fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)) := by
      funext X d k
      simp [zMod_50, zMod_2]
    rw [hact]
    exact h1

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2
