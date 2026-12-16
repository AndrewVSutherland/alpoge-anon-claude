module

public import P.ResidueBoxFamilies.ProductApproximation.ArtinLSeriesEqLog
public import P.ResidueBoxFamilies.ProductApproximation.LogLeM
public import P.ResidueBoxFamilies.ProductApproximation.FamZMod3
public import P.ResidueBoxFamilies.ProductApproximation.Matrix2
public import P.ResidueBoxFamilies.ProductApproximation.FamZMod
public import P.GaloisReductionEstimates.EquivariantFamilies.MvPolynomialGt
public import P.ResidueBoxFamilies.ProductApproximation.CardLog
public import P.BoxTileEstimates.TiledBoxFamilies.DistIdentity
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SubringCondition_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

theorem existsMatrixCard_5 (hH : NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∃ c : ℕ, ∀ {B x carrierInProof_13 Θ : ℝ} {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → MatrixInProof} {m e : ℕ} {f : σ → ℕ} {D R o ε : ℝ} (N : ℕ),
    1 ≤ x → MetricSpaceCountablePolynomialDep ce c C₀ B x carrierInProof_13 Θ sc h η (Fintype.card σ) →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → m ≤ sc.n →
    (e : ℝ) * Real.log 2 ≤ carrierInProof_13 → 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 → 0 ≤ ε → ε ≤ 1 / 2 →
    (∀ α, (P α).SubringLamCondition m 0 (FilterExpCondition.logInProof_3 η)) → (∀ α, 5 * sc.n ≤ f α) → (∀ α, f α + 2 * sc.n ≤ e) →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    mvPolynomialInProof_2 w sc h η P (fun _ : σ => 2 ^ e) D R o ε →
    Nonempty (mvPolynomialInProof_2 w sc h η (fun p : σ × Fin N => P p.1) (fun p : σ × Fin N => 2 ^ f p.1)
      (N * (D - h * (∑ α, MatrixInProof.wt (P α) η m 0 (FilterExpCondition.logInProof_3 η) * ((e : ℝ) - f α)) * Real.log 2) +
        C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2))
      (Θ ^ 13 * Real.sqrt N) (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (ε + 2 * η)) := by
  obtain ⟨cr, depGt_2⟩ := existsNeZeroFrame_2 hH
  obtain ⟨hMatrixIdentity_241, hLeMaxIff_13, hmid⟩ := logArtinLSeries cr
  obtain ⟨hSubringConditionPowBound, hfr⟩ := matrixLog_9 cr
  obtain ⟨hPowBound_160, hLeMaxIff_8, hbig⟩ := zLeLog hH cr
  obtain ⟨hHcomap_2, hLeMaxIff_10, hcop⟩ := EnvRpowLeOneOfOneLeOfNonposTheory.mvPolynomialBound_14 hH
  obtain ⟨hMaxInProof_3, hHcomapMulBound, C, hcomapImpl, hnum⟩ := HindepSubtypeUnivEquivTheory.cardLog_2 cr
  obtain ⟨hHjj_5, realInProof_138, hsup⟩ := uLeLog hH
  refine ⟨max (max (max hMatrixIdentity_241 hSubringConditionPowBound) (max hPowBound_160 hHcomap_2)) (max hMaxInProof_3 hHjj_5),
    max (max (max hLeMaxIff_13 cr) (max hLeMaxIff_8 hLeMaxIff_10)) (max hHcomapMulBound realInProof_138), C, hcomapImpl, ?_⟩
  intro ce hce
  simp only [max_le_iff] at hce
  obtain ⟨⟨⟨hLeTransIdentity_38, hLeTransIdentity_41⟩, hLeTransIdentity_79, hLeMaxIff_17⟩, hLeMaxIff_2, hLeMaxIff_6⟩ := hce
  obtain ⟨countableMvPolynomial, hM⟩ := hmid ce hLeTransIdentity_38
  obtain ⟨cF, hF⟩ := hfr ce hLeTransIdentity_41
  obtain ⟨cBImpl, hB⟩ := hbig ce hLeTransIdentity_79
  obtain ⟨mvPolynomialBound, hAddIdentity_11⟩ := hcop ce hLeMaxIff_17
  obtain ⟨cN, hN⟩ := hnum ce hLeMaxIff_2
  obtain ⟨cS, hS⟩ := hsup ce hLeMaxIff_6
  refine ⟨max (max (max countableMvPolynomial cF) (max cBImpl mvPolynomialBound)) (max cN cS), ?_⟩
  intro B x carrierInProof_13 Θ w sc h η σ _ _ _ P m e f D R o ε N hx hst hR0Impl hRBound_2 hD0 hDLeMul_2 hONonneg_2 hOLePow hm he hlo hε0 hSubMemPow hP
    hPostCarrier hf2 hN1 hN2 s
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hh1Impl : (1 : ℝ) ≤ h := (one_le_pow₀ coefficientNormInProof).trans hst.isDedekindDomainNeIsIntegral.hPowLeH
  have hh : 0 < h := by linarith
  have hη : 0 < η := hst.hValuePos_2
  have existsCongr : η ≤ 1 / 50 := hst.step.arithmeticPos.trans (by norm_num)
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hst.step.ge
  have hEInProof_7 : carrierInProof_13 ≤ Θ := hst.hLe_14
  have sM := hst.mono (c' := countableMvPolynomial) (C₀' := hLeMaxIff_13) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have sF := hst.mono (c' := cF) (C₀' := cr) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have sBImpl := hst.mono (c' := cBImpl) (C₀' := hLeMaxIff_8) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have intermediateFieldSubmatrix := hst.mono (c' := mvPolynomialBound) (C₀' := hLeMaxIff_10) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have spanToList := hst.mono (c' := cN) (C₀' := hHcomapMulBound) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  have modularFormEta := hst.mono (c' := cS) (C₀' := realInProof_138) hx (by simp [le_max_iff]) (by simp [le_max_iff]) le_rfl
  set W : σ → ℝ := fun α => MatrixInProof.wt (P α) η m 0 (FilterExpCondition.logInProof_3 η) with spaceInProof_39
  have hW : ∀ α, 0 ≤ W α ∧ W α ≤ sc.n := by
    intro α
    obtain ⟨h0, h1⟩ := logLeM (P := P α) (m := m) hη (hst.step.arithmeticPos.trans (by norm_num)) (hP α).2.1
    exact ⟨h0, h1.trans (by exact_mod_cast hm)⟩
  obtain ⟨hLeMaxIff_16, hLeMaxIff_14, hLeMaxIff_5, hLeMaxIff_15, hLeMaxIff_18, hLeMaxIff_19, hLeMaxIff_4, hLeMaxIff, hLeMaxIff_7, hLeMaxIff_9, hLeMaxIff_3, hLeMaxIff_12, hLeMaxIff_11, leMaxIff_3, leMaxIff_2, leMaxIff, hLeMaxIff_22⟩ :=
    hN (W := W) hx spanToList hD0 hDLeMul_2 hONonneg_2 hOLePow hε0 hSubMemPow hlo he hPostCarrier hf2 hN1 hN2 hW
  have hl2Impl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLogIdentity_3 : ∀ k : ℕ, Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
    intro k; push_cast; exact Real.log_pow 2 k
  have hfe : ∀ α, (f α : ℝ) * Real.log 2 ≤ e * Real.log 2 := by
    intro α
    have : (f α : ℝ) ≤ e := by exact_mod_cast (le_trans (Nat.le_add_right _ _) (hf2 α))
    exact mul_le_mul_of_nonneg_right this hl2Impl.le
  have hPowEqPowLePowRight_8 : Θ ^ 2 ≤ (N : ℝ) := (pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)).trans hN1
  obtain ⟨logHeightLeNum, valuationAlgebraMap_5, -⟩ := hAddIdentity_11 N hx intermediateFieldSubmatrix hm hP (fun _ => by rw [hLogIdentity_3]; linarith) hR0Impl hRBound_2 hD0 hDLeMul_2 hONonneg_2 hOLePow
    hε0 (by linarith) hPowEqPowLePowRight_8 hN2 s
  obtain ⟨hsupp, -⟩ := hS (U := sc.T / 4) hx modularFormEta hm le_rfl
  have sinInProof_4 : ∀ α, Nonempty (w.AtTopMeasureCondition sc (2 ^ e) ((P α).of_applyInProof h η)) := by
    intro α
    refine (hsupp (P α) (hP α)).1 _ ?_ ?_
    · rw [hLogIdentity_3]; exact hlo
    · rw [hLogIdentity_3]; linarith
  let J : ∀ α, w.AtTopMeasureCondition sc ((fun _ : σ => 2 ^ e) α) (ofApply h η P α) := fun α => (sinInProof_4 α).some
  have hcell : ∀ α, ∃ ζ : NeZeroFamZModCellData w sc (2 ^ f α) ((P α).of_applyInProof h η), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ := by
    intro α
    refine (hsupp _ (hP α)).2 _ ?_ ?_
    · rw [hLogIdentity_3]
      have : (5 * sc.n : ℝ) ≤ f α := by exact_mod_cast hPostCarrier α
      push_cast
      exact mul_le_mul_of_nonneg_right this hl2Impl.le
    · rw [hLogIdentity_3]; linarith [hfe α]
  set G := ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory.expToNat hh hη existsCongr 0 (FilterExpCondition.logInProof_3 η) with hG
  have hβ : G.β = h := by simp [hG, ArtinLSeries.BoxShearEstimates.MeasurableCeilLtSelfPowTheory.expToNat]
  have separableInProof_20 := hM (M := Fintype.card σ) (z := e * Real.log 2) hh hη existsCongr hx sM hLeMaxIff_5 he hLeMaxIff_15
  have hE : ∀ α : σ, 3 * sc.n * Real.log sc.Y ≤ (((fun _ : σ => e) α : ℕ) : ℝ) * Real.log 2 ∧
      (((fun _ : σ => e) α : ℕ) : ℝ) * Real.log 2 ≤ e * Real.log 2 := fun _ => ⟨hlo, le_rfl⟩
  obtain ⟨Ω, hLinearIndependentGt⟩ := hF (σ := σ) (P := P) (N := N) (e := fun _ : σ => e) (z := e * Real.log 2) hh hη existsCongr hx sF hm
    hP hst.step.names hE hLeMaxIff_18 hLeMaxIff_19
  obtain ⟨hB1, hB2, frameInProof_3⟩ := hB (w := w) (σ := σ) (P := P) (e := fun _ : σ => e) (z := e * Real.log 2) hx sBImpl hm hP
    he hE
  have hI : ValuationSubringDistCondition w.A := fun ℓ _ _ hx hx' => distIdentity_22 w.exact ℓ hx hx'
  obtain ⟨submoduleInProof_35, _, -, -, -, hZImpl⟩ := depGt_2 w hI sc G Θ (e * Real.log 2) separableInProof_20 σ N (ofApply h η P) (fun _ : σ => 2 ^ e) Ω hLinearIndependentGt
    J (fun _ : σ => 2 ^ (e + 2 * sc.n)) (fun α => by rw [hβ]; exact hB1 α) (fun α => hB2 α)
    (fun α Q _ h1 h2 => frameInProof_3 α Q h1 h2) Finset.univ (fun α => 2 ^ f α) (fun α _ => hLeMaxIff_4 α)
    (fun α _ => by rw [hβ]; exact hLeMaxIff α) (fun α _ => (hcell α).choose)
    (fun α _ X hX => (hcell α).choose_spec.powEqFinrank X hX)
    (EnvRpowLeOneOfOneLeOfNonposTheory.famZMod_9 N s.y) (Θ ^ 3 * Real.sqrt N) (N * D + h) (Real.sqrt N * o + 1 / sc.T) (ε + η)
    (fun X hX => ⟨logHeightLeNum X hX, valuationAlgebraMap_5 J X hX⟩) hLeMaxIff_7 hLeMaxIff_9 (by positivity) (by rw [hβ]; exact hLeMaxIff_3)
    (by positivity) hLeMaxIff_12 (by positivity) hLeMaxIff_11
  obtain ⟨st⟩ := HindepSubtypeUnivEquivTheory.mvPolynomialGt_23 (w := w) (sc := sc) (h := h) (η := η) (P := P) J
    (fun α _ => (hcell α).choose) (fun α _ => (hcell α).choose_spec) _ hZImpl
    (ε' := ε + 2 * η) (by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_right hLeMaxIff_22 (Real.sqrt_nonneg _))
  have hsum : ∑ α ∈ Finset.univ, ArtinLSeries.rangeIoi_8 sc.n (ofApply h η P α) *
        (Real.log (((fun _ : σ => 2 ^ e) α : ℕ) : ℝ) - Real.log (((fun α => 2 ^ f α) α : ℕ) : ℝ) -
          (2 * cr + 1) * Real.log (G.β * sc.T)) =
      ∑ α, h * W α * ((e : ℝ) * Real.log 2 - Real.log ((2 ^ f α : ℕ) : ℝ) - (2 * cr + 1) * Real.log (h * sc.T)) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    have h1 : ArtinLSeries.rangeIoi_8 sc.n (ofApply h η P α) = h * W α := artinLSeriesEqLog hh hη hm (hP α)
    rw [h1, hβ, hLogIdentity_3 e]
  obtain ⟨st', -⟩ := mvPolynomialInProof_2.mono (D' := N * (D - h * (∑ α, MatrixInProof.wt (P α) η m 0 (FilterExpCondition.logInProof_3 η) * ((e : ℝ) - f α)) *
      Real.log 2) + C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2))
    (R' := Θ ^ 13 * Real.sqrt N) (o' := Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (ε' := ε + 2 * η)
    (by
      show N * D + h - N * ∑ α ∈ Finset.univ, ArtinLSeries.rangeIoi_8 sc.n (ofApply h η P α) *
          (Real.log (((fun _ : σ => 2 ^ e) α : ℕ) : ℝ) - Real.log (((fun α => 2 ^ f α) α : ℕ) : ℝ) -
            (2 * cr + 1) * Real.log (G.β * sc.T)) +
          ((Fintype.card σ * N : ℕ) : ℝ) * G.β *
            (20 * (ε + η) * sc.n * (e * Real.log 2) ^ 2 + 10 / (e * Real.log 2)) ≤ _
      rw [hsum, hβ]
      exact leMaxIff_2)
    leMaxIff_3 leMaxIff le_rfl st
  exact ⟨st'⟩

end ArtinLSeries.CutOutInWeightImpl.SubringCondition_2
