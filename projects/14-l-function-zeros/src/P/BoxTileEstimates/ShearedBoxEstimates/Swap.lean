module

public import P.BoxTileEstimates.ShearedBoxEstimates.MeasureTheoryBigOperators
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.LastCasesCardLeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates ArtinLSeries.BoxTileEstimates.BoxNeZeroTheory

theorem swap (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → ∀ hi : ℝ, (σ' : ℝ) ≤ hi → 4 * hi ≤ k * σ' →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : MixedSampleSpace → Box Q) (Z : MixedSampleSpace → Box N), IsUniformLocal (pairVariables B' Z) →
    ∀ D : BinaryForms.Data w.A.M (k + 1), (∀ u, D.R u = R) →
      (∀ u : Fin k, D.z u.castSucc = BinaryForms.roundedTruncation R (σ' • (famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y (pairVariables B' Z))) →
      D.z (Fin.last k) = BinaryForms.roundedTruncation R (hi.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z) ⊞₂ hi.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e B')) →
    ∃ D' : BinaryForms.Data w.A.M (k + 1), D'.g = D.g ∧ (∀ u, D'.R u = R) ∧ (∀ u, w.A.IsFiniteStepGenerated (D'.z u)) ∧
      (∀ u, w.d.D (D'.z u) ≤ ((σ' : ℝ) + hi) * sc.G ^ 20) ∧
      (∀ u : Fin k, dist (D'.z u.castSucc) (σ' • (famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y (pairVariables B' Z)) ≤ σ' * (sc.T ^ c₁)⁻¹ + 4) ∧
      dist (D'.z (Fin.last k)) (hi.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e Z) ⊞₂ hi.toNNReal • entropyFiltration w.A.toGaussianGeometry (submoduleZMod_34 e B')) ≤ hi * (sc.T ^ c₁)⁻¹ + 4 ∧
      ∀ u, dist (D.z u) (D'.z u) ≤ 3 * (((σ' : ℝ) + hi) * (sc.T ^ c₁)⁻¹) + 10 := by
  classical
  obtain ⟨tagInProof_10, hMulNeZeroDistinct_2⟩ := DivInvEqMulInvLeOneOfOneLeTheory.neZeroLeRationalPoint hS c₁
  refine ⟨max tagInProof_10 (max c₁ 30), ?_⟩
  intro c hc w sc g invLeInv hCoeffMemSubring Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ ValuationMatrixCondition hCS J k ν hk hν σ' hσ' hi castSuccInProof_7 hhi R
    hR1 ofComplexInProof_7 hR2Impl B' Z hBZ D hRMembership hDz castSuccInProof_6
  have hc1 : tagInProof_10 ≤ c := le_trans (le_max_left _ _) hc
  have hLeTransIdentity_185 : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hMaxEqLeTrans_5 : 30 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hIndepGt : sc.T ≤ sc.G := sc.maxBound
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hG1Impl : (1 : ℝ) ≤ sc.G := by linarith
  have hAddBound_15 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) invLeInv.2.2.2.1
  have hPowEqLeTrans_51 : sc.T ^ c ≤ sc.G := by
    refine le_trans ?_ hCoeffMemSubring
    exact pow_le_pow_left₀ (by linarith) (by nlinarith) c
  have hPowIdentity_524 : sc.T ^ c₁ ≤ sc.G ^ 4 :=
    le_trans (pow_le_pow_right₀ coefficientNormInProof hLeTransIdentity_185) (le_trans hPowEqLeTrans_51 (le_self_pow₀ hG1Impl (by norm_num)))
  have hTLePow_2 : sc.T ^ 30 ≤ sc.G := le_trans (pow_le_pow_right₀ coefficientNormInProof hMaxEqLeTrans_5) hPowEqLeTrans_51
  have hOBound_3 : (sc.G ^ 4)⁻¹ ≤ (sc.T ^ c₁)⁻¹ := inv_anti₀ (by positivity) hPowIdentity_524
  have hONonneg_2 : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ := by positivity
  have hPrimrecSuccIdentity : (sc.T ^ c₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)
  have hPowEqInvLeOneOfOneLe_5 : (sc.G ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hG1Impl)
  have hMaxIdentity : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    have h := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num : (1 : ℝ) / 100 ≤ 1)
    rwa [Real.rpow_one] at h
  have hNNRealIdentity_12 : (0 : ℝ) ≤ σ' := NNReal.coe_nonneg σ'
  have hCardEqBy_32 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ'
  have hi0Impl : 0 ≤ hi := le_trans hNNRealIdentity_12 castSuccInProof_7
  have hPowBound_95 : (σ' : ℝ) ≤ sc.G ^ 2 := by
    have h5 : (0 : ℝ) < sc.G ^ 5 := by positivity
    have h7 : sc.G ^ 2 * sc.G ^ 5 = sc.G ^ 7 := by ring
    have : (σ' : ℝ) * sc.G ^ 5 ≤ sc.G ^ 2 * sc.G ^ 5 := by linarith
    exact le_of_mul_le_mul_right this h5
  have hKMembership_2 : (k : ℝ) ≤ sc.G := le_trans hk (le_trans hMaxIdentity hIndepGt)
  have hMulLeCard : (k : ℝ) * σ' ≤ sc.G ^ 3 := by
    calc (k : ℝ) * σ' ≤ sc.G * sc.G ^ 2 := mul_le_mul hKMembership_2 hPowBound_95 hNNRealIdentity_12 (by linarith)
      _ = sc.G ^ 3 := by ring
  have hLtSuccIffIdentity_5 : hi ≤ sc.G ^ 3 := by linarith
  have hti : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ hi0Impl
  obtain ⟨hZModEqBy_2, hZu, hIndepIdentity_4⟩ := indepIff.mp hBZ
  have hfo : ∀ {M : σ → ℕ} (V : MixedSampleSpace → Box M), IsDeterminedBy (submoduleZMod_34 e V) V := fun V ω ω' h => by
    show (fun x => V ω (elimInr_18 e x)) = (fun x => V ω' (elimInr_18 e x))
    rw [h]
  have hind : Indep (submoduleZMod_34 e Z) (submoduleZMod_34 e B') := hIndepIdentity_4.symm.mono (hfo Z) (hfo B')
  have hCardEqBy_170 : Fintype.card (Pl ⊕ rInProof_4) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h ⊢
    omega
  have hNeZeroBound : ∀ {M : σ → ℕ} [∀ α, NeZero (M α)], (∀ α, Real.log (M α) ≤ sc.T / 100) →
      ∀ V : MixedSampleSpace → Box M, Loc V → H (submoduleZMod_34 e V) ≤ sc.T ^ 2 := by
    intro M _ hM V hV
    have hL : Loc (submoduleZMod_34 e V) := hV.rootSharpMordellConjecture (hfo V)
    refine le_trans (ZeroFreeHalfPlane.logBound_3 hL) ?_
    rw [Fintype.card_pi]
    simp only [ZMod.card]
    rw [Nat.cast_prod, Real.log_prod (fun x _ => Nat.cast_ne_zero.mpr (NeZero.ne _))]
    have differentiableOnEqExp : ∀ x : Pl ⊕ rInProof_4, Real.log (M (elimInr_18 e x)) ≤ sc.T / 100 := fun x => hM _
    refine le_trans (Finset.sum_le_sum fun x _ => differentiableOnEqExp x) ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hOneLeC_3 : (Fintype.card (Pl ⊕ rInProof_4) : ℝ) ≤ sc.T := by
      have h := hCS.card_le
      have h' : (Fintype.card (Pl ⊕ rInProof_4) : ℝ) ≤ Fintype.card σ := by exact_mod_cast hCardEqBy_170
      linarith
    have hT0Impl : (0 : ℝ) ≤ sc.T / 100 := by positivity
    calc (Fintype.card (Pl ⊕ rInProof_4) : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) :=
          mul_le_mul_of_nonneg_right hOneLeC_3 hT0Impl
      _ ≤ sc.T ^ 2 := by nlinarith
  have hLogBound_38 : ∀ α, Real.log (N α) ≤ sc.T / 100 := by
    intro α
    have inlInr : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have idealAbsNorm_17 : (N α : ℝ) ≤ Q α := by
      have h1 := hCS.hLe_4 α
      have h2 : (N α : ℝ) ≤ N α * sc.T ^ c := le_mul_of_one_le_right inlInr.le (one_le_pow₀ coefficientNormInProof)
      linarith
    exact le_trans (Real.log_le_log inlInr idealAbsNorm_17) (hCS.hLogBound_3 α)
  obtain ⟨hsum, psumInProof_2⟩ := DivInvEqMulInvLeOneOfOneLeTheory.lamIdentity_28 w (submoduleZMod_34 e Z) (submoduleZMod_34 e B') hind.1 hind.2.1 hind hT hTLePow_2
    (hNeZeroBound hLogBound_38 Z hZu.1) (hNeZeroBound hCS.hLogBound_3 B' hZModEqBy_2.1) hi.toNNReal (by rw [hti]; exact hLtSuccIffIdentity_5)
  have lastInProof_8 : ((hi.toNNReal : ℝ≥0) : ℝ) * (sc.G / 2 + (sc.G ^ 4)⁻¹) + 4 ≤ R := by
    rw [hti]
    have h1 : hi * (sc.G ^ 4)⁻¹ ≤ hi := mul_le_of_le_one_right hi0Impl hPowEqInvLeOneOfOneLe_5
    have h2 : 100 * hi ≤ hi * sc.G := by
      have := mul_le_mul_of_nonneg_left (show (100 : ℝ) ≤ sc.G by linarith) hi0Impl
      linarith
    have h3 : 100 ≤ (σ' : ℝ) * sc.G := by
      have := mul_le_mul hCardEqBy_32 (show (100 : ℝ) ≤ sc.G by linarith) (by norm_num) hNNRealIdentity_12
      linarith
    have h4 : hi * (sc.G / 2 + (sc.G ^ 4)⁻¹) = hi * sc.G / 2 + hi * (sc.G ^ 4)⁻¹ := by ring
    have h5 : ((σ' : ℝ) + hi) * sc.G = σ' * sc.G + hi * sc.G := by ring
    linarith
  have hToNNRealEqBy_4 : 1 ≤ hi.toNNReal := by
    rw [← NNReal.coe_le_coe, hti, NNReal.coe_one]
    linarith
  obtain ⟨existsEqNegOfNatSmul, hCastSucc_7, hCastSucc_11, hCastSucc_12, hCastSucc_10, hCastSucc_6⟩ := DivInvEqMulInvLeOneOfOneLeTheory.supportMonomialLeDist_4 psumInProof_2 hToNNRealEqBy_4 lastInProof_8
  rw [hti] at hCastSucc_12 hCastSucc_10 hCastSucc_6
  rw [← hsum] at hCastSucc_10 hCastSucc_6
  have hFinitePlaceIdentity_4 : (σ' : ℝ) * (sc.G ^ 4 + (sc.T ^ c₁)⁻¹) + 4 ≤ R := by
    have subgroupInProof_13 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ hG1Impl
    have h1 : (σ' : ℝ) * sc.G ^ 5 = σ' * sc.G ^ 4 * sc.G := by ring
    have h2 : 100 * ((σ' : ℝ) * sc.G ^ 4) ≤ σ' * sc.G ^ 4 * sc.G := by
      have := mul_le_mul_of_nonneg_left (show (100 : ℝ) ≤ sc.G by linarith) (by positivity : (0 : ℝ) ≤ σ' * sc.G ^ 4)
      linarith
    have h3 : (σ' : ℝ) ≤ σ' * sc.G ^ 4 := le_mul_of_one_le_right hNNRealIdentity_12 subgroupInProof_13
    have h4 : (σ' : ℝ) * (sc.T ^ c₁)⁻¹ ≤ σ' := mul_le_of_le_one_right hNNRealIdentity_12 hPrimrecSuccIdentity
    have h5 : (σ' : ℝ) * (sc.G ^ 4 + (sc.T ^ c₁)⁻¹) = σ' * sc.G ^ 4 + σ' * (sc.T ^ c₁)⁻¹ := by ring
    linarith
  have hfin : ∀ u : Fin k, ∃ z : w.A.M.F, BinaryForms.IsIntegerStepWithin z R ∧ w.A.IsFiniteStepGenerated z ∧ w.d.D z ≤ ((σ' : ℝ) + hi) * sc.G ^ 20 ∧
      dist z (σ' • (famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν u) N).Y (pairVariables B' Z)) ≤ σ' * (sc.T ^ c₁)⁻¹ + 4 ∧
      dist (D.z u.castSucc) z ≤ 3 * (((σ' : ℝ) + hi) * (sc.T ^ c₁)⁻¹) + 10 := by
    intro u
    have toSInProof := hMulNeZeroDistinct_2 c hc1 w sc g invLeInv hCoeffMemSubring e st m l L q₀ N Q ValuationMatrixCondition hCS J (ν u) (hν u) (pairVariables B' Z) hBZ
    obtain ⟨z, hzI, iooCarrier_4, hzDImpl, distMvPolynomial, hzo⟩ := DivInvEqMulInvLeOneOfOneLeTheory.supportMonomialLeDist_4 toSInProof hσ' hFinitePlaceIdentity_4
    refine ⟨z, hzI, iooCarrier_4, ?_, distMvPolynomial, ?_⟩
    · exact le_trans hzDImpl (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · rw [hDz u, dist_comm]
      have h := mul_le_mul_of_nonneg_right (show (σ' : ℝ) ≤ σ' + hi by linarith) hONonneg_2
      linarith
  choose valuationSubringValuation hzf using hfin
  set z' : Fin (k + 1) → w.A.M.F := fun v => Fin.lastCases (motive := fun _ => w.A.M.F) existsEqNegOfNatSmul valuationSubringValuation v with hz'
  have hzlImpl : z' (Fin.last k) = existsEqNegOfNatSmul := by simp [hz']
  have hzcImpl : ∀ u : Fin k, z' u.castSucc = valuationSubringValuation u := fun u => by simp [hz']
  have hint : ∀ v, BinaryForms.IsIntegerStepWithin (z' v) (D.R v) := by
    intro v
    rw [hRMembership v]
    refine Fin.lastCases ?_ (fun u => ?_) v
    · rw [hzlImpl]; exact hCastSucc_7
    · rw [hzcImpl]; exact (hzf u).1
  refine ⟨⟨D.g, D.det, D.pairwise_point_ne, z', D.R, hint⟩, rfl, hRMembership, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    refine Fin.lastCases ?_ (fun u => ?_) v
    · show w.A.IsFiniteStepGenerated (z' (Fin.last k))
      rw [hzlImpl]; exact hCastSucc_11
    · show w.A.IsFiniteStepGenerated (z' u.castSucc)
      rw [hzcImpl]; exact (hzf u).2.1
  · intro v
    refine Fin.lastCases ?_ (fun u => ?_) v
    · show w.d.D (z' (Fin.last k)) ≤ _
      rw [hzlImpl]
      exact le_trans hCastSucc_12 (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · show w.d.D (z' u.castSucc) ≤ _
      rw [hzcImpl]; exact (hzf u).2.2.1
  · intro u
    show dist (z' u.castSucc) _ ≤ _
    rw [hzcImpl]; exact (hzf u).2.2.2.1
  · show dist (z' (Fin.last k)) _ ≤ _
    rw [hzlImpl]
    have h := mul_le_mul_of_nonneg_left hOBound_3 hi0Impl
    linarith
  · intro v
    refine Fin.lastCases ?_ (fun u => ?_) v
    · show dist (D.z (Fin.last k)) (z' (Fin.last k)) ≤ _
      rw [hzlImpl, castSuccInProof_6, dist_comm]
      have h1 := mul_le_mul_of_nonneg_left hOBound_3 hi0Impl
      have h2 := mul_le_mul_of_nonneg_right (show hi ≤ (σ' : ℝ) + hi by linarith) hONonneg_2
      linarith
    · show dist (D.z u.castSucc) (z' u.castSucc) ≤ _
      rw [hzcImpl]; exact (hzf u).2.2.2.2

end ArtinLSeries.BoxTileEstimates.LastCasesCardLeTheory
