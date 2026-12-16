module

public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.RationalPointProperty.Chart
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.GaloisPrimeEstimates.ScaleParameters.SpanUniv
public import P.ResidueBoxProfiles.SqrtDistanceBounds.AddLeMatrix
public import P.ResidueBoxFamilies.FamilyClosenessBounds.LogBound2
public import P.ResidueBoxProfiles.SqrtDistanceBounds.CastAddEqV
public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.EnvBoxTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl

def ElimNeZeroCondition_5 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U envInProof US zc : ℝ} {realInProof_114 Q₂ Q q₁ elimInProof_9 : ℕ} [NeZero realInProof_114] [NeZero Q₂] [NeZero Q] [NeZero q₁] [NeZero elimInProof_9],
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    4 ^ artinLSeriesCutOutInWeight β r * (artinLSeriesCutOutInWeight β r + 1) * sc.T ^ 10 * Q₂ ≤ realInProof_114 → envInProof ≤ Real.log realInProof_114 → Real.log realInProof_114 + 10 * Real.log sc.T ≤ US →
    Real.log Q ≤ US → zc ≤ Real.log q₁ → Real.log q₁ ≤ z →
    ∀ J₂ : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc realInProof_114 ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η),
      ∀ ζ : ∀ x : SubringOrderExponentTestData Φ β r, NeZeroFamZModCellData w sc q₁ ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η), (∀ x, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ x)) →
        ∀ (v : Fin 3) (A : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q₂) (B' : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => Q)
          (Z : MixedSampleSpace → BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => elimInProof_9), IsUniformLocal (fun o => (A o, (B' o, Z o))) →
          radius ((setoidInProof (some (onePointZMod_3 v)) Q₂ (FamImpl.productSubmodules fun x => (J₂ x).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y A) ^ 2 ≤ C * sc.T ^ (1 / 1000 : ℝ) * (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) ∧
            radius ((setoidInProof (some (onePointZMod_3 v)) elimInProof_9 (FamImpl.productSubmodules fun x => (ζ x).toFamImpl)).Y Z) ^ 2 ≤ C * sc.T ^ (1 / 1000 : ℝ) * (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) ∧
            radius (entropyFiltration w.A.toGaussianGeometry B') ^ 2 ≤ C * sc.T ^ (1 / 1000 : ℝ) * (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ)

namespace EnvSubLeIffLeAddTheory

theorem ofApplyCard {c : ℕ} {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {k₀ : ℤ} {Θ z lo U envInProof US zc : ℝ} {FixMemMvPolynomialSymplecticGroup : ℕ} [NeZero FixMemMvPolynomialSymplecticGroup]
    (hR : ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0)
    (J : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η)) :
    (∑ x : SubringOrderExponentTestData Φ β r, rangeIoi sc.n ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η) ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η)) ≤
      Θ * (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) := by
  obtain ⟨X, Y, hXY, -⟩ := ZeroFreeHalfPlane.PrimesRightInvTheory.existsSubmoduleZMod_3 FixMemMvPolynomialSymplecticGroup FixMemMvPolynomialSymplecticGroup
  have hX : IsUniformLocal X := ArithmeticProofFramework.ResidueGeometry.IsUniformLocal.computableGt hXY
  calc (∑ x : SubringOrderExponentTestData Φ β r, rangeIoi sc.n ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η) ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η))
        ≤ ∑ _x : SubringOrderExponentTestData Φ β r, Θ :=
        Finset.sum_le_sum fun x _ => (ArtinLSeries.ResidueFamilyEstimates.ContinuousCoeContinuousOnInvTheory.logBound_81 (J x) hX).trans hR.env.hLogBound_7
    _ = Θ * (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; rfl


theorem submoduleIdentity_233 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] (c : ℝ≥0) (y : FamImpl w Γ) :
    submoduleInProof_46 (FamImpl.smul c y) = c * submoduleInProof_46 y := by
  unfold submoduleInProof_46
  split_ifs with h
  · exact valuationIdentity_3 _ _
  · simp

theorem submoduleNonneg_2 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] (y : FamImpl w Γ) : 0 ≤ submoduleInProof_46 y := by
  unfold submoduleInProof_46
  split_ifs
  · exact valueNonneg _
  · exact le_refl _

theorem submoduleSetoid {w : ZeroFreeHalfPlane.PairMemDomUpperData} {β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {q elimInProof_9 : ℕ} [NeZero q]
    [NeZero elimInProof_9] (v : Fin 3) (P : FamImpl w (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => q)) :
    submoduleInProof_46 (setoidInProof (β := β) (some (onePointZMod_3 v)) elimInProof_9 P) ≤ submoduleInProof_46 P := by
  unfold setoidInProof
  rw [submoduleIdentity_233]
  have h1 := ShiftedCoefficientFamilies.submoduleBound_13 (q' := fun _ : SubringOrderExponentTestData Φ β r => elimInProof_9) (some (onePointZMod_3 v)) (2 * r : ℝ≥0)
    (FamImpl.smul (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) P)
  rw [submoduleIdentity_233] at h1
  by_cases hρ : (artinLSeriesCutOutInWeight_2 β r : ℝ≥0) = 0
  · rw [hρ, inv_zero, NNReal.coe_zero, zero_mul]
    exact submoduleNonneg_2 _
  · calc ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹ : ℝ≥0) * submoduleInProof_46 _ ≤ ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0)⁻¹ : ℝ≥0) * ((artinLSeriesCutOutInWeight_2 β r : ℝ≥0) * submoduleInProof_46 P) :=
          mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg _)
      _ = submoduleInProof_46 P := by
          rw [← mul_assoc, NNReal.coe_inv, inv_mul_cancel₀ (by exact_mod_cast hρ), one_mul]

theorem submoduleLeSum_3 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ x, NeZero (q x)]
    (F : ∀ x, FamImpl w (ZMod (q x))) (b : σ → ℝ) (hb0Impl : ∀ x, 0 ≤ b x)
    (hb : ∀ x (X : MixedSampleSpace → ZMod (q x)), IsUniformLocal X → radius ((F x).Y X) ^ 2 ≤ b x) :
    submoduleInProof_46 (FamImpl.productSubmodules F) ^ 2 ≤ ∑ x, b x := by
  have hR0Impl : 0 ≤ ∑ x, b x := Finset.sum_nonneg fun x _ => hb0Impl x
  unfold submoduleInProof_46
  split_ifs with h
  · obtain ⟨hU, hI⟩ := (iffCardSubmoduleIndep (E := fun x o => h.choose o x)).mp h.choose_spec
    have hx : ∀ x, ((F x).Y fun o => h.choose o x).firstMoment = 0 ∧ IsFixedByStabilizer (fun o => h.choose o x) ((F x).Y fun o => h.choose o x) :=
      fun x => ⟨(F x).mean _ (hU x), (F x).fix _ (hU x)⟩
    obtain ⟨-, hn, -⟩ := zMod_8 hI hx hx
    show radius (boxSum Finset.univ fun x => (F x).Y fun o => h.choose o x) ^ 2 ≤ _
    rw [hn]
    exact Finset.sum_le_sum fun x _ => hb x _ (hU x)
  · simpa using hR0Impl

theorem powBoundInProof_638 {Θ T : ℝ} {c : ℕ} (hT : 1 ≤ T) (hc : 1000 ≤ c) (hΘ : Θ ^ c ≤ T) :
    Θ ≤ T ^ (1 / 1000 : ℝ) := by
  rcases le_or_gt Θ 1 with h1 | h1
  · exact h1.trans (Real.one_le_rpow hT (by norm_num))
  · have hPowEqLeTrans_2 : Θ ^ (1000 : ℕ) ≤ T := (pow_le_pow_right₀ h1.le hc).trans hΘ
    have hFrameIdentity_4 : 0 ≤ Θ := by linarith
    calc Θ = (Θ ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hFrameIdentity_4]
          norm_num
      _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) hPowEqLeTrans_2 (by norm_num)

theorem valueNonneg_451 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : 0 ≤ rangeIoi n a b := by
  unfold rangeIoi
  exact Finset.sum_nonneg fun m _ => MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
    div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)

end EnvSubLeIffLeAddTheory

open EnvSubLeIffLeAddTheory in
theorem normLeEval : ElimNeZeroCondition_5 := by
  refine ⟨1000, 101, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc realInProof_114 Q₂ Q q₁ elimInProof_9 _ _ _ _ _ hN hR hOneLeMul_3 hl1Impl hl2Impl realInProof_36 hltInProof hLBound
    J₂ ζ hζ v A B' Z hU
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hΘ : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := powBoundInProof_638 coefficientNormInProof (le_refl _) hR.env.hPowBound_10
  have hu1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow coefficientNormInProof (by norm_num)
  set M : ℝ := (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) with cardInProof_157
  have hM0Impl : 0 ≤ M := Nat.cast_nonneg _
  have transvectionInProof_6 := ofApplyCard hR J₂
  obtain ⟨hA, hBZ, -⟩ := indepIff.1 hU
  obtain ⟨hB', hZImpl, -⟩ := indepIff.1 hBZ
  have hEBound : sc.e * sc.T ≤ 1 := by
    have h1 : sc.e ≤ (sc.T ^ 1000)⁻¹ := hR.env.addLeLog
    have h2 : (sc.T ^ 1000)⁻¹ ≤ sc.T⁻¹ :=
      inv_anti₀ hT0Impl (le_self_pow₀ coefficientNormInProof (by norm_num))
    have h3 : sc.e * sc.T ≤ sc.T⁻¹ * sc.T := mul_le_mul_of_nonneg_right (h1.trans h2) hT0Impl.le
    rwa [inv_mul_cancel₀ hT0Impl.ne'] at h3
  have he0 : 0 ≤ sc.e := sc.valuePos.le
  set G := ∑ x : SubringOrderExponentTestData Φ β r, rangeIoi sc.n ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η)
    ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η) with matrixOfApply_12
  have hIteratedPreimageMembership : ∀ t : ℝ, ∑ x : SubringOrderExponentTestData Φ β r, (rangeIoi sc.n ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η)
      ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η) + t) = G + M * t := by
    intro t
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hPowNonneg_2 : Θ * M ≤ sc.T ^ (1 / 1000 : ℝ) * M := mul_le_mul_of_nonneg_right hΘ hM0Impl
  refine ⟨?_, ?_, ?_⟩
  · rw [← submoduleIdentity_5 _ A hA]
    refine le_trans (pow_le_pow_left₀ (submoduleNonneg_2 _) (submoduleSetoid v _) 2) ?_
    refine le_trans (submoduleLeSum_3 (fun x => (J₂ x).toNeZeroSubmoduleZModDigitsData.toFamImpl)
      (fun x => rangeIoi sc.n ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η) ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η) +
        100 * sc.e * sc.T) (fun x => add_nonneg (valueNonneg_451 _ _ _) (by positivity))
      (fun x X hX => sub_le_iff_le_add'.1 (abs_le.1 ((J₂ x).rangeIoiLeMul w hX)).2)) ?_
    rw [hIteratedPreimageMembership]
    nlinarith
  · rw [← submoduleIdentity_5 _ Z hZImpl]
    refine le_trans (pow_le_pow_left₀ (submoduleNonneg_2 _) (submoduleSetoid v _) 2) ?_
    refine le_trans (submoduleLeSum_3 (fun x => (ζ x).toFamImpl)
      (fun x => rangeIoi sc.n ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η) ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η) +
        1 / sc.T) (fun x => add_nonneg (valueNonneg_451 _ _ _) (by positivity))
      (fun x X hX => sub_le_iff_le_add'.1 (abs_le.1 ((hζ x).powEqFinrank _ hX)).2)) ?_
    rw [hIteratedPreimageMembership]
    have hEncardEqLtOfLeOfLt : 1 / sc.T ≤ 1 := by rw [div_le_one hT0Impl]; exact coefficientNormInProof
    nlinarith
  · have h1 := radius_sq_entropyFiltration_eq_entropy (W := w.A.toGaussianGeometry) hB'.1
    rw [IsUniformLocal.H hB', Fintype.card_pi] at h1
    simp only [ZMod.card, Finset.prod_const, Finset.card_univ] at h1
    rw [Nat.cast_pow, Real.log_pow] at h1
    rw [h1]
    have hQ : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := realInProof_36.trans hR.hUSLePow
    have h2 : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) * Real.log Q ≤ M * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_left hQ hM0Impl
    nlinarith

end ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory.EnvBoxTheory_2
