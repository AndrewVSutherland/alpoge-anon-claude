module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxProfiles.RationalPointProperty.RationalPointSetoid2
public import P.ResidueBoxProfiles.RationalPointProperty.CoeffConditionGtCard2
public import P.RationalPointApproximation.BoxShearEstimates.SubmoduleBound
public import P.ResidueBoxProfiles.RationalPointProperty.CoeffConditionGtCard
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Isomorphic
public import P.ResidueBoxProfiles.RationalPointProperty.PowBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.AuxHPosTheory

open ArtinLSeries.CutOutInWeightImpl

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.SetoidSizeCarrier

section Aux

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

private theorem coeffCondition_57 {Γ : Type} [Fintype Γ] {y y' : FamImpl w Γ} {R R' o o' : ℝ} (h : CoeffCondition_3 y R o)
    (hy : ∀ X, y.Y X = y'.Y X) (hR : R ≤ R') (ho : o ≤ o') : CoeffCondition_3 y' R' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.mono hR, by rw [← hy X]; exact hd.trans ho⟩

private theorem rationalPointGtCard_2 {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {st : σ → ℕ → ℝ → ℝ≥0} (ζ : ∀ α, NeZeroFamZModCellData w sc (q α) (st α)) (hζ : ∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) {S K : ℝ}
    (hS : 100 ≤ S) (hΛ : S ^ 10 ≤ sc.ω.Λ) (hK0 : 0 ≤ K)
    (hRS : (Fintype.card σ : ℝ) * (sc.G + 1) ≤ S) (hBS : (Fintype.card σ : ℝ) * (sc.G + K) ≤ S)
    (hK : 10 ^ 4 * ((Fintype.card σ : ℝ) * (sc.G + 1) + 1) * Real.log S ≤ K) :
    RationalPointInProof (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) (Fintype.card σ * (sc.G + 1))
      (Fintype.card σ * (sc.G + K)) (Fintype.card σ * ((1 / sc.T) + 1 / S)) := by
  intro X hX
  have hHyx_2 : ∀ α, IsUniformLocal fun o => X o α := ZeroFreeHalfPlane.volumeIco (X := fun α o => X o α) hX
  have hS0 : 0 < S := by linarith
  have hG0Impl : 0 ≤ sc.G := by linarith [sc.tEqLeSelfPowLe, sc.maxBound]
  have he0 : 0 ≤ (1 / sc.T) := by have := sc.tEqLeSelfPowLe; positivity
  have hL : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hinv : ∀ n : ℝ, 0 ≤ n → n / S ≤ n := fun n hn => div_le_self hn (by linarith)
  let N := Fintype.card σ
  let rel : w.A.M.F → ℕ → Prop := fun x n => (n = 0 → x = 0) ∧ (1 ≤ n → n ≤ N →
    w.IsHomogeneousSubalgebraCondition x (n * sc.G + ((n : ℝ) - 1) / S) (n * sc.G + ((n : ℝ) - 1) * K) (n * (1 / sc.T) + ((n : ℝ) - 1) / S))
  have hbase : rel 0 0 := ⟨fun _ => rfl, fun h => absurd h (by norm_num)⟩
  have hstepImpl : ∀ (x : w.A.M.F) (a : ℕ) (y : w.A.M.F) (b : ℕ), rel x a → rel y b → rel (box x y) (a + b) := by
    intro x a y b hx hy
    obtain ⟨hx0, hx1⟩ := hx
    obtain ⟨hy0, hy1⟩ := hy
    refine ⟨fun hab => ?_, fun h1 hN => ?_⟩
    · rw [hx0 (by omega), hy0 (by omega), xIdentity]
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      rw [hx0 rfl, xIdentity]
      simpa using hy1 (by omega) (by omega)
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      rw [hy0 rfl, boxEqTop]
      simpa using hx1 ha (by omega)
    have hxa := hx1 ha (by omega)
    have hyb := hy1 hb (by omega)
    have ha1Impl : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hAddIdentity_103 : (a : ℝ) + b ≤ N := by exact_mod_cast hN
    have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hra := hinv ((a : ℝ) - 1) (by linarith)
    have depGt_2 := hinv ((b : ℝ) - 1) (by linarith)
    have hSubEqDivNonneg_2 : 0 ≤ ((a : ℝ) - 1) / S := div_nonneg (by linarith) hS0.le
    have hSubEqDivNonneg : 0 ≤ ((b : ℝ) - 1) / S := div_nonneg (by linarith) hS0.le
    have hRLeA : (a : ℝ) * sc.G + ((a : ℝ) - 1) / S ≤ S := by nlinarith
    have hRb : (b : ℝ) * sc.G + ((b : ℝ) - 1) / S ≤ S := by nlinarith
    have hOneLePow : (a : ℝ) * sc.G + ((a : ℝ) - 1) * K ≤ S := by nlinarith
    have hBBound_6 : (b : ℝ) * sc.G + ((b : ℝ) - 1) * K ≤ S := by nlinarith
    have hA := ArtinLSeries.BoxShearEstimates.MeasureTheoryBigOperatorsTheory_2.logInProof_56 (w := w) sc.ω hS hRLeA hRb hOneLePow hBBound_6 hΛ hxa hyb
    refine ZeroFreeHalfPlane.PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono _ hA (le_of_eq ?_) ?_ (le_of_eq ?_)
    · push_cast; ring
    · have hsum : (a : ℝ) * sc.G + ((a : ℝ) - 1) / S + ((b : ℝ) * sc.G + ((b : ℝ) - 1) / S) + 1 ≤
          (N : ℝ) * (sc.G + 1) + 1 := by nlinarith
      have hKInclusion : 10 ^ 4 * ((a : ℝ) * sc.G + ((a : ℝ) - 1) / S + ((b : ℝ) * sc.G + ((b : ℝ) - 1) / S) + 1) *
          Real.log S ≤ K := le_trans (by gcongr) hK
      push_cast
      nlinarith
    · push_cast; ring
  have hrel := spanMembership_4 (r := rel) hbase hstepImpl (s := Finset.univ) (u := fun α => (ζ α).Y fun o => X o α)
    (c := fun _ => 1) (fun α _ => ⟨by simp, fun _ _ => by
      have := (hζ α).approx _ (hHyx_2 α)
      simpa using this⟩)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hrel
  show w.IsHomogeneousSubalgebraCondition (boxSum Finset.univ fun α => (ζ α).Y fun o => X o α) _ _ _
  rcases Nat.eq_zero_or_pos N with hN | hN
  · rw [hrel.1 hN]
    have hN' : (Fintype.card σ : ℝ) = 0 := by exact_mod_cast hN
    rw [hN']
    exact ⟨0, by simpa using IsRat.aevalIff w.bGt, by simp⟩
  · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hr := hinv ((N : ℝ) - 1) (by linarith)
    refine ZeroFreeHalfPlane.PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono _ (hrel.2 hN le_rfl) ?_ ?_ ?_
    · show (N : ℝ) * sc.G + ((N : ℝ) - 1) / S ≤ N * (sc.G + 1)
      nlinarith
    · show (N : ℝ) * sc.G + ((N : ℝ) - 1) * K ≤ N * (sc.G + K)
      nlinarith
    · show (N : ℝ) * (1 / sc.T) + ((N : ℝ) - 1) / S ≤ N * ((1 / sc.T) + 1 / S)
      have : ((N : ℝ) - 1) / S ≤ N * (1 / S) := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hS0.le
      linarith


end Aux

private theorem powLeMul_66 {sc : UltrafilterTendstoAtTopRepData} {M : ℝ} (hPowLeT_3 : (10 : ℝ) ^ 9 ≤ sc.T) (hG3 : 10 ^ 6 * sc.T ^ 3 ≤ sc.G)
    (hIndepGt : sc.T ≤ sc.G) (boundedDegree_139 : M ≤ sc.T ^ (1 / 1000 : ℝ)) (hLogLePow_14 : M ≤ sc.T) :
    M * (1 / sc.T + 1 / sc.G ^ 3) + 6 * (1 / sc.G ^ 2) ≤ 4 * ResidueFamilyEstimates.oneInProof sc 5 := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hPowLeT_3
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  obtain ⟨hPowBoundValuePos_2, -⟩ := powBoundInProof_487 (M := M) (e := 0) hPowLeT_3 hG3 hIndepGt hLogLePow_14 le_rfl (by positivity)
  have hMulBoundIdentity : 1 / sc.T ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hPowIdentity_286 : M * (1 / sc.T) ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
    have h1 : M * (1 / sc.T) ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, ← one_div]
      exact mul_le_mul_of_nonneg_right boundedDegree_139 (by positivity)
    have h2 : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-1 : ℝ) = sc.T ^ ((1 / 1000 : ℝ) + -1) :=
      (Real.rpow_add hT0Impl _ _).symm
    have h3 : sc.T ^ ((1 / 1000 : ℝ) + -1) ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
      unfold ResidueFamilyEstimates.oneInProof
      exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    linarith only [h1, h2, h3]
  have e : M * (1 / sc.T + 1 / sc.G ^ 3) + 6 * (1 / sc.G ^ 2) =
      M * (1 / sc.T) + (M * (0 + 1 / sc.G ^ 3) + 6 * (1 / sc.G ^ 2)) := by ring
  rw [e]
  linarith only [hPowIdentity_286, hPowBoundValuePos_2, hMulBoundIdentity]

set_option maxHeartbeats 800000 in
theorem powLeMatrix_31 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U envInProof US zc : ℝ} {FixMemMvPolynomialSymplecticGroup Q q₁ elimInProof_9 : ℕ} [NeZero FixMemMvPolynomialSymplecticGroup] [NeZero Q] [NeZero q₁]
    [NeZero elimInProof_9] {R₀ : ℕ},
    PowBoundAddBoundLamSqLeData h η β r k₀ → ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc 0 0 0 0 0 →
    Real.log FixMemMvPolynomialSymplecticGroup ≤ US → Real.log q₁ ≤ US → artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * sc.G ^ 2 + 2 ≤ R₀ →
    ∀ J : ∀ x : SubringOrderExponentTestData Φ β r, w.AtTopMeasureCondition sc FixMemMvPolynomialSymplecticGroup ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η),
    ∀ ζ : ∀ x : SubringOrderExponentTestData Φ β r, NeZeroFamZModCellData w sc q₁ ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η), (∀ x, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ x)) →
    ∀ i : Fin 3,
      CoeffCondition_3 (setoidInProof (β := β) (some (onePointZMod_3 i)) Q (FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl))
              (R₀ / (Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) : ℝ)) (4 * ResidueFamilyEstimates.oneInProof sc 5) ∧
        CoeffCondition_3 (setoidInProof (β := β) (some (onePointZMod_3 i)) elimInProof_9 (FamImpl.productSubmodules fun x => (ζ x).toFamImpl))
          (R₀ / (Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) : ℝ)) (4 * ResidueFamilyEstimates.oneInProof sc 5) := by
  refine ⟨4000, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U envInProof US zc FixMemMvPolynomialSymplecticGroup Q q₁ elimInProof_9 _ _ _ _ R₀ hN hR hlAImpl hl₁ hR₁ J ζ hζ
  have hE := hR.env
  have kInProof : 0 < artinLSeriesCutOutInWeight_2 β r := by
    have := hN.hOneLeR
    unfold artinLSeriesCutOutInWeight_2
    omega
  set t : ℝ≥0 := Real.toNNReal (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) with adicAbvAddLeMax_2
  obtain ⟨hPowLeT_3, hPowEqLeTrans_32, intermediateFieldInProof_131, hG3⟩ := powLeC hE.subfieldIdentity_2.1 hE.maxBound hE.hPowBound_5
  obtain ⟨hu0, hCoeffIdentity_3, logNumberField_3, hIdealGtElim⟩ := powIdentity_150 hE.subfieldIdentity_2.1
  set u : ℝ := sc.T ^ (1 / 1000 : ℝ) with hu
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hPowLeT_3
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hIndepGt := sc.maxBound
  have hG1Impl : (1 : ℝ) ≤ sc.G := coefficientNormInProof.trans hIndepGt
  have hG0Impl : (0 : ℝ) < sc.G := lt_of_lt_of_le one_pos hG1Impl
  have hPowEqLeSelfPow_22 : sc.T ≤ sc.G ^ 2 := hIndepGt.trans (le_self_pow₀ hG1Impl (by norm_num))
  set M : ℝ := (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) with hMdefImpl
  have boundedDegree_139 : M ≤ u := hE.hCardLePow
  have hLogLePow_14 : M ≤ sc.T := boundedDegree_139.trans logNumberField_3
  have hMaxEqLeMaxRight_2 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hLogEqLogLeLog_4 : Real.log FixMemMvPolynomialSymplecticGroup ≤ u := hlAImpl.trans hR.hUSLePow
  have hLogEqBy_33 : ∀ {L : ℝ}, L ≤ u → M * L ≤ u * u := fun hL =>
    (mul_le_mul_of_nonneg_left hL hMaxEqLeMaxRight_2).trans (mul_le_mul_of_nonneg_right boundedDegree_139 hu0)
  have hPowEqMulLeMul_7 : u * u ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul logNumberField_3 logNumberField_3 hu0 hT0Impl.le
  have hprodImpl : ∀ n : ℕ, Real.log (∏ _α : SubringOrderExponentTestData Φ β r, (n : ℝ)) = M * Real.log n := by
    intro n
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
  have hβ := hN.hValuePos
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.hOneLeR
  have hByIdentity_125 : (r : ℝ) ≤ artinLSeriesCutOutInWeight β r := by
    have h1 : 60 * (r : ℝ) / β ≤ artinLSeriesCutOutInWeight β r := Nat.le_ceil _
    have h2 : (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hβ]
      have := mul_le_mul_of_nonneg_left hN.hLe_12 hr0
      linarith only [this, hr0]
    linarith only [h1, h2]
  have hValueNonneg_67 : (20 : ℝ) ≤ Θ := by
    have h1 := hR.hLe_21
    have h2 : (20 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ hβ]; linarith only [hN.hLe_12]
    linarith only [h1, h2]
  have hPowBound_3 : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ (by linarith only [hValueNonneg_67]) (by norm_num)) hE.hPowBound_10
  have hRStrictBound : (artinLSeriesCutOutInWeight_2 β r : ℝ) = artinLSeriesCutOutInWeight β r + 2 * r := by simp [artinLSeriesCutOutInWeight_2]
  have realInProof_71 : (artinLSeriesCutOutInWeight β r : ℝ) + 2 * r ≤ sc.T := by
    have hLeTransIdentity_8 : (artinLSeriesCutOutInWeight β r : ℝ) ≤ Θ := hR.realInProof_8
    have h3 := mul_le_mul_of_nonneg_right hValueNonneg_67 (by linarith only [hValueNonneg_67] : (0 : ℝ) ≤ Θ)
    have e : Θ * Θ = Θ ^ 2 := by ring
    linarith only [hLeTransIdentity_8, h3, e, hPowBound_3, hByIdentity_125, hValueNonneg_67]
  have algebraMapInProof_148 : (1 : ℝ) ≤ artinLSeriesCutOutInWeight_2 β r := by rw [hRStrictBound]; linarith only [hByIdentity_125, hr1]
  have hExpEqMinLeRight : (artinLSeriesCutOutInWeight_2 β r : ℝ) ≤ sc.T := by rw [hRStrictBound]; exact realInProof_71
  have hMulEqMulNonneg_3 : 0 < artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r := by
    unfold artinLSeriesCutOutInWeight_3; have := hN.h_pos; positivity
  have ht : 0 < t := by rw [adicAbvAddLeMax_2]; exact Real.toNNReal_pos.mpr hMulEqMulNonneg_3
  have normAddLe : (t : ℝ) = artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r := Real.coe_toNNReal _ hMulEqMulNonneg_3.le
  have hPowEqLeTrans_30 : sc.T ≤ (t : ℝ) := by
    rw [normAddLe]
    refine intermediateFieldInProof_131.trans ?_
    unfold artinLSeriesCutOutInWeight_3
    have := hN.h_pos
    nlinarith only [algebraMapInProof_148, this]
  have hMulBoundIdentity : 1 / sc.T ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hValuationEqBy : sc.G ^ 2 ≤ R₀ / (t : ℝ) := by
    rw [le_div_iff₀ (by rw [normAddLe]; exact hMulEqMulNonneg_3), normAddLe]
    have e : sc.G ^ 2 * (artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r) = artinLSeriesCutOutInWeight_3 h * artinLSeriesCutOutInWeight_2 β r * sc.G ^ 2 := by ring
    linarith only [e, hR₁]
  have htT : (1 / t : ℝ) ≤ ResidueFamilyEstimates.oneInProof sc 5 := (one_div_le_one_div_of_le hT0Impl hPowEqLeTrans_30).trans hMulBoundIdentity
  have hLogLeS_2 : Real.log sc.G ≤ sc.G := (Real.log_le_sub_one_of_pos hG0Impl).trans (by linarith only)
  have hPowEqFieldSimp_4 : sc.T / (1 / sc.G ^ 2) = sc.T * sc.G ^ 2 := by field_simp
  have monicInProof_37 : Real.log (sc.T / (1 / sc.G ^ 2)) ≤ 3 * sc.G := by
    rw [hPowEqFieldSimp_4]
    have h2 : sc.T * sc.G ^ 2 ≤ sc.G ^ 3 := by
      have := mul_le_mul_of_nonneg_right hIndepGt (sq_nonneg sc.G)
      have e : sc.G * sc.G ^ 2 = sc.G ^ 3 := by ring
      linarith only [this, e]
    calc Real.log (sc.T * sc.G ^ 2) ≤ Real.log (sc.G ^ 3) := Real.log_le_log (by positivity) h2
      _ = 3 * Real.log sc.G := by rw [Real.log_pow]; norm_num
      _ ≤ 3 * sc.G := by linarith only [hLogLeS_2]
  have hL0Impl : 0 ≤ Real.log (sc.T / (1 / sc.G ^ 2)) := by
    apply Real.log_nonneg
    rw [hPowEqFieldSimp_4]
    exact one_le_mul_of_one_le_of_one_le coefficientNormInProof (one_le_pow₀ hG1Impl)
  obtain ⟨hBox_28, hBox_31, hBox_34, hBox_30, hBox_32⟩ := addLePow_39 (T := sc.T) (G := sc.G) (M := M) (ρ := (artinLSeriesCutOutInWeight_2 β r : ℝ))
    (L := Real.log (sc.T / (1 / sc.G ^ 2))) hPowLeT_3 hG3 hIndepGt hMaxEqLeMaxRight_2 hLogLePow_14 algebraMapInProof_148 hExpEqMinLeRight hL0Impl monicInProof_37
  set K : ℝ := 10 ^ 4 * (M * (sc.G + 1) + 1) * Real.log (sc.G ^ 3) with hK
  obtain ⟨hK0, hBDistinct_2, hLogNonneg_8⟩ := logNonneg_33 (T := sc.T) (G := sc.G) (M := M) (ρ := (artinLSeriesCutOutInWeight_2 β r : ℝ))
    hPowLeT_3 hG3 hIndepGt hMaxEqLeMaxRight_2 hLogLePow_14 algebraMapInProof_148 hExpEqMinLeRight hK
  have he2Impl : sc.e ≤ (sc.T ^ 2)⁻¹ :=
    hE.addLeLog.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by norm_num)))
  obtain ⟨hPowBoundValuePos_2, hPowBoundValuePos⟩ := powBoundInProof_487 (M := M) hPowLeT_3 hG3 hIndepGt hLogLePow_14 sc.valuePos.le he2Impl
  have hr : FamilyOperations.ElimBoundHRData (sc.G ^ 20) (sc.G ^ 2) (1 / sc.G ^ 2) := by
    refine ⟨?_, ?_, ?_, ?_, le_rfl, ?_, ⟨sc.ω, ?_⟩⟩
    · linarith only [le_self_pow₀ hG1Impl (show 20 ≠ 0 by norm_num), hPowLeT_3, hIndepGt]
    · linarith only [le_self_pow₀ hG1Impl (show 2 ≠ 0 by norm_num), hPowLeT_3, hIndepGt]
    · exact pow_le_pow_right₀ hG1Impl (by norm_num)
    · rw [← pow_mul]; exact pow_le_pow_right₀ hG1Impl (by norm_num)
    · rw [div_le_one (by positivity)]; exact one_le_pow₀ hG1Impl
    · rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ hG1Impl (by norm_num)) hE.hPowBound_16
  have hpi := rationalPointGtCard (w := w) (sc := sc) J (S := sc.G ^ 3) (K := K)
    (by linarith only [le_self_pow₀ hG1Impl (show 3 ≠ 0 by norm_num), hPowLeT_3, hIndepGt])
    (by rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ hG1Impl (by norm_num)) hE.hPowBound_16) hK0 hBox_31 hBDistinct_2 le_rfl
  have hPowIdentity_529 := rationalPointGtCard_2 (w := w) (sc := sc) ζ hζ (S := sc.G ^ 3) (K := K)
    (by linarith only [le_self_pow₀ hG1Impl (show 3 ≠ 0 by norm_num), hPowLeT_3, hIndepGt])
    (by rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ hG1Impl (by norm_num)) hE.hPowBound_16) hK0 hBox_31 hBDistinct_2 le_rfl
  have hExpIdentity_6 : 0 ≤ ResidueFamilyEstimates.oneInProof sc 5 := Real.rpow_nonneg hT0Impl.le _
  have hAuxInProof_4 := powLeMul_66 hPowLeT_3 hG3 hIndepGt boundedDegree_139 hLogLePow_14
  intro i
  refine ⟨?_, ?_⟩
  · have hH : Real.log (∏ _α : SubringOrderExponentTestData Φ β r, (FixMemMvPolynomialSymplecticGroup : ℝ)) ≤ sc.T ^ 2 := by
      rw [hprodImpl]; exact (hLogEqBy_33 hLogEqLogLeLog_4).trans hPowEqMulLeMul_7
    have hl := ArtinLSeries.CutOutInWeightImpl.CoeInvBoxTheory.rationalPointSetoid hr (some (onePointZMod_3 i)) Q (Y := FamImpl.productSubmodules fun x => (J x).toNeZeroSubmoduleZModDigitsData.toFamImpl)
      (σ := sc.T) hN.hOneLeR coefficientNormInProof hPowEqLeSelfPow_22 hH (hExpEqMinLeRight.trans hPowEqLeSelfPow_22) hBox_28 hBox_34 hLogNonneg_8 hpi
    exact coeffCondition_57 (ArtinLSeries.BoxShearEstimates.coeffCondition_7 hl) (fun _ => rfl) (hBox_30.trans hValuationEqBy)
      (by linarith only [hPowBoundValuePos_2, hMulBoundIdentity, hExpIdentity_6])
  · have hH : Real.log (∏ _α : SubringOrderExponentTestData Φ β r, (q₁ : ℝ)) ≤ sc.T ^ 2 := by
      rw [hprodImpl]; exact (hLogEqBy_33 (hl₁.trans hR.hUSLePow)).trans hPowEqMulLeMul_7
    have hl := ArtinLSeries.CutOutInWeightImpl.CoeInvBoxTheory.rationalPointSetoid hr (some (onePointZMod_3 i)) elimInProof_9 (Y := FamImpl.productSubmodules fun x => (ζ x).toFamImpl)
      (σ := sc.T) hN.hOneLeR coefficientNormInProof hPowEqLeSelfPow_22 hH (hExpEqMinLeRight.trans hPowEqLeSelfPow_22) hBox_28 hBox_34 hLogNonneg_8 hPowIdentity_529
    exact coeffCondition_57 (ArtinLSeries.BoxShearEstimates.coeffCondition_7 hl) (fun _ => rfl) (hBox_30.trans hValuationEqBy) hAuxInProof_4

end ArtinLSeries.AuxHPosTheory
