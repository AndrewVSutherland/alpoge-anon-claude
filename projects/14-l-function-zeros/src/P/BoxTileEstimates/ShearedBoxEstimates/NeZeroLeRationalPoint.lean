module

public import P.BoxTileEstimates.ShearedBoxEstimates.FamBox
public import P.BoxTileEstimates.ShearedBoxEstimates.BoxNeZero
public import P.BoxTileEstimates.ModulusFrames.ParWidthFactorialBoundTestData
public import P.GaloisPrimeEstimates.ScaleParameters.TotalDegree
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
public import P.GaloisPrimeEstimates.ScaleParameters.DistHS

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.DivInvEqMulInvLeOneOfOneLeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

private theorem spanUniv_32 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ : Type} [Fintype σ] (x : σ → w.A.M.F)
    {T G e : ℝ} (c₁ : ℕ) (hT : 100 ≤ T) (hIndepGt : T ^ (c₁ + 3) ≤ G) (hcard : (Fintype.card σ : ℝ) ≤ T)
    (he : e ≤ (T ^ (c₁ + 3))⁻¹) (hx0 : ∀ i, (x i).firstMoment = 0) (hx : ∀ i, w.IsHomogeneousSubalgebraCondition (x i) G G e) :
    w.IsHomogeneousSubalgebraCondition (boxSum Finset.univ x) (8 * G ^ 2) (10 ^ 6 * G ^ 6) (T ^ (c₁ + 1))⁻¹ := by
  classical
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hT0Impl : (0 : ℝ) < T := by linarith
  have isPreconnectedInProof_12 : T ≤ T ^ (c₁ + 3) := le_self_pow₀ coefficientNormInProof (by omega)
  have hMulEqLeMulOfOneLeRight_3 : T ≤ G := isPreconnectedInProof_12.trans hIndepGt
  have hG0Impl : 0 < G := by linarith
  have hpos : 0 < T ^ (c₁ + 3) := by positivity
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℝ, e₀ = (T ^ (c₁ + 3))⁻¹ := ⟨_, rfl⟩
  have hValueNonneg_51 : 0 < e₀ := by rw [he₀]; positivity
  have hOneBound_35 : e₀ ≤ 1 := by rw [he₀]; exact inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)
  obtain ⟨N, hXIdentity_2⟩ : ∃ N : ℕ, N = Fintype.card σ + 1 := ⟨_, rfl⟩
  have hN1 : (1 : ℝ) ≤ N := by
    rw [hXIdentity_2]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _)]
  have hN2 : (N : ℝ) ≤ 2 * T := by rw [hXIdentity_2]; push_cast; linarith
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = N * (G + 2) := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hS]; positivity
  have hSb : S ≤ 4 * G ^ 2 := by
    rw [hS]
    calc (N : ℝ) * (G + 2) ≤ (2 * G) * (2 * G) := by gcongr <;> linarith
      _ = 4 * G ^ 2 := by ring
  have hS1 : 1 ≤ S := by rw [hS]; nlinarith
  have differentiableOnEqExp : Real.log (2 * S / e₀) ≤ 8 * G ^ 3 := by
    have hq : 2 * S / e₀ = 2 * S * T ^ (c₁ + 3) := by rw [he₀, div_inv_eq_mul]
    rw [hq]
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 2 * S * T ^ (c₁ + 3) by positivity)
    have h2 : 2 * S * T ^ (c₁ + 3) ≤ 2 * (4 * G ^ 2) * G := by gcongr
    nlinarith
  have hLogNonneg : 0 ≤ Real.log (2 * S / e₀) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hValueNonneg_51]
    linarith
  obtain ⟨ω, -, -, hΛ, -⟩ := mulIff_8 (x := max (10 ^ 6)
      (8 * S * (N : ℝ) ^ 3 * ((N : ℝ) * G + 2000 * N * S * Real.log (2 * S / e₀)) / (1 / 2 : ℝ) ^ 3))
      (le_max_left _ _)
  have hsum := (w.spanGtDist Finset.univ (N := N) (by rw [hXIdentity_2]; simp) (by rw [hXIdentity_2]; omega) x
    (fun _ => 1) ω (R₀ := G) (B₀ := G) (e₀ := e₀) (e₁ := 1 / 2) (S := S) (fun i _ => hx0 i)
    (fun i _ => PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w (hx i) le_rfl le_rfl (he.trans he₀.symm.le)) (fun _ _ => le_rfl)
    (by linarith) hG0Impl.le hValueNonneg_51 hOneBound_35 (by norm_num) hS ((le_max_right _ _).trans hΛ)).1
  simp only [one_smul] at hsum
  refine PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w hsum (by linarith) ?_ ?_
  · have hMulBound_25 : (N : ℝ) ≤ 2 * G := by linarith
    have h1 : (N : ℝ) * G ≤ 2 * G ^ 6     := by
      have : G ^ 2 ≤ G ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    have h2 : 2000 * (N : ℝ) * S * Real.log (2 * S / e₀) ≤ 2000 * (2 * G) * (4 * G ^ 2) * (8 * G ^ 3) := by
      gcongr
    nlinarith
  · have hp : T ^ (c₁ + 3) = T ^ (c₁ + 1) * T ^ 2 := by rw [← pow_add]
    have hp0 : 0 < T ^ (c₁ + 1) := by positivity
    calc 20 * (N : ℝ) * e₀ ≤ 20 * (2 * T) * e₀ := by gcongr
      _ = (T ^ (c₁ + 1))⁻¹ * (40 / T) := by rw [he₀, hp]; field_simp; ring
      _ ≤ (T ^ (c₁ + 1))⁻¹ * 1 := by
          gcongr
          rw [div_le_one hT0Impl]; linarith
      _ = (T ^ (c₁ + 1))⁻¹ := mul_one _

private theorem logBound_104 {c c₁ : ℕ} (hc : c₁ + 5 ≤ c) {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} (hR : ParWidthFactorialBoundTestData c sc g)
    (hG : (g.β * sc.T) ^ c ≤ sc.G) : sc.T ^ (c₁ + 5) ≤ sc.G ∧ sc.e ≤ (sc.T ^ (c₁ + 3))⁻¹ := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  unfold ParWidthFactorialBoundTestData SubringOrderExponentTestData at hR
  obtain ⟨⟨he, -⟩, -, -, hβ, -⟩ := hR
  have hAddBound_15 : 1 ≤ g.β := (one_le_pow₀ coefficientNormInProof).trans hβ
  have h1 : sc.T ^ (c₁ + 5) ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof hc
  have h2 : sc.T ^ c ≤ (g.β * sc.T) ^ c :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) hAddBound_15) c
  refine ⟨h1.trans (h2.trans hG), he.trans ?_⟩
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega))

private theorem powGt_89 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {Pl rInProof_4 σ : Type} [Fintype σ] [DecidableEq σ]
    (e : InjectiveElimCondition Pl rInProof_4 σ) {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) (u : ℤ) (c₁ : ℕ) (hT : 100 ≤ sc.T) (hIndepGt : sc.T ^ (c₁ + 3) ≤ sc.G)
    (hcard : (Fintype.card σ : ℝ) ≤ sc.T) (he : sc.e ≤ (sc.T ^ (c₁ + 3))⁻¹) (X : MixedSampleSpace → Box Q) (hX : IsUniformLocal X) :
    w.IsHomogeneousSubalgebraCondition ((famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u).Y X) (8 * sc.G ^ 2) (10 ^ 6 * sc.G ^ 6)
      (sc.T ^ (c₁ + 1))⁻¹ := by
  classical
  have hY : IsUniformLocal fun o => e.mvPolynomialDvdAeval u (X o) := FamilyOperations.comapGt (e.submoduleCondition_3 u) X hX
  have hcoImpl : ∀ α, IsUniformLocal fun o => e.mvPolynomialDvdAeval u (X o) α :=
    ((iffCardSubmoduleIndep (E := fun α o => e.mvPolynomialDvdAeval u (X o) α)).mp hY).1
  exact spanUniv_32 (fun α => (J α).Y fun o => e.mvPolynomialDvdAeval u (X o) α) c₁ hT hIndepGt hcard he
    (fun α => (J α).mean _ (hcoImpl α)) (fun α => (J α).approx _ (hcoImpl α))

private theorem cardBound_111 {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ]
    (h : (Fintype.card σ : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100)) : (Fintype.card σ : ℝ) ≤ sc.T := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  refine h.trans ?_
  simpa using Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (show (1 : ℝ) / 100 ≤ 1 by norm_num)

theorem neZeroLeRationalPoint_2 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      FamilyOperations.RationalPointInProof (famBox e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u) (sc.G ^ 4) (sc.G ^ 20) (sc.T ^ c₁)⁻¹ := by
  refine ⟨c₁ + 5, ?_⟩
  intro c hc w sc g hR hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u _ X hX
  have hT := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨hLogBound_133, he⟩ := logBound_104 hc hR hG
  have hIndepGt : sc.T ^ (c₁ + 3) ≤ sc.G := (pow_le_pow_right₀ coefficientNormInProof (by omega)).trans hLogBound_133
  have hG : 100 ≤ sc.G := (le_self_pow₀ coefficientNormInProof (by omega)).trans hIndepGt |>.trans' hT
  have h := powGt_89 e J u c₁ hT hIndepGt (cardBound_111 hC.card_le) he X hX
  refine PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w h ?_ ?_ ?_
  · have hG2Impl : 100 ≤ sc.G ^ 2 := by nlinarith
    have h4 : sc.G ^ 4 = sc.G ^ 2 * sc.G ^ 2 := by ring
    rw [h4]
    nlinarith
  · have depCondition_6 : (100 : ℝ) ^ 14 ≤ sc.G ^ 14 := pow_le_pow_left₀ (by norm_num) hG 14
    have h6Impl : 0 ≤ sc.G ^ 6 := by positivity
    have : sc.G ^ 20 = sc.G ^ 6 * sc.G ^ 14 := by ring
    rw [this]
    nlinarith
  · exact inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega))

theorem neZeroLeRationalPoint (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
      FamilyOperations.RationalPointInProof (BoxNeZeroTheory.famBox_4 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N) (sc.G ^ 4) (sc.G ^ 20) (sc.T ^ c₁)⁻¹ := by
  classical
  refine ⟨c₁ + 5, ?_⟩
  intro c hc w sc g hR hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ HomogeneousStdElimFderivData hC J u _ X hX
  have hT := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  obtain ⟨hLogBound_133, he⟩ := logBound_104 hc hR hG
  have hIndepGt : sc.T ^ (c₁ + 3) ≤ sc.G := (pow_le_pow_right₀ coefficientNormInProof (by omega)).trans hLogBound_133
  have hPowEqPowLePowRight_153 : sc.T ^ 5 ≤ sc.G := (pow_le_pow_right₀ coefficientNormInProof (by omega)).trans hLogBound_133
  have hLeSelfPowIdentity_3 : sc.T ≤ sc.G := (le_self_pow₀ coefficientNormInProof (by omega)).trans hPowEqPowLePowRight_153
  have hPowEqLeTrans_13 : (10 : ℝ) ^ 10 ≤ sc.G := by
    refine le_trans ?_ hPowEqPowLePowRight_153
    calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
      _ ≤ sc.T ^ 5 := pow_le_pow_left₀ (by norm_num) hT 5
  have hcard := cardBound_111 hC.card_le
  have hAdd : IsUniformLocal fun o => zMod_2 (X o).1 (X o).2 := FamilyOperations.comapGt boxGtZMod X hX
  have hA := powGt_89 e J u c₁ hT hIndepGt hcard he _ hAdd
  have hfst : IsUniformLocal fun o => (X o).1 := FamilyOperations.comapGt FamilyOperations.toFunInvFunMap_2 X hX
  have hH : H (fun o => (X o).1) ≤ sc.T ^ 2 := by
    have h1 := ZeroFreeHalfPlane.logBound_3 hfst.1
    have hCardEqBy_21 : (Fintype.card (BoxShearEstimates.Box Q) : ℝ) = ∏ α, (Q α : ℝ) := by
      simp [BoxShearEstimates.Box, Fintype.card_pi, ZMod.card]
    have h2 : Real.log (∏ α, (Q α : ℝ)) = ∑ α, Real.log (Q α) :=
      Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))
    have h3 : ∑ α, Real.log (Q α) ≤ Fintype.card σ * (sc.T / 100) := by
      have := Finset.sum_le_card_nsmul Finset.univ (fun α => Real.log (Q α)) (sc.T / 100)
        (fun α _ => hC.hLogBound_3 α)
      simpa [nsmul_eq_mul] using this
    rw [hCardEqBy_21, h2] at h1
    have h4 : (Fintype.card σ : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) := by gcongr
    nlinarith
  have hG0Impl : 0 < sc.G := by linarith
  have hG1Impl : 1 ≤ sc.G := by linarith
  have hG3 : sc.G ≤ sc.G ^ 3 := le_self_pow₀ hG1Impl (by norm_num)
  obtain ⟨ω, -, -, hΛ, -⟩ := mulIff_8 (x := max (10 ^ 6) ((sc.G ^ 24) ^ 140)) (le_max_left _ _)
  have hr : FamilyOperations.OneDivLeOneDivOfLeCoeNonnegTheory.ParWidthFactorialBoundTestData (sc.G ^ 24) (sc.G ^ 3) (1 / (4 * sc.G ^ 3)) := by
    refine ⟨by linarith, le_of_eq (by ring), le_rfl, ?_, ⟨ω, (le_max_right _ _).trans hΛ⟩⟩
    rw [div_le_one (by positivity)]
    linarith
  have hB := FamilyOperations.OneDivLeOneDivOfLeCoeNonnegTheory.logInProof_58 hr hA (by nlinarith) (by
      have memComplSingletonIff_4 : (4 * 10 ^ 6 : ℝ) ≤ sc.G ^ 18 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hPowEqLeTrans_13 18)
      have : sc.G ^ 24 = sc.G ^ 6 * sc.G ^ 18 := by ring
      rw [this]
      nlinarith [pow_pos hG0Impl 6])
    1 (by simpa using one_le_pow₀ hG1Impl) hfst.1 (σ := sc.T) coefficientNormInProof (by linarith) hH (η := 1 / sc.G ^ 24) le_rfl
    (div_le_one_of_le₀ (one_le_pow₀ hG1Impl) (by positivity))
  simp only [NNReal.coe_one, one_mul] at hB
  refine PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w hB ?_ ?_ ?_
  ·
    have hq : sc.T / (1 / (4 * sc.G ^ 3)) = 4 * sc.T * sc.G ^ 3 := by rw [one_div, div_inv_eq_mul]; ring
    have hLogLeS_2 : Real.log sc.G ≤ sc.G := (Real.log_le_sub_one_of_pos hG0Impl).trans (by linarith)
    have h5 : 4 * sc.T * sc.G ^ 3 ≤ sc.G ^ 5 := by
      have : sc.G ^ 5 = sc.G * sc.G * sc.G ^ 3 := by ring
      rw [this]
      gcongr
      linarith
    have hl : Real.log (sc.T / (1 / (4 * sc.G ^ 3))) ≤ 5 * sc.G := by
      rw [hq]
      calc Real.log (4 * sc.T * sc.G ^ 3) ≤ Real.log (sc.G ^ 5) := Real.log_le_log (by positivity) h5
        _ = 5 * Real.log sc.G := by rw [Real.log_pow]; norm_num
        _ ≤ 5 * sc.G := by linarith
    have hAlgebraMapNeZero : 0 ≤ 1 + Real.log (sc.T / (1 / (4 * sc.G ^ 3))) := by
      have : 0 ≤ Real.log (sc.T / (1 / (4 * sc.G ^ 3))) := by
        rw [hq]; apply Real.log_nonneg; nlinarith [one_le_pow₀ (n := 3) hG1Impl]
      linarith
    have hR1 : 20 * sc.T * (1 + Real.log (sc.T / (1 / (4 * sc.G ^ 3)))) ≤ 20 * sc.G * (6 * sc.G) := by
      gcongr
      linarith
    have hη : 1 / sc.G ^ 24 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hG1Impl) (by positivity)
    have hG2Impl : 1000 ≤ sc.G ^ 2 := by nlinarith
    have h4 : sc.G ^ 4 = sc.G ^ 2 * sc.G ^ 2 := by ring
    rw [h4]
    nlinarith
  ·
    have hLogLeS_2 : Real.log sc.G ≤ sc.G := (Real.log_le_sub_one_of_pos hG0Impl).trans (by linarith)
    have hl : Real.log (sc.G ^ 24) ≤ 24 * sc.G := by rw [Real.log_pow]; push_cast; linarith
    have h7 : (10 : ℝ) ^ 9 ≤ sc.G ^ 7 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hPowEqLeTrans_13 7)
    have hPowEqLeRfl_2 : 0 ≤ sc.G ^ 13 := by positivity
    have e1 : 10 ^ 6 * sc.G ^ 6 ≤ 10 ^ 6 * sc.G ^ 13 := by
      gcongr
      · norm_num
    have e2 : 2 * 10 ^ 6 * (sc.G ^ 3) ^ 4 * Real.log (sc.G ^ 24) ≤ 2 * 10 ^ 6 * (sc.G ^ 3) ^ 4 * (24 * sc.G) := by
      gcongr
    have e3Impl : (2 * 10 ^ 6 * (sc.G ^ 3) ^ 4 * (24 * sc.G) : ℝ) = 48 * 10 ^ 6 * sc.G ^ 13 := by ring
    have e4 : sc.G ^ 20 = sc.G ^ 13 * sc.G ^ 7 := by ring
    rw [e4]
    nlinarith
  ·
    have ht : 0 < (sc.T ^ c₁)⁻¹ := by positivity
    have e1 : (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ * 100⁻¹ := by
      rw [pow_succ, mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hT) ht.le
    have e2 : 1 / sc.G ≤ (sc.T ^ c₁)⁻¹ * 100⁻¹ := by
      rw [one_div]
      refine (inv_anti₀ (by positivity) hLogBound_133).trans ?_
      rw [pow_add, mul_inv]
      refine mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) ?_) ht.le
      exact hT.trans (le_self_pow₀ coefficientNormInProof (by norm_num))
    have e3Impl : 1 / (4 * sc.G ^ 3) ≤ 1 / sc.G := one_div_le_one_div_of_le hG0Impl (by linarith)
    have e4 : 1 / sc.G ^ 24 ≤ 1 / sc.G := one_div_le_one_div_of_le hG0Impl (le_self_pow₀ hG1Impl (by norm_num))
    linarith

end ArtinLSeries.BoxTileEstimates.DivInvEqMulInvLeOneOfOneLeTheory
