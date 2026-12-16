module

public import P.ResidueBoxFamilies.RampProfiles.FamZMod
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.OrderReduction.RationalPointFamZMod
public import P.GaloisReductionEstimates.PrimeDigitCones.MoveIsRat
public import P.BoxTileEstimates.ModulusFrames.ParWidthFactorialBoundTestData
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone
public import P.Framework.PrimePowerFiltrations.EquivariantRules.SubmoduleMatrix
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MeanFixTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

theorem logBound_245 {S₁ : ℝ} (h : 10 ^ 9 ≤ S₁) : 3 ≤ Real.log S₁ := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have : Real.exp 1 ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he 3
  rw [h3]; linarith

theorem logBound_223 : Real.log 31622 ≤ 10.4 := by
  have h1 : Real.log 31622 ≤ Real.log (2 ^ 15) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  push_cast at h1; linarith [Real.log_two_lt_d9]

theorem logBound_123 {c z S₁ realInProof_39 θ : ℝ} (hcz : 1 ≤ c * z) (hMulBound_46 : c * z ≤ S₁)
    (hS₁ : 10 ^ 9 ≤ S₁) (hδ : 1 / S₁ ≤ realInProof_39) (hValuePos_26 : 0 ≤ θ) (hθ : θ ≤ 1) :
    100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / realInProof_39)) + 10 ≤
        1000 * √(c * z) * Real.log S₁ ∧
      100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / realInProof_39)) + 10 ≤ S₁ / 2 := by
  have hS0 : 0 < S₁ := by linarith
  have hValueNonneg : 0 < realInProof_39 := lt_of_lt_of_le (by positivity) hδ
  have hL3 : 3 ≤ Real.log S₁ := logBound_245 hS₁
  set L := Real.log S₁ with hL
  set t := √(c * z) with ht
  have ht1Impl : 1 ≤ t := by
    rw [ht, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hcz
  have ht0Impl : 0 < t := by linarith
  have hs0 : √(2 * (c * z)) = √2 * t := by rw [ht, Real.sqrt_mul (by norm_num)]
  have hsq2 : √2 ≤ 1.5 := by
    calc √2 ≤ √(1.5 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 1.5 := Real.sqrt_sq (by norm_num)
  have hCardEqBy_36 : 0 < √2 := by positivity
  have hLogIdentity_3 : Real.log √2 ≤ 0.35 := by
    rw [Real.log_sqrt (by norm_num)]; have := Real.log_two_lt_d9; linarith
  have hu : √S₁ ^ 2 = S₁ := Real.sq_sqrt hS0.le
  have htu : t ≤ √S₁ := Real.sqrt_le_sqrt hMulBound_46
  have hLogIdentity_19 : Real.log t ≤ L / 2 := by
    calc Real.log t ≤ Real.log √S₁ := Real.log_le_log ht0Impl htu
      _ = L / 2 := by rw [Real.log_sqrt hS0.le]
  have hinv : 1 / realInProof_39 ≤ S₁ := by
    rw [div_le_iff₀ hValueNonneg]; rw [div_le_iff₀ hS0] at hδ; linarith
  have hB : 1 + Real.log (√(2 * (c * z)) / realInProof_39) ≤ 1.35 + 1.5 * L := by
    have h1 : √(2 * (c * z)) / realInProof_39 ≤ √2 * t * S₁ := by
      rw [hs0, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    have h2 : Real.log (√(2 * (c * z)) / realInProof_39) ≤ Real.log (√2 * t * S₁) :=
      Real.log_le_log (by rw [hs0]; positivity) h1
    rw [Real.log_mul (by positivity) hS0.ne', Real.log_mul hCardEqBy_36.ne' ht0Impl.ne'] at h2
    linarith
  have hK : 100 * (θ + 2) * √(2 * (c * z)) ≤ 450 * t := by
    rw [hs0]
    have : (θ + 2) * √2 ≤ 3 * 1.5 := mul_le_mul (by linarith) hsq2 hCardEqBy_36.le (by norm_num)
    nlinarith
  have hK0 : 0 ≤ 100 * (θ + 2) * √(2 * (c * z)) := by positivity
  have hmainImpl : 100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / realInProof_39)) + 10 ≤
      617.5 * t + 675 * t * L := by
    have e1 := mul_le_mul_of_nonneg_left hB hK0
    have e2 := mul_le_mul_of_nonneg_right hK (by linarith : (0 : ℝ) ≤ 1.35 + 1.5 * L)
    nlinarith
  refine ⟨?_, ?_⟩
  · have : 0 ≤ t * (L - 3) := mul_nonneg ht0Impl.le (by linarith)
    nlinarith
  · set u := √S₁ with hu'
    have hu0 : 31622 ≤ u := by
      rw [hu']
      calc (31622 : ℝ) = √(31622 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ √S₁ := Real.sqrt_le_sqrt (by linarith)
    have hValueNonneg_33 : L = 2 * Real.log u := by
      rw [hL, hu', Real.log_sqrt hS0.le]; ring
    have logNumberField_4 : Real.log u ≤ 9.4 + u / 31622 := by
      have h1 : Real.log u = Real.log 31622 + Real.log (u / 31622) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
      have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 31622)
      have h3 := logBound_223
      linarith
    have hL0Impl : 0 ≤ L := by linarith
    have e1 : 617.5 * t + 675 * t * L ≤ 617.5 * u + 675 * u * L := by
      have := mul_le_mul_of_nonneg_right htu hL0Impl
      nlinarith
    have e2 : 675 * u * L ≤ 1350 * u * (9.4 + u / 31622) := by
      rw [hValueNonneg_33]; have := mul_le_mul_of_nonneg_left logNumberField_4 (by linarith : (0 : ℝ) ≤ 1350 * u); nlinarith
    have e3Impl : 0 ≤ u * (0.4573 * u - 13307.5) := mul_nonneg (by linarith) (by linarith)
    have e4 : S₁ = u ^ 2 := hu.symm
    nlinarith


variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem rationalPointFamZMod_6 {S S₁ δ : ℝ} (hr : ElimBoundHRData S S₁ δ) (θ : ℝ≥0) (hOneLeExp : (θ : ℝ) ≤ 1) {s : ℝ} (hs : 1 ≤ s)
    (hs₁ : s ≤ S₁) (hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ s ^ 2) {y : FamImpl w (∀ α, ZMod (q α))}
    {R D o : ℝ} (hR : R ≤ S₁) (hR' : R + 200 * s * (1 + Real.log (s / δ)) + 10 ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : RationalPointInProof y R D o) :
    RationalPointInProof (ResidueFamilyEstimates.famZMod_4 θ q' y) (R + 200 * s * (1 + Real.log (s / δ)) + 10)
      (D + 20 * S₁ ^ 6 * Real.log S) (o + 30 * δ) := by
  have hθ : (θ : ℝ) ≤ S₁ := by linarith [hr.hPowBound_6]
  have hro : OneDivLeOneDivOfLeCoeNonnegTheory.ParWidthFactorialBoundTestData S S₁ δ := ⟨hr.hPowBound_6, hr.hPowLeS_2,
    le_trans (one_div_le_one_div_of_le (by linarith [hr.hPowBound_6]) (by linarith [hr.hPowBound_6])) hr.hLe_9, hr.hOneBound, hr.elimBound⟩
  intro V hV
  obtain ⟨h1, hDetFinThree, hS, hValueNonneg, hinv, hl1Impl, -⟩ := hro.logEqExp
  have hδ := hr.hLe_9
  have hδ1 := hr.hOneBound
  have differentiableOnEqExp := hro.logBound_7
  have h4 := hro.logBound_207
  have hS₁ := hr.hPowBound_6
  have hsh := comapGt (OneDivLeOneDivOfLeCoeNonnegTheory.zModGt_19 (q := q) q') V hV
  have hV1 : IsUniformLocal fun o => (V o).1 := comapGt toFunInvFunMap_2 V hV
  have hV2 : IsUniformLocal fun o => (V o).2 := comapGt toFunInvFunMap V hV
  have hq1Impl := OneDivLeOneDivOfLeCoeNonnegTheory.prodBound_6 q
  have hResDistinct := OneDivLeOneDivOfLeCoeNonnegTheory.prodBound_6 q'
  have hlq : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) =
      Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) := Real.log_mul (by positivity) (by positivity)
  have hLogEqLogNonneg_7 : 0 ≤ Real.log (∏ α, (q α : ℝ)) := Real.log_nonneg hq1Impl
  have hLogEqLogNonneg : 0 ≤ Real.log (∏ α, (q' α : ℝ)) := Real.log_nonneg hResDistinct
  have hZ1 : Loc fun o => (V o).1 := hV.1.comp Prod.fst
  have hZ2 : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  have hHLeAdd : H (fun o => (V o).1) ≤ s ^ 2 := by
    rw [IsUniformLocal.H hV1, OneDivLeOneDivOfLeCoeNonnegTheory.cardEqProd_2]
    linarith
  have hHUImpl : H (fun o => (V o).2) ≤ s ^ 2 := by
    rw [IsUniformLocal.H hV2, OneDivLeOneDivOfLeCoeNonnegTheory.cardEqProd_2]
    linarith
  have hHV : Real.log (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))) ≤ s ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, OneDivLeOneDivOfLeCoeNonnegTheory.cardEqProd_2, OneDivLeOneDivOfLeCoeNonnegTheory.cardEqProd_2]
    exact hH
  have hLogEqLogNonneg_14 : 0 ≤ Real.log (s / δ) := Real.log_nonneg (by rw [le_div_iff₀ hValueNonneg]; linarith)
  have hValuePos_26 : (0 : ℝ) ≤ θ := NNReal.coe_nonneg θ
  have hMulEqMulNonneg_14 : 0 ≤ (θ : ℝ) * s := mul_nonneg hValuePos_26 (by linarith)
  have hLogEqMulNonneg_13 : 0 ≤ (θ : ℝ) * s * Real.log (s / δ) := mul_nonneg hMulEqMulNonneg_14 hLogEqLogNonneg_14
  have hAddBound_26 : 0 ≤ s * Real.log (s / δ) := mul_nonneg (by linarith) hLogEqLogNonneg_14
  have idealInProof_70 : 0 ≤ (θ : ℝ) * δ := mul_nonneg hValuePos_26 hValueNonneg.le
  have hMulIdentity_397 : (θ : ℝ) * s ≤ s := by nlinarith
  have hLogEqMulLeMulOfNonnegRight_3 : (θ : ℝ) * s * Real.log (s / δ) ≤ s * Real.log (s / δ) := mul_le_mul_of_nonneg_right hMulIdentity_397 hLogEqLogNonneg_14
  have hMulIdentity_312 : (θ : ℝ) * δ ≤ δ := by nlinarith
  have h2 : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  have hη : 1 / (8 * S₁) ≤ δ / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := hδ
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hOneBound_22 : δ / 8 ≤ 1 := by linarith
  have hSBound_7 : 1 / S ≤ δ / 8 := le_trans (one_div_le_one_div_of_le (by positivity) hDetFinThree) hη
  have h6Impl : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have hPowEqLeRfl : ((2 : ℝ≥0) : ℝ) ≤ S₁ := by rw [h2]; linarith
  have hA1 := OneDivLeOneDivOfLeCoeNonnegTheory.logInProof_58 hro (h _ hsh) hR (by linarith) θ hθ hZ2 hs hs₁ hHUImpl hSBound_7 hOneBound_22
  have hA2 := OneDivLeOneDivOfLeCoeNonnegTheory.logInProof_58 hro hA1 (by linarith) (by linarith) 2 hPowEqLeRfl hZ1 hs hs₁ hHLeAdd hSBound_7 hOneBound_22
  rw [h2] at hA2
  have hA3 := OneDivLeOneDivOfLeCoeNonnegTheory.logInProof_58 hro hA2 (by linarith) (by linarith) 2 hPowEqLeRfl hZ2 hs hs₁ hHUImpl hSBound_7 hOneBound_22
  rw [h2] at hA3
  have hfix := (distDistBound 2 Prod.snd (distDistBound 2 Prod.fst (famZMod_7 θ q' y))).fix V hV
  have frameInProof_4 := OneDivLeOneDivOfLeCoeNonnegTheory.logInProof_43 hro hη hOneBound_22 hV hfix 2 hPowEqLeRfl hs hs₁ hHV hA3 (by rw [h2]; linarith) (by linarith)
  rw [h2] at frameInProof_4
  have hMap_10 := OneDivLeOneDivOfLeCoeNonnegTheory.logInProof_58 hro frameInProof_4 (by linarith) (by linarith) θ hθ hZ1 hs hs₁ hHLeAdd hSBound_7 hOneBound_22
  have hFamZModIdentity := (distDistBound θ Prod.fst (toExtLeMatrix 2 Prod.fst Prod.snd (famZMod_7 θ q' y))).fix V hV
  have hPowLeA_2 := OneDivLeOneDivOfLeCoeNonnegTheory.logInProof_43 hro hη hOneBound_22 hV hFamZModIdentity θ hθ hs hs₁ hHV hMap_10 (by linarith) (by linarith)
  exact PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono _ hPowLeA_2 (by linarith) (by linarith) (by linarith)

theorem cardZModGt_2 {κ : Type} [Fintype κ] [DecidableEq κ] {m : κ → ℕ} [∀ k, NeZero (m k)]
    {X : MixedSampleSpace → ∀ k, ZMod (m k)} (hX : IsUniformLocal X) : MutuallyIndependent fun k o => X o k := by
  refine ⟨fun k => (ZeroFreeHalfPlane.volumeIco (X := fun k o => X o k) hX k).1, fun c => ?_⟩
  have h1 : eventProbability (fun ω => ∀ k, X ω k = c k) = 1 / Fintype.card (∀ k, ZMod (m k)) := by
    rw [← hX.2 c]
    congr 1
    funext ω
    exact propext funext_iff.symm
  have h2 : ∀ k, eventProbability (fun ω => X ω k = c k) = 1 / (m k : ℝ) := by
    intro k
    rw [(ZeroFreeHalfPlane.volumeIco (X := fun k o => X o k) hX k).2 (c k), ZMod.card]
  rw [h1, Finset.prod_congr rfl fun k _ => h2 k, Fintype.card_pi]
  simp [ZMod.card]

theorem comapSubmoduleGtRec (A : ∀ α, FamImpl w (ZMod (q α))) (B : ∀ α, FamImpl w (ZMod (q' α))) :
    CondSuccCondition (comapSubmodule (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (ResidueGeometry.uniqueApplySymmApply _)
        (FamImpl.box (FamImpl.productSubmodules A) (FamImpl.productSubmodules B)))
      (FamImpl.productSubmodules fun s => Sum.rec (motive := fun s => FamImpl w (ZMod (Sum.elim q q' s))) A B s) 0 := by
  intro X hX
  have hBoundedDegreeIdentity : ∀ s, IsUniformLocal fun o => X o s := fun s => ZeroFreeHalfPlane.volumeIco (X := fun s o => X o s) hX s
  obtain ⟨𝒦, spanInProof_19, hmem, -⟩ := matrixConditionMembership (W := w.A.toGaussianGeometry) (cardZModGt_2 hX)
    (x := fun s => (Sum.rec (motive := fun s => FamImpl w (ZMod (Sum.elim q q' s))) A B s).Y fun o => X o s)
    (fun s => ⟨matrixCondition_2 ((Sum.rec (motive := fun s => FamImpl w (ZMod (Sum.elim q q' s))) A B s).mean _ (hBoundedDegreeIdentity s)),
      (Sum.rec (motive := fun s => FamImpl w (ZMod (Sum.elim q q' s))) A B s).fix _ (hBoundedDegreeIdentity s)⟩)
  have huniv : (Finset.univ : Finset (σ ⊕ σ)) =
      Finset.univ.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr := by
    ext x
    cases x <;> simp
  have key : (FamImpl.productSubmodules fun s => Sum.rec (motive := fun s => FamImpl w (ZMod (Sum.elim q q' s))) A B s).Y X =
      (comapSubmodule (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (ResidueGeometry.uniqueApplySymmApply _)
        (FamImpl.box (FamImpl.productSubmodules A) (FamImpl.productSubmodules B))).Y X := by
    change boxSum Finset.univ (fun s => (Sum.rec (motive := fun s => FamImpl w (ZMod (Sum.elim q q' s))) A B s).Y
        fun o => X o s) =
      boxSum Finset.univ (fun α => (A α).Y fun o => X o (Sum.inl α)) ⊞₂
        boxSum Finset.univ (fun α => (B α).Y fun o => X o (Sum.inr α))
    rw [huniv, RadialMetricAction.SmulBoxMatrixInfixlData.spanIdentity_29 spanInProof_19 (Finset.disjoint_map_inl_map_inr _ _) (fun i _ => hmem i),
      RadialMetricAction.SmulBoxMatrixInfixlData.spanIdentity_7 spanInProof_19 _ (fun i _ => hmem (Function.Embedding.inl i)),
      RadialMetricAction.SmulBoxMatrixInfixlData.spanIdentity_7 spanInProof_19 _ (fun i _ => hmem (Function.Embedding.inr i))]
    rfl
  rw [← key, dist_self]

end ArtinLSeries.MeanFixTheory
