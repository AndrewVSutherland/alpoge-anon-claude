module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.UniformVariables.AlgebraMapCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
import P.ResidueBoxFamilies.OrderReduction.RationalPointFamZMod
import P.ResidueBoxFamilies.FamilyClosenessBounds.DistBound6
import P.ResidueBoxFamilies.FamilyOperations.MonomialSplitting
import P.ResidueBoxFamilies.UniformVariables.ElimGtComapSubmodule

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

def famZMod_4 (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : FamImpl w (∀ α, ZMod (q α))) :
    FamImpl w ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :=
  univCard θ (distDistBound θ Prod.fst (toExtLeMatrix 2 Prod.fst Prod.snd (famZMod_7 θ q' y)))

instance instNeZeroElim (s : σ ⊕ σ) : NeZero (Sum.elim q q' s) := by
  cases s <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance

def famZMod_8 (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)] (y : FamImpl w (∀ α, ZMod (q α))) :
    FamImpl w (∀ s : σ ⊕ σ, ZMod (Sum.elim q q' s)) :=
  comapSubmodule (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (ResidueGeometry.uniqueApplySymmApply _)
    (famZMod_4 θ q' y)

private theorem famZModEqComapSubmodule_2 (θ : ℝ≥0) (y : FamImpl w (∀ α, ZMod (q α))) :
    famZMod_7 θ q' y = distDistBound θ Prod.snd (comapSubmodule (fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => zMod_2 a.1 a.2)
      (OneDivLeOneDivOfLeCoeNonnegTheory.zModGt_19 q') y) := rfl

theorem CondSuccCondition.famZMod_4 (θ : ℝ≥0) {y y' : FamImpl w (∀ α, ZMod (q α))} {e : ℝ} (h : CondSuccCondition y y' e) :
    CondSuccCondition (ResidueFamilyEstimates.famZMod_4 θ q' y) (ResidueFamilyEstimates.famZMod_4 θ q' y') e := by
  have h1 : CondSuccCondition (famZMod_7 θ q' y) (famZMod_7 θ q' y') e := by
    rw [famZModEqComapSubmodule_2, famZModEqComapSubmodule_2]
    exact CondSuccCondition.distDistBound θ Prod.snd (CondSuccCondition.comapSubmodule _ h)
  exact CondSuccCondition.univCard θ (CondSuccCondition.distDistBound θ Prod.fst (CondSuccCondition.toExtLeMatrix 2 Prod.fst Prod.snd h1))

theorem rationalPointFamZMod_2 {S S₁ δ : ℝ} (hr : ElimBoundHRData S S₁ δ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ S₁) {s : ℝ} (hs : 1 ≤ s)
    (hs₁ : s ≤ S₁) (hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ s ^ 2) {y : FamImpl w (∀ α, ZMod (q α))}
    {R D o : ℝ} (hR : R ≤ S₁) (hR' : R + 200 * (θ + 2) * s * (1 + Real.log (s / δ)) + 20 ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : RationalPointInProof y R D o) :
    RationalPointInProof (famZMod_4 θ q' y) (R + 200 * (θ + 2) * s * (1 + Real.log (s / δ)) + 20)
      (D + 20 * S₁ ^ 6 * Real.log S) (o + (20 + 4 * θ) * δ) := by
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

theorem famZMod_14 {θ : ℝ≥0} (hθ : θ ≤ 1) {y : FamImpl w (∀ α, ZMod (q α))} {S Λ e : ℝ} (h : distLeAdd y S Λ e)
    (hq : ∑ α, Real.log (q α) ≤ S) (hq' : ∑ α, Real.log (q' α) ≤ S) :
    distLeAdd (famZMod_4 θ q' y) S (Λ + 20) e := by
  have hNeInProof : ∀ (r : σ → ℕ) [∀ α, NeZero (r α)], ∀ α ∈ Finset.univ, ((r α : ℕ) : ℝ) ≠ 0 :=
    fun r _ α _ => Nat.cast_ne_zero.2 (NeZero.ne (r α))
  have hc : Real.log (Fintype.card (∀ α, ZMod (q α))) ≤ S := by
    rw [OneDivLeOneDivOfLeCoeNonnegTheory.cardEqProd_2, Real.log_prod (hNeInProof q)]
    exact hq
  have hc' : Real.log (Fintype.card (∀ α, ZMod (q' α))) ≤ S := by
    rw [OneDivLeOneDivOfLeCoeNonnegTheory.cardEqProd_2, Real.log_prod (hNeInProof q')]
    exact hq'
  have h1 : distLeAdd (famZMod_7 θ q' y) S (Λ + 2 * θ) e := by
    rw [famZModEqComapSubmodule_2]
    exact hXDist θ Prod.snd hc' (comapSubmodule_4 _ h)
  have h2 : distLeAdd (toExtLeMatrix 2 Prod.fst Prod.snd (famZMod_7 θ q' y)) S (Λ + 2 * θ + 2 * (2 : ℝ≥0) + 2 * (2 : ℝ≥0)) e :=
    univCard_4 2 (hXDist 2 Prod.snd hc' (hXDist 2 Prod.fst hc h1))
  have h3 := univCard_4 θ (hXDist θ Prod.fst hc h2)
  refine hXValueNonneg h3 ?_ le_rfl
  have hOneLeExp : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  push_cast
  linarith

theorem neZeroCard_2 : ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q q' Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (Q α)]
    {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}, (sc.T)⁻¹ ≤ θ → θ ≤ 1 → TendstoNhdsCondition sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ (ζ : ∀ α, NeZeroFamZModCellData w sc (q α) (a α)) (hMinGt : ∀ α, NeZeroFamZModCellData w sc (q α) fun m μ => min (a α m μ) θ)
      (minInProof_12 : ∀ α, NeZeroFamZModCellData w sc (q' α) fun m μ => a α m μ - θ)
      (minInProof_14 : ∀ α, NeZeroFamZModCellData w sc (q α) fun m μ => a α m μ - θ),
    (∀ α, NeZeroSubmoduleZModData (ζ α)) → (∀ α, NeZeroSubmoduleZModData (hMinGt α)) → (∀ α, NeZeroSubmoduleZModData (minInProof_12 α)) → (∀ α, NeZeroSubmoduleZModData (minInProof_14 α)) →
    ∀ (minInProof_17 : ∀ α, NeZeroFamZModCellData w sc (q α) ((1 / 2 : ℝ≥0) • a α))
      (minInProof_18 : ∀ α, NeZeroFamZModCellData w sc (q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => min (a α m μ) θ)))
      (minInProof_20 : ∀ α, NeZeroFamZModCellData w sc (q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => a α m μ - θ))),
    (∀ α, NeZeroSubmoduleZModData (minInProof_17 α)) → (∀ α, NeZeroSubmoduleZModData (minInProof_18 α)) → (∀ α, NeZeroSubmoduleZModData (minInProof_20 α)) →
    (∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ α, Nonempty (w.AtTopMeasureCondition sc (Q α) (a α)) ∧ Nonempty (w.AtTopMeasureCondition sc (Q α) fun m μ => min (a α m μ) θ) ∧
      Nonempty (w.AtTopMeasureCondition sc (Q α) fun m μ => a α m μ - θ)) →
    (∀ α, Nonempty (w.AtTopMeasureCondition sc (Q α) ((1 / 2 : ℝ≥0) • a α)) ∧
      Nonempty (w.AtTopMeasureCondition sc (Q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => min (a α m μ) θ))) ∧
      Nonempty (w.AtTopMeasureCondition sc (Q α) ((1 / 2 : ℝ≥0) • (a α + fun m μ => a α m μ - θ)))) →
    ∀ (Q₂ : σ → ℕ) [∀ α, NeZero (Q₂ α)], (∀ α, (Q α : ℝ) * sc.T ^ 10 ≤ Q₂ α) →
    (∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ)) → (∀ α, Nonempty (w.AtTopMeasureCondition sc (Q₂ α) fun m μ => min (a α m μ) θ)) →
    CondSuccCondition (famZMod_4 θ q' (FamImpl.productSubmodules fun α => (ζ α).toFamImpl))
      (FamImpl.box (FamImpl.productSubmodules fun α => (hMinGt α).toFamImpl) (FamImpl.productSubmodules fun α => (minInProof_12 α).toFamImpl))
      (artinLSeries_4 sc * √(Fintype.card σ)) := by
  intro w sc σ _ _ q q' Q _ _ _ a θ hValuePos_26 hOneLeExp hT hσ ζ hMinGt minInProof_12 minInProof_14 hζ hPowEqOne minInProof_13 minInProof_15 minInProof_17 minInProof_18 minInProof_20 minInProof_16 minInProof_19 minInProof_21 hq hQ
    hLogLePow_11 hJImpl hTLeH Q₂ _ hQ₂ hLogLePow_18 minInProof_25
  have hT0Impl : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have he0 : (0 : ℝ) ≤ oneInProof sc 3 := Real.rpow_nonneg hT0Impl _
  have key := MeanFixTheory.univCardFamZMod (w := w) θ (F := fun α => (ζ α).toFamImpl) (G := fun α => (hMinGt α).toFamImpl)
    (H := fun α => (minInProof_12 α).toFamImpl) (e := fun _ => oneInProof sc 3) (fun _ => he0)
    (fun α _ _ setoidInProof_19 => MeanFixTheory.distBound_179 hValuePos_26 hOneLeExp hT (hQ α) (hLogLePow_11 α) (hq α) (hJImpl α).1.some (hJImpl α).2.1.some
      (hJImpl α).2.2.some (hTLeH α).1.some (hTLeH α).2.1.some (hTLeH α).2.2.some (hQ₂ α) (hLogLePow_18 α) (minInProof_25 α).some
      (hζ α) (hPowEqOne α) (minInProof_13 α) (minInProof_15 α) (minInProof_16 α) (minInProof_19 α) (minInProof_21 α) setoidInProof_19)
  have hsq : √(∑ _α : σ, oneInProof sc 3 ^ 2) = artinLSeries_4 sc * √(Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq he0, artinLSeries_4, mul_comm]
  rw [← hsq]
  exact key

theorem elimGtFamZMod {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} {θ : ℝ≥0} (hT : TendstoNhdsCondition sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hθ : θ ≤ 1) (hValuePos_26 : (sc.T)⁻¹ ≤ θ) (hp : ∀ α m μ, p α m μ ≤ 1) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α)
    (hLogLeU : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) (y : FamImpl w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AtTopMeasureCondition sc (Q α) (p α)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q α) ((1 / 2 : ℝ≥0) • p α)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ))) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => p α m μ - θ))))
    (hcell : ∀ α, ∃ ζ : NeZeroFamZModCellData w sc (q' α) (fun m μ => p α m μ - θ), NeZeroSubmoduleZModData ζ)
    (h : AlgebraMapCondition_2 sc p y lo U δ) :
    AlgebraMapCondition_2 sc (Sum.elim (fun α m μ => min (p α m μ) θ) fun α m μ => p α m μ - θ) (famZMod_8 θ q' y) lo
      (U - 10 * Real.log sc.T) (δ + oneInProof sc 4) := by
  exact MulNonnegIffOfPosRightSumPiEquivTheory.elimGtComapSubmodule hT hσ hU hθ hValuePos_26 hq hLogLeU y hex h

end ArtinLSeries.ResidueFamilyEstimates
