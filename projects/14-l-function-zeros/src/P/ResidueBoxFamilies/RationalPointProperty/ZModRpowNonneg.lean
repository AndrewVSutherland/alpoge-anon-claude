module

public import P.ResidueBoxFamilies.RampProfiles.FamZMod
public import P.ResidueBoxFamilies.RationalPointProperty.ActBijective
public import P.ResidueBoxFamilies.RationalPointProperty.UnivLeCard
public import P.ResidueBoxFamilies.FamilyClosenessBounds.FamGtCard

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {q₁ q₁' : σ → ℕ} [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)]

def zMod_107 (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))
    (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) :=
  (zMod_2 a.1 d.1, zMod_2 a.2 d.2)

theorem univCard_6 (θ : ℝ≥0) (y : FamImpl w (∀ α, ZMod (q α))) (η : FamImpl w (∀ α, ZMod (q₁ α))) {δ : ℝ}
    (h : Le zMod_2 y η δ) (hT : TendstoNhdsCondition sc) :
    Le zMod_2 (univCard θ y) (univCard θ η) (δ + oneInProof sc 3) := by
  have hT0Impl : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have hErrBound : 0 ≤ oneInProof sc 3 := by
    unfold oneInProof
    exact Real.rpow_nonneg hT0Impl _
  exact actInProof (actUnivCard h θ) (by linarith)

theorem powNonneg_14 (hT : TendstoNhdsCondition sc) : 0 ≤ (sc.T ^ 9)⁻¹ ∧ (sc.T ^ 9)⁻¹ ≤ 1 ∧ 0 ≤ oneInProof sc 3 := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hT0Impl : (0 : ℝ) ≤ sc.T := le_trans zero_le_one coefficientNormInProof
  refine ⟨inv_nonneg.mpr (pow_nonneg hT0Impl 9), inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof), ?_⟩
  unfold oneInProof
  exact Real.rpow_nonneg hT0Impl _

theorem restrictInProof_121 (y : FamImpl w (∀ α, ZMod (q α))) (η : FamImpl w (∀ α, ZMod (q₁ α))) {δ S Λ e : ℝ}
    (h : Le zMod_2 y η δ) (hmodImpl : distLeAdd y S Λ e) (hT : TendstoNhdsCondition sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq₁ : ∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α)
    (realInProof_85 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q' α) (realInProof_149 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) :
    Le zMod_2 (restrictImpl 1 q' y) (restrictImpl 1 q₁' η) (δ + e + Λ * toFunToLex ((sc.T ^ 9)⁻¹) S + oneInProof sc 3) := by
  obtain ⟨h0, h1, hErrBound⟩ := powNonneg_14 hT
  exact actInProof (ProdShearAddGroupTheory.zModRestrict h hmodImpl h0 h1
    (UnionFilterProductLeftTheory.univLeCard_13 (q := q) hT hσ realInProof_85 realInProof_149)) (by linarith)

theorem powNonnegAct (θ : ℝ≥0) (y : FamImpl w (∀ α, ZMod (q α))) (η : FamImpl w (∀ α, ZMod (q₁ α))) {δ S Λ e : ℝ}
    (h : Le zMod_2 y η δ) (hmodImpl : distLeAdd y S Λ e) (hT : TendstoNhdsCondition sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq₁ : ∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α)
    (realInProof_85 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q' α) (realInProof_149 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) :
    Le zMod_2 (famZMod_2 θ q' y) (famZMod_2 θ q₁' η) (δ + e + Λ * toFunToLex ((sc.T ^ 9)⁻¹) S + oneInProof sc 3) := by
  obtain ⟨h0, h1, hErrBound⟩ := powNonneg_14 hT
  exact actInProof (ProdShearAddGroupTheory.zModFamZMod θ h hmodImpl h0 h1
    (UnionFilterProductLeftTheory.univLeCard_16 (q := q) hT hσ realInProof_85 realInProof_149)) (by linarith)

theorem zMod_128 (θ : ℝ≥0) (y : FamImpl w (∀ α, ZMod (q α))) (η : FamImpl w (∀ α, ZMod (q₁ α))) {δ S Λ e : ℝ}
    (h : Le zMod_2 y η δ) (hmodImpl : distLeAdd y S Λ e) (hT : TendstoNhdsCondition sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq₁ : ∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α)
    (realInProof_85 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q' α) (realInProof_149 : ∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) :
    Le zMod_107 (famZMod_4 θ q' y) (famZMod_4 θ q₁' η) (δ + e + Λ * toFunToLex ((sc.T ^ 9)⁻¹) S + oneInProof sc 3) := by
  obtain ⟨h0, h1, hErrBound⟩ := powNonneg_14 hT
  exact actInProof (ProdShearAddGroupTheory.zModGt_67 θ h hmodImpl h0 h1
    (UnionFilterProductLeftTheory.univLeCard_16 (q := q) hT hσ realInProof_85 realInProof_149)) (by linarith)

theorem famGtCard_4 {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ₀ : (sc.T)⁻¹ ≤ θ) (hθ : θ ≤ 1) (hT : TendstoNhdsCondition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (ζ : ∀ α, NeZeroFamZModCellData w sc (q α) (a α)) (ζ' : ∀ α, NeZeroFamZModCellData w sc (q' α) (a α)) (hζ : ∀ α, NeZeroSubmoduleZModData (ζ α))
    (hζ' : ∀ α, NeZeroSubmoduleZModData (ζ' α)) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hLogLePow_11 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : ∀ α, w.AtTopMeasureCondition sc (Q α) (a α)) :
    CondSuccCondition (famZMod_4 θ q' (distDistBound θ id (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)))
      (FamImpl.box (FamImpl.filterLocal θ) (FamImpl.productSubmodules fun α => (ζ' α).toFamImpl)) (oneInProof sc 3 * √(Fintype.card σ)) :=
  TsubSelfAddTsubCancelRightTheory.famGtCard_4 hθ₀ hθ hT hσ ζ ζ' hζ hζ' hq hQ hLogLePow_11 _J

end ArtinLSeries.ResidueFamilyEstimates
