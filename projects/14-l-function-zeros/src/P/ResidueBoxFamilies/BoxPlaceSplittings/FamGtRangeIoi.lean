module

public import P.ResidueBoxFamilies.UniformVariables.AlgebraMapCondition
public import P.ResidueBoxFamilies.UniformVariables.FoundationsLemmas
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.BoxPlaceSplittings.MulIdentityLeMatrix
public import P.ResidueBoxFamilies.BoxPlaceSplittings.Small

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

theorem rangeIoiLeMatrix_5 (hT : TendstoNhdsCondition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {g : σ → ℕ → ℝ → ℝ≥0} {mulIdentity : ℝ} (hMulIdentityEqSqrt : 1 ≤ mulIdentity) (hMulIdentityLePow : mulIdentity ≤ sc.T ^ (1 / 1000 : ℝ))
    (hgp : ∀ α, rangeIoi sc.n (p α) (p α) ≤ mulIdentity ^ 2) (hgg : ∀ α, rangeIoi sc.n (g α) (g α) ≤ mulIdentity ^ 2)
    (y : FamImpl w (∀ α, ZMod (q α))) (h : AlgebraMapCondition_2 sc p y lo U δ)
    (hy : ∀ X : MixedSampleSpace → ∀ α, ZMod (q α), IsUniformLocal X → radius (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ))
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQl : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U) (hLogLePow_11 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (coeNonneg : ∀ α, w.AtTopMeasureCondition sc (Q α) (p α)) (p1InProof : ∀ α, w.AtTopMeasureCondition sc (Q α) (g α))
    {ζ : ∀ α, NeZeroFamZModCellData w sc (q α) (g α)} (hζ : ∀ α, NeZeroSubmoduleZModData (ζ α)) {X : MixedSampleSpace → ∀ α, ZMod (q α)} (hX : IsUniformLocal X) :
    ∑ α, rangeIoi sc.n (p α) (g α) - 10 * (δ + artinLSeries_4 sc) * Fintype.card σ * mulIdentity ≤
      conePairing (y.Y X) ((FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y X) := by
  classical
  have hle := h Q hQ hQl coeNonneg
  have key := mulIdentityLeMatrix_3 hT hσ hMulIdentityEqSqrt hMulIdentityLePow hgp hgg coeNonneg y hy hle hQ hLogLePow_11 p1InProof hζ hX
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have he : oneInProof sc 1 ≤ artinLSeries_4 sc := by
    unfold artinLSeries_4 oneInProof
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hc0 : 0 ≤ artinLSeries_4 sc := by
    unfold artinLSeries_4 oneInProof
    exact Real.rpow_nonneg (by linarith) _
  have heImpl : oneInProof sc 1 ≤ 10 * artinLSeries_4 sc * mulIdentity := by nlinarith
  have hcard : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have h2 : oneInProof sc 1 * Fintype.card σ ≤ 10 * artinLSeries_4 sc * mulIdentity * Fintype.card σ :=
    mul_le_mul_of_nonneg_right heImpl hcard
  nlinarith

theorem famGtRangeIoi (hT : TendstoNhdsCondition sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {mulIdentity : ℝ} (hMulIdentityEqSqrt : 1 ≤ mulIdentity) (hMulIdentityLePow : mulIdentity ≤ sc.T ^ (1 / 1000 : ℝ))
    (hgp : ∀ α, rangeIoi sc.n (p α) (p α) ≤ mulIdentity ^ 2)
    (y : FamImpl w (∀ α, ZMod (q α))) (h : AlgebraMapCondition_2 sc p y lo U δ)
    (hy : ∀ X : MixedSampleSpace → ∀ α, ZMod (q α), IsUniformLocal X → radius (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ)) {e₀ : ℝ} (he₀ : 0 ≤ e₀) (hPowBound_116 : e₀ ≤ sc.T ^ (1 / 4 : ℝ))
    (hn : ∀ X : MixedSampleSpace → ∀ α, ZMod (q α), IsUniformLocal X →
      radius (y.Y X) ≤ √(∑ α, rangeIoi sc.n (p α) (p α)) + e₀)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQl : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U) (hLogLePow_11 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (coeNonneg : ∀ α, w.AtTopMeasureCondition sc (Q α) (p α)) {ζ : ∀ α, NeZeroFamZModCellData w sc (q α) (p α)} (hζ : ∀ α, NeZeroSubmoduleZModData (ζ α)) :
    CondSuccCondition y (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)
      √(2 * e₀ * √(∑ α, rangeIoi sc.n (p α) (p α)) + e₀ ^ 2 + Fintype.card σ / sc.T +
        20 * (δ + artinLSeries_4 sc) * Fintype.card σ * mulIdentity) := by
  classical
  intro X hX
  have hip := rangeIoiLeMatrix_5 hT hσ hMulIdentityEqSqrt hMulIdentityLePow hgp hgp y h hy hQ hQl hLogLePow_11 coeNonneg coeNonneg hζ hX
  have hXc := (iffCardSubmoduleIndep (E := fun α ω => X ω α)).1 hX
  have mZ : ∀ α, (ζ α).Y (fun o => X o α) ∈ submoduleMatrix_14 w.A (fun o => X o α) :=
    fun α => ⟨(ζ α).fix _ (hXc.1 α), (ζ α).mean _ (hXc.1 α)⟩
  have P : radius ((FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y X) ^ 2 =
      ∑ α, radius ((ζ α).Y fun o => X o α) ^ 2 := by
    rw [← matrixEqPow]
    simp only [← matrixEqPow]
    exact InvLeInvMulLtMulTheory.matrixIdentity_82 hXc.2 mZ mZ
  have powNeZero : ∀ α, radius ((ζ α).Y fun o => X o α) ^ 2 ≤ rangeIoi sc.n (p α) (p α) + 1 / sc.T :=
    fun α => by linarith [(abs_le.1 ((hζ α).powEqFinrank _ (hXc.1 α))).2]
  have hsum : radius ((FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y X) ^ 2 ≤
      ∑ α, rangeIoi sc.n (p α) (p α) + Fintype.card σ / sc.T := by
    rw [P]
    refine (Finset.sum_le_sum fun α _ => powNeZero α).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hG0Impl : 0 ≤ ∑ α, rangeIoi sc.n (p α) (p α) := by
    refine Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun m _ => ?_
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
  set G := ∑ α, rangeIoi sc.n (p α) (p α) with hG
  have hs : √G ^ 2 = G := Real.sq_sqrt hG0Impl
  have hs0 : 0 ≤ √G := Real.sqrt_nonneg G
  have hny := hn X hX
  have hy0 := valueNonneg (y.Y X)
  have hRangeIoiIdentity : radius (y.Y X) ^ 2 ≤ G + 2 * e₀ * √G + e₀ ^ 2 := by nlinarith
  have hd := integrableOnEqIoi (y.Y X) ((FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y X)
  have hd2Impl : dist (y.Y X) ((FamImpl.productSubmodules fun α => (ζ α).toFamImpl).Y X) ^ 2 ≤
      2 * e₀ * √G + e₀ ^ 2 + Fintype.card σ / sc.T +
        20 * (δ + artinLSeries_4 sc) * Fintype.card σ * mulIdentity := by
    rw [hd]
    linarith
  exact (le_abs_self _).trans (Real.abs_le_sqrt hd2Impl)

end ArtinLSeries.ResidueFamilyEstimates
