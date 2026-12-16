module

public import P.PrimeDigitModels.StableGLModPrimePower.FinitePlaceLeInfinitePlace

namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
export _root_.ArithmeticProofFramework.ResidueGeometry (liftLeCard)
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry
namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsDenseEqvTheory_2
open _root_.ArithmeticProofFramework _root_.ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {j : ℕ} {η l : ℝ}

theorem mulIdentity_128 {γ : ℝ → ℝ≥0} (hγ : ∀ μ ∉ window η l, γ μ = 0) (ϱ : ℝ≥0) (i : ℕ) (μ : ℝ) :
    liftDigitWeight η l j ϱ γ i μ = if i < j then ϱ * windowIndicator η l μ else if i = j then γ μ else 0 := by
  have h0 : γ μ * (1 - windowIndicator η l μ) = 0 := by
    by_cases hμ : μ ∈ window η l
    · simp [windowIndicator, Set.indicator_of_mem hμ]
    · simp [hγ μ hμ]
  have h1 : γ μ * windowIndicator η l μ = γ μ := by
    by_cases hμ : μ ∈ window η l
    · simp [windowIndicator, Set.indicator_of_mem hμ]
    · simp [hγ μ hμ]
  unfold liftDigitWeight
  split_ifs <;> simp [h0, h1] <;> omega
theorem infApplyMulIdentityGt {γ : ℝ → ℝ≥0} (hγ : ∀ μ ∉ window η l, γ μ = 0) {c ϱ : ℝ≥0} (le : c ≤ ϱ) :
    (fun _ _ => c) ⊓ liftDigitWeight η l j ϱ γ = liftDigitWeight η l j c ((fun _ => c) ⊓ γ) := by
  have hγ' : ∀ μ ∉ window η l, ((fun _ => c) ⊓ γ) μ = 0 := fun μ hμ => by simp [hγ μ hμ]
  funext i μ
  show c ⊓ liftDigitWeight η l j ϱ γ i μ = liftDigitWeight η l j c ((fun _ => c) ⊓ γ) i μ
  rw [mulIdentity_128 hγ, mulIdentity_128 hγ']
  split_ifs
  · by_cases hμ : μ ∈ window η l
    · simp [windowIndicator, Set.indicator_of_mem hμ, le]
    · simp [windowIndicator, Set.indicator_of_notMem hμ]
  · rfl
  · simp
omit [Fact p.Prime] in
theorem integrableGt_3 {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    {γ : ℝ → ℝ≥0} (hγ : IsBoundedWeight p γ) : Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  filter_upwards [mem_ae_iff.2 hm] with μ hμ
  rw [Real.norm_eq_abs, NNReal.abs_eq]
  exact_mod_cast hC ⟨μ, hμ, rfl⟩
theorem toNNRealLePow_2 (h : IsAdmissibleWindow p η l) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    ∫ μ, ((((fun _ => l.toNNReal) ⊓ ρ • windowTent η l) μ : ℝ) - (l.toNNReal • windowIndicator η l) μ) ^ 2 ∂logMeasure p
      ≤ l ^ 2 / ρ := by
  have hl : (0 : ℝ) < l := by linarith [h.expLeY]
  have hw : MeasurableSet (window η l) := measurableSet_Ioo
  calc _ = ∫ μ in window η l, (max (l - ρ * windowTent η l μ) 0) ^ 2 ∂logMeasure p := by
        rw [← integral_indicator hw]
        congr 1
        funext μ
        by_cases hμ : μ ∈ window η l
        · simp only [Set.indicator_of_mem hμ, windowIndicator, Pi.inf_apply, Pi.smul_apply, smul_eq_mul,
            Pi.one_apply, NNReal.coe_min, NNReal.coe_mul, mul_one, Real.coe_toNNReal _ hl.le]
          rcases le_total l (ρ * windowTent η l μ) with hle | hle
          · rw [min_eq_left hle, max_eq_right (by linarith)]
            ring
          · rw [min_eq_right hle, max_eq_left (by linarith)]
            ring
        · have hψ : windowTent η l μ = 0 := by
            by_contra hNeInProof
            exact hμ ((h.memLowLe μ).2.1 (pos_iff_ne_zero.2 hNeInProof))
          simp [Set.indicator_of_notMem hμ, windowIndicator, hψ]
    _ ≤ _ := h.maxLePow (ρ := ρ) (by exact_mod_cast hρ)
variable [W.IsDense] {D : PrimeDigitModel W} {G : PrimePowerFiltrationRule W j} {O : LiftingModel D η l G} (h : IsAdmissibleWindow p η l)
  (hG : IsGoodRule D η l j G) {c ϱ : ℝ≥0} {β β' : ℝ → ℝ≥0} {x x' : PrimePowerFiltrationRule W (j + 1)} (hx : O.Lift ϱ β x)
include h hG hx
theorem distEqIntegral_2 (hx' : O.Lift ϱ β' x') {L} (hL : IsUniformLocal L) :
    dist (x L) (x' L) ^ 2 = ∫ μ, ((β μ : ℝ) - β' μ) ^ 2 ∂logMeasure p := by
  rw [hx.distIdentity_11 h hG hx' hL]
  exact ConjMetricSpaceTheory.distEqMeasure hx.isBoundedWeight hx'.isBoundedWeight hL h
theorem liftGt_2 (hc : c ≠ 0) (le : c ≤ ϱ) (hβ : ∀ μ, β μ ≤ ϱ) (supp : ∀ μ ∉ window η l, β μ = 0) :
    O.Lift c ((fun _ => c) ⊓ β) (shiftProj W c x) := by
  have hp : 3 ≤ p := by have := h.seven_le; omega
  have hδ : IsBoundedWeight p ((fun _ => c) ⊓ β) := (IsBoundedWeight.const c).min hx.isBoundedWeight.1
  have h0 : IsUniformLocal (evenForm (basisVec 0 : VectorModPow p j)) := submoduleZMod_15 (zModNeZero_2 0)
  have hm := eqvInProof_6 hx.isCenteredEquivariant.eqv c
  set Q := shiftProj W c x (evenForm (basisVec 0)) with hQ
  set ξ := c • O.G' (basisVec 0) ⊞₂ O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1) with hξ
  have supportIdentity : conePairing (O.G' (basisVec 0)) (O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1)) = 0 :=
    ((O.succCondition_2 h hG (zModNeZero_2 0)).coneAckMembershipNe hδ).1 _ (by simp)
  have hTendstoEqDist : radius ξ ^ 2 =
      c * c * (j * windowMass η) + ∫ μ, (((fun _ => c) ⊓ β) μ * ((fun _ => c) ⊓ β) μ : ℝ) ∂O.Z.m := by
    rw [powEqMatrix, matrixIdentity_4, supportIdentity, valuationIdentity_3, mul_pow, powEqMul_14 h hG, ← matrixEqPow,
      O.Z.matrixEqIntegral hδ hδ (by simp)]
    ring
  have up := logHeightLeFinrank_3 D c (exactsConst hx.isBoundedWeight) hp (ϱ := ϱ)
    (pos_iff_ne_zero.2 hc |>.trans_le le).ne'
    (fun i μ => by
      rw [mulIdentity_128 supp]
      split_ifs
      · by_cases hμ : μ ∈ window η l <;> simp [windowIndicator, hμ]
      · exact hβ μ
      · exact zero_le) hx.isCenteredEquivariant.eqv hx.isAsymptotic_digitFiltration submoduleZModGt_5
  rw [infApplyMulIdentityGt supp le, ← hQ, ← liftDigitFiltration, ← matrixEqPow (liftDigitFiltration ..), matrixEqMeasure h hδ hδ h0,
    ← O.castGtNeSec h hG, ← hTendstoEqDist] at up
  have lim := (submoduleZModGt_5 (p := p) (j := j)).tendstoGtSubmoduleEqv hx.isCenteredEquivariant.eqv c
  have mem : ∀ i, submoduleEqv c x (evenForm (basisVec 0)) (evenForm (basisVec (i + 1))) ∈ subInProof_15 G 1 := fun i =>
    subset_closure ⟨_, finsuppSingle_13 h hG hx i.succ_ne_zero hc le⟩
  have cone := isClosedInProof_3 h hG (1 : stableGLModPow p j)
  have hConeIdentity_4 := fun N => (grpOverMembership _ N).2.2.2 _ (cone.1.projIdentitySmul cone.2) fun i _ => mem i
  have realInProof_82 : Q ∈ subInProof_15 G 1 := cone.2.mem_of_tendsto lim (.of_forall hConeIdentity_4)
  have low : radius ξ ^ 2 ≤ conePairing (O.embed Q) ξ := by
    have lim' : Tendsto (fun N => O.embed (grpOver (fun i => submoduleEqv c x (evenForm (basisVec 0)) (evenForm (basisVec (i + 1)))) N))
        atTop (𝓝 (O.embed Q)) := tendsto_iff_dist_tendsto_zero.2
      ((tendsto_iff_dist_tendsto_zero.1 lim).congr fun N => (distIdentity_9 h hG O.T (hConeIdentity_4 N) realInProof_82).1.symm)
    refine ge_of_tendsto' ((continuousGtMatrix.tendsto (O.embed Q, ξ)).comp
      (lim'.prodMk_nhds tendsto_const_nhds)) fun N => ?_
    rw [Function.comp_apply, LiftingModel.embed, grpOverIdentity_4 h hG O.T mem]
    refine le_trans ?_ ((grpOverMembership _ N).1 ξ)
    rw [le_div_iff₀' (by positivity)]
    simpa using Finset.card_nsmul_le_sum (Finset.range (N + 1)) _ _ fun i _ =>
      hTendstoEqDist.trans_le (finitePlaceLeInfinitePlace h hG hx i.succ_ne_zero le)
  have hMulLeQ : radius (O.embed Q) = radius Q := (L2Filtration.matrixIdentity_18 _ _ _ Q 0).2
  have matrixGeneralLinearGroup_3 : O.embed Q = ξ := xEqY ((sq_le_sq₀ (valueNonneg _) (valueNonneg _)).1
    (by rw [hMulLeQ]; exact (le_add_of_nonneg_right (sq_nonneg _)).trans up)) low
  have hMatrixEqBy_8 : IsAsymptotic (truncEntropySum W (j + 1) (evenForm (basisVec 0))) Q (liftDigitFiltration D η l j c ((fun _ => c) ⊓ β) (evenForm (basisVec 0))) := by
    rw [← hMulLeQ, matrixGeneralLinearGroup_3, add_le_iff_nonpos_right] at up
    exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm up (sq_nonneg _))
  have finrankEqProd : ∀ L, IsUniformLocal L →
      IsAsymptotic (truncEntropySum W (j + 1) L) (shiftProj W c x L) (liftDigitFiltration D η l j c ((fun _ => c) ⊓ β) L) := by
    intro L hL
    obtain ⟨g, rfl⟩ := algebraicNumbersEqConj h0 hL
    rw [← eqvMatrix _ g _ h0, ← hm g _ h0, liftDigitFiltration, ← (spanRange_5 (exactsConst hδ)).eqv g _ h0, IsAsymptotic,
      smulCommRootEq]
    exact hMatrixEqBy_8
  have hPowLeG := O.liftInProof_2 h hG
  refine ⟨hδ, ⟨hm, fun L hL => ?_⟩, liftLeCard hx.isCenteredEquivariant.eqv c, fun L hL => ?_, matrixGeneralLinearGroup_3, finrankEqProd⟩
  · simpa using ((finrankEqProd L hL).zMod_3 hL hp (exactsConst hδ)).1 0
  · obtain ⟨g, rfl⟩ := algebraicNumbersEqConj h0 hL
    rw [← hm g _ h0, ← hPowLeG.isCenteredEquivariant.eqv g _ h0, matrixIdentity_11]
    refine (distIdentity_9 h hG O.T realInProof_82 (subset_closure ⟨_, hPowLeG.finsuppSingle_2 h hG 1 0⟩)).2.2.symm.trans ?_
    rw [← LiftingModel.embed, matrixGeneralLinearGroup_3, matrixIdentity]
    exact (matrixIdentity_121 (O.G' (basisVec 0)) _ c).trans (by rw [supportIdentity, powEqMul_14 h hG, add_zero])
end ArithmeticProofFramework.ZerosVariant.ArithmeticProofFramework.ResidueGeometry.IsDenseEqvTheory_2
