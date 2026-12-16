module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
import P.EntropyEstimates.ScaleWindowEstimates.CoeffConditionFam
import P.EntropyEstimates.ScaleWindowEstimates.LogBound
import P.BoxTileEstimates.ShearedBoxEstimates.PowLeLog
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
import P.Framework.SubmoduleSystems.L2Filtrations.CompStep
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.DivLtDivOfPosRightRLeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

private theorem stepIdentityStepBoundGe {w : ZeroFreeHalfPlane.PairMemDomUpperData} {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : StepCondition u (R / t)) : (t • u).truncate (R : ℝ≥0) = t • u := by
  have ht0Impl : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply L2Filtration.ext
  funext a
  rw [L2Filtration.stepIdentity, L2Filtration.stepBoundInProof (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ ht0Impl, neg_mul, div_mul_cancel₀ _ ht0Impl.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) ht0Impl

private theorem distBound_97 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {x u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : StepCondition u (R / t)) (hud : dist u x ≤ o) :
    dist (BinaryForms.roundedTruncation R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : totalRank (w.A.M.Sub Unit) = 1 := subEqOne w.A
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [ArithmeticProofFramework.RadialMetricAction.distIdentity, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have eRImpl : dist ((t • x).truncate (R : ℝ≥0)) (BinaryForms.roundedTruncation R (t • x)) ≤ 1 := by
    have h1 := L2Filtration.distLeMul (δ := 1) (θ := 0) one_pos ((t • x).truncate (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • x).truncate (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (L2Filtration.lipschitzWithGtLam (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [stepIdentityStepBoundGe ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h3 := dist_triangle4 (BinaryForms.roundedTruncation R (t • x)) ((t • x).truncate (R : ℝ≥0)) (t • u) (t • x)
  linarith [dist_comm (BinaryForms.roundedTruncation R (t • x)) ((t • x).truncate (R : ℝ≥0)), dist_comm (t • u) (t • x)]

private theorem injectiveInProof_149 {κ m N : ℕ} [NeZero N] (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) :
    Function.Injective (matrixInProof_47 𝓔 N) := by
  intro x y hxy
  have h : ∀ α, (N : ℤ) * x.1.1 α + ((x.2 α).val : ℤ) = (N : ℤ) * y.1.1 α + ((y.2 α).val : ℤ) :=
    fun α => congrFun hxy α
  have hξ : ∀ α, x.2 α = y.2 α := by
    intro α
    have h' := congrArg (fun z : ℤ => (z : ZMod N)) (h α)
    simpa using h'
  have he : ∀ α, x.1.1 α = y.1.1 α := by
    intro α
    have h' := h α
    rw [hξ α] at h'
    have hN : (N : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
    exact mul_left_cancel₀ hN (by linarith)
  exact Prod.ext (Subtype.ext (funext he)) (funext hξ)

private theorem matrixMemMap {κ m N : ℕ} [NeZero N] {E : Finset (Fin κ → Fin (m + 1) → ℤ)} {b : ℝ}
    (hbdImpl : ∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ b) (x : CoeffEvalCondition (matrixInProof_253 E) N) (α : matrixInProof_2 κ m) :
    |((matrixInProof_47 (matrixInProof_253 E) N x α : ℤ) : ℝ)| ≤ N * (b + 1) := by
  have hz : |((x.1.1 α : ℤ) : ℝ)| ≤ b := by
    have hx := x.1.2
    simp only [matrixInProof_253, Finset.mem_map] at hx
    obtain ⟨a, ha, hxa⟩ := hx
    rw [← hxa]
    exact hbdImpl a ha α.1 α.2
  have hv0Impl : (0 : ℝ) ≤ ((x.2 α).val : ℝ) := Nat.cast_nonneg _
  have hvImpl : ((x.2 α).val : ℝ) ≤ N := by exact_mod_cast (ZMod.val_lt (x.2 α)).le
  have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  unfold matrixInProof_47
  push_cast
  calc |(N : ℝ) * ((x.1.1 α : ℤ) : ℝ) + ((x.2 α).val : ℝ)|
      ≤ |(N : ℝ) * ((x.1.1 α : ℤ) : ℝ)| + |((x.2 α).val : ℝ)| := abs_add_le _ _
    _ = N * |((x.1.1 α : ℤ) : ℝ)| + (x.2 α).val := by rw [abs_mul, abs_of_nonneg inlInr, abs_of_nonneg hv0Impl]
    _ ≤ N * b + N := add_le_add (mul_le_mul_of_nonneg_left hz inlInr) hvImpl
    _ = N * (b + 1) := by ring

private theorem sqrtBound_4 {Θ m c ϖ R : ℝ} (hΘ : 100 ≤ Θ) (hm0 : 0 ≤ m) (hMBound_6 : m ≤ Θ) (hc : c ≤ 4)
    (hϖ : 0 < ϖ) (hR : ϖ * Θ ^ 10 ≤ R) :
    c * (m * (20 * (2 * Θ ^ 2) * (1 + Real.log ((2 * Θ ^ 2) / (1 / (32 * Θ ^ 2)))))) ≤ R / ϖ := by
  have hFrameIdentity_4 : (0 : ℝ) < Θ := by linarith
  have hsdImpl : (2 * Θ ^ 2) / (1 / (32 * Θ ^ 2)) = 64 * Θ ^ 4 := by field_simp; ring
  rw [hsdImpl]
  have hMDivisibility : (1 : ℝ) ≤ 64 * Θ ^ 4 := by
    have : (1 : ℝ) ≤ Θ ^ 4 := one_le_pow₀ (by linarith)
    linarith
  have differentiableOnEqExp : 1 + Real.log (64 * Θ ^ 4) ≤ 64 * Θ ^ 4 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 64 * Θ ^ 4 by positivity)
    linarith
  have hA0Impl : 0 ≤ 1 + Real.log (64 * Θ ^ 4) := by
    have := Real.log_nonneg hMDivisibility
    linarith
  have k1Impl : 20 * (2 * Θ ^ 2) * (1 + Real.log (64 * Θ ^ 4)) ≤ 20 * (2 * Θ ^ 2) * (64 * Θ ^ 4) :=
    mul_le_mul_of_nonneg_left differentiableOnEqExp (by positivity)
  have k2Impl : m * (20 * (2 * Θ ^ 2) * (1 + Real.log (64 * Θ ^ 4))) ≤ Θ * (20 * (2 * Θ ^ 2) * (64 * Θ ^ 4)) :=
    mul_le_mul hMBound_6 k1Impl (by positivity) (by positivity)
  have k3 : c * (m * (20 * (2 * Θ ^ 2) * (1 + Real.log (64 * Θ ^ 4)))) ≤
      4 * (Θ * (20 * (2 * Θ ^ 2) * (64 * Θ ^ 4))) :=
    mul_le_mul hc k2Impl (by positivity) (by norm_num)
  have k4 : 4 * (Θ * (20 * (2 * Θ ^ 2) * (64 * Θ ^ 4))) = 10240 * Θ ^ 7 := by ring
  have h3 : (10240 : ℝ) ≤ Θ ^ 3 := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ 100 by norm_num) hΘ 3
    norm_num at h
    linarith
  have k5 : 10240 * Θ ^ 7 ≤ Θ ^ 10 := by
    have h7 : (0 : ℝ) ≤ Θ ^ 7 := by positivity
    calc 10240 * Θ ^ 7 ≤ Θ ^ 3 * Θ ^ 7 := mul_le_mul_of_nonneg_right h3 h7
      _ = Θ ^ 10 := by ring
  have k6 : Θ ^ 10 ≤ R / ϖ := by
    rw [le_div_iff₀ hϖ, mul_comm]
    exact hR
  linarith

private theorem uniformBoundsLeCard {Θ m ϖ n d : ℝ} (hΘ : 100 ≤ Θ) (hm : 1 ≤ m) (hϖ : 40 * Θ ^ 2 ≤ ϖ)
    (hn : n ≤ 2 * Θ ^ 2) (hd0Impl : 0 ≤ d) (hd : d ≤ ϖ * m / (4 * Θ ^ 2) + 1) : n * d ≤ ϖ * m := by
  have hFrameIdentity_4 : (0 : ℝ) < Θ := by linarith
  have s1 : n * d ≤ 2 * Θ ^ 2 * (ϖ * m / (4 * Θ ^ 2) + 1) := mul_le_mul hn hd hd0Impl (by positivity)
  have s2 : 2 * Θ ^ 2 * (ϖ * m / (4 * Θ ^ 2) + 1) = ϖ * m / 2 + 2 * Θ ^ 2 := by field_simp; ring
  have s3Impl : 2 * Θ ^ 2 ≤ ϖ * m / 2 := by
    have : ϖ ≤ ϖ * m := le_mul_of_one_le_right (by nlinarith [sq_nonneg Θ]) hm
    nlinarith [sq_nonneg Θ]
  linarith

set_option maxHeartbeats 800000 in
theorem existsNeZeroExp : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ E : Finset (Fin κ → Fin (m + 1) → ℤ),
    (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ Real.exp (Θ ^ 2)) →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ X : MixedSampleSpace → CoeffEvalCondition (matrixInProof_253 E) N, IsUniformLocal X → ∀ B : FamElimInrDepNilData, B.Is X → ∀ i : Fin 3,
      (ϖ : ℝ) * conePairing ((FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (famInProof (w := w) m (artinLSeriesFilter_2 i) (matrixInProof_47 (matrixInProof_253 E) N))).Y X)
          (FamElimInrDepNilData.existsCharZeroIsAlgClosed w.A.toGaussianGeometry B) - ϖ * (m + ResidueFamilyEstimates.oneInProof sc 5 / 3) ≤
        conePairing (BinaryForms.roundedTruncation R (ϖ • (FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (famInProof (w := w) m (artinLSeriesFilter_2 i)
          (matrixInProof_47 (matrixInProof_253 E) N))).Y X)) (FamElimInrDepNilData.existsCharZeroIsAlgClosed w.A.toGaussianGeometry B) := by
  refine ⟨10, 3, ?_⟩
  intro w sc g hMaxEqBy_2 ε Θ r κ m N _ ϖ i₀ kl hMap hS E hE R hR₁ _ X hX B hB i
  set v : SpecAlgebraicClosureCarrier := artinLSeriesFilter_2 i with hvImpl
  set Y : w.A.M.F := (FamImpl.smul (padicIntDistinct v) (famInProof (w := w) m v (matrixInProof_47 (matrixInProof_253 E) N))).Y X with hAlgebraMapEqAeval
  set powBoundInProof_14 : w.A.M.F := FamElimInrDepNilData.existsCharZeroIsAlgClosed w.A.toGaussianGeometry B with hnB
  have hΘ : (100 : ℝ) ≤ Θ := hS.leTransLe
  have hFrameIdentity_4 : (0 : ℝ) < Θ := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hS.hOneLeM
  have hMBound_6 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.hMLeR) hS.r_le
  have hLe_51 : (κ : ℝ) ≤ Θ := hS.realInProof_6
  have hValueNonneg_22 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hLogBound_38 : Real.log N ≤ Θ := hS.hLogBound_19
  set qInProof : ℝ := N * (Real.exp (Θ ^ 2) + 1) with expInProof_169
  have hExpEqOneLeExp : (1 : ℝ) ≤ Real.exp (Θ ^ 2) := Real.one_le_exp (by positivity)
  have h1 : 1 ≤ qInProof := by rw [expInProof_169]; nlinarith
  have matrixInProof_955 : ∀ x α, |(matrixInProof_47 (matrixInProof_253 E) N x α : ℝ)| ≤ qInProof := fun x α => matrixMemMap hE x α
  have hinj : Function.Injective (matrixInProof_47 (matrixInProof_253 E) N) := injectiveInProof_149 _
  have realInProof_36 : Real.log (3 * qInProof) ≤ Θ ^ 2 + Θ + 3 := by
    have hpos : (0 : ℝ) < Real.exp (Θ ^ 2) + 1 := by positivity
    rw [expInProof_169, ← mul_assoc, Real.log_mul (by positivity) hpos.ne',
      Real.log_mul (by norm_num) (by linarith)]
    have e3Impl : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have eeImpl : Real.exp (Θ ^ 2) + 1 ≤ Real.exp (Θ ^ 2 + 1) := by
      rw [Real.exp_add]
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith
    have e4 : Real.log (Real.exp (Θ ^ 2) + 1) ≤ Θ ^ 2 + 1 := by
      calc Real.log (Real.exp (Θ ^ 2) + 1) ≤ Real.log (Real.exp (Θ ^ 2 + 1)) := Real.log_le_log hpos eeImpl
        _ = Θ ^ 2 + 1 := Real.log_exp _
    linarith
  set σ : ℝ := 2 * Θ ^ 2 with hRoots_5
  have hσ : 1 ≤ σ := by nlinarith
  have hPowIdentity_13 : (κ : ℝ) * (m + 1) * Real.log (3 * qInProof) ≤ σ ^ 2 := by
    have hAlgebraMapNeZero : 0 ≤ Real.log (3 * qInProof) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hLe_51 (by linarith) (by positivity) (by positivity)
    have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * qInProof) ≤ Θ * (Θ + 1) * (Θ ^ 2 + Θ + 3) :=
      mul_le_mul e1 realInProof_36 hAlgebraMapNeZero (by positivity)
    have f1 : Θ * (Θ + 1) ≤ 2 * Θ ^ 2 := by nlinarith
    have f2 : Θ ^ 2 + Θ + 3 ≤ 2 * Θ ^ 2 := by nlinarith
    have e3Impl : Θ * (Θ + 1) * (Θ ^ 2 + Θ + 3) ≤ (2 * Θ ^ 2) * (2 * Θ ^ 2) :=
      mul_le_mul f1 f2 (by positivity) (by positivity)
    have e4 : (2 * Θ ^ 2) * (2 * Θ ^ 2) = σ ^ 2 := by rw [hRoots_5]; ring
    linarith
  have hHLeAdd : H X ≤ σ ^ 2 := (ArtinLSeries.Filter.FloorNonnegCardIccTheory.logBound_91 hinj h1 matrixInProof_955 X hX).trans hPowIdentity_13
  have sqrtLog_7 : radius powBoundInProof_14 = radius (entropyFiltration w.A.toGaussianGeometry X) := by
    have hB' : Setoid.ker X = B.existsArithmeticAbelianHeights := hB
    rw [hnB, ArtinLSeries.BoxTileEstimates.DistCommMeasureTheoryTheory.topIdentity_32]
    simp only [FamElimInrDepNilData.top, entropyFiltration, hB']
  have hn0Impl : 0 ≤ radius powBoundInProof_14 := valueNonneg _
  have hn : radius powBoundInProof_14 ≤ σ := by
    have hsq : radius powBoundInProof_14 ^ 2 ≤ σ ^ 2 := by rw [sqrtLog_7, radius_sq_entropyFiltration_eq_entropy hX.1]; exact hHLeAdd
    nlinarith
  have coefficientNormMvPolynomial : Θ ^ 3 ≤ sc.T := hS.hPowBound_7
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by linarith)) coefficientNormMvPolynomial
  have logInProof_149 : sc.T ^ 3 ≤ g.β := hMaxEqBy_2.logBound.2.2.2.1
  have hTT : sc.T ≤ sc.T ^ 3 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have hexpImpl : (1 : ℝ) ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.hValuePos_2.le; positivity)
  have hScEqBy_2 : 2 / 5 * g.β ≤ (ϖ : ℝ) := by
    rw [hS.hExpIdentity]
    have := g.hValuePos
    nlinarith
  have hPowEqLeTrans : 100 * Θ ^ 2 ≤ Θ ^ 3 := by
    have : (0 : ℝ) ≤ Θ ^ 2 := by positivity
    calc 100 * Θ ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right hΘ this
      _ = Θ ^ 3 := by ring
  have hMulIdentity_462 : 20 * σ ≤ (ϖ : ℝ) := by rw [hRoots_5]; linarith
  have hNNRealIdentity_2 : (0 : ℝ) < ϖ := by nlinarith
  have hValueNeZero_16 : 0 < ϖ := by exact_mod_cast hNNRealIdentity_2
  set δ : ℝ := 1 / (32 * Θ ^ 2) with hAddIdentity_8
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 := by
    rw [hAddIdentity_8, div_le_one (by positivity)]; nlinarith
  have algebraMapInProof_149 : ((padicIntDistinct v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [padicIntDistinct]
  have hMemIcc : (0 : ℝ) ≤ ((padicIntDistinct v : ℝ≥0) : ℝ) := (padicIntDistinct v).2
  have hinImpl := ArtinLSeries.BelowInProof.coeffConditionFam_2 (w := w) hinj h1 matrixInProof_955 v (padicIntDistinct v) hσ hPowIdentity_13 hδ hδ₁ X hX
  obtain ⟨u, hu, hud⟩ := hinImpl
  have hrange : ((padicIntDistinct v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ (R : ℝ) / ϖ :=
    sqrtBound_4 hΘ (by positivity) hMBound_6 algebraMapInProof_149 hNNRealIdentity_2 (by exact_mod_cast hR₁)
  have hu' : StepCondition u ((R : ℝ) / ϖ) := StepCondition.mono hu hrange
  have hdist := distBound_97 hValueNeZero_16 hu' hud
  have hPowEqBy_477 : ((padicIntDistinct v : ℝ≥0) : ℝ) * (m * δ) ≤ m / (8 * Θ ^ 2) := by
    have : (m : ℝ) * δ = m / (32 * Θ ^ 2) := by rw [hAddIdentity_8]; ring
    rw [this]
    have e : (m : ℝ) / (8 * Θ ^ 2) = 4 * (m / (32 * Θ ^ 2)) := by field_simp; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right algebraMapInProof_149 (by positivity)
  have hD : dist (BinaryForms.roundedTruncation R (ϖ • Y)) (ϖ • Y) ≤ ϖ * m / (4 * Θ ^ 2) + 1 := by
    have : 2 * ((ϖ : ℝ) * (((padicIntDistinct v : ℝ≥0) : ℝ) * (m * δ))) ≤ 2 * (ϖ * (m / (8 * Θ ^ 2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPowEqBy_477 hNNRealIdentity_2.le) (by norm_num)
    have e : 2 * ((ϖ : ℝ) * (m / (8 * Θ ^ 2))) = ϖ * m / (4 * Θ ^ 2) := by field_simp; ring
    linarith
  have hD0 : 0 ≤ dist (BinaryForms.roundedTruncation R (ϖ • Y)) (ϖ • Y) := dist_nonneg
  have hLogNonneg_2 : radius powBoundInProof_14 * dist (ϖ • Y) (BinaryForms.roundedTruncation R (ϖ • Y)) ≤ ϖ * m := by
    rw [dist_comm]
    exact uniformBoundsLeCard hΘ hm1 (by rw [hRoots_5] at hMulIdentity_462; linarith) hn hD0 hD
  have key := matrixLeDist powBoundInProof_14 (ϖ • Y) (BinaryForms.roundedTruncation R (ϖ • Y))
  rw [matrixIdentity_2, matrixIdentity powBoundInProof_14 Y, matrixIdentity powBoundInProof_14] at key
  have hErrBound : 0 ≤ ResidueFamilyEstimates.oneInProof sc 5 := by unfold ResidueFamilyEstimates.oneInProof; positivity
  nlinarith

end ArtinLSeries.Filter.DivLtDivOfPosRightRLeTheory
