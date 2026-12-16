module
public import P.GaussianGeometryMethod.UltralimitSequences.EventuallyLeConstBound
public import P.GaussianGeometryMethod.UltralimitSequences.Split

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits.AsymptoticsUpdateTheory

open ConeActMulActionDepthData

variable {R : UltrafilterFilterAtTopUniformOnData} {a b c : ℕ → ℕ} (W : DistGtValuationSubringFilterDepth R a b c)
variable {σ : Type} [Fintype σ] [DecidableEq σ] {Z F : σ → submoduleProjectiveVarieties} {z f : σ → ℕ → ℝ} {α γ : σ}

omit [DecidableEq σ] in
theorem sqEqSqDistNonnegEq (hZImpl : FamImpl R Z) (hF : FamImpl R F) (w : σ × Fin R.n → ℝ≥0) : idealEqLog (W.K F w) = idealEqLog (W.K Z w) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, MetricSpaceZeroMulActionCombClass.powEqFinrank, MetricSpaceZeroMulActionCombClass.powEqFinrank, W.toConeActMulActionDepthData.matrixEqMin hF,
    W.toConeActMulActionDepthData.matrixEqMin hZImpl]

omit [DecidableEq σ] in
theorem distBound_245 (hn : 0 < R.n) (hF : ∀ δ, R.MeasureUniformOnCondition (F δ) (f δ)) (hi : R.MeasureUniformOnCondition_2 F) {t : σ → ℝ}
    (ht : ∀ δ, 0 ≤ t δ ∧ t δ ≤ R.logHeightLeFinrank_2 (f δ)) (hu : R.subfieldInProof_2 F t) (w : σ × Fin R.n → ℝ≥0) (x : W.X) :
    ∑ δ, t δ * eNNRealLeMetric R.n W.κ (fun j => w (δ, j)) - (∑ δ, t δ) * √W.toConeActMulActionDepthData.z2Impl * dist x (W.K F w) ≤ W.D x := by
  have hfam : FamImpl R F := ⟨fun δ => ⟨_, hF δ⟩, hi⟩
  have term : ∀ δ, t δ * eNNRealLeMetric R.n W.κ (fun j => w (δ, j)) -
      t δ * (√W.toConeActMulActionDepthData.z2Impl * dist x (W.K F w)) ≤ t δ * matrixInProof x (W.toConeActMulActionDepthData.ζ 1 (F δ)) := by
    intro δ
    have hm := W.toConeActMulActionDepthData.matrixIdentity_218 hfam w δ
    have hl := MetricSpaceZeroMulActionCombClass.matrixLeDist_5 (W.toConeActMulActionDepthData.ζ 1 (F δ)) (W.K F w) x
    rw [W.toConeActMulActionDepthData.mulIdentity_122 (hF δ) 1, NNReal.coe_one, one_mul, MetricSpaceZeroMulActionCombClass.matrixIdentity _ (W.K F w), hm,
      MetricSpaceZeroMulActionCombClass.matrixIdentity, dist_comm] at hl
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (by linarith) (ht δ).1
  have hsum := Finset.sum_le_sum fun δ (_ : δ ∈ Finset.univ) => term δ
  rw [Finset.sum_sub_distrib] at hsum
  have e : (∑ δ, t δ) * √W.toConeActMulActionDepthData.z2Impl * dist x (W.K F w) =
      ∑ δ, t δ * (√W.toConeActMulActionDepthData.z2Impl * dist x (W.K F w)) := by
    rw [mul_assoc, Finset.sum_mul]
  linarith [W.matrixBound_68 hn hF ht hu x]

theorem signType_2 {𝔭 : valuationSubringInProof} (h : 𝔭.SubringLamCondition R) (hd : 0 < 𝔭.depth R) (hZImpl : R.LocMeasureCondition_2 Z z) (hNeInProof : α ≠ γ)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) {w : σ × Fin R.n → ℝ≥0}
    (hw : SubMembershipCondition (fun j => w (α, j)) fun j => w (γ, j)) (hL : ∃ lowOnePoint, R.MeasureUniformOnCondition (𝔭.natDegreeIdentity (Z α) (Z γ)) lowOnePoint)
    {s : W.X} (hs : W.K (Function.update Z α (𝔭.natDegreeIdentity (Z α) (Z γ))) w = s) (hn : idealEqLog s = idealEqLog (W.K Z w))
    {C : ℝ} (hC : 0 ≤ C) (low : ∀ x, W.D (W.K Z w) + 𝔭.depth R *
      (eNNRealLeMetric R.n W.κ (fun j => w (α, j)) - eNNRealLeMetric R.n W.κ fun j => w (γ, j)) - C * dist x s ≤ W.D x) :
    W.ν 𝔭 s = W.ν 𝔭 (W.K Z w) := by
  set N := idealEqLog (W.K Z w) with hN
  have inlInr : 0 ≤ N := dist_nonneg
  have hNormEqLtOfLeOfLt_4 : dist (W.ν 𝔭 (W.K Z w)) (W.ν 𝔭 0) = N := W.hDistIdentity_3 𝔭 _ h
  have key : ∀ η > 0, 𝔭.depth R * N ^ 2 ≤ 𝔭.depth R * W.limUnderAtTop 𝔭 s (W.ν 𝔭 (W.K Z w)) + η := by
    intro η hη
    have hpos : 0 < 1 + C + 𝔭.depth R * N := by positivity
    set ε := η / (1 + C + 𝔭.depth R * N) with hε
    have hε0 : 0 < ε := div_pos hη hpos
    obtain ⟨x, hx, hstepImpl⟩ := W.distGt Z z α γ w 𝔭 hNeInProof hZImpl hz h hw hL ε hε0
    rw [hs] at hx
    have hlip := W.subLeDist_3 𝔭 x s (W.ν 𝔭 (W.K Z w)) (W.ν 𝔭 0) h
    rw [W.valueEqZero_54 𝔭 x h, W.valueEqZero_54 𝔭 s h, hNormEqLtOfLeOfLt_4] at hlip
    have hlo := low x
    have c1 : C * dist x s ≤ C * ε := mul_le_mul_of_nonneg_left hx hC
    have c2 : 𝔭.depth R * (dist x s * N) ≤ 𝔭.depth R * (ε * N) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hx inlInr) hd.le
    have c3Impl : 𝔭.depth R * (W.limUnderAtTop 𝔭 x (W.ν 𝔭 (W.K Z w)) - W.limUnderAtTop 𝔭 s (W.ν 𝔭 (W.K Z w))) ≤
        𝔭.depth R * (dist x s * N) := mul_le_mul_of_nonneg_left (by linarith) hd.le
    have he : ε * (1 + C + 𝔭.depth R * N) = η := div_mul_cancel₀ _ hpos.ne'
    nlinarith
  have hb : N ^ 2 ≤ W.limUnderAtTop 𝔭 s (W.ν 𝔭 (W.K Z w)) :=
    le_of_mul_le_mul_left (le_of_forall_pos_le_add key) hd
  have hsq := W.hDistBound_4 𝔭 s (W.ν 𝔭 (W.K Z w)) h
  rw [hNormEqLtOfLeOfLt_4, hn] at hsq
  exact (dist_le_zero.mp (by nlinarith [dist_nonneg (x := W.ν 𝔭 (W.K Z w)) (y := W.ν 𝔭 s)])).symm

theorem updateIdentity_9 (hn : 0 < R.n) {𝔭 : valuationSubringInProof} (h : 𝔭.SubringLamCondition R) (hd : 0 < 𝔭.depth R) (hZImpl : R.LocMeasureCondition_2 Z z)
    (hNeInProof : α ≠ γ) (hz : ∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i)
    (heightLeFinrank : R.logHeightLeFinrank_2 (z α) = R.logHeightLeFinrank_2 (z γ)) (hdt : 𝔭.depth R ≤ R.logHeightLeFinrank_2 (z γ)) {w : σ × Fin R.n → ℝ≥0}
    (hw : SubMembershipCondition (fun j => w (α, j)) fun j => w (γ, j)) {lowOnePoint : ℕ → ℝ} (hL : R.MeasureUniformOnCondition (𝔭.natDegreeIdentity (Z α) (Z γ)) lowOnePoint)
    (hIntermediateFieldMembership : R.logHeightLeFinrank_2 lowOnePoint = R.logHeightLeFinrank_2 (z γ) + 𝔭.depth R) {Y : submoduleProjectiveVarieties} {y : ℕ → ℝ} (hY : R.MeasureUniformOnCondition Y y) (hy : R.logHeightLeFinrank_2 y = R.logHeightLeFinrank_2 (z γ))
    (hF : F = Function.update (Function.update Z γ Y) α (𝔭.natDegreeIdentity (Z α) (Z γ))) (hi : R.MeasureUniformOnCondition_2 F)
    (hu : R.subfieldInProof_2 F (Function.update (Function.update (fun δ => R.logHeightLeFinrank_2 (z δ)) γ (R.logHeightLeFinrank_2 (z γ) - 𝔭.depth R)) α
      (R.logHeightLeFinrank_2 (z γ) + 𝔭.depth R)))
    (hK : W.K (Function.update Z α (𝔭.natDegreeIdentity (Z α) (Z γ))) w = W.K F w) :
    W.ν 𝔭 (W.K (Function.update Z α (𝔭.natDegreeIdentity (Z α) (Z γ))) w) = W.ν 𝔭 (W.K Z w) := by
  set d := 𝔭.depth R
  set f := Function.update (Function.update z γ y) α lowOnePoint with hf
  set t := Function.update (Function.update (fun δ => R.logHeightLeFinrank_2 (z δ)) γ (R.logHeightLeFinrank_2 (z γ) - d)) α (R.logHeightLeFinrank_2 (z γ) + d)
    with htd
  have hFs : ∀ δ, R.MeasureUniformOnCondition (F δ) (f δ) := by
    intro δ
    rw [hF, hf]
    by_cases ha : δ = α
    · subst ha
      simpa only [Function.update_self] using hL
    by_cases hg : δ = γ
    · subst hg
      simpa only [Function.update_of_ne ha, Function.update_self] using hY
    simpa only [Function.update_of_ne ha, Function.update_of_ne hg] using hZImpl.addGtLog δ
  have ht : ∀ δ, 0 ≤ t δ ∧ t δ ≤ R.logHeightLeFinrank_2 (f δ) := by
    intro δ
    have h0 := (hZImpl.2.1 γ).valueNonneg_55.1
    by_cases ha : δ = α
    · subst ha
      simp only [htd, hf, Function.update_self, hIntermediateFieldMembership]
      constructor <;> linarith
    by_cases hg : δ = γ
    · subst hg
      simp only [htd, hf, Function.update_of_ne ha, Function.update_self, hy]
      constructor <;> linarith
    simp only [htd, hf, Function.update_of_ne ha, Function.update_of_ne hg]
    exact ⟨(hZImpl.2.1 δ).valueNonneg_55.1, le_rfl⟩
  have hfam : FamImpl R F := ⟨fun δ => ⟨_, hFs δ⟩, hi⟩
  refine signType_2 W h hd hZImpl hNeInProof hz hw ⟨lowOnePoint, hL⟩ rfl ?_ (C := (∑ δ, t δ) * √W.toConeActMulActionDepthData.z2Impl)
    (mul_nonneg (Finset.sum_nonneg fun δ _ => (ht δ).1) (Real.sqrt_nonneg _)) fun x => ?_
  · rw [hK]
    exact sqEqSqDistNonnegEq W (FamImpl.famInProof_2 hZImpl) hfam w
  · have valuationAlgebraMap_5 := distBound_245 W hn hFs hi ht hu w x
    have hsum := updateEqSum hNeInProof (fun δ => R.logHeightLeFinrank_2 (z δ))
      (fun δ => eNNRealLeMetric R.n W.κ (fun j => w (δ, j))) d heightLeFinrank
    rw [← htd] at hsum
    have hMulEqLeTrans_2 := W.sumIdentity_75 hn hZImpl w
    rw [hK]
    linarith

end ArithmeticProofFramework.Ultralimits.AsymptoticsUpdateTheory
