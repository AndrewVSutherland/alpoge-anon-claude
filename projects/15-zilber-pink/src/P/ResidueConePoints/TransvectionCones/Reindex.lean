module

public import P.ResidueConePoints.ProfileSpans.SqrtBound
public import P.ResidueConePoints.ProfileSpans.ValuePos
public import P.ResidueConePoints.TransvectionCones.AppIncGt
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData
public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem Cone.coneIdentity_12 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W}
    (S : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D) {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) {a : κ → ℕ → ℝ → ℝ≥0} (ha : ∀ k, MeasurableCondition n (a k)) {F : MixedSampleSpace → κ → ZMod (p ^ n)} (hF : IsUniformLocal F) :
    Cone.lNeCard S n (fun i => a (e i)) (fun ω i => F ω (e i)) = Cone.lNeCard S n a F := by
  have hU := (iffCardSubmoduleIndep (E := fun k ω => F ω k)).1 hF
  obtain ⟨𝒦, spanInProof_19, hmem, -⟩ := matrixConditionMembership hU.2 (x := fun k => spanRange S n (a k) fun ω => F ω k) fun k =>
    ⟨(Cone.spanRange_4 S (ha k)).isCentered _ (hU.1 k), (Cone.spanRange_4 S (ha k)).eqv.aevalEqU (hU.1 k)⟩
  have h := spanInProof_19.spanIdentity_7 e.toEmbedding (t := Finset.univ) (u := fun k => spanRange S n (a k) fun ω => F ω k)
    fun i _ => hmem _
  rw [Finset.map_univ_equiv] at h
  exact h.symm

theorem PairMemDomUpperData.coneIdentity_12 (w : PairMemDomUpperData) (P : Nat.Primes) (n : ℕ) {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {a : κ → ℕ → ℝ → ℝ≥0} (ha : ∀ k, MeasurableCondition n (a k))
    {E : κ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hE : IsUniformLocal fun ω k => E k ω) :
    w.lNeCard P n (fun i => a (e i)) (fun i => E (e i)) = w.lNeCard P n a E := by
  by_cases hP : 7 ≤ (P : ℕ)
  · unfold PairMemDomUpperData.lNeCard PairMemDomUpperData.coneImpl
    simp only [dif_pos hP]
    rw [← spanIdentity_10, ← spanIdentity_10]
    congr 1
    exact Cone.coneIdentity_12 (w.sys P hP) e ha hE
  · unfold PairMemDomUpperData.lNeCard PairMemDomUpperData.coneImpl
    simp only [dif_neg hP]
    rw [LevelLift.spanEqZero_4 (fun _ _ => rfl), LevelLift.spanEqZero_4 (fun _ _ => rfl)]

theorem PairMemDomUpperData.SubmoduleZModCondition.reindexImpl {w : PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {a : κ → ℕ → ℝ → ℝ≥0} {V : κ → MixedSampleSpace → ℤ} {x : w.A.M.F}
    (ha : ∀ k, MeasurableCondition sc.n (a k)) (h : w.SubmoduleZModCondition sc a V x) :
    w.SubmoduleZModCondition sc (fun i => a (e i)) (fun i => V (e i)) x := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, h1, ?_⟩
  unfold TotalDegreeRegularCondition.EvalGtNcardCondition at h2 ⊢
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => sc.ω.nonneg P) h2
  intro P hP
  simp only [Finset.mem_filter] at hP ⊢
  refine ⟨hP.1, fun hQ => hP.2 ?_⟩
  intro E hE hErrBound
  have hEImpl : IsUniformLocal fun ω k => E (e.symm k) ω := by
    have := ExportDependsOnTheory.submoduleIndep hE (Equiv.arrowCongr e (Equiv.refl _))
    convert this using 1
    funext ω k
    rfl
  have hErrLePow : ∀ k, eventProbability (fun ω => E (e.symm k) ω ≠ submoduleInProof_2 _ (V k) ω) ≤ sc.τ := by
    intro k
    simpa [Equiv.apply_symm_apply] using hErrBound (e.symm k)
  have key := hQ (fun k => E (e.symm k)) hEImpl hErrLePow
  have hreImpl := w.coneIdentity_12 P sc.n e ha (E := fun k => E (e.symm k)) hEImpl
  simp only [Equiv.symm_apply_apply] at hreImpl
  unfold PairMemDomUpperData.lNeCard at hreImpl
  rw [hreImpl]
  exact key

end ZeroFreeHalfPlane
