import P.ShafarevichVarieties.HolomorphicMaps.ContinuousIffContinuousAtSubmonoid
import P.ShafarevichVarieties.HolomorphicMaps.CenterInvariant
set_option autoImplicit false

noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder
namespace ProjectiveVarieties.Hodge
namespace hMap_48
variable {n : ℕ}

theorem pullPosSemidef (A : E n →L[ℝ] E n) {g : FlipCondition n} (h : g.PosSemidef) : (pull A g).PosSemidef := by
  have e : (arithmeticEqMvPolynomial A)ᵀ = ((arithmeticEqMvPolynomial A).map (starRingEnd ℂ))ᴴ := by
    ext i j
    simp [Matrix.conjTranspose_apply]
  rw [pull, e]
  exact h.conjTranspose_mul_mul_same _

theorem posDefInProof_17 {g g' : FlipCondition n} (h : g.PosSemidef) (h' : g'.PosDef) {ε : ℝ} (hε : 0 < ε) : (g + (ε : ℂ) • g').PosDef :=
  Matrix.PosDef.posSemidef_add h (h'.smul (by exact_mod_cast hε))

theorem natDegreeNeEval {φ ψ : E n → ℂ} {y : E n} (hφ : DifferentiableAt ℝ φ y) (hψ : DifferentiableAt ℝ ψ y) (a : ℂ) (k : Fin n) :
    isPullbackSpec k (fun z => φ z + a * ψ z) y = isPullbackSpec k φ y + a * isPullbackSpec k ψ y ∧
      primrecGtEncode k (fun z => φ z + a * ψ z) y = primrecGtEncode k φ y + a * primrecGtEncode k ψ y := by
  have e : fderiv ℝ (fun z => φ z + a * ψ z) y = fderiv ℝ φ y + a • fderiv ℝ ψ y :=
    (hφ.hasFDerivAt.add (hψ.hasFDerivAt.const_mul a)).fderiv
  simp only [isPullbackSpec, primrecGtEncode, e, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  constructor <;> ring

theorem addGt_187 {g g' : E n → FlipCondition n} {θ θ' : E n → Fin n → ℂ} {y : E n} (p : ContDiffAtCondition g θ y) (p' : ContDiffAtCondition g' θ' y) (a : ℂ) :
    ContDiffAtCondition (fun z => g z + a • g' z) (fun z => θ z + a • θ' z) y := by
  filter_upwards [p, p'] with z q q'
  have d := fun j k => natDegreeNeEval (((contDiffAt_pi.1 q.1) j).differentiableAt (by simp))
    (((contDiffAt_pi.1 q'.1) j).differentiableAt (by simp)) a k
  refine ⟨q.1.add (q'.1.const_smul a), fun j k => ⟨(d j k).1.trans ?_, (d j k).2.trans (Eq.trans ?_ (d k j).2.symm)⟩⟩
  · rw [(q.2 j k).1, (q'.2 j k).1]
    rfl
  · rw [(q.2 j k).2, (q'.2 j k).2]

theorem filterUpwardsInProof_3 {g g' : E n → FlipCondition n} {θ : E n → Fin n → ℂ} {y : E n} (p : ContDiffAtCondition g θ y) (e : g =ᶠ[𝓝 y] g') :
    ContDiffAtCondition g' θ y := by
  filter_upwards [p, e] with z q h
  rw [← h]
  exact q

theorem continuousAtInProof_6 (L : MatrixConditionSubmonoidSingleData) {g : E n → FlipCondition n} {θ : E n → Fin n → ℂ} {y : E n} (p : ContDiffAtCondition g θ y) : ContinuousAt g y := by
  obtain ⟨m, ⟨G⟩⟩ := L.submonoidInProof n
  exact continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => (((L.E8 n _ G).1 g θ y p).self_of_nhds.1 j k).continuousAt

variable {Z X : submonoidInProof_2 n} {ψ : Z.M → X.M} {F : Z.M → ℂ} {c : EtaleCoordinates n Z.M} {c' : EtaleCoordinates n X.M} {z : Z.M}

theorem rep (C : MvPolynomialEvalCondition_2) (hψ : ArithmeticHeightTransferCondition ψ F) (h : Pair ψ c c' z) :
    pull (fderiv ℝ (detLog ψ c c') (c z)) (pullToP X.g c' (detLog ψ c c' (c z))) =
      pullToP (fun z => pull (matrixIdentity_110 ψ z) (X.g (ψ z))) c (c z) := by
  rw [TendstoFilterCondition.submoduleRatFunc_2 h.2.2.1, pullToP, pullToP, c.left_inv h.2.2.1, c'.left_inv h.2.2.2,
    ← (((C.EvalEvalCondition n).1 _ (TendstoFilterCondition.toPInProof C h.2.1 h.2.2.2)).2.2.2.2.2 _).1, ← (((C.EvalEvalCondition n).1 _ (TendstoFilterCondition.aevalDistinctSubmoduleRefl C hψ z)).2.2.2.2.2 _).1,
    TendstoFilterCondition.centerInvariant C hψ h]

theorem contDiffAtIdentity (C : MvPolynomialEvalCondition_2) (P : PullFderivCondition) (hψ : ArithmeticHeightTransferCondition ψ F) (hc : SourceChartAtCondition c) (hz : z ∈ c.source) :
    ∃ θ, ContDiffAtCondition (pullToP (fun z => pull (matrixIdentity_110 ψ z) (X.g (ψ z))) c) θ (c z) := by
  obtain ⟨c', θ, h1, h2, h3⟩ := X.contDiffAtIdentity (ψ z)
  have h : Pair ψ c c' z := ⟨hc, h1, hz, h2⟩
  rw [← TendstoFilterCondition.submoduleRatFunc_2 (c := c) hz] at h3
  exact ⟨_, filterUpwardsInProof_3 (P n _ θ _ _ (TendstoFilterCondition.differentiableAtGtTop C hψ h) h3) (TendstoFilterCondition.fIdentity_9 hz ((TendstoFilterCondition.aevalIdentity_57 hψ.1 h).mono fun _ q => rep C hψ q))⟩

end hMap_48

theorem smoothHypersurfacesEffectiveFormMap_2 : MvPolynomialEvalCondition_2 → SubmonoidConditionSubmonoidCondition → PullFderivCondition → SubmonoidEtaleCoordinatesCondition_2 → SubmonoidPullCondition := fun C _ P D n Z X ψ F hψ => by
  refine ⟨fun ε hε => ⟨fun z => hMap_48.posDefInProof_17 (hMap_48.pullPosSemidef _ (X.pos _).posSemidef) (Z.pos z) hε, fun z => ?_⟩,
    D n Z (fun z => pull (matrixIdentity_110 ψ z) (X.g (ψ z))) fun z => ?_⟩
  · obtain ⟨c, θ, h1, h2, h3⟩ := Z.contDiffAtIdentity z
    obtain ⟨θ', h4⟩ := hMap_48.contDiffAtIdentity C P hψ h1 h2
    exact ⟨c, _, h1, h2, hMap_48.filterUpwardsInProof_3 (hMap_48.addGt_187 h4 h3 ε) (Eventually.of_forall fun y => (hMap_68.repIdentity_2 _ _ _ c y).symm)⟩
  · obtain ⟨θ, h⟩ := hMap_48.contDiffAtIdentity C P hψ (Z.differentiableAtGtTop z) (mem_chart_source _ z)
    exact ⟨_, Z.differentiableAtGtTop z, mem_chart_source _ z, hMap_48.continuousAtInProof_6 C.toMatrixConditionSubmonoidSingleData h⟩

end ProjectiveVarieties.Hodge
