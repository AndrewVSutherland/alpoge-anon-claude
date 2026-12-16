import P.ShafarevichVarieties.CompactComplexManifolds.Regular

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.Hodge

namespace ProjectiveVarieties.Hodge.submoduleInProof_75
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : NormedAddCommGroupNormedSpaceCond n V} {Z : submonoidInProof_2 n}
  {A A' : Set (E n)} {χ : E n → ℝ} {α β : E n → V →L[ℂ] V} {f f' : E n → V} {c : EtaleCoordinates n Z.M} {F F₁ F₂ : (E n → V) → E n → V}

abbrev matrixEqOne_4 (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (χ : E n → ℝ) : E n → V →L[ℂ] V := fun y => χ y • 1
def zilberPinkConjectureEqToL (G : NormedAddCommGroupNormedSpaceCond n V) (χ : E n → ℝ) : E n → V →L[ℂ] V := fun y => G.e (fderiv ℝ (fun z => (χ z : ℂ)) y)
def ProjectiveVarietiesCondition_3 (F : (E n → V) → E n → V) : Prop := ∀ A f, IsCompactContDiffCondition A f → (∃ A', IsCompactContDiffCondition A' (F f)) ∧
  ∀ A' f' (a : ℂ), IsCompactContDiffCondition A' f' → F (a • f + f') = a • F f + F f'

theorem fderivInProof_5 {M : ℝ} (h : ProjectiveVarietiesCondition_32 F M) : ProjectiveVarietiesCondition_3 F := fun A f hf => ⟨(h A f hf).1, (h A f hf).2.2⟩
theorem smulContDiffConst (h : IsCompactContDiffCondition A χ) : IsCompactContDiffCondition A (matrixEqOne_4 V χ) :=
  ⟨h.1, h.2.1.smul contDiff_const, fun y hy => by simp only [matrixEqOne_4, h.2.2 y hy, zero_smul]⟩
theorem ofRealIdentity (h : IsCompactContDiffCondition A χ) : ContDiff ℝ ∞ fun z => (χ z : ℂ) := ofRealCLM.contDiff.comp h.2.1
theorem restrictScalarsContDiff (h : IsCompactContDiffCondition A χ) : IsCompactContDiffCondition A (zilberPinkConjectureEqToL G χ) := by
  refine ⟨h.1, (G.e.restrictScalars ℝ).contDiff.comp (contDiff_infty_iff_fderiv.1 (ofRealIdentity h)).2, fun y hy => ?_⟩
  have : (fun z => (χ z : ℂ)) =ᶠ[𝓝 y] fun _ => 0 :=
    Filter.mem_of_superset (h.1.isClosed.isOpen_compl.mem_nhds hy) fun z hz => by simp [h.2.2 z hz]
  simp only [zilberPinkConjectureEqToL, this.fderiv_eq, fderiv_fun_const, Pi.zero_apply, map_zero]
theorem contDiffGt_5 (h : ContDiff ℝ ∞ α) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun y => α y (f y) :=
  ((ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).contDiff.comp h).clm_apply hf
theorem continuousLinearMapZeroApplyGt (h : IsCompactContDiffCondition A α) (hf : ContDiff ℝ ∞ f) : IsCompactContDiffCondition A fun y => α y (f y) :=
  ⟨h.1, contDiffGt_5 h.2.1 hf, fun y hy => by simp only [h.2.2 y hy, ContinuousLinearMap.zero_apply]⟩
theorem contDiffGtMul_2 (h : ContDiff ℝ ∞ α) (h' : ContDiff ℝ ∞ β) : ContDiff ℝ ∞ fun y => α y * β y :=
  (((ContinuousLinearMap.compL ℂ V V V).bilinearRestrictScalars ℝ).contDiff.comp h).clm_apply h'
theorem mulGt_59 (h : IsCompactContDiffCondition A α) (h' : ContDiff ℝ ∞ β) : (IsCompactContDiffCondition A fun y => α y * β y) ∧ IsCompactContDiffCondition A fun y => β y * α y :=
  ⟨⟨h.1, contDiffGtMul_2 h.2.1 h', fun y hy => by simp only [h.2.2 y hy, zero_mul]⟩,
    h.1, contDiffGtMul_2 h' h.2.1, fun y hy => by simp only [h.2.2 y hy, mul_zero]⟩
theorem unionGtSub (h : IsCompactContDiffCondition A f) (h' : IsCompactContDiffCondition A' f') : IsCompactContDiffCondition (A ∪ A') fun y => f y - f' y :=
  ⟨h.1.union h'.1, h.2.1.sub h'.2.1, fun y hy => by
    simp only [h.2.2 y fun q => hy (Or.inl q), h'.2.2 y fun q => hy (Or.inr q), sub_zero]⟩
theorem addIdentity_537 (h : IsCompactContDiffCondition A f) (h' : IsCompactContDiffCondition A' f') (a : ℂ) : G.contDiffAtInProof (a • f + f') = a • G.contDiffAtInProof f + G.contDiffAtInProof f' := by
  funext y
  have e : fderiv ℝ (a • f + f') y = a • fderiv ℝ f y + fderiv ℝ f' y :=
    (((h.2.1.differentiable (by simp) y).hasFDerivAt.const_smul a).add (h'.2.1.differentiable (by simp) y).hasFDerivAt).fderiv
  have hz : ∀ j, primrecGtEncode j (a • f + f') y = a • primrecGtEncode j f y + primrecGtEncode j f' y := fun j => by
    simp only [primrecGtEncode, e, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    module
  have hb : ∀ j, isPullbackSpec j (a • f + f') y = a • isPullbackSpec j f y + isPullbackSpec j f' y := fun j => by
    simp only [isPullbackSpec, e, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    module
  simp only [NormedAddCommGroupNormedSpaceCond.contDiffAtInProof, NormedAddCommGroupNormedSpaceCond.contDiffAtInProof_3, NormedAddCommGroupNormedSpaceCond.linearEquivOfLinearMap, hz, hb, map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
    Pi.add_apply, Pi.smul_apply, smul_add]
  abel
theorem addIdentity_397 (f f' : E n → V) : G.ext c (fun y => f y + f' y) = G.ext c f + G.ext c f' := by
  funext x
  by_cases h : x ∈ c.source
  · simp only [NormedAddCommGroupNormedSpaceCond.ext, Pi.add_apply, Set.indicator_of_mem h, map_add]
  · simp only [NormedAddCommGroupNormedSpaceCond.ext, Pi.add_apply, Set.indicator_of_notMem h, add_zero]
theorem addIdentityIdentity_4 {u : Z.M → V} (h : F (fun z => β z (G.rep u c z)) = F₁ (fun z => β z (G.rep u c z)) + F₂ fun z => β z (G.rep u c z)) :
    addIdentity_66 G c α F β u = addIdentity_66 G c α F₁ β u + addIdentity_66 G c α F₂ β u := by
  unfold addIdentity_66
  rw [h, ← addIdentity_397]
  simp only [Pi.add_apply, map_add]
theorem addIdentityIdentity_5 {u : Z.M → V} (h : F (fun z => β z (G.rep u c z)) = F₁ fun z => β z (G.rep u c z)) :
    addIdentity_66 G c α F β u = addIdentity_66 G c α F₁ β u := by
  unfold addIdentity_66
  rw [h]
theorem inlEqOne (k : ℕ) : (1 / ((k : ℝ) + 1)) > 0 := by positivity
theorem aLeMul_9 {a C : ℝ} (h : a ≤ C * l2Impl f) : a ≤ |C| * l2Impl f := h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _))

variable [FiniteDimensional ℂ V] (H : MvPolynomialEvalCondition_2) (K : ModelInProof G Z)
include H

theorem fullConditionOnePos (h : IsCompactContDiffCondition A f) : IsCompactContDiffCondition A (G.contDiffAtInProof f) := by
  obtain ⟨κ, hκ⟩ := H.FullCondition.1 n
  obtain ⟨C, h5⟩ := H.FullCondition.2 n V G κ hκ
  exact (h5 1 one_pos A f h).2.2.2.2.1
theorem hfHBGt {C : ℝ} (hF : ProjectiveVarietiesCondition_3 F) (h : ∀ A f, IsCompactContDiffCondition A f → l2Impl (G.contDiffAtInProof (F f)) ≤ C * l2Impl f) : ProjectiveVarietiesCondition_32 (fun f => G.contDiffAtInProof (F f)) |C| := by
  intro A f hf
  obtain ⟨⟨B, hB⟩, e⟩ := hF A f hf
  refine ⟨⟨B, fullConditionOnePos H hB⟩, aLeMul_9 (h A f hf), fun A' f' a hf' => ?_⟩
  obtain ⟨⟨B', hB'⟩, -⟩ := hF A' f' hf'
  change G.contDiffAtInProof (F (a • f + f')) = a • G.contDiffAtInProof (F f) + G.contDiffAtInProof (F f')
  rw [e A' f' a hf', addIdentity_537 hB hB']
theorem fullConditionOneMulMap (G : NormedAddCommGroupNormedSpaceCond n V) {κ : E n → ℝ} (hκ : ContDiffTsupportCondition κ) {ε : ℝ} (hε : ε > 0) : ProjectiveVarietiesCondition_32 (normedAddCommGroupNormedSpace κ ε : (E n → V) → E n → V) 1 := by
  obtain ⟨C, h5⟩ := H.FullCondition.2 n V G κ hκ
  intro A f hf
  have := h5 ε hε A f hf
  exact ⟨⟨_, this.1⟩, by rw [one_mul]; exact this.2.2.1, fun A' f' a hf' => (this.2.2.2.2.2.2.2 A' f' a hf').1⟩
theorem addIdentity_868 (h : IsCompactContDiffCondition A χ) {y : E n} (hf : ContDiffAt ℝ ∞ f y) :
    G.contDiffAtInProof (fun z => matrixEqOne_4 V χ z (f z)) y = matrixEqOne_4 V χ y (G.contDiffAtInProof f y) + zilberPinkConjectureEqToL G χ y (f y) :=
  ((H.E1Impl n V G f y hf).2.2.2.2.2.2.2.2.2.1 _ (ofRealIdentity h).contDiffAt).1
theorem contDiffAtEqRep (smImpl : SourceChartAtCondition_2 c) (s : K.S) {y : E n} (hy : y ∈ c.target) :
    ContDiffAt ℝ ∞ (G.rep (K.ι s) c) y ∧ G.rep (K.ι (K.d s)) c y = G.contDiffAtInProof (G.rep (K.ι s) c) y := by
  rw [K.d_eq]
  exact ((H.D2 n V G Z).2.2.1 _ ((K.range _).1 ⟨s, rfl⟩)).2 c smImpl y hy
theorem repGt_3 (smImpl : SourceChartAtCondition_2 c) (sub : A ⊆ c.target) (h : IsCompactContDiffCondition A β) (s : K.S) : IsCompactContDiffCondition A fun z => β z (G.rep (K.ι s) c z) :=
  (H.MatrixSubringIdentityCondition.2 n V A c.target (G.rep (K.ι s) c) h.1 c.open_target sub fun _ hy => (contDiffAtEqRep H K smImpl s hy).1.contDiffWithinAt).2
    (V →L[ℂ] V) V (ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ) β h
theorem addIdentityIdentity_2 (smImpl : SourceChartAtCondition_2 c) (sub : A ⊆ c.target) (h : IsCompactContDiffCondition A χ) (hβ : IsCompactContDiffCondition A β) (hF : ProjectiveVarietiesCondition_3 F) {s w : K.S}
    (e : K.ι w = addIdentity_66 G c (matrixEqOne_4 V χ) F β (K.ι s)) :
    K.ι (K.d w) = addIdentity_66 G c (matrixEqOne_4 V χ) (fun f => G.contDiffAtInProof (F f)) β (K.ι s) + addIdentity_66 G c (zilberPinkConjectureEqToL G χ) F β (K.ι s) := by
  obtain ⟨⟨B, hB⟩, -⟩ := hF _ _ (repGt_3 H K smImpl sub hβ s)
  rw [K.d_eq, e]
  unfold addIdentity_66
  rw [((H.D2 n V G Z).2.2.2 c A _ smImpl sub (continuousLinearMapZeroApplyGt (smulContDiffConst h) hB.2.1)).2.2, ← addIdentity_397]
  exact congrArg _ (funext fun y => addIdentity_868 H h hB.2.1.contDiffAt)
theorem addIdentityIdentity_3 (smImpl : SourceChartAtCondition_2 c) (sub : A ⊆ c.target) (h : IsCompactContDiffCondition A χ) (hF : ProjectiveVarietiesCondition_3 F) (s : K.S) :
    addIdentity_66 G c α (fun f => F (G.contDiffAtInProof f)) (matrixEqOne_4 V χ) (K.ι s) = addIdentity_66 G c α F (matrixEqOne_4 V χ) (K.ι (K.d s)) + addIdentity_66 G c α F (zilberPinkConjectureEqToL G χ) (K.ι s) := by
  have t0 := repGt_3 H K smImpl sub (smulContDiffConst h) s
  have t1 := repGt_3 H K smImpl sub (smulContDiffConst h) (K.d s)
  have t2 := repGt_3 H K smImpl sub (restrictScalarsContDiff (G := G) h) s
  have e : (G.contDiffAtInProof fun z => matrixEqOne_4 V χ z (G.rep (K.ι s) c z)) =
      (1 : ℂ) • (fun z => matrixEqOne_4 V χ z (G.rep (K.ι (K.d s)) c z)) + fun z => zilberPinkConjectureEqToL G χ z (G.rep (K.ι s) c z) := by
    rw [one_smul]
    funext y
    by_cases hy : y ∈ A
    · have r := contDiffAtEqRep H K smImpl s (sub hy)
      rw [addIdentity_868 H h r.1, ← r.2]
      rfl
    · rw [(fullConditionOnePos H t0).2.2 y hy]
      exact ((congrArg₂ (· + ·) (t1.2.2 y hy) (t2.2.2 y hy)).trans (add_zero 0)).symm
  unfold addIdentity_66
  rw [← addIdentity_397]
  refine congrArg _ (funext fun y => ?_)
  change α y (F (G.contDiffAtInProof fun z => matrixEqOne_4 V χ z (G.rep (K.ι s) c z)) y) = _
  rw [e, (hF _ _ t1).2 _ _ 1 t2, one_smul, Pi.add_apply, map_add]
omit H [FiniteDimensional ℂ V] in
theorem sumIdentity_23 {m : ℕ} {c : Fin m → EtaleCoordinates n Z.M} {χ : Fin m → E n → ℝ} {κ : E n → ℝ} {J : ℕ → K.S →L[ℂ] K.S} (hJImpl : AddIdentityCondition K c χ κ J) {k : ℕ}
    {X : Fin m → K.S →L[ℂ] K.S} (e : ∀ l s, K.ι (X l s) = addIdentity_66 G (c l) (matrixEqOne_4 V (χ l)) (normedAddCommGroupNormedSpace κ (1 / ((k : ℝ) + 1))) (matrixEqOne_4 V (χ l)) (K.ι s))
    (s : K.S) : J k s = ∑ l, X l s := K.inj (by
  rw [hJImpl, map_sum]
  exact Finset.sum_congr rfl fun l _ => (e l s).symm)

end ProjectiveVarieties.Hodge.submoduleInProof_75
