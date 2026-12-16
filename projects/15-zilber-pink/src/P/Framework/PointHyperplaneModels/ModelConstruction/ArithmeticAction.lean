module

public import P.Framework.PointHyperplaneModels.ModelConstruction.SuppBack

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry

open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]

variable {M N M' N' : FiniteMassSubmoduleSystem.{0} K}

variable (p) in
structure ClosedIsClosedSmulMemSpanPairData (𝒦 : Set (M.F × N.F)) : Prop where
  closed : IsClosed 𝒦
  smul : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦
  box : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦
  fib : ∀ (z : OnePoint (ZMod p) → M.F) (z' : OnePoint (ZMod p) → N.F) s, (∀ v, (z v, z' v) ∈ 𝒦) →
    (frobeniusLimitFp z (onePointEmbedding p s), frobeniusLimitFp z' (onePointEmbedding p s)) ∈ 𝒦

theorem appOnePoint_3 (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (h : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A)
    (z : OnePoint (ZMod p) → M.F) (t : OnePoint K) :
    frobeniusLimitFp (fun v => FiniteMassSubmoduleSystem.mapFiltration φ h (z v)) t = FiniteMassSubmoduleSystem.mapFiltration φ h (frobeniusLimitFp z t) :=
  appRangeCondition (N := Finset.univ.map (onePointEmbedding p)) (z := fun v => z (Function.invFun (onePointEmbedding p) v))
      (s := t) p φ h

private theorem supportSubsetRange_5 {v : FpSpace p} {i l : ℕ} (hvImpl : v l ≠ 0) (hl : i ≤ l) :
    ¬ v.support ⊆ Finset.range i := fun h =>
  absurd hl (Nat.not_le.2 (Finset.mem_range.1 (h (Finsupp.mem_support_iff.2 hvImpl))))

private theorem finsuppSingleApplyEq (m l : ℕ) : e p m l = if m = l then 1 else 0 := by
  simp [e, Finsupp.single_apply]

private theorem finsuppLapplyEqZero_4 {d : FpSpace p} {i : ℕ} (hi : d.support ⊆ Finset.range i) :
    coordFunctional p i d = 0 := by
  by_contra h
  exact supportSubsetRange_5 (i := i) (l := i) (by simpa [coordFunctional] using h) le_rfl hi

private theorem linearIndependentZMod_15 {d : FpSpace p} {i : ℕ} (h₀ : d ≠ 0) (hd : coordFunctional p i d = 0) :
    LinearIndependent (ZMod p) ![d, e p i] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have ht : t = 0 := by simpa [hd, finsuppLapplyIdentity_2] using congrArg (coordFunctional p i) hst
  subst ht
  exact ⟨(smul_eq_zero.1 (by simpa using hst)).resolve_right h₀, rfl⟩

private theorem iLeL_2 {i m : ℕ} (hm : i ≤ m) (s : ZMod p) :
    ∀ l ∈ (e p i + s • e p m).support, i ≤ l := fun l hl => by
  by_contra h
  simp [finsuppSingleApplyEq, show i ≠ l by omega, show m ≠ l by omega] at hl

namespace ClosedIsClosedSmulMemSpanPairData

variable {𝒦 : Set (M.F × N.F)} (spanInProof_19 : ClosedIsClosedSmulMemSpanPairData p 𝒦)

include spanInProof_19

theorem comapSubmodule (φ : M'.toSubmoduleSystem.Hom M.toSubmoduleSystem)
    (h : ∀ A : M'.Sub Unit, FiniteMassSubmoduleSystem.rank (M := M) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A)
    (ψ : N'.toSubmoduleSystem.Hom N.toSubmoduleSystem) (k : ∀ A : N'.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (ψ.app Unit A) = FiniteMassSubmoduleSystem.rank A) :
    ClosedIsClosedSmulMemSpanPairData p {x : M'.F × N'.F | (FiniteMassSubmoduleSystem.mapFiltration φ h x.1, FiniteMassSubmoduleSystem.mapFiltration ψ k x.2) ∈ 𝒦} := by
  refine ⟨spanInProof_19.closed.preimage (((FiniteMassSubmoduleSystem.isometryCone φ h).continuous.comp continuous_fst).prodMk
    ((FiniteMassSubmoduleSystem.isometryCone ψ k).continuous.comp continuous_snd)), fun c x hx => ?_,
    fun x hx y hy => ?_, fun z z' s hz => ?_⟩
  · simpa only [Set.mem_ofPred_eq, FiniteMassSubmoduleSystem.coneIdentity_2] using spanInProof_19.smul c _ hx
  · simpa only [Set.mem_ofPred_eq, FiniteMassSubmoduleSystem.coneIdentity] using spanInProof_19.box _ hx _ hy
  · simpa only [Set.mem_ofPred_eq, appOnePoint_3] using
      spanInProof_19.fib (fun v => FiniteMassSubmoduleSystem.mapFiltration φ h (z v)) (fun v => FiniteMassSubmoduleSystem.mapFiltration ψ k (z' v)) s hz

theorem kMembership_4 {x : ℕ → M.F} {y : ℕ → N.F} (h : ∀ i, (x i, y i) ∈ 𝒦) (n : ℕ) :
    (distLimUnder x n, distLimUnder y n) ∈ 𝒦 := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    have ht : (1 / ((n:ℝ) + 2)) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]⟩
    rw [distLimUnder, distLimUnder, RadialMetricAction.toNNRealIdentity_2 _ _ ht, RadialMetricAction.toNNRealIdentity_2 _ _ ht]
    exact spanInProof_19.box (_ • distLimUnder x n, _ • distLimUnder y n) (spanInProof_19.smul _ _ ih) (_ • x (n + 1), _ • y (n + 1))
      (spanInProof_19.smul _ _ (h (n + 1)))

theorem closedMemOfTendstoMem {x : ℕ → M.F} {y : ℕ → N.F} (h : ∀ i, (x i, y i) ∈ 𝒦) {u : M.F}
    {v : N.F} (hx : Tendsto (distLimUnder x) atTop (𝓝 ((1 / 2 : ℝ≥0) • u)))
    (hy : Tendsto (distLimUnder y) atTop (𝓝 ((1 / 2 : ℝ≥0) • v))) : (u, v) ∈ 𝒦 := by
  have h2 := spanInProof_19.smul 2 _ (spanInProof_19.closed.mem_of_tendsto (hx.prodMk_nhds hy)
    (Eventually.of_forall (kMembership_4 spanInProof_19 h)))
  norm_num [← mul_smul] at h2
  exact h2

variable {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}

theorem arithmeticActionImpl (g g' : eventuallyFixingGL p) : ClosedIsClosedSmulMemSpanPairData p {x : M.F × N.F | (a.smul g x.1, b.smul g' x.2) ∈ 𝒦} :=
  spanInProof_19.comapSubmodule _ (a.rank_hom_app g Unit) _ (b.rank_hom_app g' Unit)

variable [IsAlgClosed K] (hM : M.mass = 1) (hN : N.mass = 1) {X : PointHyperplaneModel a} {X' : PointHyperplaneModel b}
  (B : SpectralRepresentation X) (B' : SpectralRepresentation X')

include hM hN

theorem setoidMembership (g : eventuallyFixingGL p) (hF : ∀ s, (X.F (g.1 (pointVector s)), X'.F (g.1 (pointVector s))) ∈ 𝒦)
    (hH : ∀ s, (X.H (toLinearMapOnePoint g (pointCovector s)), X'.H (toLinearMapOnePoint g (pointCovector s))) ∈ 𝒦) (γ s) :
    (a.smul g ((B.ofWeight γ).pointFiltration s), b.smul g ((B'.ofWeight γ).pointFiltration s)) ∈ 𝒦 := by
  have hg := arithmeticActionImpl spanInProof_19 (a := a) (b := b) g g
  have hValueNeZero_21 : ∀ s, (X.pointFiltration s, X'.pointFiltration s) ∈ {x : M.F × N.F | (a.smul g x.1, b.smul g x.2) ∈ 𝒦} :=
    fun s => hg.smul _ _ (hg.box (X.F (pointVector s), X'.F (pointVector s))
      (by change (a.smul g _, b.smul g _) ∈ 𝒦
          rw [X.smul_F g _ (valueNeZero_5 s), X'.smul_F g _ (valueNeZero_5 s)]; exact hF s)
      (X.H (pointCovector s), X'.H (pointCovector s))
      (by change (a.smul g _, b.smul g _) ∈ 𝒦
          rw [X.smul_H g _ (linearMapZeroApply s), X'.smul_H g _ (linearMapZeroApply s)]; exact hH s))
  exact SpectralRepresentation.toLinearMapMembership hM hN B B' _ hg.closed hg.smul hg.box hValueNeZero_21
    (fun l t => hg.fib _ _ _ fun v => hg.smul l _ (hValueNeZero_21 v)) γ s

theorem fieldIdentity (g : eventuallyFixingGL p) (n : ℕ)
    (hF : ∀ m > n, ∀ s,
      (X.F ((g * subgroupZMod_5 p 1 m).1 (pointVector s)), X'.F ((g * subgroupZMod_5 p 1 m).1 (pointVector s))) ∈ 𝒦)
    (hH : ∀ m > n, ∀ s,
      (X.H (toLinearMapOnePoint (g * subgroupZMod_5 p 1 m) (pointCovector s)), X'.H (toLinearMapOnePoint (g * subgroupZMod_5 p 1 m) (pointCovector s))) ∈ 𝒦)
    (γ) : ((B.ofWeight γ).F (g.1 (e p 0)), (B'.ofWeight γ).F (g.1 (e p 0))) ∈ 𝒦 ∧
      ((B.ofWeight γ).H (toLinearMapOnePoint g (coordFunctional p 0)), (B'.ofWeight γ).H (toLinearMapOnePoint g (coordFunctional p 0))) ∈ 𝒦 := by
  have hg := arithmeticActionImpl spanInProof_19 (a := a) (b := b) g g
  obtain ⟨hf, hh⟩ := (B.ofWeight γ).tendstoGtSetoid n
  obtain ⟨hf', hh'⟩ := (B'.ofWeight γ).tendstoGtSetoid n
  have hLogBound_36 := closedMemOfTendstoMem hg ?_ hf hf'
  have hhyp := closedMemOfTendstoMem hg ?_ hh hh'
  · change (a.smul g _, b.smul g _) ∈ 𝒦 at hLogBound_36 hhyp
    rw [PointHyperplaneModel.smul_F _ g _ (valueNeZero_3 0), PointHyperplaneModel.smul_F _ g _ (valueNeZero_3 0)] at hLogBound_36
    rw [PointHyperplaneModel.smul_H _ g _ (eventuallyGtAtTopMono 0), PointHyperplaneModel.smul_H _ g _ (eventuallyGtAtTopMono 0)] at hhyp
    exact ⟨hLogBound_36, hhyp⟩
  all_goals
    intro l
    change (a.smul g _, b.smul g _) ∈ 𝒦
    rw [← Action.mulIdentity_47, ← Action.mulIdentity_47]
    exact setoidMembership spanInProof_19 hM hN B B' _ (hF _ (by omega)) (hH _ (by omega)) γ _

end ClosedIsClosedSmulMemSpanPairData

theorem ClosedIsClosedSmulMemSpanPairData.evalEqZero {𝒦 : Set (M.F × N.F)} (spanInProof_19 : ClosedIsClosedSmulMemSpanPairData p 𝒦) {a : Action (eventuallyFixingGL p) M}
    {b : Action (eventuallyFixingGL p) N} [IsAlgClosed K] (hM : M.mass = 1) (hN : N.mass = 1) {X : PointHyperplaneModel a}
    {X' : PointHyperplaneModel b} (B : SpectralRepresentation X) (B' : SpectralRepresentation X') {d : FpSpace p} {φ : FpDual p}
    (hφ : IsNonzeroFinitelySupported p φ) (hd : φ d = 1)
    (hF : ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦)
    (hH : ∀ᶠ m in atTop, ∀ s : ZMod p, (X.H (s • φ - coordFunctional p m), X'.H (s • φ - coordFunctional p m)) ∈ 𝒦)
    (memSpanPair : (X.H φ, X'.H φ) ∈ 𝒦) (γ) :
    ((B.ofWeight γ).F d, (B'.ofWeight γ).F d) ∈ 𝒦 ∧ ((B.ofWeight γ).H φ, (B'.ofWeight γ).H φ) ∈ 𝒦 := by
  obtain ⟨g, hg⟩ := eventuallyFixingGL.derivationIdentity ![d] ![φ] (by simpa using hφ) (by simpa using hd)
  obtain ⟨hg₀, hBallMembership_11⟩ : g.1 (e p 0) = d ∧ toLinearMapOnePoint g (coordFunctional p 0) = φ := by simpa using hg 0
  obtain ⟨n, hn⟩ := eventually_atTop.1 ((hF.and hH).and
    (((show ∀ᶠ m in atTop, g.1 (e p m) = e p m from g.2).and (eventuallyFixingGL.finsuppLapplyIdentity_4 g)).and
      (eventually_gt_atTop 1)))
  have key := ClosedIsClosedSmulMemSpanPairData.fieldIdentity spanInProof_19 hM hN B B' g n ?_ ?_ γ
  · rwa [hg₀, hBallMembership_11] at key
  · intro m hm s
    obtain ⟨⟨⟨monicInProof_34, hFs⟩, -⟩, ⟨hgm, -⟩, hm₁⟩ := hn m hm.le
    induction s using OnePoint.rec with
    | infty =>
      rwa [show (g * subgroupZMod_5 p 1 m).1 (pointVector OnePoint.infty) = e p m by
        change g.1 ((subgroupZMod_5 p 1 m).1 (e p 1)) = e p m
        rw [subgroupZMod_5, subgroupZMod_9, Equiv.swap_apply_left, hgm]]
    | coe s =>
      have : (g * subgroupZMod_5 p 1 m).1 (pointVector (s : OnePoint (ZMod p))) = d + s • e p m := by
        change g.1 ((subgroupZMod_5 p 1 m).1 (e p 0 + s • e p 1)) = d + s • e p m
        rw [map_add, map_smul, subgroupZMod_5, subgroupZMod_9, subgroupZMod_9, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne (show (0:ℕ) ≠ 1 by omega) (show (0:ℕ) ≠ m by omega),
          map_add, map_smul, hg₀, hgm]
      exact this ▸ hFs s
  · intro m hm s
    obtain ⟨⟨-, hCoeffEqZero⟩, ⟨-, hcmImpl⟩, hm₁⟩ := hn m hm.le
    have h₀ : toLinearMapOnePoint (g * subgroupZMod_5 p 1 m) (coordFunctional p 0) = φ := by
      change toLinearMapOnePoint g (toLinearMapOnePoint (subgroupZMod_5 p 1 m) (coordFunctional p 0)) = φ
      rw [subgroupZMod_5, subgroupZMod_10, Equiv.swap_apply_of_ne_of_ne (show (0:ℕ) ≠ 1 by omega)
          (show (0:ℕ) ≠ m by omega), hBallMembership_11]
    induction s using OnePoint.rec with
    | infty =>
      change (X.H (toLinearMapOnePoint (g * subgroupZMod_5 p 1 m) (coordFunctional p 0)),
        X'.H (toLinearMapOnePoint (g * subgroupZMod_5 p 1 m) (coordFunctional p 0))) ∈ 𝒦
      exact h₀ ▸ memSpanPair
    | coe s =>
      have : toLinearMapOnePoint (g * subgroupZMod_5 p 1 m) (pointCovector (s : OnePoint (ZMod p))) = s • φ - coordFunctional p m := by
        change (s • coordFunctional p 0 - coordFunctional p 1) ∘ₗ (g * subgroupZMod_5 p 1 m).1.symm.toLinearMap =
          s • φ - coordFunctional p m
        rw [LinearMap.sub_comp, LinearMap.smul_comp]
        change s • toLinearMapOnePoint (g * subgroupZMod_5 p 1 m) (coordFunctional p 0) -
          toLinearMapOnePoint g (toLinearMapOnePoint (subgroupZMod_5 p 1 m) (coordFunctional p 1)) = _
        rw [h₀, subgroupZMod_5, subgroupZMod_10, Equiv.swap_apply_left, hcmImpl]
      exact this ▸ hCoeffEqZero s

theorem IsNonzeroFinitelySupported.univLeAdd {φ : FpDual p} (h : IsNonzeroFinitelySupported p φ) : ∃ l, φ (e p l) ≠ 0 := by
  by_contra h'
  push Not at h'
  refine h.1 (Finsupp.lhom_ext fun l c => ?_)
  have : (Finsupp.single l c : FpSpace p) = c • e p l := by simp [e]
  simp [this, h' l]

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem PointHyperplaneModel.addIdentity_303 {a : Action (eventuallyFixingGL p) M} (X : PointHyperplaneModel a) {d d' : FpSpace p}
    (h : LinearIndependent (ZMod p) ![d, d']) : X.F (d + d') ⊞₂ X.F d' = X.F d ⊞₂ X.F d' := by
  obtain ⟨φ, hφ, incInProof⟩ := ringHomEqLamSubmodule ![d, d'] h
  obtain ⟨g, hg⟩ := eventuallyFixingGL.derivationIdentity ![d, d'] φ hφ incInProof
  obtain ⟨hg₀, -⟩ := hg 0
  obtain ⟨hg₁, -⟩ := hg 1
  simp at hg₀ hg₁
  have prodMulDistribHprod : ∀ x y, a.smul g (x ⊞₂ y) = a.smul g x ⊞₂ a.smul g y := fun x y => FiniteMassSubmoduleSystem.coneIdentity _ _ x y
  have hAddDistinct_13 : e p 0 + e p 1 ≠ 0 := fun h => by
    simpa [finsuppSingleApplyEq] using congrArg (fun v : FpSpace p => v 0) h
  have key := congrArg (a.smul g) X.box_F_add_self_left
  rw [prodMulDistribHprod, prodMulDistribHprod, X.smul_F g _ hAddDistinct_13, X.smul_F g _ (valueNeZero_3 1), X.smul_F g _ (valueNeZero_3 0), map_add, hg₀,
    hg₁] at key
  exact key

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem twoStepConditionEq {a : Action (eventuallyFixingGL p) M} (X : PointHyperplaneModel a) {d : FpSpace p} {i : ℕ} (h₀ : d ≠ 0)
    (hd : coordFunctional p i d = 0) : X.F d = X.F (d + e p i) ⊞₂ X.F (e p i) ⊞₂ X.H (coordFunctional p i) := by
  rw [PointHyperplaneModel.addIdentity_303 X (linearIndependentZMod_15 h₀ hd)]
  exact ((X.valueEqZero_32 (eventuallyGtAtTopMono i) (by simp [finsuppLapplyIdentity_2])).xIdentity_4
    (X.topConstSmul.impTopSmulEq (eventuallyGtAtTopMono i) (by simp [finsuppLapplyIdentity_2]) h₀ (Or.inl hd))).symm

namespace ClosedIsClosedSmulMemSpanPairData

variable {𝒦 : Set (M.F × N.F)} (spanInProof_19 : ClosedIsClosedSmulMemSpanPairData p 𝒦) {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}
  [IsAlgClosed K] (hM : M.mass = 1) (hN : N.mass = 1) {X : PointHyperplaneModel a} {X' : PointHyperplaneModel b}
  (B : SpectralRepresentation X) (B' : SpectralRepresentation X') {i : ℕ}
  (hH : ∀ φ, IsNonzeroFinitelySupported p φ → (∀ l < i, φ (e p l) = 0) → (X.H φ, X'.H φ) ∈ 𝒦)

include spanInProof_19 hM hN hH

theorem monoMem {d : FpSpace p} {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) (hi : ∀ l < i, φ (e p l) = 0)
    (hd : φ d = 1) (hF : ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦) (γ) :
    ((B.ofWeight γ).F d, (B'.ofWeight γ).F d) ∈ 𝒦 ∧ ((B.ofWeight γ).H φ, (B'.ofWeight γ).H φ) ∈ 𝒦 := by
  refine ClosedIsClosedSmulMemSpanPairData.evalEqZero spanInProof_19 hM hN B B' hφ hd hF ?_ (hH φ hφ hi) γ
  filter_upwards [hφ.2, eventually_ge_atTop i] with m measurableInProof_43 himImpl s
  refine hH _ ⟨fun h₀ => ?_, ?_⟩ fun l hl => ?_
  · have := LinearMap.congr_fun h₀ (e p m)
    simp [measurableInProof_43, finsuppLapplyIdentity_2] at this
  · filter_upwards [hφ.2, eventually_gt_atTop m] with n hSSupIdentity hmn
    simp [hSSupIdentity, finsuppLapplyIdentity_2, hmn.ne]
  · rw [LinearMap.sub_apply, LinearMap.smul_apply, hi l hl, finsuppLapplyIdentity_2]
    simp [(hl.trans_le himImpl).ne']

theorem aevalNeIdeal {d₀ : FpSpace p} (h₀ : d₀ ≠ 0) (hi : d₀.support ⊆ Finset.range i)
    (hF : ∀ (c : ZMod p) (d : FpSpace p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) →
      (X.F (c • d₀ + d), X'.F (c • d₀ + d)) ∈ 𝒦)
    (γ) : ((B.ofWeight γ).F d₀, (B'.ofWeight γ).F d₀) ∈ 𝒦 := by
  have hd₀ := finsuppLapplyEqZero_4 hi
  have hoverImpl : ∀ l < i, coordFunctional p i (e p l) = 0 := fun l hl => by simp [finsuppLapplyIdentity_2, hl.ne']
  have pairInProof_27 := fun c : ZMod p =>
    monoMem spanInProof_19 hM hN B B' hH (d := c • d₀ + e p i) (eventuallyGtAtTopMono i) hoverImpl
      (by simp [hd₀, finsuppLapplyIdentity_2])
      (Filter.eventually_atTop.2 ⟨i + 1, fun m hm => ⟨by
        have h := hF 0 (e p m) (valueNeZero_3 m) fun l hl => by
          simp [e] at hl; omega
        rwa [zero_smul, zero_add] at h, fun s => by
        have hne' : e p i + s • e p m ≠ 0 := fun h => by
          simpa [finsuppLapplyIdentity_2, show i ≠ m by omega] using congrArg (coordFunctional p i) h
        have h := hF c _ hne' (iLeL_2 (by omega) s)
        rwa [← add_assoc] at h⟩⟩) γ
  obtain ⟨h₁, h₂⟩ := pairInProof_27 1
  have h₀' := (pairInProof_27 0).1
  simp only [one_smul, zero_smul, zero_add] at h₁ h₀'
  rw [twoStepConditionEq (B.ofWeight γ) h₀ hd₀, twoStepConditionEq (B'.ofWeight γ) h₀ hd₀]
  have h3 := spanInProof_19.box _ (spanInProof_19.box _ h₁ _ h₀') _ h₂
  dsimp only at h3
  exact h3

theorem all (hF : ∀ d : FpSpace p, ¬ d.support ⊆ Finset.range i → (X.F d, X'.F d) ∈ 𝒦) (γ) :
    (∀ d, d ≠ 0 → ((B.ofWeight γ).F d, (B'.ofWeight γ).F d) ∈ 𝒦) ∧
      ∀ φ, IsNonzeroFinitelySupported p φ → (∀ l < i, φ (e p l) = 0) → ((B.ofWeight γ).H φ, (B'.ofWeight γ).H φ) ∈ 𝒦 := by
  have hfarImpl : ∀ {v : FpSpace p} {l : ℕ}, i ≤ l → v l ≠ 0 → ∀ᶠ m in Filter.atTop,
      (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧ ∀ s : ZMod p,
          (X.F (v + s • e p m), X'.F (v + s • e p m)) ∈ 𝒦 :=
    fun {v l} hl hvImpl => Filter.eventually_atTop.2 ⟨l + 1, fun m hm =>
      ⟨hF _ (supportSubsetRange_5 (l := m) (by simp [finsuppSingleApplyEq]) (by omega)),
        fun s => hF _ (supportSubsetRange_5 (l := l)
          (by simpa [finsuppSingleApplyEq, show m ≠ l by omega] using hvImpl) hl)⟩⟩
  refine ⟨fun d h₀ => ?_, fun φ hφ hInjectiveEqMvPolynomial => ?_⟩
  · by_cases hsub : d.support ⊆ Finset.range i
    · refine aevalNeIdeal spanInProof_19 hM hN B B' hH h₀ hsub (fun c d' hd' hsupp => hF _ ?_) γ
      obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd'
      have hdl : d l = 0 := by_contra fun h => supportSubsetRange_5 h (hsupp l hl) hsub
      exact supportSubsetRange_5 (l := l) (by simpa [hdl] using Finsupp.mem_support_iff.1 hl)
        (hsupp l hl)
    · obtain ⟨l, hl, hli⟩ := Finset.not_subset.1 hsub
      have hilImpl : i ≤ l := by simpa using hli
      have hvImpl : d l ≠ 0 := Finsupp.mem_support_iff.1 hl
      exact (monoMem spanInProof_19 hM hN B B' hH ((eventuallyGtAtTopMono l).smul (inv_ne_zero hvImpl))
        (fun k hk => by simp [finsuppLapplyIdentity_2, show l ≠ k by omega]) (by simp [coordFunctional, hvImpl])
            (hfarImpl hilImpl hvImpl) γ).1
  · obtain ⟨l, hl⟩ := IsNonzeroFinitelySupported.univLeAdd hφ
    have hilImpl : i ≤ l := by_contra fun h => hl (hInjectiveEqMvPolynomial l (by omega))
    exact (monoMem spanInProof_19 hM hN B B' hH (d := (φ (e p l))⁻¹ • e p l) hφ hInjectiveEqMvPolynomial
      (by simp [hl]) (hfarImpl hilImpl (by simpa [finsuppSingleApplyEq] using hl)) γ).2

end ClosedIsClosedSmulMemSpanPairData

end ArithmeticProofFramework.ResidueGeometry
