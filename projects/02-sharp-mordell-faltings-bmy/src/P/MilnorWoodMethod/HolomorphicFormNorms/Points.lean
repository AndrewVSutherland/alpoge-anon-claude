import P.MilnorWoodMethod.HolomorphicFormNorms.MapMulAlgEquivEq
import P.MilnorWoodMethod.HolomorphicFormNorms.Forms

noncomputable section

namespace Arithmetic.MilnorWood.FormsL2Norm

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open GenusImpl PointedCurveAlgebra
open Hyperbolic (Space detIdentity)
open GenusImpl PointedCurveAlgebra
open Hyperbolic (Space detIdentity)

namespace algebraicClosureAlgebraMapMap

variable {Y : Type} [TopologicalSpace Y] {g : ℕ}

theorem iffMemInterIffMemOfPredEq {F : SpaceMvPolynomialIsCoveringMapOnData Y 1} {N : ℕ} {ξ : Space N} {y : Fin N → Y} :
    y ∈ (existsSubalgebraAlgebraicIndependent F N).detLogIff ξ ↔ ∀ j, y j ∈ F.Ω ∧ F.p (y j) 0 = ξ j := by
  simp only [SpaceMvPolynomialIsCoveringMapOnData.detLogIff, existsSubalgebraAlgebraicIndependent, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
    Set.mem_singleton_iff, funext_iff]
  exact ⟨fun h j => ⟨h.1 j, h.2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩

theorem subsingletonElimGt (ξ : Space 1) : (fun _ : Fin 1 => ξ 0) = ξ :=
  funext fun i => by rw [Subsingleton.elim i 0]

theorem iffMemInterIffMemPreimage {F : SpaceMvPolynomialIsCoveringMapOnData Y 1} {t : ℂ} {x : Y} :
    x ∈ F.detLogIff (fun _ => t) ↔ x ∈ F.Ω ∧ F.p x 0 = t := by
  simp only [SpaceMvPolynomialIsCoveringMapOnData.detLogIff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, congrFun h2 0⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← subsingletonElimGt (F.p x), h2]⟩

theorem existsFderivIdentityDifferentiableOn (l : ModelCondition) {F : SpaceMvPolynomialIsCoveringMapOnData Y 1} (hF : F.MvPolynomialEvalCondition) {x : Y} (hx : x ∈ F.Ω) :
    ∃ O τ, F.IsOpenDifferentiableOnCondition O τ ∧ F.p x ∈ O ∧ τ (F.p x) = x ∧
      ∀ᶠ x' in 𝓝[F.Ω] x, τ (F.p x') = x' := by
  obtain ⟨-, -, -, logHeightLeFinrank, t2SpaceInProof_4, -⟩ := l.fderivIdentity_2 1 Y F hF
  obtain ⟨O, τ, hs, hO, hτ, -⟩ := (t2SpaceInProof_4 0).1 (fun O σ _ => differentiableOn_const 0) x hx
  refine ⟨O, τ, hs, hO, hτ, ?_⟩
  have := logHeightLeFinrank O τ hs (F.p x) hO
  rwa [hτ] at this

theorem tailGtCons {F : SpaceMvPolynomialIsCoveringMapOnData Y 1} {N : ℕ} {valuationSubringRatFunc_4 : Set (Space 1)} {τ : Space 1 → Y}
    {O : Set (Space N)} {σ : Space N → Fin N → Y} (h₀ : F.IsOpenDifferentiableOnCondition valuationSubringRatFunc_4 τ)
    (h : (existsSubalgebraAlgebraicIndependent F N).IsOpenDifferentiableOnCondition O σ) :
    (existsSubalgebraAlgebraicIndependent F (N + 1)).IsOpenDifferentiableOnCondition {ξ | (fun _ => ξ 0) ∈ valuationSubringRatFunc_4 ∧ Fin.tail ξ ∈ O}
      (fun ξ => Fin.cons (τ fun _ => ξ 0) (σ (Fin.tail ξ))) := by
  have hc0 : Continuous fun ξ : Space (N + 1) => (fun _ : Fin 1 => ξ 0) :=
    continuous_pi fun _ => continuous_apply 0
  have hct : Continuous fun ξ : Space (N + 1) => Fin.tail ξ :=
    continuous_pi fun j => continuous_apply j.succ
  refine ⟨(h₀.1.preimage hc0).inter (h.1.preimage hct), ?_, ?_⟩
  · refine continuousOn_pi.2 fun j => ?_
    refine Fin.cases ?_ (fun k => ?_) j
    · have := h₀.2.1.comp hc0.continuousOn
        (s := {ξ : Space (N + 1) | (fun _ => ξ 0) ∈ valuationSubringRatFunc_4 ∧ Fin.tail ξ ∈ O}) (fun ξ hξ => hξ.1)
      simpa [Function.comp_def] using this
    · simpa using (continuousOn_pi.1 (h.2.1.comp hct.continuousOn (fun ξ hξ => hξ.2))) k
  · intro ξ hξ
    have h0 := h₀.2.2 _ hξ.1
    have h1 := h.2.2 _ hξ.2
    simp only [existsSubalgebraAlgebraicIndependent, Set.mem_ofPred_eq] at h1 ⊢
    refine ⟨fun j => Fin.cases h0.1 (fun k => h1.1 k) j,
      funext fun j => Fin.cases ?_ (fun k => ?_) j⟩
    · simp [h0.2]
    · simpa [Fin.tail] using congrFun h1.2 k


theorem tailGt_6 (F : SpaceMvPolynomialIsCoveringMapOnData Y 1) (x : Y) : (fun _ : Fin 1 => F.p x 0) = F.p x := subsingletonElimGt _

theorem continuousOnInProof_7 (l : ModelCondition) {F : SpaceMvPolynomialIsCoveringMapOnData Y 1} (hF : F.MvPolynomialEvalCondition) (N : ℕ) :
    ContinuousOn (existsSubalgebraAlgebraicIndependent F N).p (existsSubalgebraAlgebraicIndependent F N).Ω := by
  obtain ⟨hpc, -⟩ := l.fderivIdentity_2 1 Y F hF
  refine continuousOn_pi.2 fun j => ?_
  exact (continuous_apply 0).comp_continuousOn
    (hpc.comp (continuous_apply j).continuousOn fun y hy => hy j)

theorem univIsOpenUnivMem (l : ModelCondition) {F : SpaceMvPolynomialIsCoveringMapOnData Y 1} (hF : F.MvPolynomialEvalCondition) :
    ∀ (N : ℕ) (y : Fin N → Y), y ∈ (existsSubalgebraAlgebraicIndependent F N).Ω → ∃ O σ, (existsSubalgebraAlgebraicIndependent F N).IsOpenDifferentiableOnCondition O σ ∧
      (existsSubalgebraAlgebraicIndependent F N).p y ∈ O ∧ σ ((existsSubalgebraAlgebraicIndependent F N).p y) = y ∧
      ∀ᶠ y' in 𝓝[(existsSubalgebraAlgebraicIndependent F N).Ω] y, σ ((existsSubalgebraAlgebraicIndependent F N).p y') = y'
  | 0, y, _ => ⟨univ, fun _ => y, ⟨isOpen_univ, continuousOn_const,
      fun _ _ => ⟨fun j => j.elim0, Subsingleton.elim _ _⟩⟩, trivial, rfl,
      Eventually.of_forall fun _ => Subsingleton.elim _ _⟩
  | N + 1, y, hy => by
    obtain ⟨valuationSubringRatFunc_4, τ, h₀, hSubalgebraEqSubmodule, hτ, hTotalDegreeLeSub⟩ := existsFderivIdentityDifferentiableOn l hF (hy 0)
    obtain ⟨O, σ, h, hO, hσ, logHeightLeFinrank⟩ := univIsOpenUnivMem l hF N (Fin.tail y) (fun j => hy j.succ)
    have hp0 : ∀ y' : Fin (N + 1) → Y, (fun _ : Fin 1 => (existsSubalgebraAlgebraicIndependent F (N + 1)).p y' 0) = F.p (y' 0) :=
      fun y' => tailGt_6 F (y' 0)
    have hptImpl : ∀ y' : Fin (N + 1) → Y, Fin.tail ((existsSubalgebraAlgebraicIndependent F (N + 1)).p y') =
      (existsSubalgebraAlgebraicIndependent F N).p (Fin.tail y') := fun _ => rfl
    refine ⟨_, _, tailGtCons h₀ h, ⟨by rw [hp0]; exact hSubalgebraEqSubmodule, by rw [hptImpl]; exact hO⟩, ?_, ?_⟩
    · simp only [hp0, hptImpl, hτ, hσ, Fin.cons_self_tail]
    · have t0 : Tendsto (fun y' : Fin (N + 1) → Y => y' 0) (𝓝[(existsSubalgebraAlgebraicIndependent F (N + 1)).Ω] y)
          (𝓝[F.Ω] (y 0)) :=
        (continuous_apply 0).continuousWithinAt.tendsto_nhdsWithin fun y' hy' => hy' 0
      have tt : Tendsto (fun y' : Fin (N + 1) → Y => Fin.tail y') (𝓝[(existsSubalgebraAlgebraicIndependent F (N + 1)).Ω] y)
          (𝓝[(existsSubalgebraAlgebraicIndependent F N).Ω] (Fin.tail y)) :=
        (continuous_pi fun j => continuous_apply j.succ).continuousWithinAt.tendsto_nhdsWithin
          fun y' hy' j => hy' j.succ
      filter_upwards [t0.eventually hTotalDegreeLeSub, tt.eventually logHeightLeFinrank] with y' h1 h2
      simp only [hp0, hptImpl, h1, h2, Fin.cons_self_tail]

theorem continuousOnInProof_19 (l : ModelCondition) {F : SpaceMvPolynomialIsCoveringMapOnData Y 1} (hF : F.MvPolynomialEvalCondition) {N : ℕ}
    {G : (Fin N → Y) → ℂ} (hG : (existsSubalgebraAlgebraicIndependent F N).OpensDifferentiableAtToMulData G) : ContinuousOn G (existsSubalgebraAlgebraicIndependent F N).Ω := by
  intro y hy
  obtain ⟨O, σ, hs, hO, hσ, logHeightLeFinrank⟩ := univIsOpenUnivMem l hF N y hy
  have hc : ContinuousAt (G ∘ σ) ((existsSubalgebraAlgebraicIndependent F N).p y) :=
    (hG O σ hs).continuousOn.continuousAt (hs.1.mem_nhds hO)
  have := hc.comp_continuousWithinAt (continuousOnInProof_7 l hF N y hy)
  refine this.congr_of_eventuallyEq (logHeightLeFinrank.mono fun y' h => ?_) ?_
  · simp [h]
  · simp [hσ]

theorem elimGt_7 {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} {ι : Type}
    (s : Finset ι) {f : ι → X → ℂ} (hf : ∀ i, U.OpensDifferentiableAtToMulData (f i)) : U.OpensDifferentiableAtToMulData fun x => ∑ i ∈ s, f i x :=
  fun O σ h => by
    have : (fun x => ∑ i ∈ s, f i x) ∘ σ = fun ξ => ∑ i ∈ s, (f i ∘ σ) ξ := rfl
    rw [this]; exact DifferentiableOn.fun_sum fun i _ => hf i O σ h

theorem hfMulApply {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} {f g : X → ℂ}
    (hf : U.OpensDifferentiableAtToMulData f) (hg : U.OpensDifferentiableAtToMulData g) : U.OpensDifferentiableAtToMulData fun x => f x * g x :=
  fun O σ h => (hf O σ h).mul (hg O σ h)

theorem cGt_3 {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} (c : ℂ) :
    U.OpensDifferentiableAtToMulData fun _ => c := fun _ _ _ => differentiableOn_const c

theorem subGt_11 {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} {f g : X → ℂ}
    (hf : U.OpensDifferentiableAtToMulData f) (hg : U.OpensDifferentiableAtToMulData g) : U.OpensDifferentiableAtToMulData fun x => f x - g x :=
  fun O σ h => (hf O σ h).sub (hg O σ h)

theorem consGt_3 (l : ModelCondition) {F : SpaceMvPolynomialIsCoveringMapOnData Y 1} (hF : F.MvPolynomialEvalCondition) {N : ℕ}
    {G : (Fin (N + 1) → Y) → ℂ} (hG : (existsSubalgebraAlgebraicIndependent F (N + 1)).OpensDifferentiableAtToMulData G) {y' : Fin N → Y}
    (hy' : y' ∈ (existsSubalgebraAlgebraicIndependent F N).Ω) : F.OpensDifferentiableAtToMulData fun y0Impl => G (Fin.cons y0Impl y') := by
  intro valuationSubringRatFunc_4 τ h₀
  obtain ⟨O, σ, h, hO, hσ, -⟩ := univIsOpenUnivMem l hF N y' hy'
  have hd := hG _ _ (tailGtCons h₀ h)
  let L : Space 1 → Space (N + 1) := fun ξ => Fin.cons (ξ 0) ((existsSubalgebraAlgebraicIndependent F N).p y')
  have hL : Differentiable ℂ L := by
    refine differentiable_pi.2 fun j => Fin.cases ?_ (fun k => ?_) j
    · simpa [L] using differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin 1 => ℂ) 0
    · simp [L]
  refine (hd.comp hL.differentiableOn fun ξ hξ => ?_).congr fun ξ hξ => ?_
  · simp only [L, Set.mem_ofPred_eq, Fin.cons_zero, Fin.tail_cons, subsingletonElimGt]
    exact ⟨hξ, hO⟩
  · simp [L, subsingletonElimGt, hσ]

theorem consGt_2 (l : ModelCondition) {F : SpaceMvPolynomialIsCoveringMapOnData Y 1} (hF : F.MvPolynomialEvalCondition) {N : ℕ}
    {G : (Fin (N + 1) → Y) → ℂ} (hG : (existsSubalgebraAlgebraicIndependent F (N + 1)).OpensDifferentiableAtToMulData G) {z : Y} (hz : z ∈ F.Ω) :
    (existsSubalgebraAlgebraicIndependent F N).OpensDifferentiableAtToMulData fun y' => G (Fin.cons z y') := by
  intro O σ h
  obtain ⟨valuationSubringRatFunc_4, τ, h₀, hSubalgebraEqSubmodule, hτ, -⟩ := existsFderivIdentityDifferentiableOn l hF hz
  have hd := hG _ _ (tailGtCons h₀ h)
  let L : Space N → Space (N + 1) := fun ξ => Fin.cons (F.p z 0) ξ
  have hL : Differentiable ℂ L := by
    refine differentiable_pi.2 fun j => Fin.cases ?_ (fun k => ?_) j
    · simp [L]
    · simpa [L] using differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin N => ℂ) k
  refine (hd.comp hL.differentiableOn fun ξ hξ => ?_).congr fun ξ hξ => ?_
  · simp only [L, Set.mem_ofPred_eq, Fin.cons_zero, Fin.tail_cons, tailGt_6]
    exact ⟨hSubalgebraEqSubmodule, hξ⟩
  · simp [L, tailGt_6, hτ]


theorem subsetMemPi {F : SpaceMvPolynomialIsCoveringMapOnData Y 1} (hF : F.MvPolynomialEvalCondition) (N : ℕ) (ξ : Space N) :
    ((existsSubalgebraAlgebraicIndependent F N).detLogIff ξ).Finite := by
  refine (Set.Finite.pi (t := fun j => F.detLogIff (fun _ => ξ j)) fun j => hF.2.2.2 _).subset ?_
  intro y hy
  simp only [Set.mem_pi, Set.mem_univ, true_implies]
  intro j
  exact iffMemInterIffMemPreimage.2 (iffMemInterIffMemOfPredEq.1 hy j)

theorem measurableGtSum_6 (l : ModelCondition) {F : SpaceMvPolynomialIsCoveringMapOnData Y 1} (hF : F.MvPolynomialEvalCondition) {f : Y → ℝ≥0∞}
    (hf : ContinuousOn f F.Ω) : Measurable fun ξ : Space 1 => ∑' x : F.detLogIff ξ, f x := by
  obtain ⟨⟨-, -, -, hμ⟩, -⟩ := l.mass 1 Y F hF
  let _ : MeasurableSpace F.Ω := borel F.Ω
  have _ : BorelSpace F.Ω := ⟨rfl⟩
  obtain ⟨μ, -, -, h⟩ := hμ
  exact (h f hf.domRestrict.measurable).1

theorem measurableGtSum_7 (l : ModelCondition) {F : SpaceMvPolynomialIsCoveringMapOnData Y 1} (hF : F.MvPolynomialEvalCondition) (N : ℕ)
    {g : (Fin N → Y) → ℝ≥0∞} (hg : ContinuousOn g (existsSubalgebraAlgebraicIndependent F N).Ω) :
    Measurable fun ξ : Space N => ∑' y : (existsSubalgebraAlgebraicIndependent F N).detLogIff ξ, g y := by
  classical
  obtain ⟨-, -, hconv, -⟩ := l.fderivIdentity_2 1 Y F hF
  set V : Set (Space N) := {ξ | ∀ j, MvPolynomial.eval (fun _ => ξ j) F.Δ ≠ 0} with hVdef
  have hD : IsOpen {η : Space 1 | MvPolynomial.eval η F.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval F.Δ) continuous_const
  have hcj : ∀ j : Fin N, Continuous fun ξ : Space N => (fun _ : Fin 1 => ξ j) :=
    fun j => continuous_pi fun _ => continuous_apply j
  have hV : IsOpen V := by
    have : V = ⋂ j, (fun ξ : Space N => (fun _ : Fin 1 => ξ j)) ⁻¹'
        {η : Space 1 | MvPolynomial.eval η F.Δ ≠ 0} := by
      ext ξ; simp [hVdef]
    rw [this]; exact isOpen_iInter_of_finite fun j => hD.preimage (hcj j)
  set Φ := fun ξ : Space N => ∑' y : (existsSubalgebraAlgebraicIndependent F N).detLogIff ξ, g y
  have hoff : ∀ ξ ∉ V, Φ ξ = 0 := by
    intro ξ hξ
    simp only [hVdef, Set.mem_ofPred_eq, not_forall, not_not] at hξ
    obtain ⟨j, hj⟩ := hξ
    refine ENNReal.tsum_eq_zero.2 fun y => absurd hj ?_
    have := iffMemInterIffMemOfPredEq.1 y.2 j
    rw [← this.2, tailGt_6]
    exact hF.2.1 _ this.1
  have hon : ContinuousOn Φ V := by
    refine continuousOn_of_locally_continuousOn fun ξ hξ => ?_
    have hr : ∀ j, ∃ r > 0, ball (fun _ : Fin 1 => ξ j) r ⊆
        {η : Space 1 | MvPolynomial.eval η F.Δ ≠ 0} :=
      fun j => Metric.isOpen_iff.1 hD _ (hξ j)
    choose r hr0 hRangeIdentity_4 using hr
    have hs : ∀ j, ∃ σ : Fin F.asIdealEqP → Space 1 → Y,
        (∀ i, F.IsOpenDifferentiableOnCondition (ball (fun _ => ξ j) (r j)) (σ i)) ∧
        ∀ η ∈ ball (fun _ : Fin 1 => ξ j) (r j), BijOn (fun i => σ i η) univ (F.detLogIff η) :=
      fun j => hconv _ isOpen_ball (convex_ball _ _) fun η hη => hRangeIdentity_4 j hη
    choose σ hσ hbij using hs
    set t : Set (Space N) := {η | ∀ j, (fun _ : Fin 1 => η j) ∈ ball (fun _ : Fin 1 => ξ j) (r j)}
      with htdef
    have ht : IsOpen t := by
      have : t = ⋂ j, (fun η : Space N => (fun _ : Fin 1 => η j)) ⁻¹'
          ball (fun _ : Fin 1 => ξ j) (r j) := by
        ext η; simp [htdef]
      rw [this]; exact isOpen_iInter_of_finite fun j => isOpen_ball.preimage (hcj j)
    have hMemBallSelfIdentity : ξ ∈ t := fun j => mem_ball_self (hr0 j)
    refine ⟨t, ht, hMemBallSelfIdentity, ?_⟩
    have heq : ∀ η ∈ t, Φ η = ∑ K : Fin N → Fin F.asIdealEqP,
        g (fun j => σ j (K j) (fun _ => η j)) := by
      intro η hη
      have hmem : ∀ K : Fin N → Fin F.asIdealEqP,
          (fun j => σ j (K j) (fun _ => η j)) ∈ (existsSubalgebraAlgebraicIndependent F N).detLogIff η := by
        intro K
        refine iffMemInterIffMemOfPredEq.2 fun j => ?_
        exact iffMemInterIffMemPreimage.1 ((hbij j _ (hη j)).mapsTo (Set.mem_univ (K j)))
      let e : (Fin N → Fin F.asIdealEqP) → (existsSubalgebraAlgebraicIndependent F N).detLogIff η := fun K => ⟨_, hmem K⟩
      have he : Function.Bijective e := by
        constructor
        · intro K K' hK
          funext j
          exact (hbij j _ (hη j)).injOn (Set.mem_univ _) (Set.mem_univ _)
            (congrFun (congrArg Subtype.val hK) j)
        · intro y
          have : ∀ j, ∃ k, σ j k (fun _ => η j) = y.1 j := by
            intro j
            obtain ⟨k, -, hk⟩ := (hbij j _ (hη j)).surjOn (iffMemInterIffMemPreimage.2 (iffMemInterIffMemOfPredEq.1 y.2 j))
            exact ⟨k, hk⟩
          choose K hK using this
          exact ⟨K, Subtype.ext (funext hK)⟩
      show ∑' y : (existsSubalgebraAlgebraicIndependent F N).detLogIff η, g y = _
      rw [← (Equiv.ofBijective e he).tsum_eq, tsum_fintype]
      rfl
    refine ContinuousOn.congr ?_ fun η hη => heq η hη.2
    refine (continuousOn_finsetSum _ fun K _ => ?_).mono Set.inter_subset_right
    refine hg.comp (continuousOn_pi.2 fun j => ?_) ?_
    · exact (hσ j (K j)).2.1.comp (hcj j).continuousOn (s := t) fun η hη => hη j
    · intro η hη j
      exact ((hσ j (K j)).2.2 _ (hη j)).1
  have : Φ = V.piecewise Φ 0 := by
    funext ξ
    by_cases h : ξ ∈ V
    · simp [Set.piecewise, h]
    · simp [Set.piecewise, h, hoff ξ h]
  show Measurable Φ
  rw [this]
  exact hon.measurable_piecewise continuousOn_const hV.measurableSet


theorem consIdentity_14 (F : SpaceMvPolynomialIsCoveringMapOnData Y 1) (N : ℕ) (t : ℂ) (ξ : Space N)
    (g : (Fin (N + 1) → Y) → ℝ≥0∞) :
    ∑' y : (existsSubalgebraAlgebraicIndependent F (N + 1)).detLogIff (Fin.cons t ξ), g y =
      ∑' y' : (existsSubalgebraAlgebraicIndependent F N).detLogIff ξ, ∑' y0Impl : F.detLogIff (fun _ => t), g (Fin.cons y0Impl y') := by
  let e : F.detLogIff (fun _ => t) × (existsSubalgebraAlgebraicIndependent F N).detLogIff ξ ≃ (existsSubalgebraAlgebraicIndependent F (N + 1)).detLogIff (Fin.cons t ξ) :=
    { toFun := fun p => ⟨Fin.cons p.1.1 p.2.1, iffMemInterIffMemOfPredEq.2 fun j => Fin.cases
        (by simpa using iffMemInterIffMemPreimage.1 p.1.2) (fun k => by simpa using iffMemInterIffMemOfPredEq.1 p.2.2 k) j⟩
      invFun := fun y => (⟨y.1 0, iffMemInterIffMemPreimage.2 (by simpa using iffMemInterIffMemOfPredEq.1 y.2 0)⟩,
        ⟨Fin.tail y.1, iffMemInterIffMemOfPredEq.2 fun k => by simpa [Fin.tail] using iffMemInterIffMemOfPredEq.1 y.2 k.succ⟩)
      left_inv := fun p => by ext <;> simp
      right_inv := fun y => by ext1; simp }
  rw [← e.tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
  rfl

theorem measurableEqCons (l : ModelCondition) {F : SpaceMvPolynomialIsCoveringMapOnData Y 1} (hF : F.MvPolynomialEvalCondition) (N : ℕ)
    {g : (Fin (N + 1) → Y) → ℝ≥0∞} (hg : ContinuousOn g (existsSubalgebraAlgebraicIndependent F (N + 1)).Ω) :
    Measurable (fun ξ : Space N => ∑' y' : (existsSubalgebraAlgebraicIndependent F N).detLogIff ξ,
      F.eNNRealLeMetric fun y0Impl => g (Fin.cons y0Impl y')) ∧
    (existsSubalgebraAlgebraicIndependent F (N + 1)).eNNRealLeMetric g =
      ∫⁻ ξ, ∑' y' : (existsSubalgebraAlgebraicIndependent F N).detLogIff ξ, F.eNNRealLeMetric fun y0Impl => g (Fin.cons y0Impl y') := by
  have hΦ := measurableGtSum_7 l hF (N + 1) hg
  set Φ := fun ξ : Space (N + 1) => ∑' y : (existsSubalgebraAlgebraicIndependent F (N + 1)).detLogIff ξ, g y with depInProof_147
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℂ) 0
  have hmp : MeasurePreserving e.symm ((volume : Measure ℂ).prod (volume : Measure (Space N)))
      volume := (volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℂ) 0).symm
  have he : ∀ t finiteIndexInProof, e.symm (t, finiteIndexInProof) = Fin.cons t finiteIndexInProof := fun t finiteIndexInProof => by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
  have hfu := volume_preserving_funUnique (Fin 1) ℂ
  have hinImpl : ∀ finiteIndexInProof, ∫⁻ t, Φ (e.symm (t, finiteIndexInProof)) =
      ∑' y' : (existsSubalgebraAlgebraicIndependent F N).detLogIff finiteIndexInProof, F.eNNRealLeMetric fun y0Impl => g (Fin.cons y0Impl y') := by
    intro finiteIndexInProof
    have : Countable ((existsSubalgebraAlgebraicIndependent F N).detLogIff finiteIndexInProof) := (subsetMemPi hF N finiteIndexInProof).countable.to_subtype
    simp_rw [he, depInProof_147, consIdentity_14]
    have hmeas : ∀ y' : (existsSubalgebraAlgebraicIndependent F N).detLogIff finiteIndexInProof,
        Measurable fun ξ : Space 1 => ∑' y0Impl : F.detLogIff ξ, g (Fin.cons y0Impl y'.1) := by
      intro y'
      have hcons : Continuous fun y0Impl : Y => (Fin.cons y0Impl y'.1 : Fin (N + 1) → Y) :=
        continuous_pi fun j =>
          Fin.cases (by simpa using continuous_id') (fun k => by simpa using continuous_const) j
      exact measurableGtSum_6 l hF (f := fun y0Impl => g (Fin.cons y0Impl y'.1)) (hg.comp hcons.continuousOn
        fun y0Impl hy0 => show ∀ j, _ ∈ F.Ω from fun j =>
          Fin.cases (by simpa using hy0) (fun k => by simpa using (iffMemInterIffMemOfPredEq.1 y'.2 k).1) j)
    have hc : Measurable fun t : ℂ => (fun _ : Fin 1 => t) :=
      (continuous_pi fun _ => continuous_id).measurable
    rw [lintegral_tsum (f := fun (y' : (existsSubalgebraAlgebraicIndependent F N).detLogIff finiteIndexInProof) (t : ℂ) =>
      ∑' y0Impl : F.detLogIff (fun _ => t), g (Fin.cons y0Impl y'.1))
      fun y' => ((hmeas y').comp hc).aemeasurable]
    congr 1; funext y'
    unfold SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric
    rw [← hfu.lintegral_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding]
    congr 1; funext ξ
    rw [show (fun _ : Fin 1 => (MeasurableEquiv.funUnique (Fin 1) ℂ) ξ) = ξ from subsingletonElimGt ξ]
  refine ⟨?_, ?_⟩
  · have := (hΦ.comp e.symm.measurable).lintegral_prod_left' (μ := (volume : Measure ℂ))
    simpa only [Function.comp_def, hinImpl] using this
  · have h1 : (existsSubalgebraAlgebraicIndependent F (N + 1)).eNNRealLeMetric g = ∫⁻ ξ, Φ ξ := rfl
    rw [h1, ← hmp.lintegral_comp_emb e.symm.measurableEmbedding Φ,
      lintegral_prod_symm' (fun z => Φ (e.symm z)) (hΦ.comp e.symm.measurable)]
    congr 1; funext finiteIndexInProof
    exact hinImpl finiteIndexInProof


theorem defaultIdentity (F : SpaceMvPolynomialIsCoveringMapOnData Y 1) (f : (Fin 0 → Y) → ℝ≥0∞) :
    (existsSubalgebraAlgebraicIndependent F 0).eNNRealLeMetric f = f default := by
  have hs : ∀ ξ : Space 0, (existsSubalgebraAlgebraicIndependent F 0).detLogIff ξ = univ := fun ξ => by
    ext y; simp [iffMemInterIffMemOfPredEq]
  unfold SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric
  simp only [tsum_subtype, hs, Set.indicator_univ, tsum_fintype, Fintype.sum_unique]
  rw [lintegral_const]
  simp [volume_pi]

theorem ordIdentity {X : Type} {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} {f f' : X → ℝ≥0∞}
    (h : ∀ x ∈ U.Ω, f x = f' x) : U.eNNRealLeMetric f = U.eNNRealLeMetric f' := by
  unfold SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric
  congr 1; funext ξ; congr 1; funext x; exact h x.1 x.2.1

theorem eNNRealEqSum {ι : Type} [Fintype ι] (c : ι → ℂ) :
    ENNReal.ofReal (detIdentity c) = ∑ i, ‖c i‖ₑ ^ 2 := by
  unfold detIdentity
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
  congr 1; funext i
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem starEqDetIdentity_5 (c : Fin g → ℂ) :
    (star c ⬝ᵥ (1 : Matrix (Fin g) (Fin g) ℂ).mulVec c).re = detIdentity c := by
  rw [Matrix.one_mulVec]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, detIdentity]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

theorem sumEqENNReal_6 {F : SpaceMvPolynomialIsCoveringMapOnData Y 1} {h : Fin g → Y → ℂ} (hb : PosDefENNRealCondition F h 1) (c : Fin g → ℂ) :
    F.eNNRealLeMetric (fun y => ‖∑ i, c i * h i y‖ₑ ^ 2) = ENNReal.ofReal (detIdentity c) := by
  rw [hb.2.2.2 c, starEqDetIdentity_5]

theorem continuousOnGtNorm_2 {X : Type} [TopologicalSpace X] {s : Set X} {f : X → ℂ} (hf : ContinuousOn f s) :
    ContinuousOn (fun x => ‖f x‖ₑ ^ 2) s :=
  (ENNReal.continuous_pow 2).comp_continuousOn hf.enorm

theorem sumGt_78 {F : SpaceMvPolynomialIsCoveringMapOnData Y 1} {h : Fin g → Y → ℂ} (hh : ∀ i, ContinuousOn (h i) F.Ω)
    (N : ℕ) (d : (Fin N → Fin g) → ℂ) :
    ContinuousOn (fun y : Fin N → Y => ∑ I, d I * ∏ j, h (I j) (y j)) (existsSubalgebraAlgebraicIndependent F N).Ω :=
  continuousOn_finsetSum _ fun I _ => continuousOn_const.mul (continuousOn_finsetProd _ fun j _ =>
    (hh (I j)).comp (continuous_apply j).continuousOn fun _ hy => hy j)

theorem argInlEqDeduction {M : Type} [AddCommMonoid M] {N : ℕ} (f : (Fin (N + 1) → Fin g) → M) :
    ∑ I, f I = ∑ i, ∑ I' : Fin N → Fin g, f (Fin.cons i I') := by
  rw [← (Fin.consEquiv fun _ => Fin g).sum_comp, Fintype.sum_prod_type]; rfl

theorem powerSeriesExpand {N : ℕ} (h : Fin g → Y → ℂ) (d : (Fin (N + 1) → Fin g) → ℂ) (y0Impl : Y)
    (y' : Fin N → Y) :
    ∑ I, d I * ∏ j, h (I j) ((Fin.cons y0Impl y' : Fin (N + 1) → Y) j) =
      ∑ i, (∑ I' : Fin N → Fin g, d (Fin.cons i I') * ∏ j, h (I' j) (y' j)) * h i y0Impl := by
  rw [argInlEqDeduction]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun I' _ => ?_
  rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring

theorem sumEqENNReal_5 (l : ModelCondition) {F : SpaceMvPolynomialIsCoveringMapOnData Y 1} (hF : F.MvPolynomialEvalCondition) {h : Fin g → Y → ℂ}
    (hb : PosDefENNRealCondition F h 1) : ∀ (N : ℕ) (d : (Fin N → Fin g) → ℂ),
    (existsSubalgebraAlgebraicIndependent F N).eNNRealLeMetric (fun y => ‖∑ I, d I * ∏ j, h (I j) (y j)‖ₑ ^ 2) = ENNReal.ofReal (detIdentity d)
  | 0, d => by
    rw [defaultIdentity, eNNRealEqSum]
    simp
  | N + 1, d => by
    have hh : ∀ i, ContinuousOn (h i) F.Ω := fun i =>
      (l.fderivIdentity_2 1 Y F hF).2.2.2.2.2.1 (h i) (hb.2.1 i)
    rw [(measurableEqCons l hF N (continuousOnGtNorm_2 (sumGt_78 hh (N + 1) d))).2]
    set c : Fin g → (Fin N → Y) → ℂ := fun i y' =>
      ∑ I' : Fin N → Fin g, d (Fin.cons i I') * ∏ j, h (I' j) (y' j) with hCEqAdd
    have hinImpl : ∀ y' : Fin N → Y,
        F.eNNRealLeMetric (fun y0Impl => ‖∑ I, d I * ∏ j, h (I j) ((Fin.cons y0Impl y' : Fin (N + 1) → Y) j)‖ₑ ^ 2)
          = ∑ i, ‖c i y'‖ₑ ^ 2 := by
      intro y'
      simp only [powerSeriesExpand]
      rw [← eNNRealEqSum, ← sumEqENNReal_6 hb]
    simp only [hinImpl]
    have hswap : ∀ ξ : Space N, ∑' y' : (existsSubalgebraAlgebraicIndependent F N).detLogIff ξ, ∑ i, ‖c i y'‖ₑ ^ 2 =
        ∑ i, ∑' y' : (existsSubalgebraAlgebraicIndependent F N).detLogIff ξ, ‖c i y'‖ₑ ^ 2 := fun ξ =>
      Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    simp only [hswap]
    rw [lintegral_finsetSum _ fun i _ =>
      measurableGtSum_7 l hF N (continuousOnGtNorm_2 (sumGt_78 hh N fun I' => d (Fin.cons i I')))]
    have hi : ∀ i, ∫⁻ ξ, ∑' y' : (existsSubalgebraAlgebraicIndependent F N).detLogIff ξ, ‖c i y'‖ₑ ^ 2 =
        ENNReal.ofReal (detIdentity fun I' => d (Fin.cons i I')) := fun i =>
      sumEqENNReal_5 l hF hb N fun I' => d (Fin.cons i I')
    refine (Finset.sum_congr rfl fun i _ => hi i).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (f := fun i => detIdentity fun I' => d (Fin.cons i I'))
      fun i _ => by unfold detIdentity; positivity]
    congr 1
    unfold detIdentity
    rw [argInlEqDeduction]


theorem pEqZero {F : SpaceMvPolynomialIsCoveringMapOnData Y 1} {h : Fin g → Y → ℂ} (hb : PosDefENNRealCondition F h 1) (c : Fin g → ℂ)
    (hc : ∀ y ∈ F.Ω, ∑ i, c i * h i y = 0) : c = 0 := by
  have h0 : F.eNNRealLeMetric (fun y => ‖∑ i, c i * h i y‖ₑ ^ 2) = 0 := by
    rw [ordIdentity (f' := fun _ => 0) fun y hy => by simp [hc y hy]]
    simp [SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric]
  rw [sumEqENNReal_6 hb, ENNReal.ofReal_eq_zero] at h0
  unfold detIdentity at h0
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖c i‖)).1
    (le_antisymm h0 (Finset.sum_nonneg fun i _ => sq_nonneg _))
  funext i
  simpa using h1 i (Finset.mem_univ i)

theorem pointsImpl {F : SpaceMvPolynomialIsCoveringMapOnData Y 1} {h : Fin g → Y → ℂ} (hb : PosDefENNRealCondition F h 1) :
    ∃ (k : ℕ) (z : Fin k → Y), (∀ m, z m ∈ F.Ω) ∧
      ∀ c : Fin g → ℂ, (∀ m, ∑ i, c i * h i (z m) = 0) → c = 0 := by
  classical
  let φ : F.Ω → (Fin g → ℂ) := fun y i => h i y
  obtain ⟨b, hbSImpl, hspanImpl, hli⟩ := exists_linearIndependent ℂ (Set.range φ)
  have : Finite b := hli.finite
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin b
  have hy : ∀ m : Fin k, ∃ y : F.Ω, φ y = (e.symm m).1 := fun m => hbSImpl (e.symm m).2
  choose y hy using hy
  refine ⟨k, fun m => (y m).1, fun m => (y m).2, fun c hc => pEqZero hb c fun x hx => ?_⟩
  have hb0Impl : ∀ v ∈ b, c ⬝ᵥ v = 0 := by
    intro v hvImpl
    have h1 := hc (e ⟨v, hvImpl⟩)
    have h2 := hy (e ⟨v, hvImpl⟩)
    rw [Equiv.symm_apply_apply] at h2
    have h2' : φ (y (e ⟨v, hvImpl⟩)) = v := h2
    rw [← h2']
    exact h1
  have hspImpl : ∀ v ∈ Submodule.span ℂ b, c ⬝ᵥ v = 0 := by
    intro v hvImpl
    induction hvImpl using Submodule.span_induction with
    | mem x hx => exact hb0Impl x hx
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]
  have hφ : φ ⟨x, hx⟩ ∈ Submodule.span ℂ b := by
    rw [hspanImpl]; exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
  exact hspImpl _ hφ

theorem sumIdentity_517 (l : ModelCondition) {F : SpaceMvPolynomialIsCoveringMapOnData Y 1} (hF : F.MvPolynomialEvalCondition) {h : Fin g → Y → ℂ}
    (hb : PosDefENNRealCondition F h 1) : ∀ (N : ℕ) (G : (Fin N → Y) → ℂ), (existsSubalgebraAlgebraicIndependent F N).OpensDifferentiableAtToMulData G →
    (existsSubalgebraAlgebraicIndependent F N).eNNRealLeMetric (fun y => ‖G y‖ₑ ^ 2) < ⊤ →
    ∃ d : (Fin N → Fin g) → ℂ, ∀ y ∈ (existsSubalgebraAlgebraicIndependent F N).Ω, G y = ∑ I, d I * ∏ j, h (I j) (y j)
  | 0, G, _, _ => ⟨fun _ => G default, fun y _ => by simp [Subsingleton.elim y default]⟩
  | N + 1, G, hG, hm => by
    classical
    obtain ⟨k, z, hz, hzi⟩ := pointsImpl hb
    let E : (Fin g → ℂ) →ₗ[ℂ] (Fin k → ℂ) := Matrix.mulVecLin (Matrix.of fun m i => h i (z m))
    have hVolumeBound : ∀ c m, E c m = ∑ i, c i * h i (z m) := fun c m => by
      simp [E, Matrix.mulVec, dotProduct, mul_comm]
    have hE : LinearMap.ker E = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro c hc
      exact hzi c fun m => by rw [← hVolumeBound, hc]; rfl
    obtain ⟨L, hL⟩ := E.exists_leftInverse_of_injective hE
    let A : Fin g → Fin k → ℂ := fun i m => L (fun j => if m = j then 1 else 0) i
    have locInProof_63 : ∀ w i, L w i = ∑ m, A i m * w m := by
      intro w i
      rw [LinearMap.pi_apply_eq_sum_univ L w]
      simp [A, Finset.sum_apply, mul_comm]
    let c : Fin g → (Fin N → Y) → ℂ := fun i y' => ∑ m, A i m * G (Fin.cons (z m) y')
    have hAlgebraMapLeT : ∀ y', (fun i => c i y') = L (fun m => G (Fin.cons (z m) y')) :=
      fun y' => funext fun i => (locInProof_63 _ i).symm
    have hTailInProof_4 : ∀ i, (existsSubalgebraAlgebraicIndependent F N).OpensDifferentiableAtToMulData (c i) := fun i =>
      elimGt_7 _ fun m => hfMulApply (cGt_3 _) (consGt_2 l hF hG (hz m))
    have hCoeffMemSubring : ContinuousOn (fun y => ‖G y‖ₑ ^ 2) (existsSubalgebraAlgebraicIndependent F (N + 1)).Ω :=
      continuousOnGtNorm_2 (continuousOnInProof_19 l hF hG)
    obtain ⟨hmeas, hBallMembership_7⟩ := measurableEqCons l hF N hCoeffMemSubring
    rw [hBallMembership_7] at hm
    have hae := ae_lt_top' hmeas.aemeasurable hm.ne
    have hgood : ∀ y' : Fin N → Y, y' ∈ (existsSubalgebraAlgebraicIndependent F N).Ω →
        F.eNNRealLeMetric (fun y0Impl => ‖G (Fin.cons y0Impl y')‖ₑ ^ 2) < ⊤ →
        ∀ y0Impl ∈ F.Ω, G (Fin.cons y0Impl y') = ∑ i, c i y' * h i y0Impl := by
      intro y' hy' hfin
      let f : Y → ℂ := fun y0Impl => if y0Impl ∈ F.Ω then G (Fin.cons y0Impl y') else 0
      have hf : f ∈ F.countableLeIntermediateField 0 := by
        refine ⟨fun O τ hτ => ?_, fun y0Impl hy0 => by simp [f, hy0], ?_⟩
        · refine (consGt_3 l hF hG hy' O τ hτ).congr fun ξ hξ => ?_
          simp [f, (hτ.2.2 ξ hξ).1]
        · simp only [Pi.zero_apply, neg_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one]
          refine lt_of_le_of_lt (le_of_eq ?_) hfin
          exact ordIdentity fun x hx => by simp [f, hx]
      obtain ⟨c', hc'⟩ := hb.2.2.1 f hf
      have hvalImpl : (fun m => G (Fin.cons (z m) y')) = E c' := by
        funext m
        have := hc' (z m) (hz m)
        simp only [f, hz m, ite_true] at this
        rw [this, hVolumeBound]
      have hcc : (fun i => c i y') = c' := by
        rw [hAlgebraMapLeT, hvalImpl, ← LinearMap.comp_apply, hL, LinearMap.id_apply]
      intro y0Impl hy0
      have := hc' y0Impl hy0
      simp only [f, hy0, ite_true] at this
      rw [this]
      exact Finset.sum_congr rfl fun i _ => by rw [← congrFun hcc i]
    have hallImpl : ∀ y' ∈ (existsSubalgebraAlgebraicIndependent F N).Ω, ∀ y0Impl ∈ F.Ω, G (Fin.cons y0Impl y') = ∑ i, c i y' * h i y0Impl := by
      intro y' hy' y0Impl hy0
      let D : (Fin N → Y) → ℂ := fun y' => G (Fin.cons y0Impl y') - ∑ i, c i y' * h i y0Impl
      have hD : (existsSubalgebraAlgebraicIndependent F N).OpensDifferentiableAtToMulData D :=
        subGt_11 (consGt_2 l hF hG hy0) (elimGt_7 _ fun i => hfMulApply (hTailInProof_4 i) (cGt_3 _))
      obtain ⟨O, σ, hs, hO, hσ, -⟩ := univIsOpenUnivMem l hF N y' hy'
      have hcont : ContinuousOn (D ∘ σ) O := (hD O σ hs).continuousOn
      set S := {ξ : Space N | ∑' y' : (existsSubalgebraAlgebraicIndependent F N).detLogIff ξ,
        F.eNNRealLeMetric (fun y0Impl => ‖G (Fin.cons y0Impl y')‖ₑ ^ 2) < ⊤} with hSdef
      have hzeroImpl : ∀ ξ ∈ O ∩ S, (D ∘ σ) ξ = 0 := by
        rintro ξ ⟨hValuationIdentity_10, hξ⟩
        have hmem : σ ξ ∈ (existsSubalgebraAlgebraicIndependent F N).detLogIff ξ := ⟨(hs.2.2 ξ hValuationIdentity_10).1, (hs.2.2 ξ hValuationIdentity_10).2⟩
        have hfin : F.eNNRealLeMetric (fun y0Impl => ‖G (Fin.cons y0Impl (σ ξ))‖ₑ ^ 2) < ⊤ :=
          lt_of_le_of_lt (ENNReal.le_tsum (f := fun y' : (existsSubalgebraAlgebraicIndependent F N).detLogIff ξ =>
            F.eNNRealLeMetric fun y0Impl => ‖G (Fin.cons y0Impl y'.1)‖ₑ ^ 2) ⟨σ ξ, hmem⟩) hξ
        simp [D, hgood (σ ξ) (hs.2.2 ξ hValuationIdentity_10).1 hfin y0Impl hy0]
      have hdenseImpl : Dense S := Measure.dense_of_ae hae
      have hclImpl : (existsSubalgebraAlgebraicIndependent F N).p y' ∈ closure (O ∩ S) := hdenseImpl.open_subset_closure_inter hs.1 hO
      have h1 := ((hcont _ hO).mono Set.inter_subset_left).mem_closure_image hclImpl
      have h2 : (D ∘ σ) '' (O ∩ S) ⊆ {0} := by
        rintro _ ⟨ξ, hξ, rfl⟩; exact hzeroImpl ξ hξ
      have h3 := closure_mono h2 h1
      rw [closure_singleton, Set.mem_singleton_iff, Function.comp_apply, hσ] at h3
      exact sub_eq_zero.1 h3
    have hcmImpl : ∀ i, (existsSubalgebraAlgebraicIndependent F N).eNNRealLeMetric (fun y' => ‖c i y'‖ₑ ^ 2) < ⊤ := by
      intro i
      refine lt_of_le_of_lt ?_ hm
      show ∫⁻ ξ, ∑' y' : (existsSubalgebraAlgebraicIndependent F N).detLogIff ξ, ‖c i y'‖ₑ ^ 2 ≤ _
      refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun y' => ?_
      have hy' : y'.1 ∈ (existsSubalgebraAlgebraicIndependent F N).Ω := fun j => (iffMemInterIffMemOfPredEq.1 y'.2 j).1
      rw [ordIdentity (f' := fun y0Impl => ‖∑ i, c i y'.1 * h i y0Impl‖ₑ ^ 2)
        fun y0Impl hy0 => by rw [hallImpl _ hy' _ hy0], sumEqENNReal_6 hb, eNNRealEqSum]
      exact Finset.single_le_sum (f := fun i => ‖c i y'.1‖ₑ ^ 2) (fun _ _ => bot_le)
        (Finset.mem_univ i)
    choose ddImpl hdd using fun i => sumIdentity_517 l hF hb N (c i) (hTailInProof_4 i) (hcmImpl i)
    refine ⟨fun I => ddImpl (I 0) (Fin.tail I), fun y hy => ?_⟩
    have hy' : Fin.tail y ∈ (existsSubalgebraAlgebraicIndependent F N).Ω := fun j => hy j.succ
    rw [← Fin.cons_self_tail y, hallImpl _ hy' _ (hy 0), powerSeriesExpand]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hdd i _ hy']
    simp

end algebraicClosureAlgebraMapMap

theorem algebraicClosureAlgebraMapMap : ModelConditionCondition_18 := by
  intro l g N Y _ F h hF hb
  exact ⟨algebraicClosureAlgebraMapMap.sumEqENNReal_5 l hF hb N,
    fun G hG hm => algebraicClosureAlgebraMapMap.sumIdentity_517 l hF hb N G hG hm⟩

end Arithmetic.MilnorWood.FormsL2Norm
