import P.MilnorWoodMethod.L2RiemannRoch.SaturationPointCount

noncomputable section

namespace Arithmetic.MilnorWood.CountImpl

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic (Space detIdentity)

namespace submoduleEnd

theorem filterUpwardsNormAddLe {F G : ℂ → ℂ} {a : ℤ} (hF : ArithmeticCountCondition F a) (hG : ArithmeticCountCondition G a) :
    ArithmeticCountCondition (F + G) a := by
  obtain ⟨c, hc⟩ := hF
  obtain ⟨d, hd⟩ := hG
  refine ⟨c + d, ?_⟩
  filter_upwards [hc, hd] with s h1 h2
  calc ‖(F + G) s‖ ≤ ‖F s‖ + ‖G s‖ := norm_add_le _ _
    _ ≤ c * ‖s‖ ^ a + d * ‖s‖ ^ a := add_le_add h1 h2
    _ = (c + d) * ‖s‖ ^ a := by ring

theorem filterUpwardsSmulApply {F : ℂ → ℂ} {a : ℤ} (c : ℂ) (hF : ArithmeticCountCondition F a) : ArithmeticCountCondition (c • F) a := by
  obtain ⟨d, hd⟩ := hF
  refine ⟨‖c‖ * d, ?_⟩
  filter_upwards [hd] with s h
  rw [Pi.smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

theorem filterEventually_2 (a : ℤ) : ArithmeticCountCondition 0 a := ⟨0, Filter.Eventually.of_forall fun s => by simp⟩

theorem normLeOneInProof_13 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ≤ 1 := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0 : ℂ) one_pos)]
    with s hs
  simpa using hs

theorem maxFilterUpwards_3 {F : ℂ → ℂ} {a b : ℤ} (hF : ArithmeticCountCondition F a) (h : b ≤ a) : ArithmeticCountCondition F b := by
  obtain ⟨c, hc⟩ := hF
  refine ⟨max c 0, ?_⟩
  filter_upwards [hc, normLeOneInProof_13, self_mem_nhdsWithin] with s hs hs1 hs0
  have hpos : 0 < ‖s‖ := norm_pos_iff.2 hs0
  calc ‖F s‖ ≤ c * ‖s‖ ^ a := hs
    _ ≤ max c 0 * ‖s‖ ^ a :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg hpos.le _)
    _ ≤ max c 0 * ‖s‖ ^ b :=
        mul_le_mul_of_nonneg_left (zpow_le_zpow_right_of_le_one₀ hpos hs1 h) (le_max_right _ _)

theorem filterUpwardsInProof_4 {F G : ℂ → ℂ} {a : ℤ} (hF : ArithmeticCountCondition F a)
    (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), F s = G s) : ArithmeticCountCondition G a := by
  obtain ⟨c, hc⟩ := hF
  exact ⟨c, by filter_upwards [hc, h] with s h1 h2; rwa [← h2]⟩

theorem addGt_15 {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} {f g : X → ℂ}
    (hf : U.OpensDifferentiableAtToMulData f) (hg : U.OpensDifferentiableAtToMulData g) : U.OpensDifferentiableAtToMulData (f + g) :=
  fun O σ h => (hf O σ h).add (hg O σ h)

theorem constSmul_2 {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} {f : X → ℂ} (c : ℂ)
    (hf : U.OpensDifferentiableAtToMulData f) : U.OpensDifferentiableAtToMulData (c • f) :=
  fun O σ h => (hf O σ h).const_smul c

theorem differentiableOnConstGt_3 {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} : U.OpensDifferentiableAtToMulData 0 :=
  fun _ _ _ => differentiableOn_const 0

def subringMvPowerSeries_6 {X : Type} [TopologicalSpace X] (C : SpaceMvPolynomialIsCoveringMapOnData X 1) {k : ℕ} (β : Fin k → Option ℂ)
    (e : Fin k → ℕ) (σ : Fin k → ℂ → X) (ν : Fin k → ℤ) (m : ℤ) : Submodule ℂ (X → ℂ) where
  carrier := elimInProof_72 C β e σ ν m
  add_mem' := fun {f g} hf hg => ⟨addGt_15 hf.1 hg.1, fun x hx => by simp [hf.2.1 x hx, hg.2.1 x hx],
    fun i => filterUpwardsNormAddLe (hf.2.2 i) (hg.2.2 i)⟩
  zero_mem' := ⟨differentiableOnConstGt_3, fun _ _ => rfl, fun _ => filterEventually_2 _⟩
  smul_mem' := fun c f hf => ⟨constSmul_2 c hf.1, fun x hx => by simp [hf.2.1 x hx],
    fun i => filterUpwardsSmulApply c (hf.2.2 i)⟩

theorem iffIff_5 {X : Type} [TopologicalSpace X] {C : SpaceMvPolynomialIsCoveringMapOnData X 1} {k : ℕ} {β : Fin k → Option ℂ}
    {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {ν : Fin k → ℤ} {m : ℤ} {f : X → ℂ} :
    f ∈ subringMvPowerSeries_6 C β e σ ν m ↔ f ∈ elimInProof_72 C β e σ ν m := Iff.rfl

theorem monotoneInProof_71 {X : Type} [TopologicalSpace X] {C : SpaceMvPolynomialIsCoveringMapOnData X 1} {k : ℕ} {β : Fin k → Option ℂ}
    {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {ν : Fin k → ℤ} : Monotone (subringMvPowerSeries_6 C β e σ ν) := by
  intro m m' h f hf
  refine ⟨hf.1, hf.2.1, fun i => maxFilterUpwards_3 (hf.2.2 i) ?_⟩
  cases β i with
  | none => simp only [Option.elim]; nlinarith [(Int.natCast_nonneg (e i))]
  | some _ => simp [Option.elim]

section GeometricPoint
variable {X : Type} [TopologicalSpace X] {C : SpaceMvPolynomialIsCoveringMapOnData X 1} {k : ℕ} {β : Fin k → Option ℂ}
  {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ} {ν : Fin k → ℤ}

theorem sMembership_17 {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) : arithmeticInProof_5 e r ∈ 𝓝[≠] (0 : ℂ) := by
  have h1 : {s : ℂ | ‖s‖ ^ e < r} ∈ 𝓝 (0 : ℂ) := by
    apply IsOpen.mem_nhds
    · exact isOpen_lt (continuous_norm.pow e) continuous_const
    · simp [zero_pow he.ne', hr]
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with s h1 h2
  exact ⟨h2, h1⟩

theorem sDistinct_8 (hE : C.MvPolynomialEvalCondition_7 β e σ r) (i : Fin k) : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
    s ≠ 0 ∧ σ i s ∈ C.Ω ∧ C.p (σ i s) 0 = elimInProof_11 (β i) (e i) s := by
  filter_upwards [sMembership_17 (hE.2.2.1 i).1 hE.1] with s hs
  exact ⟨hs.1, (hE.2.2.1 i).2.2.2 s hs⟩

theorem filterUpwardsSelfMemNhdsWithin_2 {F G : ℂ → ℂ} {a b : ℤ} (hF : ArithmeticCountCondition F a) (hG : ArithmeticCountCondition G b) :
    ArithmeticCountCondition (F * G) (a + b) := by
  obtain ⟨c, hc⟩ := hF
  obtain ⟨d, hd⟩ := hG
  refine ⟨c * d, ?_⟩
  filter_upwards [hc, hd, self_mem_nhdsWithin] with s h1 h2 hs
  have hs' : ‖s‖ ≠ 0 := norm_ne_zero_iff.2 hs
  rw [Pi.mul_apply, norm_mul, zpow_add₀ hs']
  calc ‖F s‖ * ‖G s‖ ≤ (c * ‖s‖ ^ a) * (d * ‖s‖ ^ b) :=
        mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    _ = c * d * (‖s‖ ^ a * ‖s‖ ^ b) := by ring

theorem powGt_96 (n : ℤ) : ArithmeticCountCondition (fun s : ℂ => s ^ n) n :=
  ⟨1, Filter.Eventually.of_forall fun s => by simp [norm_zpow]⟩

theorem elimGt_51 (hE : C.MvPolynomialEvalCondition_7 β e σ r) (i : Fin k) :
    ArithmeticCountCondition ((fun x => C.p x 0) ∘ σ i) (-(β i).elim (e i : ℤ) fun _ => 0) := by
  cases hb : β i with
  | none =>
    refine filterUpwardsInProof_4 (powGt_96 (-(e i : ℤ))) ?_
    filter_upwards [sDistinct_8 hE i] with s hs
    simp [hs.2.2, elimInProof_11, hb, zpow_neg]
  | some b =>
    refine ⟨‖b‖ + 1, ?_⟩
    filter_upwards [sDistinct_8 hE i, normLeOneInProof_13] with s hs h1
    simp only [Option.elim, neg_zero, zpow_zero, mul_one, Function.comp_apply, hs.2.2, elimInProof_11,
      hb]
    calc ‖b + s ^ e i‖ ≤ ‖b‖ + ‖s‖ ^ e i := by rw [← norm_pow]; exact norm_add_le _ _
      _ ≤ ‖b‖ + 1 := by gcongr; exact pow_le_one₀ (norm_nonneg _) h1

theorem mulGt_95 {f : X → ℂ} (hf : C.OpensDifferentiableAtToMulData f) : C.OpensDifferentiableAtToMulData ((fun x => C.p x 0) * f) := by
  intro O σ' hs
  refine ((differentiable_apply (0 : Fin 1)).differentiableOn.mul (hf O σ' hs)).congr ?_
  intro ξ hξ
  simp [(hs.2.2 ξ hξ).2]

theorem mulMemAdd_27 (hE : C.MvPolynomialEvalCondition_7 β e σ r) {f : X → ℂ} {m : ℤ} (hf : f ∈ subringMvPowerSeries_6 C β e σ ν m) :
    (fun x => C.p x 0) * f ∈ subringMvPowerSeries_6 C β e σ ν (m + 1) := by
  refine ⟨mulGt_95 hf.1, fun x hx => by simp [hf.2.1 x hx], fun i => ?_⟩
  have h := filterUpwardsSelfMemNhdsWithin_2 (elimGt_51 hE i) (hf.2.2 i)
  cases hb : β i with
  | none =>
    simp only [hb, Option.elim] at h ⊢
    rw [show ν i - (m + 1) * (e i : ℤ) = -(e i : ℤ) + (ν i - m * e i) by ring]
    exact h
  | some b =>
    simp only [hb, Option.elim] at h ⊢
    rw [show ν i - 0 = -0 + (ν i - 0) by ring]
    exact h

theorem filterUpwardsPowGtGt (hE : C.MvPolynomialEvalCondition_7 β e σ r) (i : Fin k) (hb : β i = none) :
    ArithmeticCountCondition (fun s => (C.p (σ i s) 0)⁻¹) (e i : ℤ) := by
  refine filterUpwardsInProof_4 (powGt_96 (e i : ℤ)) ?_
  filter_upwards [sDistinct_8 hE i] with s hs
  simp [hs.2.2, elimInProof_11, hb]

theorem fMembership_35 (hE : C.MvPolynomialEvalCondition_7 β e σ r) {f : X → ℂ} {m m' : ℤ} (hf : f ∈ subringMvPowerSeries_6 C β e σ ν m')
    (h : (fun x => C.p x 0) * f ∈ subringMvPowerSeries_6 C β e σ ν (m + 1)) : f ∈ subringMvPowerSeries_6 C β e σ ν m := by
  refine ⟨hf.1, hf.2.1, fun i => ?_⟩
  cases hb : β i with
  | none =>
    have h1 := filterUpwardsSelfMemNhdsWithin_2 (filterUpwardsPowGtGt hE i hb) (h.2.2 i)
    simp only [hb, Option.elim] at h1 ⊢
    rw [show ν i - m * (e i : ℤ) = (e i : ℤ) + (ν i - (m + 1) * e i) by ring]
    refine filterUpwardsInProof_4 h1 ?_
    filter_upwards [sDistinct_8 hE i] with s hs
    have h0 : C.p (σ i s) 0 ≠ 0 := by
      rw [hs.2.2, hb]; simp [elimInProof_11, hs.1]
    simp only [Pi.mul_apply, Function.comp_apply]
    field_simp
  | some b =>
    have h1 := hf.2.2 i
    simp only [hb, Option.elim] at h1 ⊢
    exact h1

theorem isOpenLtContinuousNormMem {e₀ : ℕ} {r₀ : ℝ} (he : 0 < e₀) (hr : 0 < r₀) :
    arithmeticInProof_5 e₀ r₀ ∈ 𝓝[≠] (0 : ℂ) := by
  have h1 : {s : ℂ | ‖s‖ ^ e₀ < r₀} ∈ 𝓝 (0 : ℂ) :=
    (isOpen_lt (continuous_norm.pow e₀) continuous_const).mem_nhds
      (by simp [zero_pow he.ne', hr])
  filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with s hs hs0
  exact ⟨hs0, hs⟩

theorem normBoundInProof_166 (hE : C.MvPolynomialEvalCondition_7 β e σ r) {G : X → ℂ}
    (hlim : ∀ i, Tendsto (G ∘ σ i) (𝓝[≠] 0) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R ρ : ℝ, 0 < ρ ∧ ∀ x ∈ C.Ω, (R < ‖C.p x 0‖ ∨
      ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p x 0 - b‖ < ρ) → ‖G x‖ ≤ ε := by
  obtain ⟨hr, hroots, shrinkInProof, hcover⟩ := hE
  have logHeightLeFinrank : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ i, ‖G (σ i s)‖ ≤ ε :=
    Filter.eventually_all.2 fun i => ((hlim i).eventually
      (Metric.closedBall_mem_nhds (0 : ℂ) hε)).mono fun s hs => by simpa using hs
  obtain ⟨δ, hδ, hTotalDegreeLeS⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 logHeightLeFinrank)
  set δ' := min δ 1 with liftDerivationOfKerEqSpanCoord
  have hValueNonneg_5 : 0 < δ' := lt_min hδ one_pos
  have hOneBound_50 : δ' ≤ 1 := min_le_right _ _
  set E := ∑ i, e i with hBallIdentity_2
  set q := δ' ^ E with rangePolynomial_2
  have hq : 0 < q := pow_pos hValueNonneg_5 _
  refine ⟨max q⁻¹ r⁻¹, min q r, lt_min hq hr, fun x hx hcondImpl => ?_⟩
  have hCoeffIdentity_22 : r⁻¹ < ‖C.p x 0‖ ∨
      ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p x 0 - b‖ < r := by
    rcases hcondImpl with h | ⟨b, hb, h⟩
    · exact Or.inl (lt_of_le_of_lt (le_max_right _ _) h)
    · exact Or.inr ⟨b, hb, lt_of_lt_of_le h (min_le_right _ _)⟩
  obtain ⟨⟨i, s⟩, ⟨hs, hsx⟩, -⟩ := hcover x hx hCoeffIdentity_22
  simp only at hs hsx
  obtain ⟨he, hβ, -, hσ⟩ := shrinkInProof i
  have hps := (hσ s hs).2
  rw [hsx] at hps
  have hSqrtPosIdentity : 0 < ‖s‖ ^ e i := pow_pos (norm_pos_iff.2 hs.1) _
  suffices hsq : ‖s‖ ^ e i < q by
    have hlt : ‖s‖ < δ' := by
      by_contra hgeImpl
      rw [not_lt] at hgeImpl
      have : q ≤ ‖s‖ ^ e i := by
        calc q = δ' ^ E := rfl
          _ ≤ δ' ^ e i := pow_le_pow_of_le_one hValueNonneg_5.le hOneBound_50
              (Finset.single_le_sum (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i))
          _ ≤ ‖s‖ ^ e i := pow_le_pow_left₀ hValueNonneg_5.le hgeImpl _
      exact absurd hsq (not_lt.2 this)
    have := hTotalDegreeLeS (show dist s 0 < δ by simpa using lt_of_lt_of_le hlt (min_le_left _ _)) hs.1
    rw [← hsx]
    exact this i
  cases hbiImpl : β i with
  | none =>
    rw [hbiImpl] at hps
    simp only [elimInProof_11, Option.elim] at hps
    have hnorm : ‖C.p x 0‖ = (‖s‖ ^ e i)⁻¹ := by rw [hps, norm_inv, norm_pow]
    rcases hcondImpl with h | ⟨b, hb, h⟩
    · have : q⁻¹ < (‖s‖ ^ e i)⁻¹ := lt_of_le_of_lt (le_max_left _ _) (hnorm ▸ h)
      exact (inv_lt_inv₀ hq hSqrtPosIdentity).1 this
    · exfalso
      have hb' := (hroots b hb).1
      have h1 : ‖C.p x 0‖ ≤ ‖b‖ + ‖C.p x 0 - b‖ := by
        have := norm_add_le b (C.p x 0 - b)
        simpa using this
      have h2 : r⁻¹ < ‖C.p x 0‖ := by
        rw [hnorm]
        exact (inv_lt_inv₀ hr hSqrtPosIdentity).2 hs.2
      have h3 : ‖C.p x 0 - b‖ < r := lt_of_lt_of_le h (min_le_right _ _)
      linarith
  | some b' =>
    rw [hbiImpl] at hps
    simp only [elimInProof_11, Option.elim] at hps
    have hZpowNonneg_3 := hβ b' hbiImpl
    have hsr : ‖s‖ ^ e i < r := hs.2
    rcases hcondImpl with h | ⟨b, hb, h⟩
    · exfalso
      have h1 : ‖C.p x 0‖ ≤ ‖b'‖ + ‖s‖ ^ e i := by
        rw [hps, ← norm_pow]
        exact norm_add_le _ _
      have h2 := (hroots b' hZpowNonneg_3).1
      have h3 : r⁻¹ ≤ max q⁻¹ r⁻¹ := le_max_right _ _
      linarith
    · by_cases hbbImpl : b' = b
      · subst hbbImpl
        have : C.p x 0 - b' = s ^ e i := by rw [hps]; ring
        rw [this, norm_pow] at h
        exact lt_of_lt_of_le h (min_le_left _ _)
      · exfalso
        have h1 := (hroots b hb).2 b' hZpowNonneg_3 hbbImpl
        have h2 : ‖b' - b‖ ≤ ‖C.p x 0 - b‖ + ‖C.p x 0 - b'‖ := by
          calc ‖b' - b‖ = ‖(C.p x 0 - b) - (C.p x 0 - b')‖ := by ring_nf
            _ ≤ _ := norm_sub_le _ _
        have h3 : ‖C.p x 0 - b'‖ = ‖s‖ ^ e i := by rw [hps]; simp [norm_pow]
        have h4 : ‖C.p x 0 - b‖ < r := lt_of_lt_of_le h (min_le_right _ _)
        linarith

theorem differentiableAtGtSum_2 (L : ModelCondition) (hC : C.MvPolynomialEvalCondition) {G : X → ℂ} (hG : C.OpensDifferentiableAtToMulData G) (t : ℂ)
    (ht : MvPolynomial.eval (fun _ => t) C.Δ ≠ 0) :
    DifferentiableAt ℂ (fun t : ℂ => ∑ᶠ x ∈ C.detLogIff (fun _ => t), G x) t := by
  obtain ⟨-, -, hFderivIdentity_24, -⟩ := L.fderivIdentity_2 1 X C hC
  have hopen : IsOpen {ξ : Space 1 | MvPolynomial.eval ξ C.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (fun _ => t) ht
  obtain ⟨τ, hτ, hbij⟩ := hFderivIdentity_24 (Metric.ball (fun _ => t) ε) Metric.isOpen_ball
    (convex_ball _ _) (fun ξ hξ => hball hξ)
  have hembImpl : Continuous fun t' : ℂ => (fun _ : Fin 1 => t') := continuous_pi fun _ => continuous_id
  have valuationAlgebraMap_5 : ∀ᶠ t' in 𝓝 t, (fun _ : Fin 1 => t') ∈ Metric.ball (fun _ : Fin 1 => t) ε :=
    hembImpl.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
  have heq : (fun t' : ℂ => ∑ j, G (τ j (fun _ => t'))) =ᶠ[𝓝 t]
      fun t' => ∑ᶠ x ∈ C.detLogIff (fun _ => t'), G x := by
    filter_upwards [valuationAlgebraMap_5] with t' ht'
    rw [← finsum_mem_eq_of_bijOn (fun j => τ j (fun _ => t')) (hbij _ ht') (fun j _ => rfl),
      finsum_mem_univ, finsum_eq_sum_of_fintype]
  have hDifferentiableAtIdentity_19 : DifferentiableAt ℂ (fun t' : ℂ => (fun _ : Fin 1 => t')) t :=
    differentiableAt_pi.2 fun _ => differentiableAt_id
  have hsum : DifferentiableAt ℂ (fun t' : ℂ => ∑ j, G (τ j (fun _ => t'))) t := by
    have h := DifferentiableAt.sum (𝕜 := ℂ) (u := Finset.univ)
      (A := fun (j : Fin C.asIdealEqP) (t' : ℂ) => G (τ j (fun _ => t'))) (x := t) ?_
    · convert h using 1
      ext t'
      simp [Finset.sum_apply]
    intro j _
    have hd : DifferentiableAt ℂ (G ∘ τ j) (fun _ => t) :=
      (hG _ _ (hτ j)).differentiableAt (Metric.ball_mem_nhds _ hε)
    exact (DifferentiableAt.comp (g := G ∘ τ j) t hd hDifferentiableAtIdentity_19 :
      DifferentiableAt ℂ ((G ∘ τ j) ∘ fun t' : ℂ => (fun _ : Fin 1 => t')) t)
  exact hsum.congr_of_eventuallyEq heq.symm

theorem sumEqZero_46 (L : ModelCondition) (hC : C.MvPolynomialEvalCondition) (hE : C.MvPolynomialEvalCondition_7 β e σ r) {G : X → ℂ}
    (hG : C.OpensDifferentiableAtToMulData G) (hlim : ∀ i, Tendsto (G ∘ σ i) (𝓝[≠] 0) (𝓝 0)) (t : ℂ)
    (ht : MvPolynomial.eval (fun _ => t) C.Δ ≠ 0) :
    ∑ᶠ x ∈ C.detLogIff (fun _ => t), G x = 0 := by
  classical
  set subringInProof_7 : ℂ → ℂ := fun t => ∑ᶠ x ∈ C.detLogIff (fun _ => t), G x with hTr
  set T' : ℂ → ℂ := fun t => if MvPolynomial.eval (fun _ => t) C.Δ = 0 then 0 else subringInProof_7 t with hT'
  obtain ⟨-, hcard, -⟩ := L.fderivIdentity_2 1 X C hC
  have finsuppSingle_53 : ∀ ε > 0, ∃ R ρ : ℝ, 0 < ρ ∧ ∀ t, (R < ‖t‖ ∨
      ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖t - b‖ < ρ) → ‖T' t‖ ≤ C.asIdealEqP * ε := by
    intro ε hε
    obtain ⟨R, ρ, hρ, h⟩ := normBoundInProof_166 hE hlim hε
    refine ⟨R, ρ, hρ, fun t ht => ?_⟩
    simp only [hT']
    split_ifs with h0
    · simp only [norm_zero]; positivity
    · have hfin := hC.2.2.2 (fun _ => t)
      simp only [hTr]
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
      calc ‖∑ x ∈ hfin.toFinset, G x‖ ≤ ∑ x ∈ hfin.toFinset, ‖G x‖ := norm_sum_le _ _
        _ ≤ ∑ x ∈ hfin.toFinset, ε := Finset.sum_le_sum fun x hx => by
            rw [Set.Finite.mem_toFinset] at hx
            have hxp : C.p x = fun _ => t := hx.2
            apply h x hx.1
            simp only [hxp]
            exact ht
        _ = C.asIdealEqP * ε := by
            rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card _ hfin, hcard _ h0]
  have hopen : IsOpen {t : ℂ | MvPolynomial.eval (fun _ => t) C.Δ ≠ 0} :=
    isOpen_ne_fun ((MvPolynomial.continuous_eval _).comp (continuous_pi fun _ => continuous_id))
      continuous_const
  have hDifferentiableAtEqBy_4 : ∀ t, MvPolynomial.eval (fun _ => t) C.Δ ≠ 0 → DifferentiableAt ℂ T' t := by
    intro t ht
    refine (differentiableAtGtSum_2 L hC hG t ht).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds ht] with t' ht'
    simp [hT', ht', hTr]
  have hValuationIdentity : ∀ ε > (0 : ℝ), (C.asIdealEqP : ℝ) * (ε / (C.asIdealEqP + 1)) < ε := by
    intro ε hε
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have hContinuousAtEqBy : ∀ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 → ContinuousAt T' b := by
    intro b hb
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨R, ρ, hρ, h⟩ := finsuppSingle_53 (ε / (C.asIdealEqP + 1)) (by positivity)
    refine ⟨ρ, hρ, fun t ht => ?_⟩
    have hb0Impl : T' b = 0 := by simp [hT', hb]
    rw [hb0Impl, dist_zero_right]
    exact lt_of_le_of_lt (h t (Or.inr ⟨b, hb, by rwa [dist_eq_norm] at ht⟩)) (hValuationIdentity ε hε)
  have hdiff : Differentiable ℂ T' := by
    intro t
    by_cases ht : MvPolynomial.eval (fun _ => t) C.Δ = 0
    · have hr := hE.1
      have hball : Metric.ball t r ∈ 𝓝 t := Metric.ball_mem_nhds _ hr
      have hon : DifferentiableOn ℂ T' (Metric.ball t r \ {t}) := by
        intro t' ht'
        apply DifferentiableAt.differentiableWithinAt
        apply hDifferentiableAtEqBy_4
        intro h0
        have h1 := (hE.2.1 t ht).2 t' h0 (by simpa using ht'.2)
        have h2 : ‖t' - t‖ < r := by simpa [dist_eq_norm] using ht'.1
        linarith
      exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hball).1
        ⟨hon, hContinuousAtEqBy t ht⟩).differentiableAt hball
    · exact hDifferentiableAtEqBy_4 t ht
  have hTendstoEqBy_6 : Tendsto T' (cocompact ℂ) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨R, ρ, hρ, h⟩ := finsuppSingle_53 (ε / (C.asIdealEqP + 1)) (by positivity)
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with t ht
    rw [dist_zero_right]
    exact lt_of_le_of_lt (h t (Or.inl ht)) (hValuationIdentity ε hε)
  have h0 := hdiff.apply_eq_of_tendsto_cocompact t hTendstoEqBy_6
  simpa [hT', ht, hTr] using h0

theorem mvPolynomialNonneg_6 (P : MvPolynomial (Fin 1) ℂ) : ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℂ, 1 ≤ ‖t‖ →
    ‖MvPolynomial.eval (fun _ => t) P‖ ≤ A * ‖t‖ ^ P.totalDegree := by
  refine ⟨∑ d ∈ P.support, ‖P.coeff d‖,
    Finset.sum_nonneg fun _ _ => norm_nonneg _, fun t ht => ?_⟩
  rw [MvPolynomial.eval_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [Finset.prod_pow_eq_pow_sum, norm_pow]
  exact pow_le_pow_right₀ ht (MvPolynomial.le_totalDegree hd)

theorem differentiableGtMvPolynomial_3 (P : MvPolynomial (Fin 1) ℂ) :
    Differentiable ℂ fun ξ : Space 1 => MvPolynomial.eval ξ P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact fun ξ => (hp ξ).add (hq ξ)
  | mul_X p n hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact fun ξ => (hp ξ).mul (differentiable_apply n ξ)

theorem mvPolynomialLeNorm_3 (P : MvPolynomial (Fin 1) ℂ) (b : ℂ)
    (hb : MvPolynomial.eval (fun _ => b) P = 0) :
    ∃ A > 0, ∀ᶠ u in 𝓝 (0 : ℂ), ‖MvPolynomial.eval (fun _ => b + u) P‖ ≤ A * ‖u‖ := by
  have hd : Differentiable ℂ fun u : ℂ => MvPolynomial.eval (fun _ : Fin 1 => b + u) P :=
    (differentiableGtMvPolynomial_3 P).comp
      (differentiable_pi.2 fun _ => (differentiable_const b).add differentiable_id)
  obtain ⟨A, hA, hO⟩ := ((hd 0).hasFDerivAt.isBigO_sub).exists_pos
  refine ⟨A, hA, ?_⟩
  filter_upwards [hO.bound] with u hu
  simpa [hb] using hu

theorem tendstoDistinct_4 {F : ℂ → ℂ} {K : ℝ} {a : ℤ} (ha : 1 ≤ a)
    (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖F s‖ ≤ K * ‖s‖ ^ a) : Tendsto F (𝓝[≠] 0) (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun s : ℂ => |K| * ‖s‖) ?_ ?_
  · filter_upwards [h, normLeOneInProof_13, self_mem_nhdsWithin] with s hs hs1 hs0
    have hpos : 0 < ‖s‖ := norm_pos_iff.2 hs0
    calc ‖F s‖ ≤ K * ‖s‖ ^ a := hs
      _ ≤ |K| * ‖s‖ ^ a := mul_le_mul_of_nonneg_right (le_abs_self K) (zpow_nonneg hpos.le _)
      _ ≤ |K| * ‖s‖ ^ (1 : ℤ) := mul_le_mul_of_nonneg_left
          (zpow_le_zpow_right_of_le_one₀ hpos hs1 ha) (abs_nonneg K)
      _ = |K| * ‖s‖ := by rw [zpow_one]
  · have : Tendsto (fun s : ℂ => |K| * ‖s‖) (𝓝 0) (𝓝 (|K| * ‖(0 : ℂ)‖)) :=
      (continuous_const.mul continuous_norm).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds

theorem mvPolynomialLeNorm_6 (hE : C.MvPolynomialEvalCondition_7 β e σ r) {f h : X → ℂ} {K : ℝ} {c N : ℕ} {m : ℤ}
    (hf : f ∈ subringMvPowerSeries_6 C β e σ ν m) (hh : ∀ x ∈ C.Ω, ‖h x‖ ≤ 1 + K * (1 + ‖C.p x 0‖ ^ 2) ^ c)
    (i : Fin k) (b : ℂ) (hbiImpl : β i = some b) :
    ∃ K', ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      ‖f (σ i s) * (MvPolynomial.eval (C.p (σ i s)) C.Δ) ^ N * h (σ i s)‖ ≤
        K' * ‖s‖ ^ (ν i + N) := by
  obtain ⟨hr, -, shrinkInProof, -⟩ := hE
  obtain ⟨he, hβ, -, hσ⟩ := shrinkInProof i
  have hMvPolynomialIdentity_42 := hβ b hbiImpl
  obtain ⟨c₁, hc₁⟩ := hf.2.2 i
  rw [hbiImpl] at hc₁
  obtain ⟨A, hA, hEvalIdentity_10⟩ := mvPolynomialLeNorm_3 C.Δ b hMvPolynomialIdentity_42
  have htend : Tendsto (fun s : ℂ => s ^ e i) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun s : ℂ => s ^ e i) (𝓝 0) (𝓝 (0 ^ e i)) := (continuous_pow _).tendsto 0
    rw [zero_pow he.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  set H := 1 + |K| * (1 + (‖b‖ + 1) ^ 2) ^ c with hH
  refine ⟨max c₁ 0 * A ^ N * H, ?_⟩
  filter_upwards [hc₁, htend.eventually hEvalIdentity_10, isOpenLtContinuousNormMem he hr, normLeOneInProof_13,
    self_mem_nhdsWithin] with s hs1 hs2Impl hEquivIdentity hSBound_4 hs0
  have hpos : 0 < ‖s‖ := norm_pos_iff.2 hs0
  obtain ⟨mvPowerSeriesPderiv, hp⟩ := hσ s hEquivIdentity
  rw [hbiImpl] at hp
  simp only [elimInProof_11, Option.elim] at hp
  have hpx : C.p (σ i s) = fun _ => b + s ^ e i :=
    funext fun j => by rw [Fin.fin_one_eq_zero j, hp]
  have hfb : ‖f (σ i s)‖ ≤ max c₁ 0 * ‖s‖ ^ ν i := by
    simp only [Option.elim, sub_zero, Function.comp] at hs1
    exact hs1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg hpos.le _))
  have boundedDegree_143 : ‖MvPolynomial.eval (C.p (σ i s)) C.Δ‖ ≤ A * ‖s‖ := by
    rw [hpx]
    calc _ ≤ A * ‖s ^ e i‖ := hs2Impl
      _ ≤ A * ‖s‖ := by
        rw [norm_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hpos.le hSBound_4 he.ne') hA.le
  have coneInProof_47 : ‖h (σ i s)‖ ≤ H := by
    refine (hh _ mvPowerSeriesPderiv).trans ?_
    rw [hp]
    have h1 : ‖b + s ^ e i‖ ≤ ‖b‖ + 1 := by
      calc ‖b + s ^ e i‖ ≤ ‖b‖ + ‖s ^ e i‖ := norm_add_le _ _
        _ ≤ ‖b‖ + 1 := by rw [norm_pow]; gcongr; exact pow_le_one₀ hpos.le hSBound_4
    have h2 : (1 + ‖b + s ^ e i‖ ^ 2) ^ c ≤ (1 + (‖b‖ + 1) ^ 2) ^ c := by gcongr
    have h3 : K * (1 + ‖b + s ^ e i‖ ^ 2) ^ c ≤ |K| * (1 + (‖b‖ + 1) ^ 2) ^ c :=
      (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)).trans
        (mul_le_mul_of_nonneg_left h2 (abs_nonneg K))
    linarith
  rw [norm_mul, norm_mul, norm_pow, zpow_add₀ hpos.ne', zpow_natCast]
  calc ‖f (σ i s)‖ * ‖MvPolynomial.eval (C.p (σ i s)) C.Δ‖ ^ N * ‖h (σ i s)‖
      ≤ (max c₁ 0 * ‖s‖ ^ ν i) * (A * ‖s‖) ^ N * H := by gcongr
    _ = max c₁ 0 * A ^ N * H * (‖s‖ ^ ν i * ‖s‖ ^ N) := by ring

theorem powIdentity_940 (u : ℝ) (hu : 0 < u) (a : ℤ) (e₀ n : ℕ) :
    u ^ a * ((u ^ e₀)⁻¹) ^ n = u ^ (a - e₀ * n) := by
  rw [inv_pow, ← pow_mul, ← zpow_natCast u (e₀ * n), ← zpow_neg, ← zpow_add₀ hu.ne']
  congr 1

theorem mvPolynomialLeTotalDegree_28 (hE : C.MvPolynomialEvalCondition_7 β e σ r) {f h : X → ℂ} {K : ℝ} {c N : ℕ} {m : ℤ}
    (hf : f ∈ subringMvPowerSeries_6 C β e σ ν m) (hh : ∀ x ∈ C.Ω, ‖h x‖ ≤ 1 + K * (1 + ‖C.p x 0‖ ^ 2) ^ c)
    (i : Fin k) (hbiImpl : β i = none) :
    ∃ K', ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      ‖f (σ i s) * (MvPolynomial.eval (C.p (σ i s)) C.Δ) ^ N * h (σ i s)‖ ≤
        K' * ‖s‖ ^ (ν i - m * e i - e i * (C.Δ.totalDegree * N + 2 * c)) := by
  obtain ⟨hr, -, shrinkInProof, -⟩ := hE
  obtain ⟨he, -, -, hσ⟩ := shrinkInProof i
  obtain ⟨c₁, hc₁⟩ := hf.2.2 i
  rw [hbiImpl] at hc₁
  obtain ⟨A, hA, hAb⟩ := mvPolynomialNonneg_6 C.Δ
  set D := C.Δ.totalDegree with hD
  refine ⟨max c₁ 0 * A ^ N * (1 + |K| * 2 ^ c), ?_⟩
  filter_upwards [hc₁, isOpenLtContinuousNormMem he hr, normLeOneInProof_13, self_mem_nhdsWithin]
    with s hs1 hEquivIdentity hSBound_4 hs0
  have hpos : 0 < ‖s‖ := norm_pos_iff.2 hs0
  obtain ⟨mvPowerSeriesPderiv, hp⟩ := hσ s hEquivIdentity
  rw [hbiImpl] at hp
  simp only [elimInProof_11, Option.elim] at hp
  have hpx : C.p (σ i s) = fun _ => (s ^ e i)⁻¹ :=
    funext fun j => by rw [Fin.fin_one_eq_zero j, hp]
  set Tn := (‖s‖ ^ e i)⁻¹ with hTn
  have hNormEqNormInv : ‖(s ^ e i)⁻¹‖ = Tn := by rw [norm_inv, norm_pow]
  have hOneLeInvIdentity_2 : 1 ≤ Tn := one_le_inv₀ (pow_pos hpos _) |>.2 (pow_le_one₀ hpos.le hSBound_4)
  have hfb : ‖f (σ i s)‖ ≤ max c₁ 0 * ‖s‖ ^ (ν i - m * e i) := by
    simp only [Option.elim, Function.comp] at hs1
    exact hs1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg hpos.le _))
  have boundedDegree_143 : ‖MvPolynomial.eval (C.p (σ i s)) C.Δ‖ ≤ A * Tn ^ D := by
    rw [hpx, ← hNormEqNormInv]
    exact hAb _ (hNormEqNormInv ▸ hOneLeInvIdentity_2)
  have coneInProof_47 : ‖h (σ i s)‖ ≤ (1 + |K| * 2 ^ c) * Tn ^ (2 * c) := by
    refine (hh _ mvPowerSeriesPderiv).trans ?_
    rw [hp, hNormEqNormInv]
    have h1 : (1 + Tn ^ 2) ^ c ≤ 2 ^ c * Tn ^ (2 * c) := by
      rw [pow_mul, ← mul_pow]
      gcongr
      nlinarith
    have h2 : 1 ≤ Tn ^ (2 * c) := one_le_pow₀ hOneLeInvIdentity_2
    have h3 : K * (1 + Tn ^ 2) ^ c ≤ |K| * (2 ^ c * Tn ^ (2 * c)) :=
      (mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)).trans
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg K))
    nlinarith
  rw [norm_mul, norm_mul, norm_pow]
  calc ‖f (σ i s)‖ * ‖MvPolynomial.eval (C.p (σ i s)) C.Δ‖ ^ N * ‖h (σ i s)‖
      ≤ (max c₁ 0 * ‖s‖ ^ (ν i - m * e i)) * (A * Tn ^ D) ^ N *
          ((1 + |K| * 2 ^ c) * Tn ^ (2 * c)) := by gcongr
    _ = max c₁ 0 * A ^ N * (1 + |K| * 2 ^ c) *
          (‖s‖ ^ (ν i - m * e i) * Tn ^ (D * N + 2 * c)) := by ring
    _ = _ := by
      rw [hTn, powIdentity_940 _ hpos]
      push_cast
      ring_nf

theorem botIdentity_55 (L : ModelCondition) (S : TopologicalSpaceCondition_2) (hC : C.MvPolynomialEvalCondition) (hE : C.MvPolynomialEvalCondition_7 β e σ r) :
    ∃ m, subringMvPowerSeries_6 C β e σ ν m = ⊥ := by
  classical
  obtain ⟨c, hc⟩ := S 1 X C hC
  set D := C.Δ.totalDegree with hD
  set integerInProof_34 : ℕ := ∑ i, (ν i).natAbs with hLogHeightEqSumNonneg
  set N : ℕ := integerInProof_34 + 1 with hN
  refine ⟨-((2 * c + D * N + integerInProof_34 + 1 : ℕ) : ℤ), ?_⟩
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  funext x₀
  by_cases hx₀ : x₀ ∈ C.Ω
  swap
  · exact hf.2.1 x₀ hx₀
  obtain ⟨h, ⟨t2SpaceInProof_4, -, K, hK⟩, h1, h0⟩ := hc x₀ hx₀
  have hLogHeightEqFinrank : ∀ x ∈ C.Ω, ‖h x‖ ≤ 1 + K * (1 + ‖C.p x 0‖ ^ 2) ^ c := by
    intro x hx
    have := hK x hx
    have hα : Real.exp (((c : ℝ) • C.α) x) = (1 + ‖C.p x 0‖ ^ 2) ^ c := by
      simp only [Pi.smul_apply, smul_eq_mul, SpaceMvPolynomialIsCoveringMapOnData.α, Hyperbolic.detIdentity, Fin.sum_univ_one]
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
    rw [hα] at this
    nlinarith [sq_nonneg (‖h x‖ - 1), norm_nonneg (h x)]
  set G : X → ℂ := fun x => f x * (MvPolynomial.eval (C.p x) C.Δ) ^ N * h x with hG
  have hmodImpl := L.detIdentityZeroLeOne 1 X C hC
  have hByIdentity_704 : C.OpensDifferentiableAtToMulData G := by
    have isHomogeneousTotalDegree_4 : C.OpensDifferentiableAtToMulData fun x => MvPolynomial.eval (C.p x) C.Δ := (hmodImpl.1 C.Δ).1
    intro O τ hτ
    exact ((hf.1 O τ hτ).mul ((isHomogeneousTotalDegree_4 O τ hτ).pow N)).mul (t2SpaceInProof_4 O τ hτ)
  have hTendstoEqBy_5 : ∀ i, Tendsto (G ∘ σ i) (𝓝[≠] 0) (𝓝 0) := by
    intro i
    have hsle : (ν i).natAbs ≤ integerInProof_34 :=
      Finset.single_le_sum (f := fun i => (ν i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have hν : -((ν i).natAbs : ℤ) ≤ ν i := by
      rw [Int.natCast_natAbs]
      exact neg_abs_le _
    have hNatAbsIdentity_5 : ((ν i).natAbs : ℤ) ≤ integerInProof_34 := by exact_mod_cast hsle
    have he : 1 ≤ (e i : ℤ) := by exact_mod_cast (hE.2.2.1 i).1
    cases hbiImpl : β i with
    | none =>
      obtain ⟨K', hK'⟩ := mvPolynomialLeTotalDegree_28 (N := N) hE hf hLogHeightEqFinrank i hbiImpl
      refine tendstoDistinct_4 ?_ hK'
      have hprodImpl : ((integerInProof_34 : ℤ) + 1) ≤ ((integerInProof_34 : ℤ) + 1) * e i := by nlinarith
      have : ν i - (-((2 * c + D * N + integerInProof_34 + 1 : ℕ) : ℤ)) * e i - e i * (D * N + 2 * c) =
          ν i + ((integerInProof_34 : ℤ) + 1) * e i := by push_cast; ring
      rw [this]
      linarith
    | some b =>
      obtain ⟨K', hK'⟩ := mvPolynomialLeNorm_6 (N := N) hE hf hLogHeightEqFinrank i b hbiImpl
      refine tendstoDistinct_4 ?_ hK'
      linarith
  have hZpowNonneg : (fun _ : Fin 1 => C.p x₀ 0) = C.p x₀ :=
    funext fun j => by rw [Fin.fin_one_eq_zero j]
  have oneLeExpExp : MvPolynomial.eval (fun _ => C.p x₀ 0) C.Δ ≠ 0 := by
    rw [hZpowNonneg]; exact hC.2.1 x₀ hx₀
  have htrImpl := sumEqZero_46 L hC hE hByIdentity_704 hTendstoEqBy_5 (C.p x₀ 0) oneLeExpExp
  rw [hZpowNonneg] at htrImpl
  have hfin := hC.2.2.2 (C.p x₀)
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at htrImpl
  have hmem : x₀ ∈ hfin.toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨hx₀, rfl⟩
  rw [Finset.sum_eq_single x₀ (fun x hx hNeInProof => by
    rw [Set.Finite.mem_toFinset] at hx
    simp [hG, h0 x hx hNeInProof]) (fun h => absurd hmem h)] at htrImpl
  simp only [hG, h1, mul_one] at htrImpl
  have hNeInProof : (MvPolynomial.eval (C.p x₀) C.Δ) ^ N ≠ 0 := pow_ne_zero _ (hC.2.1 x₀ hx₀)
  simpa [hNeInProof] using htrImpl

theorem zMembership_33 {ρ : ℝ} {n : ℕ} (hn : 0 < n) {z : ℂ} (hz0Impl : z ≠ 0) (hz : ‖z‖ < min 1 ρ) :
    z ∈ arithmeticInProof_5 n ρ :=
  ⟨hz0Impl, (pow_le_of_le_one (norm_nonneg _) (hz.le.trans (min_le_left _ _)) hn.ne').trans_lt
    (hz.trans_le (min_le_right _ _))⟩

theorem sphereInclusion (hE : C.MvPolynomialEvalCondition_7 β e σ r) (i : Fin k) :
    sphere (0 : ℂ) (min (1 / 2) (r / 2)) ⊆ arithmeticInProof_5 (e i) r := by
  have hr := hE.1
  have he := (hE.2.2.1 i).1
  intro z hz
  have hz' : ‖z‖ = min (1 / 2) (r / 2) := by simpa using hz
  have hpos : 0 < min (1 / 2 : ℝ) (r / 2) := lt_min (by norm_num) (by linarith)
  refine zMembership_33 he (by rintro rfl; simp at hz'; linarith) ?_
  rw [hz']
  exact lt_min ((min_le_left _ _).trans_lt (by norm_num))
    ((min_le_right _ _).trans_lt (by linarith))

theorem continuousOnGtSphere_2 (L : ModelCondition) (hC : C.MvPolynomialEvalCondition) (hE : C.MvPolynomialEvalCondition_7 β e σ r) {f : X → ℂ} (hf : C.OpensDifferentiableAtToMulData f)
    (i : Fin k) (μ : ℤ) (j : ℕ) :
    ContinuousOn (fun z : ℂ => (z - 0)⁻¹ ^ j • (z - 0)⁻¹ • (z ^ (-μ) * f (σ i z)))
      (sphere 0 (min (1 / 2) (r / 2))) := by
  have hsub := sphereInclusion hE i
  have hNeInProof : ∀ z ∈ sphere (0 : ℂ) (min (1 / 2) (r / 2)), z ≠ 0 := fun z hz => (hsub hz).1
  have h1 : ContinuousOn (fun z : ℂ => (z - 0)⁻¹) (sphere 0 (min (1 / 2) (r / 2))) :=
    (continuousOn_id.sub continuousOn_const).inv₀ (fun z hz => by simpa using hNeInProof z hz)
  have h2 : ContinuousOn (fun z : ℂ => z ^ (-μ)) (sphere 0 (min (1 / 2) (r / 2))) :=
    continuousOn_id.zpow₀ _ (fun z hz => Or.inl (hNeInProof z hz))
  have h3 : ContinuousOn (f ∘ σ i) (sphere 0 (min (1 / 2) (r / 2))) :=
    ((L.sliceInProof_2 X C k β e σ r hC hE).1 f i hf).continuousOn.mono hsub
  exact (h1.pow j).smul (h1.smul (h2.mul h3))

theorem minLtMin_7 (L : ModelCondition) (hC : C.MvPolynomialEvalCondition) (hE : C.MvPolynomialEvalCondition_7 β e σ r) {f : X → ℂ} (hf : C.OpensDifferentiableAtToMulData f)
    (i : Fin k) (μ : ℤ) (hμ : ArithmeticCountCondition (f ∘ σ i) μ)
    (h0 : ∀ j < e i, (∮ z in C(0, min (1 / 2) (r / 2)),
      (z - 0)⁻¹ ^ j • (z - 0)⁻¹ • (z ^ (-μ) * f (σ i z))) = 0) :
    ArithmeticCountCondition (f ∘ σ i) (μ + e i) := by
  have hr := hE.1
  have he := (hE.2.2.1 i).1
  have kInProof : 0 < min (1 / 2 : ℝ) (r / 2) := lt_min (by norm_num) (by linarith)
  have hRStrictBound : min (1 / 2 : ℝ) (r / 2) < min 1 r :=
    lt_min ((min_le_left _ _).trans_lt (by norm_num)) ((min_le_right _ _).trans_lt (by linarith))
  have hR0Impl : 0 < min 1 r := kInProof.trans hRStrictBound
  have hdiff := (L.sliceInProof_2 X C k β e σ r hC hE).1 f i hf
  set g : ℂ → ℂ := fun z => z ^ (-μ) * f (σ i z) with hg
  have hsub : ball (0 : ℂ) (min 1 r) \ {0} ⊆ arithmeticInProof_5 (e i) r := fun z hz =>
    zMembership_33 he hz.2 (mem_ball_zero_iff.1 hz.1)
  have hgd : DifferentiableOn ℂ g (ball 0 (min 1 r) \ {0}) := by
    intro z hz
    exact ((differentiableAt_zpow.2 (Or.inl hz.2)).differentiableWithinAt).mul
      ((hdiff z (hsub hz)).mono hsub)
  obtain ⟨c, hc⟩ := hμ
  have hbdImpl : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖g s‖ ≤ c := by
    filter_upwards [hc, self_mem_nhdsWithin] with s hs hs0
    have hpos : 0 < ‖s‖ := norm_pos_iff.2 hs0
    calc ‖g s‖ = ‖s‖ ^ (-μ) * ‖f (σ i s)‖ := by simp [hg, norm_zpow]
      _ ≤ ‖s‖ ^ (-μ) * (c * ‖s‖ ^ μ) := mul_le_mul_of_nonneg_left hs (zpow_nonneg hpos.le _)
      _ = c := by
        rw [zpow_neg, mul_comm c, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hpos.ne'), one_mul]
  obtain ⟨δ, hδ, hLeTransIdentity_47⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hbdImpl)
  set δ' := min δ (min 1 r)
  have hLe_2 : 0 < δ' := lt_min hδ hR0Impl
  have fIdentity := Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds (0 : ℂ) hLe_2)
    (hgd.mono (sdiff_subset_sdiff_left (ball_subset_ball (min_le_right _ _))))
    ⟨c, by
      rintro _ ⟨z, hz, rfl⟩
      exact hLeTransIdentity_47 (by
        rw [dist_zero_right]
        exact (mem_ball_zero_iff.1 hz.1).trans_le (min_le_left _ _)) hz.2⟩
  set G := Function.update g 0 (limUnder (𝓝[{(0 : ℂ)}ᶜ] 0) g) with hG
  have hFInProof : ∀ z, z ≠ 0 → G z = g z := fun z hz => Function.update_of_ne hz _ _
  have differentiableAtInProof_33 : DifferentiableOn ℂ G (closedBall 0 (min (1 / 2) (r / 2))) := by
    intro z hz
    have hLogLeR_2 : z ∈ ball (0 : ℂ) (min 1 r) :=
      mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt hRStrictBound)
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases hz0Impl : z = 0
    · subst hz0Impl
      exact fIdentity.differentiableAt (ball_mem_nhds _ hLe_2)
    · have hopen : IsOpen (ball (0 : ℂ) (min 1 r) \ {0}) := isOpen_ball.sdiff isClosed_singleton
      have hat := hgd.differentiableAt (hopen.mem_nhds ⟨hLogLeR_2, hz0Impl⟩)
      refine hat.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hz0Impl] with y hy
      exact hFInProof y hy
  have hps := differentiableAtInProof_33.hasFPowerSeriesOnBall (R := ⟨min (1 / 2) (r / 2), kInProof.le⟩) kInProof
  have hcoefImpl : ∀ n < e i, cauchyPowerSeries G 0 (min (1 / 2) (r / 2)) n = 0 := by
    intro n hn
    have hI : (∮ z in C(0, min (1 / 2) (r / 2)), (z - 0)⁻¹ ^ n • (z - 0)⁻¹ • G z) = 0 := by
      refine (circleIntegral.integral_congr kInProof.le fun z hz => ?_).trans (h0 n hn)
      have hz0Impl : z ≠ 0 := by
        rintro rfl
        simp at hz
        linarith
      simp only [hFInProof z hz0Impl, hg]
    simp only [cauchyPowerSeries, hI, smul_zero]
    ext
    simp
  have hHasFPowerSeriesAtIdentity : HasFPowerSeriesAt G (cauchyPowerSeries G 0 (min (1 / 2) (r / 2))) 0 :=
    hps.hasFPowerSeriesAt
  have nonnegativeLeMax : ∀ y, (cauchyPowerSeries G 0 (min (1 / 2) (r / 2))).partialSum (e i) y = 0 := by
    intro y
    simp only [FormalMultilinearSeries.partialSum]
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [hcoefImpl n (Finset.mem_range.1 hn)]
    rfl
  obtain ⟨K, hK⟩ := (hHasFPowerSeriesAtIdentity.isBigO_sub_partialSum_pow (e i)).bound
  refine ⟨K, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hK, self_mem_nhdsWithin] with s hs hs0
  have hs0Impl : s ≠ 0 := hs0
  have hpos : 0 < ‖s‖ := norm_pos_iff.2 hs0Impl
  simp only [nonnegativeLeMax, sub_zero, zero_add, norm_pow, norm_norm] at hs
  rw [hFInProof s hs0Impl] at hs
  have hfsImpl : f (σ i s) = s ^ μ * g s := by
    simp only [hg]
    rw [← mul_assoc, ← zpow_add₀ hs0Impl, add_neg_cancel, zpow_zero, one_mul]
  calc ‖(f ∘ σ i) s‖ = ‖s‖ ^ μ * ‖g s‖ := by
        rw [Function.comp_apply, hfsImpl, norm_mul, norm_zpow]
    _ ≤ ‖s‖ ^ μ * (K * ‖s‖ ^ e i) := mul_le_mul_of_nonneg_left hs (zpow_nonneg hpos.le _)
    _ = K * ‖s‖ ^ (μ + e i) := by
        rw [zpow_add₀ hpos.ne', zpow_natCast]
        ring

theorem existsMatrix_29 (L : ModelCondition) (hC : C.MvPolynomialEvalCondition) (hE : C.MvPolynomialEvalCondition_7 β e σ r) (m : ℤ) :
    ∃ matrixInProof_25 : subringMvPowerSeries_6 C β e σ ν (m + 1) →ₗ[ℂ] ((Σ i : {i : Fin k // β i = none}, Fin (e i.1)) → ℂ),
      ∀ f, matrixInProof_25 f = 0 → (f : X → ℂ) ∈ subringMvPowerSeries_6 C β e σ ν m := by
  have kInProof : (0 : ℝ) ≤ min (1 / 2) (r / 2) := le_min (by norm_num) (by linarith [hE.1])
  let μ : Fin k → ℤ := fun i => ν i - (m + 1) * e i
  have hint : ∀ f : X → ℂ, C.OpensDifferentiableAtToMulData f → ∀ i j, CircleIntegrable
      (fun z : ℂ => (z - 0)⁻¹ ^ j • (z - 0)⁻¹ • (z ^ (-μ i) * f (σ i z))) 0 (min (1 / 2) (r / 2)) :=
    fun f hf i j => (continuousOnGtSphere_2 L hC hE hf i _ j).circleIntegrable kInProof
  refine ⟨{ toFun := fun f q => ∮ z in C(0, min (1 / 2) (r / 2)),
              (z - 0)⁻¹ ^ (q.2 : ℕ) • (z - 0)⁻¹ • (z ^ (-μ q.1.1) * (f : X → ℂ) (σ q.1.1 z))
            map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro f g
    funext q
    simp only [Submodule.coe_add, Pi.add_apply, mul_add, smul_add]
    exact circleIntegral.integral_add (hint _ f.2.1 _ _) (hint _ g.2.1 _ _)
  · intro c f
    funext q
    show _ = c • (∮ z in C(0, min (1 / 2) (r / 2)), (z - 0)⁻¹ ^ (q.2 : ℕ) • (z - 0)⁻¹ •
      (z ^ (-μ q.1.1) * (f : X → ℂ) (σ q.1.1 z)))
    rw [← circleIntegral.integral_smul]
    congr 1
    funext z
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  · intro f hf
    have hf' : (f : X → ℂ) ∈ elimInProof_72 C β e σ ν (m + 1) := f.2
    refine ⟨hf'.1, hf'.2.1, fun i => ?_⟩
    have hfi := hf'.2.2 i
    cases hi : β i with
    | some b => simpa [hi] using hfi
    | none =>
      rw [hi] at hfi
      have := minLtMin_7 L hC hE hf'.1 i (μ i) (by simpa using hfi)
        (fun j hj => congrFun hf ⟨⟨i, hi⟩, ⟨j, hj⟩⟩)
      simp only [Option.elim]
      convert this using 2
      simp only [μ]
      ring

theorem cardIdentity_207 (L : ModelCondition) (hC : C.MvPolynomialEvalCondition) (hE : C.MvPolynomialEvalCondition_7 β e σ r) :
    Fintype.card (Σ i : {i : Fin k // β i = none}, Fin (e i.1)) = C.asIdealEqP := by
  classical
  have h := (L.sliceInProof_2 X C k β e σ r hC hE).2.2.2.2.2.1 none (fun c hc => by simp at hc)
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← h]
  exact (Finset.sum_subtype _ (by simp) _).symm

theorem differentiableGtMvPolynomial_5 (b : ℂ) (Q : MvPolynomial (Fin 1) ℂ) :
    Differentiable ℂ (fun u : ℂ => MvPolynomial.eval (fun _ => b + u) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact differentiable_const a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p n hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul ((differentiable_const b).add differentiable_id)

theorem mvPolynomialLeNorm_7 (b : ℂ) (Q : MvPolynomial (Fin 1) ℂ)
    (hb : MvPolynomial.eval (fun _ => b) Q = 0) (e : ℕ) (he : 0 < e) :
    ∃ A > 0, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖MvPolynomial.eval (fun _ => b + s ^ e) Q‖ ≤ A * ‖s‖ := by
  obtain ⟨A, hA, hMem_22⟩ := ((differentiableGtMvPolynomial_5 b Q).differentiableAt (x := 0)).isBigO_sub.exists_pos
  have ht : Tendsto (fun s : ℂ => s ^ e) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun s : ℂ => s ^ e) (𝓝 0) (𝓝 (0 ^ e)) := (continuous_pow e).tendsto 0
    rw [zero_pow he.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := (hMem_22.comp_tendsto ht).bound
  refine ⟨A, hA, ?_⟩
  filter_upwards [h2, normLeOneInProof_13] with s hs hs1
  simp only [Function.comp, add_zero, hb, sub_zero] at hs
  calc ‖MvPolynomial.eval (fun _ => b + s ^ e) Q‖ ≤ A * ‖s ^ e‖ := hs
    _ ≤ A * ‖s‖ := by
      gcongr
      rw [norm_pow]
      exact pow_le_of_le_one (norm_nonneg _) hs1 he.ne'

theorem existsContinuousAtNorm {F : ℂ → ℂ} (hF : MeromorphicAt F 0) : ∃ n : ℕ, ArithmeticCountCondition F (-(n : ℤ)) := by
  obtain ⟨n, hn⟩ := hF
  obtain ⟨B, hB⟩ : ∃ B, ∀ᶠ s in 𝓝 (0 : ℂ), ‖(s - 0) ^ n • F s‖ ≤ B :=
    ⟨_, (hn.continuousAt.norm.eventually (eventually_lt_nhds (lt_add_one _))).mono
      fun s hs => hs.le⟩
  refine ⟨n, B, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hB, self_mem_nhdsWithin] with s hs hs0
  have hpos : 0 < ‖s‖ := norm_pos_iff.2 hs0
  rw [sub_zero, norm_smul, norm_pow] at hs
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos n)]
  linarith [mul_comm (‖s‖ ^ n) ‖F s‖]

theorem sMembership_48 {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ arithmeticInProof_5 e r := by
  have hc : Tendsto (fun s : ℂ => ‖s‖ ^ e) (𝓝 0) (𝓝 (‖(0 : ℂ)‖ ^ e)) :=
    ((continuous_norm.pow e).tendsto 0)
  rw [norm_zero, zero_pow he.ne'] at hc
  filter_upwards [nhdsWithin_le_nhds (hc.eventually (eventually_lt_nhds hr)), self_mem_nhdsWithin]
    with s hs hs0
  exact ⟨hs0, hs⟩

theorem valueEqZero_1039 (L : ModelCondition) (S : TopologicalSpaceCondition_2) (hC : C.MvPolynomialEvalCondition) (hE : C.MvPolynomialEvalCondition_7 β e σ r)
    (x₀ : X) (hx₀ : x₀ ∈ C.Ω) : ∃ m g, g ∈ subringMvPowerSeries_6 C β e σ ν m ∧ g x₀ = 1 ∧
      ∀ x ∈ C.detLogIff (C.p x₀), x ≠ x₀ → g x = 0 := by
  classical
  obtain ⟨c, hc⟩ := S 1 X C hC
  obtain ⟨h, hh, hMatrixIdentity_237, hNeZeroOfMemUnitSphereDistinct⟩ := hc x₀ hx₀
  obtain ⟨hQ, hring, -, -, -, -, hα, -⟩ := L.detIdentityZeroLeOne 1 X C hC
  have primeFactorsInProof_6 : C.ContinuousOnClosedBallCondition ((c : ℝ) • C.α) := Submodule.smul_mem _ _ (Submodule.subset_span hα)
  have hInrIdentity_8 : C.MvPolynomialEvalCondition_3 h := ((L.sliceInProof 1 X C hC).2 _ primeFactorsInProof_6).2.2.1 h (Or.inr hh)
  set D : X → ℂ := fun x => MvPolynomial.eval (C.p x) C.Δ with hD
  set N : ℕ := ∑ i, (ν i).toNat with hN
  have hByIdentity_111 : ∀ i, ν i ≤ N := by
    intro i
    refine (Int.self_le_toNat _).trans ?_
    rw [hN]
    push_cast
    exact Finset.single_le_sum (f := fun i => ((ν i).toNat : ℤ)) (fun _ _ => by positivity)
      (Finset.mem_univ i)
  set F : X → ℂ := fun x => D x ^ N * h x with hF
  have hByIdentity_518 : C.MvPolynomialEvalCondition_3 F := by
    have h2 := (hring _ _ (hQ (C.Δ ^ N)) hInrIdentity_8).2
    convert h2 using 1
    ext x
    simp [F, D, map_pow]
  have hD0 : D x₀ ≠ 0 := hC.2.1 x₀ hx₀
  have shrinkInProof := L.sliceInProof_2 X C k β e σ r hC hE
  have hMeromorphicOnIdentity : ∀ i, MeromorphicAt (F ∘ σ i) 0 := (shrinkInProof.2.1 F hByIdentity_518.1).1 hByIdentity_518
  choose n hn using fun i => existsContinuousAtNorm (hMeromorphicOnIdentity i)
  refine ⟨∑ i, (((ν i).toNat + n i : ℕ) : ℤ), (D x₀ ^ N)⁻¹ • F,
    ⟨constSmul_2 _ hByIdentity_518.1, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    simp [F, hh.2.1 x hx]
  · intro i
    show ArithmeticCountCondition ((D x₀ ^ N)⁻¹ • (F ∘ σ i)) _
    refine filterUpwardsSmulApply _ ?_
    obtain ⟨he, hβ, -, hσ⟩ := hE.2.2.1 i
    cases hb : β i with
    | none =>
      simp only [Option.elim]
      refine maxFilterUpwards_3 (hn i) ?_
      set M : ℤ := ∑ j, (((ν j).toNat + n j : ℕ) : ℤ) with hMdefImpl
      have hm : (((ν i).toNat + n i : ℕ) : ℤ) ≤ M :=
        Finset.single_le_sum (f := fun j => (((ν j).toNat + n j : ℕ) : ℤ))
          (fun _ _ => by positivity) (Finset.mem_univ i)
      have hm0 : (0 : ℤ) ≤ M := Finset.sum_nonneg fun _ _ => by positivity
      have he1 : (1 : ℤ) ≤ e i := by exact_mod_cast he
      have hν := Int.self_le_toNat (ν i)
      have hcast : (((ν i).toNat + n i : ℕ) : ℤ) = ((ν i).toNat : ℤ) + (n i : ℤ) := by
        push_cast; ring
      have hprodImpl := mul_le_mul_of_nonneg_left he1 hm0
      linarith
    | some b =>
      simp only [Option.elim, sub_zero]
      refine maxFilterUpwards_3 ?_ (hByIdentity_111 i)
      have hMvPolynomialIdentity_42 : MvPolynomial.eval (fun _ => b) C.Δ = 0 := hβ b hb
      obtain ⟨A, hA, hAb⟩ := mvPolynomialLeNorm_7 b C.Δ hMvPolynomialIdentity_42 (e i) he
      obtain ⟨K, hK⟩ := hh.2.2
      set B : ℝ := max K 0 * Real.exp (c * Real.log (1 + (‖b‖ + 1) ^ 2)) with hB
      refine ⟨A ^ N * (1 + B), ?_⟩
      filter_upwards [hAb, sMembership_48 he hE.1, normLeOneInProof_13] with s hs1 hs2Impl hEquivIdentity
      obtain ⟨mvPowerSeriesPderiv, hp⟩ := hσ s hs2Impl
      rw [hb] at hp
      have hp' : C.p (σ i s) = fun _ => b + s ^ e i := by
        funext j
        rw [Subsingleton.elim j 0, hp]
        rfl
      have hDs : D (σ i s) = MvPolynomial.eval (fun _ => b + s ^ e i) C.Δ := by
        simp only [D, hp']
      have hnorm : ‖C.p (σ i s) 0‖ ≤ ‖b‖ + 1 := by
        rw [hp']
        calc ‖b + s ^ e i‖ ≤ ‖b‖ + ‖s ^ e i‖ := norm_add_le _ _
          _ ≤ ‖b‖ + 1 := by
            gcongr
            rw [norm_pow]
            exact pow_le_one₀ (norm_nonneg _) hEquivIdentity
      have hValuationIdentity_35 : C.α (σ i s) ≤ Real.log (1 + (‖b‖ + 1) ^ 2) := by
        simp only [SpaceMvPolynomialIsCoveringMapOnData.α, Hyperbolic.detIdentity, Fin.sum_univ_one]
        apply Real.log_le_log (by positivity)
        gcongr
      have hh2Impl : ‖h (σ i s)‖ ^ 2 ≤ B := by
        refine (hK _ mvPowerSeriesPderiv).trans ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        calc K * Real.exp (c * C.α (σ i s)) ≤ max K 0 * Real.exp (c * C.α (σ i s)) := by
              gcongr; exact le_max_left _ _
          _ ≤ B := by
              rw [hB]
              gcongr
      have hh1Impl : ‖h (σ i s)‖ ≤ 1 + B := by
        nlinarith [norm_nonneg (h (σ i s)), sq_nonneg (‖h (σ i s)‖ - 1)]
      simp only [Function.comp, F, norm_mul, norm_pow, zpow_natCast]
      rw [hDs]
      calc ‖MvPolynomial.eval (fun _ => b + s ^ e i) C.Δ‖ ^ N * ‖h (σ i s)‖
          ≤ (A * ‖s‖) ^ N * (1 + B) := by
            gcongr
          _ = A ^ N * (1 + B) * ‖s‖ ^ N := by ring
  · simp [F, hMatrixIdentity_237, hD0]
  · intro x hx hNeInProof
    simp [F, hNeZeroOfMemUnitSphereDistinct x hx hNeInProof]

theorem zeroPowNeMem {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    arithmeticInProof_5 e r ∈ 𝓝[≠] (0 : ℂ) := by
  have hc : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e < r := by
    have h0 : ‖(0 : ℂ)‖ ^ e < r := by simpa [zero_pow he.ne'] using hr
    exact (continuous_norm.pow e).continuousAt.eventually_lt continuousAt_const h0
  filter_upwards [nhdsWithin_le_nhds hc, self_mem_nhdsWithin] with s h1 h2
  exact ⟨h2, h1⟩

theorem maxFilterUpwards_2 {F G : ℂ → ℂ} {a b : ℤ} (K : ℝ) (hF : ArithmeticCountCondition F a)
    (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖G s‖ ≤ K * ‖F s‖ * ‖s‖ ^ (b - a)) : ArithmeticCountCondition G b := by
  obtain ⟨c, hc⟩ := hF
  refine ⟨max K 0 * c, ?_⟩
  filter_upwards [hc, h, self_mem_nhdsWithin] with s h1 h2 h3
  have hpos : 0 < ‖s‖ := norm_pos_iff.2 h3
  have hz : 0 ≤ ‖s‖ ^ (b - a) := zpow_nonneg hpos.le _
  calc ‖G s‖ ≤ K * ‖F s‖ * ‖s‖ ^ (b - a) := h2
    _ ≤ max K 0 * ‖F s‖ * ‖s‖ ^ (b - a) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (norm_nonneg _)) hz
    _ ≤ max K 0 * (c * ‖s‖ ^ a) * ‖s‖ ^ (b - a) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (le_max_right _ _)) hz
    _ = max K 0 * c * (‖s‖ ^ a * ‖s‖ ^ (b - a)) := by ring
    _ = max K 0 * c * ‖s‖ ^ b := by rw [← zpow_add₀ hpos.ne']; congr 2; ring

theorem mulIdentity_974 (hC : C.MvPolynomialEvalCondition) (hE : C.MvPolynomialEvalCondition_7 β e σ r) {z : ℂ}
    (hz : MvPolynomial.eval (fun _ => z) C.Δ = 0) {f : X → ℂ} {m : ℤ} (hf : f ∈ subringMvPowerSeries_6 C β e σ ν m)
    (h : ∀ i, β i = some z → ArithmeticCountCondition (f ∘ σ i) (ν i + e i)) :
    ∃ g ∈ subringMvPowerSeries_6 C β e σ ν m, ∀ x, f x = (C.p x 0 - z) * g x := by
  have hNeInProof : ∀ x ∈ C.Ω, C.p x 0 - z ≠ 0 := by
    intro x hx h0
    apply hC.2.1 x hx
    have : C.p x = fun _ => z := by
      funext j; rw [Subsingleton.elim j 0]; exact sub_eq_zero.1 h0
    rw [this]; exact hz
  refine ⟨fun x => f x / (C.p x 0 - z), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro O τ hτ
    have h0 : Differentiable ℂ (fun ξ : Space 1 => ξ 0) := by
      have := differentiable_pi.1 (differentiable_id (𝕜 := ℂ) (E := Space 1)) 0
      simpa using this
    have hlinImpl : DifferentiableOn ℂ (fun ξ : Space 1 => ξ 0 - z) O :=
      (h0.sub_const z).differentiableOn
    have hd : DifferentiableOn ℂ (fun ξ : Space 1 => f (τ ξ) * (ξ 0 - z)⁻¹) O := by
      refine (hf.1 O τ hτ).mul (hlinImpl.inv ?_)
      intro ξ hξ
      obtain ⟨h1, h2⟩ := hτ.2.2 ξ hξ
      have := hNeInProof _ h1
      rwa [h2] at this
    refine hd.congr fun ξ hξ => ?_
    obtain ⟨-, h2⟩ := hτ.2.2 ξ hξ
    simp only [Function.comp, h2, div_eq_mul_inv]
  · intro x hx; simp [hf.2.1 x hx]
  · intro i
    obtain ⟨he, -, -, hσ⟩ := hE.2.2.1 i
    have logHeightLeFinrank : ∀ᶠ s in 𝓝[≠] (0 : ℂ), σ i s ∈ C.Ω ∧ C.p (σ i s) 0 = elimInProof_11 (β i) (e i) s :=
      Filter.mem_of_superset (zeroPowNeMem he hE.1) fun s hs => hσ s hs
    have hfi := hf.2.2 i
    cases hb : β i with
    | none =>
      rw [hb] at hfi logHeightLeFinrank
      simp only [Option.elim] at hfi ⊢
      have hδ : (0 : ℝ) < 1 / (‖z‖ + 1) := by positivity
      refine maxFilterUpwards_2 1 hfi ?_
      filter_upwards [logHeightLeFinrank, normLeOneInProof_13, self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ)] with s h1 h2 h3 h4
      simp only [sub_self, zpow_zero, mul_one, one_mul, Function.comp, h1.2, elimInProof_11,
        Option.elim]
      have hs0 : 0 < ‖s‖ := norm_pos_iff.2 h3
      have h4Impl : ‖s‖ < 1 / (‖z‖ + 1) := by simpa using h4
      have hle : ‖s‖ ^ e i ≤ 1 / (‖z‖ + 1) :=
        (pow_le_of_le_one hs0.le h2 he.ne').trans h4Impl.le
      have hinv := one_div_le_one_div_of_le (pow_pos hs0 (e i)) hle
      simp only [one_div, inv_inv] at hinv
      have hden : 1 ≤ ‖(s ^ e i)⁻¹ - z‖ := by
        have := norm_sub_norm_le (s ^ e i)⁻¹ z
        rw [norm_inv, norm_pow] at this
        linarith
      rw [norm_div]
      exact div_le_self (norm_nonneg _) hden
    | some b =>
      rw [hb] at hfi logHeightLeFinrank
      simp only [Option.elim, sub_zero] at hfi ⊢
      by_cases hbz : b = z
      · subst hbz
        refine maxFilterUpwards_2 1 (h i hb) ?_
        filter_upwards [logHeightLeFinrank, self_mem_nhdsWithin] with s h1 h3
        have hs0 : 0 < ‖s‖ := norm_pos_iff.2 h3
        have hq : ν i - (ν i + (e i : ℤ)) = -(e i : ℤ) := by ring
        simp only [Function.comp, h1.2, elimInProof_11, Option.elim, add_sub_cancel_left, hq,
          zpow_neg, zpow_natCast, norm_div, norm_pow, one_mul]
        rw [div_eq_mul_inv]
      · have hNormEqNormPosIff_6 : 0 < ‖b - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hbz)
        have hδ : (0 : ℝ) < ‖b - z‖ / 2 := by positivity
        refine maxFilterUpwards_2 (2 / ‖b - z‖) hfi ?_
        filter_upwards [logHeightLeFinrank, normLeOneInProof_13, self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ)] with s h1 h2 h3 h4
        simp only [sub_self, zpow_zero, mul_one, Function.comp, h1.2, elimInProof_11, Option.elim]
        have hs0 : 0 < ‖s‖ := norm_pos_iff.2 h3
        have h4Impl : ‖s‖ < ‖b - z‖ / 2 := by simpa using h4
        have hle : ‖s ^ e i‖ ≤ ‖s‖ := by
          rw [norm_pow]; exact pow_le_of_le_one hs0.le h2 he.ne'
        have hden : ‖b - z‖ / 2 ≤ ‖b + s ^ e i - z‖ := by
          have := norm_sub_norm_le (b - z) (-(s ^ e i))
          rw [norm_neg, sub_neg_eq_add] at this
          have heq : b - z + s ^ e i = b + s ^ e i - z := by ring
          rw [heq] at this
          linarith
        rw [norm_div, div_le_iff₀ (hδ.trans_le hden)]
        calc ‖f (σ i s)‖ = 2 / ‖b - z‖ * ‖f (σ i s)‖ * (‖b - z‖ / 2) := by
              field_simp
          _ ≤ 2 / ‖b - z‖ * ‖f (σ i s)‖ * ‖b + s ^ e i - z‖ := by gcongr
  · intro x
    by_cases hx : x ∈ C.Ω
    · simp only
      rw [mul_div_cancel₀ _ (hNeInProof x hx)]
    · simp [hf.2.1 x hx]

theorem fMemSub (hE : C.MvPolynomialEvalCondition_7 β e σ r) {f : X → ℂ} {W : ℤ} (hf : f ∈ subringMvPowerSeries_6 C β e σ ν W)
    (h : ∀ i, β i = none → ArithmeticCountCondition (fun s => s ^ (W * e i) * f (σ i s)) (ν i + e i)) :
    f ∈ subringMvPowerSeries_6 C β e σ ν (W - 1) := by
  refine ⟨hf.1, hf.2.1, fun i => ?_⟩
  cases hb : β i with
  | none =>
    have h1 := filterUpwardsSelfMemNhdsWithin_2 (powGt_96 (-(W * e i))) (h i hb)
    simp only [Option.elim]
    rw [show ν i - (W - 1) * (e i : ℤ) = -(W * e i) + (ν i + e i) by ring]
    refine filterUpwardsInProof_4 h1 ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Pi.mul_apply, Function.comp_apply, zpow_neg]
    rw [← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hs), one_mul]
  | some b =>
    have h1 := hf.2.2 i
    simp only [hb, Option.elim] at h1 ⊢
    exact h1

theorem sumEqToNat (hE : C.MvPolynomialEvalCondition_7 β e σ r) {kkImpl : ℕ} (c : Fin kkImpl → ℂ) (b : Fin kkImpl → X → ℂ)
    (w : Fin kkImpl → ℤ) (W : ℤ) (hW : ∀ a, c a ≠ 0 → w a ≤ W) (i : Fin k) (hi : β i = none) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), (∑ a, c a • fun s => s ^ (w a * e i) * b a (σ i s)) s =
      s ^ (W * e i) * (∑ a, c a • ((fun x => C.p x 0) ^ (W - w a).toNat * b a)) (σ i s) := by
  filter_upwards [sDistinct_8 hE i] with s hs
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.pow_apply, hs.2.2,
    hi, elimInProof_11, Option.elim, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hca : c a = 0
  · simp [hca]
  have hj : (((W - w a).toNat : ℕ) : ℤ) = W - w a := Int.toNat_of_nonneg (sub_nonneg.2 (hW a hca))
  have key : s ^ (W * (e i : ℤ)) * ((s ^ e i)⁻¹) ^ (W - w a).toNat = s ^ (w a * (e i : ℤ)) := by
    rw [inv_pow, ← pow_mul, ← zpow_natCast s (e i * (W - w a).toNat), ← zpow_neg,
      ← zpow_add₀ hs.1]
    congr 1
    push_cast
    rw [hj]
    ring
  rw [← key]
  ring

theorem mvPolynomialNeZero_50 (hC : C.MvPolynomialEvalCondition) : ∃ ξ : Space 1, MvPolynomial.eval ξ C.Δ ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact hC.1 (MvPolynomial.funext fun x => by simp [h x])

def submoduleInProof_547 (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → X)
    (ν : Fin k → ℤ) : Submodule ℂ (X → ℂ) := ⨆ m : ℤ, subringMvPowerSeries_6 C β e σ ν m

theorem submoduleIff_64 {f : X → ℂ} : f ∈ submoduleInProof_547 C β e σ ν ↔ ∃ m, f ∈ subringMvPowerSeries_6 C β e σ ν m :=
  Submodule.mem_iSup_of_directed _ monotoneInProof_71.directed_le

theorem submoduleBound_91 (m : ℤ) : subringMvPowerSeries_6 C β e σ ν m ≤ submoduleInProof_547 C β e σ ν := le_iSup (subringMvPowerSeries_6 C β e σ ν) m

def Top (hE : C.MvPolynomialEvalCondition_7 β e σ r) : Module.End ℂ (submoduleInProof_547 C β e σ ν) where
  toFun f := ⟨(fun x => C.p x 0) * (f : X → ℂ), by
    obtain ⟨m, hm⟩ := submoduleIff_64.1 f.2
    exact submoduleIff_64.2 ⟨m + 1, mulMemAdd_27 hE hm⟩⟩
  map_add' f g := by ext x; simp [mul_add]
  map_smul' c f := by ext x; simp; ring

theorem topSubmodule_8 (hE : C.MvPolynomialEvalCondition_7 β e σ r) (n : ℕ) (f : submoduleInProof_547 C β e σ ν) :
    (((Top hE ^ n) f : submoduleInProof_547 C β e σ ν) : X → ℂ) = (fun x => C.p x 0 ^ n) * (f : X → ℂ) := by
  induction n with
  | zero => ext x; simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    ext x
    have h1 := congrFun ih x
    simp only [Pi.mul_apply] at h1
    change C.p x 0 * _ = _
    rw [h1]; simp only [Pi.mul_apply]; ring

theorem polynomialAeval_13 (hE : C.MvPolynomialEvalCondition_7 β e σ r) (P : Polynomial ℂ) (f : submoduleInProof_547 C β e σ ν) :
    ((Polynomial.aeval (Top hE) P f : submoduleInProof_547 C β e σ ν) : X → ℂ) =
      (fun x => P.eval (C.p x 0)) * (f : X → ℂ) := by
  ext x
  rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply, Submodule.coe_sum,
    Finset.sum_apply, Pi.mul_apply, Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, topSubmodule_8, Pi.mul_apply, smul_eq_mul]
  ring

end GeometricPoint

section AlgImpl
variable {M : Type} [AddCommGroup M] [Module ℂ M] (T : Module.End ℂ M) {kkImpl : ℕ} (b : Fin kkImpl → M)
  (w : Fin kkImpl → ℤ)

theorem valueEqZero_1022 (hli : LinearIndependent ℂ (fun z : Fin kkImpl × ℕ => (T ^ z.2) (b z.1)))
    (Q : Fin kkImpl → Polynomial ℂ) (h : ∑ a, Polynomial.aeval T (Q a) (b a) = 0) : ∀ a, Q a = 0 := by
  classical
  set N := Finset.univ.sup (fun a => (Q a).natDegree) + 1 with hN
  have hdegImpl : ∀ a, (Q a).natDegree < N := fun a =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun a => (Q a).natDegree) (Finset.mem_univ a))
  have hexpImpl : ∀ a, Polynomial.aeval T (Q a) (b a) =
      ∑ j ∈ Finset.range N, (Q a).coeff j • (T ^ j) (b a) := by
    intro a
    rw [Polynomial.aeval_eq_sum_range' (hdegImpl a), LinearMap.sum_apply]
    rfl
  have h' : ∑ z ∈ Finset.univ ×ˢ Finset.range N,
      (Q z.1).coeff z.2 • (T ^ z.2) (b z.1) = 0 := by
    rw [Finset.sum_product, ← h]
    exact Finset.sum_congr rfl fun a _ => (hexpImpl a).symm
  have hz := linearIndependent_iff'.1 hli _ (fun z => (Q z.1).coeff z.2) h'
  intro a
  ext j
  rw [Polynomial.coeff_zero]
  by_cases hj : j < N
  · exact hz (a, j) (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 hj⟩)
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hdegImpl a) (not_lt.1 hj))

theorem coeffEqZero_65 (F : ℤ → Submodule ℂ M)
    (hspanImpl : ∀ m, F m = Submodule.span ℂ
      {f | ∃ (i : Fin kkImpl) (j : ℕ), w i + j ≤ m ∧ f = (T ^ j) (b i)})
    (m : ℤ) (g : M) (hg : g ∈ F m) : ∃ P : Fin kkImpl → Polynomial ℂ,
      g = ∑ a, Polynomial.aeval T (P a) (b a) ∧ ∀ a (j : ℕ), m < w a + j → (P a).coeff j = 0 := by
  classical
  rw [hspanImpl m] at hg
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, j, hij, rfl⟩ := hx
    refine ⟨Pi.single i (Polynomial.X ^ j), ?_, ?_⟩
    · rw [Finset.sum_eq_single i (fun a _ ha => by simp [ha])
        (fun h => absurd (Finset.mem_univ i) h)]
      simp
    · intro a j' hj'
      by_cases ha : a = i
      · subst ha
        simp only [Pi.single_eq_same, Polynomial.coeff_X_pow]
        rw [ite_eq_right_iff]
        rintro rfl
        omega
      · simp [ha]
  | zero => exact ⟨0, by simp, fun _ _ _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, hP'⟩ := hx
    obtain ⟨P', hQ, hQ'⟩ := hy
    refine ⟨P + P', ?_, fun a j hj => ?_⟩
    · rw [hP, hQ, ← Finset.sum_add_distrib]
      simp [map_add, LinearMap.add_apply]
    · simp [hP' a j hj, hQ' a j hj]
  | smul c x _ hx =>
    obtain ⟨P, hP, hP'⟩ := hx
    refine ⟨c • P, ?_, fun a j hj => ?_⟩
    · rw [hP, Finset.smul_sum]
      simp [map_smul, LinearMap.smul_apply]
    · simp [hP' a j hj]

theorem finrankEqSum_2 (hli : LinearIndependent ℂ (fun z : Fin kkImpl × ℕ => (T ^ z.2) (b z.1)))
    (m : ℤ) (hm : ∀ a, w a ≤ m + 1) :
    (Module.finrank ℂ (Submodule.span ℂ
      {f | ∃ (i : Fin kkImpl) (j : ℕ), w i + j ≤ m ∧ f = (T ^ j) (b i)}) : ℤ) = ∑ a, (m - w a + 1) := by
  classical
  set B := ∑ a, (m - w a + 1).toNat
  set s : Finset (Fin kkImpl × ℕ) :=
    (Finset.univ ×ˢ Finset.range B).filter (fun z => w z.1 + z.2 ≤ m) with hs
  have hB : ∀ i, (m - w i + 1).toNat ≤ B := fun i =>
    Finset.single_le_sum (f := fun a => (m - w a + 1).toNat) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have hsetImpl : {f | ∃ (i : Fin kkImpl) (j : ℕ), w i + j ≤ m ∧ f = (T ^ j) (b i)} =
      Set.range (fun z : s => (T ^ z.1.2) (b z.1.1)) := by
    ext f
    constructor
    · rintro ⟨i, j, hij, rfl⟩
      have h1 := hB i
      refine ⟨⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _,
        Finset.mem_range.2 (by omega)⟩, hij⟩⟩, rfl⟩
    · rintro ⟨⟨⟨i, j⟩, hz⟩, rfl⟩
      exact ⟨i, j, (Finset.mem_filter.1 hz).2, rfl⟩
  have linearIndependentInProof_54 : LinearIndependent ℂ (fun z : s => (T ^ z.1.2) (b z.1.1)) :=
    hli.comp (fun z : s => z.1) Subtype.val_injective
  have hfaImpl : ∀ a, (Finset.range B).filter (fun j : ℕ => w a + j ≤ m) =
      Finset.range (m - w a + 1).toNat := by
    intro a
    have h1 := hB a
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hcard : s.card = ∑ a, (m - w a + 1).toNat := by
    rw [hs, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_boole, hfaImpl a, Finset.card_range]
    simp
  rw [hsetImpl, finrank_span_eq_card linearIndependentInProof_54, Fintype.card_coe, hcard, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := hm a
  omega

omit T b w in
theorem finrankBound_144 (F : ℤ → Submodule ℂ M) (hF : Monotone F) (m₀ : ℤ) (h0 : F m₀ = ⊥)
    (ι : Type) [Fintype ι] (hL : ∀ m, ∃ L : F (m + 1) →ₗ[ℂ] (ι → ℂ), ∀ f, L f = 0 → (f : M) ∈ F m) :
    ∀ m, (F m).FG ∧ Module.finrank ℂ (F (m + 1)) ≤ Module.finrank ℂ (F m) + Fintype.card ι := by
  have hstepImpl : ∀ m, Module.Finite ℂ (F m) → Module.Finite ℂ (F (m + 1)) ∧
      Module.finrank ℂ (F (m + 1)) ≤ Module.finrank ℂ (F m) + Fintype.card ι := by
    intro m hm
    obtain ⟨L, hL⟩ := hL m
    let j : LinearMap.ker L →ₗ[ℂ] F m :=
      { toFun := fun f => ⟨f.1.1, hL f.1 f.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hj : Function.Injective j := by
      intro f g hfg
      apply Subtype.ext; apply Subtype.ext
      exact congrArg (fun x : F m => (x : M)) hfg
    have : Module.Finite ℂ (LinearMap.ker L) := Module.Finite.of_injective j hj
    have hfg : (⊤ : Submodule ℂ (F (m + 1))).FG := by
      refine Submodule.fg_of_fg_map_of_fg_inf_ker L ?_ ?_
      · exact IsNoetherian.noetherian _
      · rw [top_inf_eq]
        exact Module.Finite.iff_fg.1 inferInstance
    have : Module.Finite ℂ (F (m + 1)) := ⟨hfg⟩
    refine ⟨inferInstance, ?_⟩
    have h1 := LinearMap.finrank_range_add_finrank_ker L
    have h2 : Module.finrank ℂ (LinearMap.ker L) ≤ Module.finrank ℂ (F m) :=
      LinearMap.finrank_le_finrank_of_injective hj
    have h3 : Module.finrank ℂ (LinearMap.range L) ≤ Fintype.card ι := by
      calc Module.finrank ℂ (LinearMap.range L) ≤ Module.finrank ℂ (ι → ℂ) :=
            Submodule.finrank_le _
        _ = Fintype.card ι := Module.finrank_fintype_fun_eq_card ℂ
    omega
  have hfin : ∀ m, Module.Finite ℂ (F m) := by
    intro m
    rcases le_or_gt m m₀ with h | h
    · have : F m = ⊥ := le_bot_iff.1 (h0 ▸ hF h)
      rw [this]; infer_instance
    · refine Int.le_induction (motive := fun m _ => Module.Finite ℂ (F m)) ?_ ?_ m h.le
      · rw [h0]; infer_instance
      · intro n _ hn
        exact (hstepImpl n hn).1
  exact fun m => ⟨Module.Finite.iff_fg.1 (hfin m), (hstepImpl m (hfin m)).2⟩

end AlgImpl

section MaxCandidateOrderCondition
variable {X : Type} [TopologicalSpace X] {C : SpaceMvPolynomialIsCoveringMapOnData X 1} {k : ℕ} {β : Fin k → Option ℂ}
  {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ} {ν : Fin k → ℤ}

theorem powMemAdd_10 (hE : C.MvPolynomialEvalCondition_7 β e σ r) {f : X → ℂ} {m : ℤ} (hf : f ∈ subringMvPowerSeries_6 C β e σ ν m) (j : ℕ) :
    (fun x => C.p x 0) ^ j * f ∈ subringMvPowerSeries_6 C β e σ ν (m + j) := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    have := mulMemAdd_27 hE ih
    rw [show m + ((j + 1 : ℕ) : ℤ) = m + j + 1 by push_cast; ring, pow_succ', mul_assoc]
    exact this

theorem valueEqZero_1443 (hE : C.MvPolynomialEvalCondition_7 β e σ r) {kkImpl : ℕ} (b : Fin kkImpl → submoduleInProof_547 C β e σ ν)
    (hli : LinearIndependent ℂ (fun z : Fin kkImpl × ℕ => (Top hE ^ z.2) (b z.1)))
    (Q : Fin kkImpl → Polynomial ℂ)
    (h : ∑ a, (fun x => (Q a).eval (C.p x 0)) * ((b a : submoduleInProof_547 C β e σ ν) : X → ℂ) = 0) :
    ∀ a, Q a = 0 :=
  valueEqZero_1022 (Top hE) b hli Q (by
    apply Subtype.ext
    rw [Submodule.coe_sum, Submodule.coe_zero]
    simpa only [polynomialAeval_13] using h)

theorem coeffEqZero_74 (hE : C.MvPolynomialEvalCondition_7 β e σ r) {kkImpl : ℕ} (b : Fin kkImpl → submoduleInProof_547 C β e σ ν) (w : Fin kkImpl → ℤ)
    (hspanImpl : ∀ m, (subringMvPowerSeries_6 C β e σ ν m).comap (submoduleInProof_547 C β e σ ν).subtype = Submodule.span ℂ
      {f | ∃ (i : Fin kkImpl) (j : ℕ), w i + j ≤ m ∧ f = (Top hE ^ j) (b i)})
    (m : ℤ) (g : X → ℂ) (hg : g ∈ subringMvPowerSeries_6 C β e σ ν m) : ∃ P : Fin kkImpl → Polynomial ℂ,
      g = ∑ a, (fun x => (P a).eval (C.p x 0)) * ((b a : submoduleInProof_547 C β e σ ν) : X → ℂ) ∧
      ∀ a (j : ℕ), m < w a + j → (P a).coeff j = 0 := by
  obtain ⟨P, hP, hc⟩ := coeffEqZero_65 (Top hE) b w _ hspanImpl m ⟨g, submoduleBound_91 m hg⟩ hg
  refine ⟨P, ?_, hc⟩
  have := congrArg Subtype.val hP
  rw [Submodule.coe_sum] at this
  simpa only [polynomialAeval_13] using this

end MaxCandidateOrderCondition

end submoduleEnd

open submoduleEnd in
theorem submoduleEnd : ModelConditionCondition_53 := by
  intro L S BaseVarArithmeticActionCondition X _ C k β e σ r ν hC hE
  classical
  let M := submoduleInProof_547 C β e σ ν
  let T : Module.End ℂ M := Top hE
  let F : ℤ → Submodule ℂ M := fun m => (subringMvPowerSeries_6 C β e σ ν m).comap M.subtype
  have hMonotoneEqSubmodule : Monotone F := fun m m' h => Submodule.comap_mono (monotoneInProof_71 h)
  have hiff : ∀ m (f : M), T f ∈ F (m + 1) ↔ f ∈ F m := by
    intro m f
    obtain ⟨m', hm'⟩ := submoduleIff_64.1 f.2
    exact ⟨fun h => fMembership_35 hE hm' h, fun h => mulMemAdd_27 hE h⟩
  obtain ⟨m₀, hm₀⟩ := botIdentity_55 (ν := ν) L S hC hE
  have hbot : F m₀ = ⊥ := by
    ext f
    simp only [F, hm₀, Submodule.mem_comap, Submodule.mem_bot, Submodule.subtype_apply]
    exact ⟨fun h => Subtype.ext h, fun h => by simp [h]⟩
  have hallImpl : ∀ f : M, ∃ m, f ∈ F m := fun f => submoduleIff_64.1 f.2
  have existsSmall := finrankBound_144 F hMonotoneEqSubmodule m₀ hbot (Σ i : {i : Fin k // β i = none}, Fin (e i.1))
    (fun m => by
      obtain ⟨matrixInProof_25, hLLeM⟩ := existsMatrix_29 (ν := ν) L hC hE m
      exact ⟨matrixInProof_25 ∘ₗ (Submodule.comapSubtypeEquivOfLe (submoduleBound_91 (m + 1))).toLinearMap,
        fun f hf => hLLeM _ hf⟩)
  rw [cardIdentity_207 L hC hE] at existsSmall
  obtain ⟨kkImpl, b, w, hk, hbw, hli, hspanImpl⟩ := BaseVarArithmeticActionCondition M T F C.asIdealEqP hMonotoneEqSubmodule hiff ⟨m₀, hbot⟩ hallImpl existsSmall
  obtain ⟨mvPolynomialInProof_1018, stepCondition_30⟩ := mvPolynomialNeZero_50 hC
  have hfin : ∀ ξ, Fintype (C.detLogIff ξ) := fun ξ => (hC.2.2.2 ξ).fintype
  let Φ : ∀ ξ, (Fin kkImpl → ℂ) →ₗ[ℂ] (C.detLogIff ξ → ℂ) := fun ξ =>
    { toFun := fun c x => ∑ a, c a * (b a : X → ℂ) x
      map_add' := fun c d => by ext x; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun t c => by ext x; simp [Finset.mul_sum, mul_assoc] }
  have hΦ : ∀ ξ, MvPolynomial.eval ξ C.Δ ≠ 0 → Function.Surjective (Φ ξ) := by
    intro ξ hξ v
    have := hfin ξ
    have hδ : ∀ y : C.detLogIff ξ, ∃ c : Fin kkImpl → ℂ, ∀ x : C.detLogIff ξ,
        ∑ a, c a * (b a : X → ℂ) x = if x = y then 1 else 0 := by
      intro y
      have hy : C.p y.1 = ξ := Set.mem_singleton_iff.1 y.2.2
      obtain ⟨m, g, hg, hg1, hg0⟩ := valueEqZero_1039 (ν := ν) L S hC hE y.1 y.2.1
      obtain ⟨P, hP, -⟩ := coeffEqZero_74 hE b w hspanImpl m g hg
      refine ⟨fun a => (P a).eval (ξ 0), fun x => ?_⟩
      have hx := congrFun hP x.1
      have hpx : C.p x.1 0 = ξ 0 := by rw [Set.mem_singleton_iff.1 x.2.2]
      simp only [Finset.sum_apply, Pi.mul_apply, hpx] at hx
      rw [← hx]
      split_ifs with hxy
      · rw [hxy]; exact hg1
      · exact hg0 x.1 (by rw [hy]; exact x.2) (fun h => hxy (Subtype.ext h))
    choose coreCondition_55 hSumLeMul using hδ
    refine ⟨∑ y, v y • coreCondition_55 y, ?_⟩
    ext x
    change ∑ a, (∑ y, v y • coreCondition_55 y) a * (b a : X → ℂ) x.1 = v x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, hSumLeMul]
    simp
  have hcard : ∀ ξ, MvPolynomial.eval ξ C.Δ ≠ 0 → ∀ _ : Fintype (C.detLogIff ξ),
      Module.finrank ℂ (C.detLogIff ξ → ℂ) = C.asIdealEqP := by
    intro ξ hξ _
    rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    exact (L.fderivIdentity_2 1 X C hC).2.1 ξ hξ
  have hkkImpl : kkImpl = C.asIdealEqP := by
    apply le_antisymm hk
    have := hfin mvPolynomialInProof_1018
    have := LinearMap.finrank_range_le (Φ mvPolynomialInProof_1018)
    rw [LinearMap.range_eq_top.2 (hΦ mvPolynomialInProof_1018 stepCondition_30), finrank_top, hcard mvPolynomialInProof_1018 stepCondition_30 (hfin mvPolynomialInProof_1018),
      Module.finrank_fin_fun] at this
    exact this
  subst hkkImpl
  refine ⟨fun a => (b a : X → ℂ), w, fun a => hbw a, ?_, fun c => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ a, w a ≤ N := ⟨(∑ a, |w a|).toNat, fun a =>
      le_trans (le_abs_self _) (le_trans (Finset.single_le_sum (f := fun a => |w a|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ a)) (Int.self_le_toNat _))⟩
    refine Filter.eventually_atTop.2 ⟨N, fun m hm => ?_⟩
    have h1 : dim (elimInProof_72 C β e σ ν (m : ℤ)) = Module.finrank ℂ (F m) := by
      unfold dim
      change Module.finrank ℂ (Submodule.span ℂ (subringMvPowerSeries_6 C β e σ ν m : Set (X → ℂ))) = _
      rw [Submodule.span_eq]
      exact (Submodule.comapSubtypeEquivOfLe (submoduleBound_91 (ν := ν) (m : ℤ))).finrank_eq.symm
    rw [h1, hspanImpl]
    refine finrankEqSum_2 T b w hli m (fun a => ?_)
    have := hN a
    have : (N : ℤ) ≤ m := by exact_mod_cast hm
    omega
  · intro ξ hξ hc
    have := hfin ξ
    have hinj : Function.Injective (Φ ξ) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by rw [Module.finrank_fin_fun, hcard ξ hξ (hfin ξ)])).2 (hΦ ξ hξ)
    apply hinj
    rw [map_zero]
    ext x
    exact hc x.1 x.2
  · intro z hz hc
    let f : X → ℂ := ∑ a, c a • (b a : X → ℂ)
    have hfM : f ∈ submoduleInProof_547 C β e σ ν := by
      have := (∑ a, c a • b a).2
      simpa [f, Submodule.coe_sum] using this
    obtain ⟨m, hm⟩ := submoduleIff_64.1 hfM
    obtain ⟨g, hg, hfg⟩ := mulIdentity_974 hC hE hz hm (fun i hi => by
      have := hc i hi
      convert this using 1
      ext s
      simp [f, Finset.sum_apply])
    obtain ⟨P, hP, -⟩ := coeffEqZero_74 hE b w hspanImpl m g hg
    have key := valueEqZero_1443 hE b hli
      (fun a => Polynomial.C (c a) - (Polynomial.X - Polynomial.C z) * P a) (by
        ext x
        have h1 := hfg x
        have h2 := congrFun hP x
        simp only [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply] at h1 h2
        simp only [Finset.sum_apply, Pi.mul_apply, Polynomial.eval_sub, Polynomial.eval_C,
          Polynomial.eval_mul, Polynomial.eval_X, Pi.zero_apply, sub_mul,
          Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        rw [← h2, h1]; ring)
    funext a
    have := congrArg (Polynomial.eval z) (key a)
    simpa using this
  · intro hc
    by_contra hNeInProof
    have hS : (Finset.univ.filter fun a => c a ≠ 0).Nonempty := by
      obtain ⟨a, ha⟩ := Function.ne_iff.1 hNeInProof
      exact ⟨a, by simpa using ha⟩
    let W := (Finset.univ.filter fun a => c a ≠ 0).sup' hS w
    have hW : ∀ a, c a ≠ 0 → w a ≤ W := fun a ha => Finset.le_sup' w (by simpa using ha)
    let f : X → ℂ := ∑ a, c a • ((fun x => C.p x 0) ^ (W - w a).toNat * (b a : X → ℂ))
    have hf : f ∈ subringMvPowerSeries_6 C β e σ ν W := by
      refine Submodule.sum_mem _ fun a _ => ?_
      by_cases ha : c a = 0
      · simp [ha]
      · refine Submodule.smul_mem _ _ ?_
        have := powMemAdd_10 hE (hbw a) (W - w a).toNat
        rwa [show w a + ((W - w a).toNat : ℤ) = W by have := hW a ha; omega] at this
    have hf' := fMemSub hE hf (fun i hi =>
      filterUpwardsInProof_4 (hc i hi) (sumEqToNat hE c (fun a => (b a : X → ℂ)) w W hW i hi))
    obtain ⟨P, hP, hcoefImpl⟩ := coeffEqZero_74 hE b w hspanImpl (W - 1) f hf'
    have key := valueEqZero_1443 hE b hli
      (fun a => Polynomial.C (c a) * Polynomial.X ^ (W - w a).toNat - P a) (by
        ext x
        have h2 := congrFun hP x
        simp only [f, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply,
          Pi.pow_apply] at h2
        simp only [Finset.sum_apply, Pi.mul_apply, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Pi.zero_apply, sub_mul,
          Finset.sum_sub_distrib, mul_assoc]
        rw [← h2, sub_self])
    obtain ⟨a, ha⟩ := hS
    have hca : c a ≠ 0 := by simpa using ha
    have h3 := congrArg (fun q => Polynomial.coeff q (W - w a).toNat) (key a)
    simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at h3
    rw [hcoefImpl a _ (by have := hW a hca; omega)] at h3
    exact hca (by simpa using h3)

end Arithmetic.MilnorWood.CountImpl
