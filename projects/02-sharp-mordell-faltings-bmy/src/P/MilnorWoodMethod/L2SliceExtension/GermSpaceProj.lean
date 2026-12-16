import P.MilnorWoodMethod.L2SliceExtension.DensityProject

noncomputable section

namespace Arithmetic.MilnorWood.L2Extension

open Hyperbolic (SpaceContDiffAtCondition SpaceIsOpenCondition SpaceContDiffCondition SpaceIsOpenCondition_2)

namespace germSpace

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
open Hyperbolic (Space)

variable {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {n : ℕ}

def proj (a z : Space (n + 1)) : Space (n + 1) := supIdentity a (Fin.tail z)

def ValuationSubmonoidCondition (C : MvPolynomialSubmoduleSubgroupData Y (n + 1)) (a : Space (n + 1)) (x y : Y) : Prop :=
  ∃ O σ, C.IsOpenDifferentiableOnCondition O σ ∧ Convex ℝ O ∧ C.p x ∈ O ∧ proj a (C.p x) ∈ O ∧ σ (C.p x) = x ∧
    σ (proj a (C.p x)) = y

open Classical in
def algebraMapEqA (C : MvPolynomialSubmoduleSubgroupData Y (n + 1)) (a : Space (n + 1)) (x : Y) : Y :=
  if h : ∃ y, ValuationSubmonoidCondition C a x y then h.choose else x

lemma interHO {C : MvPolynomialSubmoduleSubgroupData Y (n + 1)} {O O' : Set (Space (n + 1))} {σ : Space (n + 1) → Y}
    (h : C.IsOpenDifferentiableOnCondition O σ) (hO' : IsOpen O') : C.IsOpenDifferentiableOnCondition (O ∩ O') σ :=
  ⟨h.1.inter hO', inter_subset_left.trans h.2.1, h.2.2.1.mono inter_subset_left,
    fun ξ hξ => h.2.2.2 ξ hξ.1⟩

lemma projIdentity_27 {C : MvPolynomialSubmoduleSubgroupData Y (n + 1)} (hG : C.RestrictIsOpenBaseSecData) (a : Space (n + 1)) {x : Y}
    {O : Set (Space (n + 1))} {σ : Space (n + 1) → Y} (hs : C.IsOpenDifferentiableOnCondition O σ) (hc : Convex ℝ O)
    (h1 : C.p x ∈ O) (h2 : proj a (C.p x) ∈ O) (h3 : σ (C.p x) = x) :
    algebraMapEqA C a x = σ (proj a (C.p x)) := by
  have hex : ∃ y, ValuationSubmonoidCondition C a x y := ⟨_, O, σ, hs, hc, h1, h2, h3, rfl⟩
  obtain ⟨O', σ', hs', hc', h1Impl, h2', h3Impl, h4Impl⟩ := hex.choose_spec
  have hr : algebraMapEqA C a x = hex.choose := by simp only [algebraMapEqA, hex, ↓reduceDIte]
  rw [hr, ← h4Impl]
  have hs2Impl : C.IsOpenDifferentiableOnCondition (O' ∩ O) σ := by rw [inter_comm]; exact interHO hs hs'.1
  have heq : EqOn σ' σ (O' ∩ O) :=
    hG.unique _ σ' σ (interHO hs' hs.1) hs2Impl (hc'.inter hc).isPreconnected
      ⟨C.p x, ⟨h1Impl, h1⟩, h3Impl.trans h3.symm⟩
  exact heq ⟨h2', h2⟩

lemma projIdentity_21 {C : MvPolynomialSubmoduleSubgroupData Y (n + 1)} (hG : C.RestrictIsOpenBaseSecData) (a : Space (n + 1))
    {O : Set (Space (n + 1))} {σ : Space (n + 1) → Y} (hs : C.IsOpenDifferentiableOnCondition O σ) (hc : Convex ℝ O)
    {ξ : Space (n + 1)} (h1 : ξ ∈ O) (h2 : proj a ξ ∈ O) : algebraMapEqA C a (σ ξ) = σ (proj a ξ) := by
  have hp : C.p (σ ξ) = ξ := hs.2.2.2 ξ h1
  have := projIdentity_27 hG a hs hc (by rw [hp]; exact h1) (by rw [hp]; exact h2) (by rw [hp])
  rw [this, hp]

lemma continuousProj (hS : IntegralIdentityLogCondition_2) (a : Space (n + 1)) : Continuous (proj a) :=
  (hS n a).2.1.continuous.comp
    (continuous_pi fun i => continuous_apply (Fin.succ i) : Continuous fun z : Space (n + 1) =>
      Fin.tail z)

lemma differentiableAtGtTail (z : Space (n + 1)) :
    DifferentiableAt ℂ (fun ξ : Space (n + 1) => Fin.tail ξ) z :=
  differentiableAt_pi.2 fun i => differentiableAt_apply (Fin.succ i) z

def spaceInProof_18 (C : MvPolynomialSubmoduleSubgroupData Y (n + 1)) (a : Space (n + 1)) (φ : Y → ℝ) : Set (Space (n + 1)) :=
  {z | ∃ ρ, ball (proj a z) ρ ⊆ C.base ∧ z ∈ ball (proj a z) ρ ∧
    ∀ x ∈ C.p ⁻¹' {z}, φ (algebraMapEqA C a x) < φ x + 1}

lemma xIdentity_194 {C : MvPolynomialSubmoduleSubgroupData Y (n + 1)} (hC : C.ValuationCondition) (hG : C.RestrictIsOpenBaseSecData) (hS : IntegralIdentityLogCondition_2)
    (a : Space (n + 1)) {x : Y} (hx : x ∈ C.mvPolynomialEqAdjoin) (hl : normLeN a (C.p x) = 0) : algebraMapEqA C a x = x := by
  obtain ⟨z, hzx⟩ : ∃ z, C.p x = z := ⟨_, rfl⟩
  have hz : z ∈ C.base := hzx ▸ hx
  rw [hzx] at hl
  have hpz : proj a z = z := ((hS n a).1 z).2.2.1.1 hl
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hC.isOpen z hz
  obtain ⟨d, σ, hspImpl⟩ := hC.split (ball z ρ) isOpen_ball (convex_ball _ _) hb
  obtain ⟨i, -, hi⟩ := (hspImpl.2 z (mem_ball_self hρ)).surjOn (show x ∈ C.p ⁻¹' {z} from hzx)
  rw [← hi, projIdentity_21 hG a (hspImpl.1 i) (convex_ball _ _) (mem_ball_self hρ)
    (by rw [hpz]; exact mem_ball_self hρ), hpz]

lemma zMemSpace {C : MvPolynomialSubmoduleSubgroupData Y (n + 1)} (hC : C.ValuationCondition) (hG : C.RestrictIsOpenBaseSecData) (hS : IntegralIdentityLogCondition_2)
    (a : Space (n + 1)) (φ : Y → ℝ) {z : Space (n + 1)} (hz : z ∈ C.base) (hl : normLeN a z = 0) :
    z ∈ spaceInProof_18 C a φ := by
  have hpz : proj a z = z := ((hS n a).1 z).2.2.1.1 hl
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hC.isOpen z hz
  refine ⟨ρ, by rw [hpz]; exact hb, by rw [hpz]; exact mem_ball_self hρ, ?_⟩
  intro x hx
  have hx' : C.p x = z := hx
  have hxd : x ∈ C.mvPolynomialEqAdjoin := by show C.p x ∈ C.base; rw [hx']; exact hz
  rw [xIdentity_194 hC hG hS a hxd (by rw [hx']; exact hl)]
  linarith

lemma isOpenSpace {C : MvPolynomialSubmoduleSubgroupData Y (n + 1)} (hC : C.ValuationCondition) (hG : C.RestrictIsOpenBaseSecData) (hS : IntegralIdentityLogCondition_2)
    (a : Space (n + 1)) {φ : Y → ℝ} (hφ : ContinuousOn φ C.mvPolynomialEqAdjoin) : IsOpen (spaceInProof_18 C a φ) := by
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨ρ, hsub, hz, hw⟩
  obtain ⟨d, σ, hspImpl⟩ := hC.split (ball (proj a z) ρ) isOpen_ball (convex_ball _ _) hsub
  have hpc := continuousProj hS a
  have valuationInProof_92 : proj a z ∈ ball (proj a z) ρ := mem_ball_self (lt_of_le_of_lt dist_nonneg hz)
  have hd : ∀ᶠ ξ in 𝓝 z, dist ξ (proj a ξ) + dist (proj a ξ) (proj a z) < ρ := by
    have hcont : Continuous fun ξ => dist ξ (proj a ξ) + dist (proj a ξ) (proj a z) :=
      (continuous_id.dist hpc).add (hpc.dist continuous_const)
    have h0 : dist z (proj a z) + dist (proj a z) (proj a z) < ρ := by
      rw [dist_self, add_zero]; exact mem_ball.1 hz
    exact hcont.continuousAt.eventually_lt continuousAt_const h0
  have hwt : ∀ i, ∀ᶠ ξ in 𝓝 z, φ (σ i (proj a ξ)) < φ (σ i ξ) + 1 := by
    intro i
    have hs := hspImpl.1 i
    have hOneBound_27 : ContinuousOn (fun ξ => φ (σ i ξ)) (ball (proj a z) ρ) :=
      hφ.comp hs.2.2.1 (fun ξ hξ => by
        show C.p (σ i ξ) ∈ C.base
        rw [hs.2.2.2 ξ hξ]; exact hsub hξ)
    have c1 : ContinuousAt (fun ξ => φ (σ i ξ)) z := hOneBound_27.continuousAt (isOpen_ball.mem_nhds hz)
    have c2 : ContinuousAt (fun ξ => φ (σ i (proj a ξ))) z :=
      (hOneBound_27.continuousAt (isOpen_ball.mem_nhds valuationInProof_92)).comp hpc.continuousAt
    have h0 : φ (σ i (proj a z)) < φ (σ i z) + 1 := by
      have := hw (σ i z) (show C.p (σ i z) = z from hs.2.2.2 z hz)
      rwa [projIdentity_21 hG a hs (convex_ball _ _) hz valuationInProof_92] at this
    exact c2.eventually_lt (c1.add continuousAt_const) h0
  filter_upwards [hd, Filter.eventually_all.2 hwt] with ξ hξ hMaxEqMaxLe_4
  have hValuationIdentity_10 : ξ ∈ ball (proj a z) ρ :=
    mem_ball.2 (lt_of_le_of_lt (dist_triangle _ _ _) hξ)
  have hProjIdentity_4 : proj a ξ ∈ ball (proj a z) ρ :=
    mem_ball.2 (by linarith [dist_nonneg (x := ξ) (y := proj a ξ)])
  refine ⟨ρ - dist (proj a ξ) (proj a z), ?_, ?_, ?_⟩
  · exact (ball_subset_ball' (by linarith)).trans hsub
  · rw [mem_ball]; linarith
  · intro x hx
    obtain ⟨i, -, rfl⟩ := (hspImpl.2 ξ hValuationIdentity_10).surjOn hx
    rw [projIdentity_21 hG a (hspImpl.1 i) (convex_ball _ _) hValuationIdentity_10 hProjIdentity_4]
    exact hMaxEqMaxLe_4 i

omit [MeasurableSpace Y] [TopologicalSpace Y] in
lemma eNNRealLeMul {x y : Y} (φ : Y → ℝ) (f : Y → ℂ) (h : φ y < φ x + 1) :
    ENNReal.ofReal (‖f y‖ ^ 2 * Real.exp (-φ x)) ≤ 3 * wt f φ y := by
  unfold wt
  have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by norm_num
  rw [h3, ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have he1 : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9; norm_num at this; linarith
  have he : Real.exp (-φ x) ≤ 3 * Real.exp (-φ y) := by
    calc Real.exp (-φ x) ≤ Real.exp (1 + -φ y) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp 1 * Real.exp (-φ y) := Real.exp_add _ _
      _ ≤ 3 * Real.exp (-φ y) := mul_le_mul_of_nonneg_right he1 (Real.exp_pos _).le
  calc ‖f y‖ ^ 2 * Real.exp (-φ x) ≤ ‖f y‖ ^ 2 * (3 * Real.exp (-φ y)) :=
        mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ = 3 * (‖f y‖ ^ 2 * Real.exp (-φ y)) := by ring

lemma differentiableAtGtTop {C : MvPolynomialSubmoduleSubgroupData Y (n + 1)} (hC : C.ValuationCondition) (hG : C.RestrictIsOpenBaseSecData) (hS : IntegralIdentityLogCondition_2) (a : Space (n + 1))
    (φ : Y → ℝ) {f : Y → ℂ} (hf : C.DifferentiableOnSupIdentityCondition a f) :
    (C.restrictImpl (spaceInProof_18 C a φ)).OpensDifferentiableAtToMulData fun x => f (algebraMapEqA C a x) := by
  intro x hx
  change C.p x ∈ spaceInProof_18 C a φ at hx
  change DifferentiableAt ℂ ((fun x => f (algebraMapEqA C a x)) ∘ C.sec x) (C.p x)
  obtain ⟨z, hzx⟩ : ∃ z, C.p x = z := ⟨_, rfl⟩
  rw [hzx] at hx ⊢
  obtain ⟨ρ, hsub, hz, -⟩ := hx
  obtain ⟨d, σ, hspImpl⟩ := hC.split (ball (proj a z) ρ) isOpen_ball (convex_ball _ _) hsub
  have valuationInProof_92 : proj a z ∈ ball (proj a z) ρ := mem_ball_self (lt_of_le_of_lt dist_nonneg hz)
  obtain ⟨i, -, hi⟩ := (hspImpl.2 z hz).surjOn (show x ∈ C.p ⁻¹' {z} from hzx)
  have hs := hspImpl.1 i
  have hsecImpl : C.sec x =ᶠ[𝓝 z] σ i := by rw [← hi]; exact (hG.fderivIdentity_2 _ _ hs).2 z hz
  have logHeightLeFinrank : ((fun x => f (algebraMapEqA C a x)) ∘ C.sec x) =ᶠ[𝓝 z]
      fun ξ => f (σ i (supIdentity a (Fin.tail ξ))) := by
    have hO : ∀ᶠ ξ in 𝓝 z, ξ ∈ ball (proj a z) ρ := isOpen_ball.mem_nhds hz
    have hO' : ∀ᶠ ξ in 𝓝 z, proj a ξ ∈ ball (proj a z) ρ :=
      (continuousProj hS a).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds valuationInProof_92)
    filter_upwards [hsecImpl, hO, hO'] with ξ h1 h2 h3
    simp only [Function.comp_apply]
    rw [h1, projIdentity_21 hG a hs (convex_ball _ _) h2 h3]
    rfl
  have hdiff : DifferentiableAt ℂ (fun ξ : Space (n + 1) => f (σ i (supIdentity a (Fin.tail ξ)))) z := by
    have hF := hf _ _ hs
    have hopen : IsOpen (supIdentity a ⁻¹' ball (proj a z) ρ) :=
      isOpen_ball.preimage (hS n a).2.1.continuous
    have hmem : Fin.tail z ∈ supIdentity a ⁻¹' ball (proj a z) ρ := valuationInProof_92
    exact (hF.differentiableAt (hopen.mem_nhds hmem)).comp z (differentiableAtGtTail z)
  exact hdiff.congr_of_eventuallyEq logHeightLeFinrank

lemma sumsImpl {C : MvPolynomialSubmoduleSubgroupData Y (n + 1)} (hC : C.ValuationCondition) (hG : C.RestrictIsOpenBaseSecData) (a : Space (n + 1))
    (φ : Y → ℝ) (f : Y → ℂ) {z : Space (n + 1)} (integerInProof_16 : z ∈ spaceInProof_18 C a φ) :
    ∑' x : C.p ⁻¹' {z}, wt (fun x => f (algebraMapEqA C a x)) φ x ≤
      3 * ∑' x : C.p ⁻¹' {supIdentity a (Fin.tail z)}, wt f φ x := by
  obtain ⟨ρ, hsub, hz, hw⟩ := integerInProof_16
  obtain ⟨d, σ, hspImpl⟩ := hC.split (ball (proj a z) ρ) isOpen_ball (convex_ball _ _) hsub
  have valuationInProof_92 : proj a z ∈ ball (proj a z) ρ := mem_ball_self (lt_of_le_of_lt dist_nonneg hz)
  have hmapImpl : ∀ x : C.p ⁻¹' {z}, algebraMapEqA C a x.1 ∈ C.p ⁻¹' {supIdentity a (Fin.tail z)} := by
    rintro ⟨x, hx⟩
    obtain ⟨i, -, rfl⟩ := (hspImpl.2 z hz).surjOn hx
    rw [projIdentity_21 hG a (hspImpl.1 i) (convex_ball _ _) hz valuationInProof_92]
    exact (hspImpl.1 i).2.2.2 _ valuationInProof_92
  let m : C.p ⁻¹' {z} → C.p ⁻¹' {supIdentity a (Fin.tail z)} := fun x => ⟨algebraMapEqA C a x.1, hmapImpl x⟩
  have hinj : Function.Injective m := by
    rintro ⟨x, hx⟩ ⟨x', hx'⟩ h
    obtain ⟨i, -, rfl⟩ := (hspImpl.2 z hz).surjOn hx
    obtain ⟨j, -, rfl⟩ := (hspImpl.2 z hz).surjOn hx'
    have h' : σ i (proj a z) = σ j (proj a z) := by
      have := congrArg Subtype.val h
      simp only [m] at this
      rwa [projIdentity_21 hG a (hspImpl.1 i) (convex_ball _ _) hz valuationInProof_92,
        projIdentity_21 hG a (hspImpl.1 j) (convex_ball _ _) hz valuationInProof_92] at this
    have hij : i = j := (hspImpl.2 _ valuationInProof_92).injOn (mem_univ _) (mem_univ _) h'
    subst hij; rfl
  calc ∑' x : C.p ⁻¹' {z}, wt (fun x => f (algebraMapEqA C a x)) φ x
      ≤ ∑' x : C.p ⁻¹' {z}, 3 * wt f φ (m x) :=
        ENNReal.tsum_le_tsum fun x => eNNRealLeMul φ f (hw x.1 x.2)
    _ = 3 * ∑' x : C.p ⁻¹' {z}, wt f φ (m x) := ENNReal.tsum_mul_left
    _ ≤ 3 * ∑' y : C.p ⁻¹' {supIdentity a (Fin.tail z)}, wt f φ y :=
        by gcongr; exact ENNReal.tsum_comp_le_tsum_of_injective hinj fun y => wt f φ y

end germSpace

theorem germSpace : ArithmeticHyperbolicCondition_4 := by
  intro evalEqPow hS n Y _ _ C a φ f hC hφ hf
  have hG : C.RestrictIsOpenBaseSecData := evalEqPow.germ (n + 1) Y C hC
  refine ⟨germSpace.spaceInProof_18 C a φ, fun x => f (germSpace.algebraMapEqA C a x),
    germSpace.isOpenSpace hC hG hS a hφ, fun z hz => ?_,
    fun z hz hl => germSpace.zMemSpace hC hG hS a φ hz hl, germSpace.differentiableAtGtTop hC hG hS a φ hf,
    fun x hx hl => ?_, fun z hz => germSpace.sumsImpl hC hG a φ f hz⟩
  · obtain ⟨ρ, hsub, hzb, -⟩ := hz
    exact hsub hzb
  · show f _ = f x
    rw [germSpace.xIdentity_194 hC hG hS a hx hl]

end Arithmetic.MilnorWood.L2Extension
