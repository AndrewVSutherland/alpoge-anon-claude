import Mathlib.Algebra.Order.Archimedean.Real.Hom
import P.ExplicitAbelianVarieties.AbelianVarietyFoundations.IdealAlgebraicClosure
import P.ExplicitAbelianVarieties.ThetaFunctions.NormBound
import P.ExplicitAbelianVarieties.ThetaHeightBounds.ExplicitBounds

namespace ExplicitBounds.ThetaFunctions

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r m : ℕ} {e : ℚ →
    k} {θ : ExplicitBoundsCarrier n → k}
  {a b c l : ExplicitBoundsCarrier n}

omit [Fintype n] [DecidableEq n] in
theorem submoduleIff_26 : a ∈ submoduleInProof_55 n ↔ (∀ i, ∃ z : ℤ, a.1 i = z) ∧
    ∀ i, ∃ z : ℤ, a.2 i = z := by
  simp [submoduleInProof_55, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff,
    eq_comm]

omit [DecidableEq n] in
theorem zIdentity_75 {u v : n → ℚ} (hu : ∀ i, ∃ z : ℤ, u i = z) (hvImpl : ∀ i, ∃ z : ℤ,
    v i = z) :
    ∃ z : ℤ, u ⬝ᵥ v = z := by
  choose s hs using hu
  choose t ht using hvImpl
  exact ⟨∑ i, s i * t i, by simp [dotProduct, hs, ht]⟩

omit [DecidableEq n] in
theorem zIdentity_17 (ha : a ∈ submoduleInProof_55 n) (hb : b ∈ submoduleInProof_55 n) :
    ∃ z : ℤ, explicitBounds_7 a b = z := by
  obtain ⟨s, hs⟩ :=
    zIdentity_75 (submoduleIff_26.1 ha).1
    (submoduleIff_26.1 hb).2
  obtain ⟨t, ht⟩ :=
    zIdentity_75 (submoduleIff_26.1 ha).2
    (submoduleIff_26.1 hb).1
  exact ⟨s - t, by rw [explicitBounds_7, hs, ht, Int.cast_sub]⟩

omit [Fintype n] [DecidableEq n] in
theorem submoduleMembership_61 {M N : ℕ} (h : M ∣ N) (ha : M • a ∈ submoduleInProof_55 n) :
    N • a ∈ submoduleInProof_55 n := by
  obtain ⟨c, rfl⟩ := h
  rw [mul_comm, mul_smul]
  exact nsmul_mem ha c

omit [Fintype n] [DecidableEq n] in
theorem subMemSubmodule_3 (hm : m ≠ 0) (h : m • c ∈ submoduleInProof_55 n) :
    ∃ b : FactorialCarrier n m, c - explicitBounds_9 b ∈ submoduleInProof_55 n := by
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have : ∀ x : ℚ, (∃ z : ℤ, m • x = z) → ∃ y : Fin m, ∃ z : ℤ, x - y / m = z := by
    rintro x ⟨z, hz⟩
    obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg z (Int.natCast_ne_zero.2 hm))
    have := Int.emod_lt_of_pos z (Int.natCast_pos.2 (Nat.pos_of_ne_zero hm))
    refine ⟨⟨y, by omega⟩, z / m, ?_⟩
    have e := Int.emod_add_mul_ediv z m
    rw [hy] at e
    have e' : (y : ℚ) + m * (z / m : ℤ) = z := by exact_mod_cast e
    rw [nsmul_eq_mul] at hz
    field_simp
    linear_combination hz - e'
  choose s hs using fun i => this _ ((submoduleIff_26.1 h).1 i)
  choose t ht using fun i => this _ ((submoduleIff_26.1 h).2 i)
  exact ⟨(s, t), submoduleIff_26.2 ⟨hs, ht⟩⟩

theorem mulEqPow_18 (h : EvenSubmoduleCardAddSubgroupData r e θ) (z : ℤ) (s : ℚ) :
    e (z * s) = e s ^ z ∧ e s ≠ 0 := by
  have e0 : e 0 = 1 := by
    have := h.add 1 0
    rw [add_zero, h.one] at this
    linear_combination this
  let ε : Multiplicative ℚ →* k := ⟨⟨fun x => e x.toAdd, e0⟩, fun x y => h.add _ _⟩
  exact ⟨by simpa [ε] using map_zpow ε (.ofAdd s) z,
    left_ne_zero_of_mul_eq_one ((h.add s (-s)).symm.trans (by rw [add_neg_cancel, e0]))⟩

end ExplicitBounds.ThetaFunctions

section

open ExplicitBounds.GroundNumberFieldCondition
namespace ExplicitBounds.ThetaFunctions

open Complex Polynomial Matrix

theorem normEqPow_3 {q : ℕ} [Fact q.Prime] (ε : algebraicClosureInProof →+* PadicAlgCl q)
    (K : intermediateFieldAlgebraicClosure_2) [NumberField K] :
    ∃ ρ : ℝ, 1 < ρ ∧ ∀ w : K, w ≠ 0 → ∃ z : ℤ, ‖ε w‖ = ρ ^ z := by
  let j : K →+* PadicAlgCl q := ε.comp (algebraMap K algebraicClosureInProof)
  obtain ⟨π, hπ⟩ := (PlaceImpl.heightOneSpectrum_5 j).valuation_exists_uniformizer K
  refine ⟨‖j π⁻¹‖, not_le.1 fun k => ?_, fun w hw =>
    ⟨WithZero.log ((PlaceImpl.heightOneSpectrum_5 j).valuation K w), ?_⟩⟩
  · rw [← PlaceImpl.valuationIffNorm, map_inv₀, hπ, ← WithZero.exp_neg,
      ← WithZero.exp_zero,
      WithZero.exp_le_exp] at k
    omega
  · rw [map_inv₀, norm_inv, _root_.inv_zpow']
    exact PlaceImpl.normEqLog_3 j hπ hw

section
variable {n : Type}

theorem iffSubmodule_3 {a : ExplicitBoundsCarrier n} :
    a ∈ submoduleInProof_55 n ↔ ∃ l : (n → ℤ) × (n → ℤ),
    a = (fun i => (l.1 i : ℚ), fun i => (l.2 i : ℚ)) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    choose x hx using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₁ i trivial)
    choose y hy using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₂ i trivial)
    exact ⟨(x, y), Prod.ext (funext fun i => by simp [← hx]) (funext fun i => by simp [← hy])⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp⟩, fun i _ => ⟨l.2 i, by simp⟩⟩

theorem injectiveInProof_47 : Function.Injective (explicitBounds_6 : ExplicitBoundsCarrier n → FinInProof n) :=
  fun _a _b h =>
  Prod.ext (funext fun i => Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.fst h) i))
    (funext fun i => Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.snd h) i))

theorem submoduleIff_10 {a : ExplicitBoundsCarrier n} :
    a ∈ submoduleInProof_55 n ↔ ∃ l, explicitBounds_6 a = explicitBounds_2 l :=
  iffSubmodule_3.trans (exists_congr fun l => by
    rw [← injectiveInProof_47.eq_iff]
    exact Eq.congr_right (by ext <;> simp [explicitBounds_6, explicitBounds_2]))

theorem xIdentity_11 {x : FinInProof n} (h : ExplicitBoundsCondition_3 x) :
    ∃ a, explicitBounds_6 a = x := by
  obtain ⟨m, l, m0, h⟩ := h
  have m0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m0
  refine ⟨(fun i => l.1 i / m, fun i => l.2 i / m), Prod.ext (funext fun i => ?_)
    (funext fun i => ?_)⟩
  · have : (m : ℝ) * x.1 i = l.1 i := congrFun (congrArg Prod.fst h) i
    simp [explicitBounds_6, ← this, m0]
  · have : (m : ℝ) * x.2 i = l.2 i := congrFun (congrArg Prod.snd h) i
    simp [explicitBounds_6, ← this, m0]

variable [Fintype n]

theorem mNeSubmodule (a : ExplicitBoundsCarrier n) :
    ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ submoduleInProof_55 n := by
  classical
  have key : ∀ (x : ℚ) (m : ℕ), x.den ∣ m → m • x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    rintro x _ ⟨c, rfl⟩
    refine ⟨c * x.num, ?_⟩
    simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by positivity, fun i _ => key _ _ ?_,
    fun i _ => key _ _ ?_⟩
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _

theorem existsIffSubmoduleDotProduct {a b : ExplicitBoundsCarrier n} (ha : a ∈ submoduleInProof_55 n)
    (hb : b ∈ submoduleInProof_55 n) :
    ∃ s t : ℤ, explicitBounds_7 a b = s ∧ b.1 ⬝ᵥ b.2 = t := by
  obtain ⟨x, rfl⟩ := iffSubmodule_3.1 ha
  obtain ⟨y, rfl⟩ := iffSubmodule_3.1 hb
  exact ⟨x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1, y.1 ⬝ᵥ y.2, by
    simp [explicitBounds_7, dotProduct], by simp [dotProduct]⟩

end

end ExplicitBounds.ThetaFunctions

end

section

section

open ExplicitBounds.IsOpenInterPreimageIsOpenComplTheory
namespace ExplicitBounds.ThetaFunctions

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {k : ℝ} {F : FinInProof n → ℂ}

theorem analyticOnNhdGt_4 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {Ω : E → Matrix n n ℂ} {z : E → n → ℂ}
    (mvPowerSeriesPderiv : ∀ i j, DifferentiableOn ℂ (fun u => Ω u i j) U) (hz : DifferentiableOn ℂ z U)
    (h : ∀ u ∈ U, IsSymmPosDefCondition (Ω u)) :
      AnalyticOnNhd ℂ (fun u => expInProof_21 (Ω u) (z u)) U := by
  have hz' : ∀ i, DifferentiableOn ℂ (fun u => z u i) U := differentiableOn_pi.1 hz
  unfold expInProof_21
  refine analyticOnNhdGtSum_2 hU (fun l => ?_) fun u hu => ?_
  · refine differentiableExp.comp_differentiableOn ?_
    simp only [dotProduct, mulVec, Pi.add_apply, two_smul]
    refine DifferentiableOn.fun_sum fun i _ => DifferentiableOn.const_mul ?_ _
    refine DifferentiableOn.add ?_ ((hz' i).add (hz' i))
    exact DifferentiableOn.fun_sum fun j _ => (mvPowerSeriesPderiv i j).mul_const _
  · obtain ⟨c, c0, hc⟩ := sumBound_14 (h u hu).2
    have hn := hU.mem_nhds hu
    have h1 : ∀ᶠ x in nhds u, ∀ i j, |(Ω x i j).im - ((Ω u).map im) i j| ≤ c / 2 := by
      simp only [Filter.eventually_all]
      intro i j
      have := Metric.tendsto_nhds.1
        ((continuous_im.continuousAt).comp ((mvPowerSeriesPderiv i j).continuousOn.continuousAt hn)).tendsto
        (c / 2) (by positivity)
      filter_upwards [this] with x hx
      exact le_of_lt (by simpa [Real.dist_eq] using hx)
    have h2 : ∀ᶠ x in nhds u, ∀ i, |(z x i).im| ≤ ‖z u‖ + 1 := by
      have := Metric.tendsto_nhds.1 (hz.continuousOn.continuousAt hn).tendsto 1 one_pos
      filter_upwards [this] with x hx i
      rw [dist_eq_norm] at hx
      have h3 := norm_le_norm_add_norm_sub' (z x) (z u)
      have h4 := norm_le_pi_norm (z x) i
      have h5 := abs_im_le_norm (z x i)
      linarith
    refine ⟨fun l => Real.exp (Real.pi * ((2 * (‖z u‖ + 1) + 1) ^ 2 / (4 * (c / 2)))) *
      Real.exp (-∑ i, |(l i : ℝ)|), expGt_3.mul_left _, ?_⟩
    filter_upwards [h1, h2] with x hx1 hx2 l
    exact normLeExp_2 (by positivity) (fun y => by
      have := hc y
      rwa [show 2 * (c / 2) = c by ring]) hx1 hx2 l

theorem analyticOnNhdGt_3 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {Ω : E → Matrix n n ℂ} {z : E → n → ℂ}
    (mvPowerSeriesPderiv : ∀ i j, DifferentiableOn ℂ (fun u => Ω u i j) U) (hz : DifferentiableOn ℂ z U)
    (h : ∀ u ∈ U, IsSymmPosDefCondition (Ω u)) (m : ℕ) :
      AnalyticOnNhd ℂ (fun u => expInProof_24 m (Ω u) (z u)) U := by
  have hz' : ∀ i, DifferentiableOn ℂ (fun u => z u i) U := differentiableOn_pi.1 hz
  rw [analyticOnNhd_pi_iff]
  intro b
  have hp : ∀ i, DifferentiableOn ℂ (fun u => explicitBounds_3 (Ω u) (explicitBounds_4 b) i) U := by
    intro i
    simp only [explicitBounds_3, dotProduct, mulVec, Pi.add_apply]
    exact (DifferentiableOn.fun_sum fun j _ => (mvPowerSeriesPderiv i j).mul_const _).add_const _
  unfold expInProof_24
  refine AnalyticOnNhd.mul (analyticOnNhdInProof_4 hU ?_)
    (analyticOnNhdGt_4 hU mvPowerSeriesPderiv ?_ h)
  · refine differentiableExp.comp_differentiableOn ?_
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact DifferentiableOn.fun_sum fun i _ =>
      ((hp i).add ((hz' i).const_mul _)).const_mul _
  · rw [differentiableOn_pi]
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((hz' i).const_mul _).add (hp i)

theorem IsSymmPosDefCondition.existsToFunMapAdd (h : IsSymmPosDefCondition Ω) :
    ∃ P : FinInProof n ≃L[ℝ] (n → ℂ), ⇑P = explicitBounds_3 Ω := by
  let L : FinInProof n →ₗ[ℝ] (n → ℂ) :=
    { toFun := explicitBounds_3 Ω
      map_add' := addIdentity_79
      map_smul' := fun c a => by
        rw [smulFstSmulSndEq_2]; funext i; simp }
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have ha' : explicitBounds_3 Ω a = 0 := ha
    have h1 : Ω.map im *ᵥ a.1 = 0 := by
      rw [← mulVecDotProductGt]
      funext i
      have := congrArg (fun v => (v i).im) ha'
      simpa [explicitBounds_3, explicitBounds_5] using this
    have h2 : a.1 = 0 := by
      by_contra h0
      have := h.2.dotProduct_mulVec_pos h0
      rw [h1] at this; simp at this
    have h3 : a.2 = 0 := by
      funext i
      have := congrFun ha' i
      simpa [explicitBounds_3, h2, explicitBounds_5, mulVec, dotProduct] using this
    exact Prod.ext h2 h3
  have hd : Module.finrank ℝ (FinInProof n) = Module.finrank ℝ (n → ℂ) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype]
    simp; ring
  exact ⟨(L.linearEquivOfInjective hi hd).toContinuousLinearEquiv, rfl⟩

theorem expIdentity_14 (k : ℝ) (a b : FinInProof n) (F : FinInProof n → ℂ) :
    expDifferentiable k a (expDifferentiable k b F) = expInProof_3 (k * explicitBounds b a) • expDifferentiable k
      (a + b) F := by
  funext x
  simp only [expDifferentiable, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, ← expIdentity_4, ← expIdentity_4, addIdentity_353,
    addIdentity_349, add_assoc x]
  congr 2
  push_cast; ring

theorem DifferentiableExpCondition.expDifferentiable (h : IsSymmPosDefCondition Ω) (hF : DifferentiableExpCondition Ω k F)
    (b : FinInProof n) : DifferentiableExpCondition Ω k (ThetaFunctions.expDifferentiable k b F) := by
  obtain ⟨f, hf, e⟩ := hF
  refine ⟨fun z =>
    expInProof_3 (k * (2 * (explicitBounds_5 b.1 ⬝ᵥ z) + explicitBounds_5 b.1 ⬝ᵥ explicitBounds_3 Ω b)) * f
      (z + explicitBounds_3 Ω b), ?_,
    fun a => ?_⟩
  · refine Differentiable.mul (differentiableExp.comp ?_) (hf.comp (by fun_prop))
    simp only [dotProduct]; fun_prop
  · simp only [ThetaFunctions.expDifferentiable]
    rw [e, addIdentity_79, ← mul_assoc, ← mul_assoc, ← expIdentity_4, ← expIdentity_4]
    congr 2
    rw [Prod.fst_add, explicitBoundsIdentity_6, add_dotProduct, dotProduct_add, dotProduct_add,
      addIdentity_156 h.1 a b, dotProductCommEq_4 a b]
    push_cast; ring

theorem DifferentiableExpCondition.continuousInProof (hF : DifferentiableExpCondition Ω k F) : Continuous F := by
  obtain ⟨f, hf, e⟩ := hF
  have hp : Continuous (explicitBounds_3 Ω) := by
    refine continuous_pi fun i => ?_
    simp only [explicitBounds_3, explicitBounds_5, mulVec, dotProduct, Pi.add_apply]; fun_prop
  rw [show F = _ from funext e]
  refine Continuous.mul (differentiableExp.continuous.comp ?_) (hf.continuous.comp hp)
  simp only [dotProduct, explicitBounds_5]; fun_prop

theorem DifferentiableExpCondition.add {G : FinInProof n → ℂ} (hF : DifferentiableExpCondition Ω k F)
    (hG : DifferentiableExpCondition Ω k G) : DifferentiableExpCondition Ω k (F + G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨g, hg, e'⟩ := hG
  exact ⟨f + g, hf.add hg, fun a => by simp only [Pi.add_apply, e, e', mul_add]⟩

theorem DifferentiableExpCondition.smul (hF : DifferentiableExpCondition Ω k F) (c : ℂ) :
    DifferentiableExpCondition Ω k (c • F) := by
  obtain ⟨f, hf, e⟩ := hF
  exact ⟨c • f, hf.const_smul c, fun a => by
    simp only [Pi.smul_apply, e, smul_eq_mul]; ring⟩

theorem DifferentiableExpCondition.valueNeZero_20 (h : IsSymmPosDefCondition Ω) {k' : ℝ} {G : FinInProof n →
    ℂ} (hF : DifferentiableExpCondition Ω k F) (hG : DifferentiableExpCondition Ω k' G)
    (h₁ : F ≠ 0) (h₂ : G ≠ 0) : F * G ≠ 0 := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨g, hg, e'⟩ := hG
  obtain ⟨P, hP⟩ := h.existsToFunMapAdd
  intro h0
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h₁
  have hfaImpl : f (explicitBounds_3 Ω a) ≠ 0 := fun h => ha (by rw [e, h]; simp)
  have hfg : ∀ z, f z ≠ 0 → g z = 0 := by
    intro z hz
    obtain ⟨x, rfl⟩ := P.surjective z
    have := congrFun h0 x
    rw [Pi.mul_apply, e, e', ← hP] at this
    simpa [expNeZero, hz] using this
  have hga : AnalyticOnNhd ℂ g Set.univ :=
    analyticOnNhdInProof_4 isOpen_univ hg.differentiableOn
  have logHeightLeFinrank : g =ᶠ[nhds (explicitBounds_3 Ω a)] 0 := by
    filter_upwards [hf.continuous.continuousAt.eventually_ne hfaImpl] with z hz using hfg z hz
  have hg0 := hga.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) logHeightLeFinrank
  apply h₂
  funext x
  rw [e', hg0 (Set.mem_univ _)]; simp

theorem DifferentiableExpCondition.inlMemInr (h : IsSymmPosDefCondition Ω) {α n' : Type} [Fintype α] [Fintype n']
    [DecidableEq n']
    {W : α → Matrix n' n' ℂ} (hW : ∀ i, IsSymmPosDefCondition (W i)) {l : α → ℝ} {G : α → FinInProof n' →
      ℂ}
    (hG : ∀ i, DifferentiableExpCondition (W i) (l i) (G i)) (T : α → FinInProof n →ₗ[ℝ] FinInProof n')
      (M : α → Matrix n' n ℂ)
    (hM : ∀ i a, explicitBounds_3 (W i) (T i a) = M i *ᵥ explicitBounds_3 Ω a)
    (hs : ∀ a b, ∑ i, l i * explicitBounds (T i a) (T i b) = k * explicitBounds a b) :
    DifferentiableExpCondition Ω k fun a => ∏ i, G i (T i a) := by
  classical
  choose g hg e using hG
  obtain ⟨P, hP⟩ := h.existsToFunMapAdd
  let v : FinInProof n → n → ℂ :=
    fun a => ∑ i, (l i : ℂ) • (explicitBounds_5 (T i a).1 ᵥ* M i) - (k : ℂ) • explicitBounds_5 a.1
  have hvImpl : ∀ a b, v a ⬝ᵥ explicitBounds_3 Ω b =
      ∑ i, (l i : ℂ) * (explicitBounds_5 (T i a).1 ⬝ᵥ explicitBounds_3 (W i) (T i b)) - k *
        (explicitBounds_5 a.1 ⬝ᵥ explicitBounds_3 Ω b) := by
    intro a b
    simp only [v, sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, hM,
      dotProduct_mulVec]
  have hsym : ∀ a b, v a ⬝ᵥ explicitBounds_3 Ω b = v b ⬝ᵥ explicitBounds_3 Ω a := by
    intro a b
    have h1 : ∑ i, (l i : ℂ) * (explicitBounds (T i a) (T i b) : ℝ) = k *
      (explicitBounds a b : ℝ) := by
      exact_mod_cast hs a b
    rw [hvImpl, hvImpl, addIdentity_156 h.1 a b]
    simp only [fun i => addIdentity_156 (hW i).1 (T i a) (T i b), mul_add,
      Finset.sum_add_distrib, h1]
    ring
  let q : (n → ℂ) → ℂ := fun z => ∑ j, (v (P.symm (Pi.single j 1)) ⬝ᵥ z) * z j
  have hq : ∀ a, q (explicitBounds_3 Ω a) = v a ⬝ᵥ explicitBounds_3 Ω a := by
    intro a
    change _ = ∑ j, v a j * explicitBounds_3 Ω a j
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hsym, ← hP, P.apply_symm_apply, dotProduct_single, mul_one]
  refine ⟨fun z => expInProof_3 (q z) * ∏ i, g i (M i *ᵥ z), ?_, fun a => ?_⟩
  · refine Differentiable.mul (differentiableExp.comp ?_) ?_
    · simp only [q, dotProduct]; fun_prop
    · have hd : ∀ i, Differentiable ℂ fun z => g i (M i *ᵥ z) := by
        intro i
        refine (hg i).comp ?_
        rw [differentiable_pi]
        intro j
        simp only [mulVec, dotProduct]; fun_prop
      intro z
      exact (HasFDerivAt.finsetProd fun i _ => (hd i z).hasFDerivAt).differentiableAt
  · simp only [e]
    rw [Finset.prod_mul_distrib, ← expIdentity_31, ← mul_assoc, ← expIdentity_4, hq, hvImpl]
    simp only [hM]
    congr 2
    ring

theorem IsSymmPosDefCondition.isOpenUnivDifferentiableOnConst (h : IsSymmPosDefCondition Ω) :
    DifferentiableExpCondition Ω 1 (expInProof_6 Ω) := by
  refine ⟨expInProof_21 Ω, ?_, fun a => by simp [expInProof_6]⟩
  have := analyticOnNhdGt_4 (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id fun _ _ => h
  exact differentiableOn_univ.1 this.differentiableOn

theorem IsSymmPosDefCondition.expDifferentiableEqPow (h : IsSymmPosDefCondition Ω) (l : (n →
    ℤ) × (n → ℤ)) :
    expDifferentiable 1 (explicitBounds_2 l) (expInProof_6 Ω) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • expInProof_6 Ω := by
  funext a
  simp only [expDifferentiable, expInProof_6, Pi.smul_apply, smul_eq_mul]
  rw [addIdentity_79, expIdentity_84 h.1, ← expEqPow_4, ← mul_assoc, ← mul_assoc,
    ← mul_assoc,
    ← expIdentity_4, ← expIdentity_4, ← expIdentity_4]
  congr 2
  have e : explicitBounds_5 (explicitBounds_2 l).1 ⬝ᵥ explicitBounds_3 Ω (explicitBounds_2 l) =
      explicitBounds_5 (explicitBounds_2 l).1 ⬝ᵥ Ω *ᵥ explicitBounds_5 (explicitBounds_2 l).1 +
        ((l.1 ⬝ᵥ l.2 : ℤ) : ℂ) := by
    rw [explicitBounds_3, dotProduct_add]; simp [explicitBounds_5, explicitBounds_2, dotProduct]
  rw [Prod.fst_add, explicitBoundsIdentity_6, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_add,
    addIdentity_156 h.1 a (explicitBounds_2 l), dotProductCommEq_4 a (explicitBounds_2 l), e,
      two_smul, dotProduct_add]
  push_cast; ring

theorem fstNegNegDotProductEq (a : FinInProof n) : expInProof_6 Ω (-a) = expInProof_6 Ω a := by
  simp only [expInProof_6, fstNegSndNegEq_2, expIdentity_78, Prod.fst_neg, explicitBoundsIdentity_10,
    neg_dotProduct,
    dotProduct_neg, neg_neg]

theorem IsSymmPosDefCondition.subalgebraOpensEqExp (h : IsSymmPosDefCondition Ω) (m : ℕ)
    (a : FinInProof n) :
    subalgebraOpens_2 m Ω a = expInProof_3
      (m ^ 2 * (explicitBounds_5 a.1 ⬝ᵥ explicitBounds_3 Ω a)) • expInProof_24 m Ω
      (explicitBounds_3 Ω a) := by
  funext b
  simp only [subalgebraOpens_2, expInProof_24, expDifferentiable, expInProof_6, Pi.smul_apply,
    smul_eq_mul]
  have e := addIdentity_156 h.1 ((m : ℝ) • a) (explicitBounds_4 b)
  rw [addIdentity_79, ← mul_assoc, ← mul_assoc, ← expIdentity_4, ← expIdentity_4, Prod.fst_add,
    explicitBoundsIdentity_6, add_dotProduct, dotProduct_add, dotProduct_add, e,
    dotProductCommEq_4 ((m : ℝ) • a) (explicitBounds_4 b), smulFstSmulSndEq_2, Prod.smul_fst,
      explicitBoundsIdentity_4]
  simp only [dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul, ofReal_natCast]
  congr 2
  push_cast; ring

theorem IsSymmPosDefCondition.subalgebraOpensEqExp_2 (h : IsSymmPosDefCondition Ω) {m : ℕ}
    (hm : Even m) (a : FinInProof n) (l : (n → ℤ) × (n → ℤ)) :
    subalgebraOpens_2 m Ω (a + explicitBounds_2 l) = expInProof_3 (m ^ 2 * explicitBounds a
      (explicitBounds_2 l)) • subalgebraOpens_2 m Ω a := by
  funext b
  have e1 : (m : ℝ) • explicitBounds_2 l = explicitBounds_2 ((m : ℤ) • l) := by
    ext i <;> simp [explicitBounds_2]
  have e2 : (-1 : ℂ) ^ (((m : ℤ) • l).1 ⬝ᵥ ((m : ℤ) • l).2) = 1 := by
    apply Even.neg_one_zpow
    rw [Prod.smul_fst, smul_dotProduct, smul_eq_mul]
    exact (Even.natCast hm).mul_right _
  have e3Impl := congrFun (h.expDifferentiableEqPow ((m : ℤ) • l))
    ((m : ℝ) • a + explicitBounds_4 b)
  rw [e2, one_smul, ← e1] at e3Impl
  obtain ⟨N, hN⟩ :
    ∃ N : ℤ, (m : ℝ) * explicitBounds (explicitBounds_4 b) (explicitBounds_2 l) = N := by
    rcases Nat.eq_zero_or_pos m with rfl | m0
    · exact ⟨0, by simp⟩
    · have : (m : ℝ) • explicitBounds_4 b = explicitBounds_2 (fun i => (b.1 i : ℤ), fun i =>
        (b.2 i : ℤ)) := by
        have : (m : ℝ) ≠ 0 := by positivity
        ext i <;> simp [explicitBounds_2, explicitBounds_4] <;> field_simp
      exact ⟨_, by rw [← mulIdentity_447, this, subIdentity_86]⟩
  simp only [subalgebraOpens_2, expDifferentiable, Pi.smul_apply, smul_eq_mul] at e3Impl ⊢
  rw [← e3Impl, smul_add, add_right_comm ((m : ℝ) • a), ← mul_assoc, ← mul_assoc, ← expIdentity_4,
    ← expIdentity_4]
  congr 1
  rw [← mul_one (expInProof_3 (_ + _ + _)), ← expEqOne_3 N, ← expIdentity_4]
  congr 1
  simp only [addIdentity_349, mulIdentity_447, mulIdentity_409,
    dotProductCommEq_4 a (explicitBounds_2 l),
      dotProductCommEq_4 (explicitBounds_4 b) (explicitBounds_2 l)]
  have : (N : ℂ) = (m : ℂ) * (explicitBounds (explicitBounds_4 b) (explicitBounds_2 l) : ℝ) := by
    exact_mod_cast hN.symm
  rw [this]
  push_cast; ring

theorem denseInProof_9 : Dense {a : FinInProof n | ExplicitBoundsCondition_3 a} := by
  rw [Metric.dense_iff]
  intro a ε ε0
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt ε0
  have m0 : (0 : ℝ) < m + 1 := by positivity
  have key : ∀ x : ℝ, dist ((⌊(m + 1) * x⌋ : ℝ) / (m + 1)) x < ε := by
    intro x
    refine lt_of_le_of_lt ?_ hm
    have h1 := Int.floor_le ((m + 1) * x)
    have h2 := Int.lt_floor_add_one ((m + 1) * x)
    rw [Real.dist_eq, show (⌊(m + 1) * x⌋ : ℝ) / (m + 1) - x =
      (⌊(m + 1) * x⌋ - (m + 1) * x) / (m + 1) by field_simp, abs_div, abs_of_pos m0]
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) m0.le <;> linarith
  refine ⟨(fun i => (⌊(m + 1) * a.1 i⌋ : ℝ) / (m + 1), fun i => (⌊(m + 1) * a.2 i⌋ : ℝ) / (m + 1)),
    ?_, m + 1, (fun i => ⌊(m + 1) * a.1 i⌋, fun i => ⌊(m + 1) * a.2 i⌋), m.succ_ne_zero, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_pi_lt_iff ε0).2 fun i => key _, (dist_pi_lt_iff ε0).2 fun i => key _⟩
  · ext i <;> simp [explicitBounds_2] <;> field_simp

end ExplicitBounds.ThetaFunctions

end

namespace ExplicitBounds.ThetaFunctions

open Complex ComplexConjugate
open MvPolynomial
variable {κ N : ℕ} {σ : RingAut ℂ} {τ τ' : ℂ}

theorem expIdentity_107 (t : ℂ) (n : ℕ) : expInProof_3 (n * t) = expInProof_3 t ^ n := by
  rw [expInProof_3, expInProof_3, ← exp_nat_mul, mul_left_comm]

end ExplicitBounds.ThetaFunctions

end
