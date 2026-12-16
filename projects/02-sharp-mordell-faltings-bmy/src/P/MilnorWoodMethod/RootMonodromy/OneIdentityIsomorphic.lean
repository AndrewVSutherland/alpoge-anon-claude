import P.MilnorWoodMethod.RootMonodromy.BirationalData

noncomputable section

open Set Filter Topology

namespace Arithmetic.MilnorWood.RootMonodromy
open _root_.Arithmetic.MilnorWood.Order

variable {P B G : Type} [TopologicalSpace P] [Group G] {K : B → B → G}

private lemma ArithmeticCondition_116.mulGt_21 {x : P → B} {f : P → G} (hf : ArithmeticCondition_116 K x f) (c : G) :
    ArithmeticCondition_116 K x (fun p => f p * c) := fun p =>
  (hf p).mono fun p' hp' => by simp only [hp', mul_assoc]

private lemma ArithmeticCondition_116.comp {Q : Type} [TopologicalSpace Q] {x : P → B} {f : P → G}
    (hf : ArithmeticCondition_116 K x f) {φ : Q → P} (hφ : Continuous φ) : ArithmeticCondition_116 K (x ∘ φ) (f ∘ φ) :=
  fun q => hφ.continuousAt.eventually (hf (φ q))

private lemma ArithmeticCondition_116.fIdentity_40 [PreconnectedSpace P] {x : P → B} {f f' : P → G}
    (hf : ArithmeticCondition_116 K x f) (hf' : ArithmeticCondition_116 K x f') {p₀ : P} (h₀ : f p₀ = f' p₀) : f = f' := by
  have hopen : IsOpen {p | f p = f' p} := isOpen_iff_mem_nhds.2 fun p hp =>
    ((hf p).and (hf' p)).mono fun p' h => by
      simp only [mem_ofPred_eq] at hp ⊢
      rw [h.1, h.2, hp]
  have hclosed : IsOpen {p | f p = f' p}ᶜ := isOpen_iff_mem_nhds.2 fun p hp =>
    ((hf p).and (hf' p)).mono fun p' h => by
      simp only [mem_compl_iff, mem_ofPred_eq] at hp ⊢
      rw [h.1, h.2]
      exact fun h' => hp (mul_left_cancel h')
  have huniv := IsClopen.eq_univ ⟨isOpen_compl_iff.1 hclosed, hopen⟩ ⟨p₀, h₀⟩
  funext p
  have hp : p ∈ {p | f p = f' p} := huniv ▸ mem_univ p
  exact hp

private lemma ArithmeticCondition_116.oneIdentity_235 [TopologicalSpace B] [SimplyConnectedSpace P] [LocallyPathConnectedSpace P]
    (hcov : TopologicalSpaceMulActionCondition) (hK : ArithmeticConeCondition K) {x : P → B} (hx : Continuous x) (p₀ : P) :
    ∃ f : P → G, ArithmeticCondition_116 K x f ∧ f p₀ = 1 := by
  obtain ⟨t, evalEqFderiv, hnhds⟩ := hcov B G G K hK
  let := t
  obtain ⟨F, ⟨hF₀, hstalk⟩, -⟩ := evalEqFderiv.existsUnique_continuousMap_lifts ⟨x, hx⟩ p₀ (x p₀, 1) rfl
  have hfst : ∀ p, (F p).1 = x p := fun p => congrFun hstalk p
  refine ⟨fun p => (F p).2, fun p => ?_, by simp [hF₀]⟩
  have h : Tendsto F (𝓝 p) (map (fun x' => (x', K (F p).1 x' • (F p).2)) (𝓝 (F p).1)) := by
    rw [← hnhds]
    exact F.continuous.continuousAt
  filter_upwards [h range_mem_map] with p' hp'
  obtain ⟨x', hx'⟩ := hp'
  have h1 : x' = x p' := by rw [← hfst p', ← hx']
  have h2 : (F p').2 = K (F p).1 x' • (F p).2 := by rw [← hx']
  rw [h2, h1, hfst p, smul_eq_mul]

private lemma OpensDifferentiableAtToMulData.isomorphicImpl {x : ℝ → B} {g g' : G} (h : OpensDifferentiableAtToMulData K x g) (h' : OpensDifferentiableAtToMulData K x g') : g = g' := by
  obtain ⟨f, hf, rEqZero, rfl⟩ := h
  obtain ⟨f', hf', hValueEqZero_26, rfl⟩ := h'
  rw [hf.fIdentity_40 hf' (p₀ := 0) (rEqZero.trans hValueEqZero_26.symm)]

private lemma ArithmeticCondition_116.addEqMul_85 {x : ℝ → B} (hx : Function.Periodic x (2 * Real.pi)) {f : ℝ → G}
    (hf : ArithmeticCondition_116 K x f) (rEqZero : f 0 = 1) (θ : ℝ) :
    f (θ + 2 * Real.pi) = f θ * f (2 * Real.pi) := by
  have h := hf.comp (continuous_add_const (2 * Real.pi))
  rw [show (x ∘ fun θ => θ + 2 * Real.pi) = x from funext hx] at h
  have := h.fIdentity_40 (hf.mulGt_21 (f (2 * Real.pi))) (p₀ := 0) (by simp [rEqZero])
  exact congrFun this θ

private lemma ArithmeticCondition_116.mulEqPow_67 {x : ℝ → B} (hx : Function.Periodic x (2 * Real.pi))
    {f : ℝ → G} (hf : ArithmeticCondition_116 K x f) (rEqZero : f 0 = 1) (n : ℤ) :
    f (n * (2 * Real.pi)) = f (2 * Real.pi) ^ n := by
  refine Int.induction_on n (by simp [rEqZero]) (fun i ih => ?_) (fun i ih => ?_)
  · rw [Int.cast_add, Int.cast_one, add_mul, one_mul, hf.addEqMul_85 hx rEqZero, ih, zpow_add_one]
  · have h := hf.addEqMul_85 hx rEqZero (((-(i : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
    have e : ((-(i : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
        ((-(i : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [e, ih] at h
    rw [zpow_sub_one, h, mul_inv_cancel_right]

theorem oneIdentityIsomorphic : ArithmeticCondition_434 := by
  intro hcov B G _ _ K hK
  refine ⟨fun x hx => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨f, hf, rEqZero⟩ := ArithmeticCondition_116.oneIdentity_235 hcov hK hx (0 : ℝ)
    exact ⟨f (2 * Real.pi), ⟨f, hf, rEqZero, rfl⟩, fun g' h' => h'.isomorphicImpl ⟨f, hf, rEqZero, rfl⟩⟩
  · rintro g hper ⟨f, hf, rEqZero, rfl⟩ n
    exact ⟨fun θ => f (n * θ), hf.comp (continuous_const_mul _), by simp [rEqZero],
      hf.mulEqPow_67 hper rEqZero n⟩
  · rintro x g g' hx hp1 hp2 ⟨f1, hf1, hValuationBoundIdentity_5, rfl⟩ ⟨f2, hf2, hFderivIdentity_7, rfl⟩
    obtain ⟨φ, hφ, hConstantCoeffEqZero⟩ := ArithmeticCondition_116.oneIdentity_235 hcov hK hx ((0, 0) : ℝ × ℝ)
    have r1 : φ (2 * Real.pi, 0) = f1 (2 * Real.pi) := congrFun
      ((hφ.comp (continuous_id.prodMk continuous_const : Continuous fun θ : ℝ => (θ, (0 : ℝ)))).fIdentity_40
        hf1 (p₀ := 0) (by simp [hConstantCoeffEqZero, hValuationBoundIdentity_5])) _
    have r2 : φ (0, 2 * Real.pi) = f2 (2 * Real.pi) := congrFun
      ((hφ.comp (continuous_const.prodMk continuous_id : Continuous fun θ : ℝ => ((0 : ℝ), θ))).fIdentity_40
        hf2 (p₀ := 0) (by simp [hConstantCoeffEqZero, hFderivIdentity_7])) _
    have shift : ∀ c : ℝ × ℝ, Function.Periodic x c → ∀ q, φ (q + c) = φ q * φ c := by
      intro c hc q
      have h := hφ.comp (continuous_add_const c)
      rw [show (x ∘ fun q => q + c) = x from funext hc] at h
      exact congrFun (h.fIdentity_40 (hφ.mulGt_21 (φ c)) (p₀ := 0) (by simp; exact hConstantCoeffEqZero)) q
    have d1 : φ (2 * Real.pi, 2 * Real.pi) = f2 (2 * Real.pi) * f1 (2 * Real.pi) := by
      have := shift _ hp1 (0, 2 * Real.pi)
      rw [Prod.mk_add_mk, zero_add, add_zero] at this
      rw [this, r1, r2]
    have d2 : φ (2 * Real.pi, 2 * Real.pi) = f1 (2 * Real.pi) * f2 (2 * Real.pi) := by
      have := shift _ hp2 (2 * Real.pi, 0)
      rw [Prod.mk_add_mk, zero_add, add_zero] at this
      rw [this, r1, r2]
    refine ⟨d2.symm.trans d1, fun θ => φ (θ, θ),
      hφ.comp (continuous_id.prodMk continuous_id : Continuous fun θ : ℝ => (θ, θ)), ?_, d1⟩
    exact hConstantCoeffEqZero

end Arithmetic.MilnorWood.RootMonodromy
