import P.MilnorWoodMethod.BoundedCocycles.BirationalData

noncomputable section

open Set Filter Topology

namespace Arithmetic.MilnorWood.Order
open Hyperbolic (Space)

variable {X Z G : Type}

private lemma finCasesEq_19 (ξ : Space 1) : mvPolynomialEqAeval (ξ 0) = ξ := by
  funext i
  fin_cases i
  rfl

private lemma continuousInProof_96 : Continuous mvPolynomialEqAeval := continuous_pi fun _ => continuous_id

private lemma differentiableInProof_23 : Differentiable ℂ mvPolynomialEqAeval := differentiable_pi.2 fun _ => differentiable_id

private lemma qNeEval_5 {C : SpaceMvPolynomialIsCoveringMapOnData X 1} (hΔ : C.Δ ≠ 0) :
    ∃ Q : Polynomial ℂ, Q ≠ 0 ∧ ∀ t, Q.eval t = MvPolynomial.eval (mvPolynomialEqAeval t) C.Δ := by
  have logHeightLeFinrank : ∀ t, ((MvPolynomial.aeval fun _ => Polynomial.X : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] Polynomial ℂ)
      C.Δ).eval t = MvPolynomial.eval (mvPolynomialEqAeval t) C.Δ := by
    intro t
    rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp only [Polynomial.aeval_X]
    rfl
  refine ⟨_, fun hQ => hΔ (MvPolynomial.funext fun ξ => ?_), logHeightLeFinrank⟩
  rw [← finCasesEq_19 ξ, ← logHeightLeFinrank, hQ, Polynomial.eval_zero, map_zero]

private lemma aevalIdentity_816 {C : SpaceMvPolynomialIsCoveringMapOnData X 1} {Q : Polynomial ℂ} (hQ : Q ≠ 0)
    (logHeightLeFinrank : ∀ t, Q.eval t = MvPolynomial.eval (mvPolynomialEqAeval t) C.Δ) : (aevalIdentity_13 C).Finite := by
  convert Polynomial.finite_setOfPred_isRoot hQ using 1
  ext t
  simp [aevalIdentity_13, logHeightLeFinrank]

variable [TopologicalSpace X] [TopologicalSpace Z]

private lemma preimageContinuous {R : SpaceMvPolynomialIsCoveringMapOnData X 1} {O : Set (Space 1)} {σ : Space 1 → X} (h : R.IsOpenDifferentiableOnCondition O σ) :
    DerivationMatrixPosValuationData R (mvPolynomialEqAeval ⁻¹' O) (σ ∘ mvPolynomialEqAeval) :=
  ⟨h.1.preimage continuousInProof_96, h.2.1.comp continuousInProof_96.continuousOn (mapsTo_preimage _ _), fun _ ht => h.2.2 _ ht⟩

private lemma spaceGt_4 {R : SpaceMvPolynomialIsCoveringMapOnData X 1} {O : Set ℂ} {τ : ℂ → X} (h : DerivationMatrixPosValuationData R O τ) :
    R.IsOpenDifferentiableOnCondition ((fun ξ : Space 1 => ξ 0) ⁻¹' O) (fun ξ => τ (ξ 0)) :=
  ⟨h.1.preimage (continuous_apply 0), h.2.1.comp (continuous_apply 0).continuousOn (mapsTo_preimage _ _),
    fun ξ hξ => ⟨(h.2.2 _ hξ).1, (h.2.2 _ hξ).2.trans (finCasesEq_19 ξ)⟩⟩

variable [Group G] [MulAction G Z]

private lemma sumLeB_17 {π : Z → X} {Ω : Set X} (h : MatrixSquareAlternatingBlockData G π Ω) {s : Z → ℂ} {b : ℝ} {z : Z}
    (hz : π z ∈ Ω) (hb : ∀ A : Finset Z, (∀ w ∈ A, π w = π z) → ∑ w ∈ A, ‖s w‖ ^ 2 ≤ b) (A : Finset G) :
    ∑ g ∈ A, ‖s (g⁻¹ • z)‖ ^ 2 ≤ b := by
  classical
  have hinj : Set.InjOn (fun g : G => g⁻¹ • z) A := by
    intro g _ k _ hgk
    exact inv_injective ((h.trans z _ hz (h.inv _ _)).unique rfl hgk.symm)
  rw [← Finset.sum_image (f := fun w => ‖s w‖ ^ 2) hinj]
  refine hb _ fun w hw => ?_
  obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hw
  exact h.inv _ _

private lemma disjointUnionEqSum_2 {π : Z → X} {Ω : Set X} (h : MatrixSquareAlternatingBlockData G π Ω) (s : Z → ℂ) {z : Z}
    (hz : π z ∈ Ω) : disjointUnionImpl π s (π z) = ∑' g : G, ‖s (g⁻¹ • z)‖ ^ 2 := by
  have hbij : Function.Bijective fun g : G => (⟨g⁻¹ • z, h.inv _ _⟩ : π ⁻¹' {π z}) := by
    refine ⟨fun g k hgk => inv_injective ((h.trans z _ hz (h.inv _ _)).unique rfl (Subtype.ext_iff.1 hgk).symm),
      fun w => ?_⟩
    obtain ⟨u, hu, -⟩ := h.trans z w hz w.2
    exact ⟨u⁻¹, Subtype.ext (by simpa using hu)⟩
  exact ((Equiv.ofBijective _ hbij).tsum_eq fun w : π ⁻¹' {π z} => ‖s w‖ ^ 2).symm

theorem bGtFrame : ModelConditionCondition_87 := by
  intro bGt frame X Z G _ _ _ _ C π hC hπ
  obtain ⟨hsplit, homogeneousComponentMemMove, hcover, hlocal⟩ := frame 1 X Z G C π hC hπ
  obtain ⟨Q, hQ, logHeightLeFinrank⟩ := qNeEval_5 hC.1
  refine ⟨⟨Q, hQ, logHeightLeFinrank⟩, aevalIdentity_816 hQ logHeightLeFinrank, ?_, ?_, ?_⟩
  · intro O hO hconv hroots
    obtain ⟨τ, hτ, hbij⟩ := hsplit ((fun ξ : Space 1 => ξ 0) ⁻¹' O) (hO.preimage (continuous_apply 0))
      (hconv.linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0))
      (fun ξ hξ => by simpa [aevalIdentity_13, finCasesEq_19] using hroots hξ)
    exact ⟨fun i => τ i ∘ mvPolynomialEqAeval, fun i => preimageContinuous (hτ i), fun t ht => hbij (mvPolynomialEqAeval t) ht⟩
  · intro z hz
    obtain ⟨O, σ, hσ, hO, hAlgebraMapIdentity_11⟩ := hcover z hz
    refine ⟨mvPolynomialEqAeval ⁻¹' O, σ ∘ mvPolynomialEqAeval, preimageContinuous hσ, ?_, ?_⟩
    · show mvPolynomialEqAeval (C.p (π z) 0) ∈ O
      rw [finCasesEq_19]
      exact hO
    · show σ (mvPolynomialEqAeval (C.p (π z) 0)) = z
      rw [finCasesEq_19]
      exact hAlgebraMapIdentity_11
  · intro O τ hτ
    have hσ := spaceGt_4 hτ
    obtain ⟨hbase, hg, hloc⟩ := homogeneousComponentMemMove _ _ hσ
    have hmem : ∀ w ∈ O, π (τ w) ∈ C.Ω := fun w hw => (hτ.2.2 w hw).1
    refine ⟨fun g => preimageContinuous (hg g),
      fun t ht => ⟨hloc (mvPolynomialEqAeval t) ht, (bGt.fderivIdentity_2 1 X C hC).2.2.2.1 _ _ hbase (mvPolynomialEqAeval t) ht⟩, ?_, ?_⟩
    · intro O' τ' t hτ' ht ht' heq
      obtain ⟨g, hgt⟩ := hlocal _ _ _ _ (mvPolynomialEqAeval t) hσ (spaceGt_4 hτ') ht ht' heq
      exact ⟨g, (continuousInProof_96.tendsto t).eventually hgt⟩
    · intro s L hs hL
      obtain ⟨t2SpaceInProof_4, K, hK⟩ := hs
      have hcont : ContinuousOn (fun w => π (τ w)) O :=
        hbase.2.1.comp continuousInProof_96.continuousOn fun w hw => hw
      refine ⟨⟨hτ.1, fun g => ?_, fun t ht => ?_⟩, fun t ht => disjointUnionEqSum_2 hπ s (hmem t ht)⟩
      · exact (t2SpaceInProof_4 _ _ (hg g⁻¹)).comp differentiableInProof_23.differentiableOn fun w hw => hw
      · have hLc : ContinuousAt (fun w => L (π (τ w))) t :=
          (hL.comp hcont fun w hw => hmem w hw).continuousAt (hτ.1.mem_nhds ht)
        refine ⟨|K| * Real.exp (L (π (τ t)) + 1), ?_⟩
        filter_upwards [hτ.1.mem_nhds ht, Filter.Tendsto.eventually hLc (gt_mem_nhds (lt_add_one (L (π (τ t)))))]
          with w hw hlt A
        exact (sumLeB_17 hπ (hmem w hw) (fun A hA => hK _ (hmem w hw) A hA) A).trans
          ((mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hlt.le) (abs_nonneg K)))

end Arithmetic.MilnorWood.Order
