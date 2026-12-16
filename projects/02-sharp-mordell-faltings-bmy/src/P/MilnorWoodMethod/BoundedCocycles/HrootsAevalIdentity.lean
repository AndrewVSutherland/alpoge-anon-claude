import P.MilnorWoodMethod.BoundedCocycles.BirationalData

noncomputable section

open Set Filter Topology

namespace Arithmetic.MilnorWood.Order
open Hyperbolic (Space detIdentity)

section Local
variable {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]

private def disjointUnionInProof_2 (C : SpaceMvPolynomialIsCoveringMapOnData X 1) (π : Z → X) (s : Z → ℂ) (t : ℂ) : ℝ :=
  ∏ᶠ x ∈ C.detLogIff (mvPolynomialEqAeval t), √(disjointUnionImpl π s x)

private lemma differentiableOnEqProd_2 (coreInProof_101 : TopologicalSpaceMulActionCondition_2) (hSqImpl : DifferentiableOnCondition_2) {C : SpaceMvPolynomialIsCoveringMapOnData X 1} {π : Z → X} {s : Z → ℂ}
    {L : X → ℝ} (hC : C.MvPolynomialEvalCondition) (hP : MatrixSquareAlternatingBlockData G π C.Ω) (hS : PullExpCondition C π s L) (hLc : ContinuousOn L C.Ω)
    {t : ℂ} (ht : t ∉ aevalIdentity_13 C) :
    ∃ O : Set ℂ, IsOpen O ∧ t ∈ O ∧ ∃ (y : Fin C.asIdealEqP → ℂ → X) (Φ : Fin C.asIdealEqP → ℂ → lp (fun _ : G => ℂ) 2),
      (∀ i, DifferentiableOn ℂ (Φ i) O) ∧ ∀ w ∈ O, BijOn (fun i => y i w) univ (C.detLogIff (mvPolynomialEqAeval w)) ∧
        (∀ i, ‖Φ i w‖ ^ 2 = disjointUnionImpl π s (y i w)) ∧ disjointUnionInProof_2 C π s w = ∏ i, ‖Φ i w‖ := by
  obtain ⟨-, hfin, hsplit, -, coreInProof_95⟩ := coreInProof_101 X Z G C π hC hP
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl t ht
  obtain ⟨τ, hτ, hbij⟩ := hsplit _ Metric.isOpen_ball (convex_ball t ε) hball
  have hfam := fun i => (coreInProof_95 _ (τ i) (hτ i)).2.2.2 s L hS hLc
  choose Φ hΦ hRootIffIdentity using fun i => hSqImpl G _ _ (hfam i).1
  refine ⟨_, Metric.isOpen_ball, Metric.mem_ball_self hε, fun i w => π (τ i w), Φ, hΦ, fun w hw => ?_⟩
  have hnorm : ∀ i, ‖Φ i w‖ ^ 2 = disjointUnionImpl π s (π (τ i w)) := fun i => by
    rw [((hRootIffIdentity i) w hw).2, ((hfam i).2 w hw)]
  refine ⟨hbij w hw, hnorm, ?_⟩
  rw [disjointUnionInProof_2, ← finprod_mem_eq_of_bijOn (f := fun i => √(disjointUnionImpl π s (π (τ i w)))) _ (hbij w hw)
    (fun i _ => rfl), finprod_mem_univ, finprod_eq_prod_of_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← hnorm i, Real.sqrt_sq (norm_nonneg _)]

end Local

private lemma expBound_210 {q u l K : ℝ} {a D : ℕ} (hq : 0 < q) (hu : 0 < u)
    (h : l ≤ a * ((D + 1) * Real.log u - Real.log q) + K) :
    q ^ a * Real.exp l ≤ Real.exp K * u ^ (a * (D + 1)) := by
  rw [← Real.exp_log (pow_pos hq a), ← Real.exp_log (pow_pos hu (a * (D + 1))), ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Real.log_pow, Real.log_pow]
  push_cast
  nlinarith [h]

theorem hrootsAevalIdentity : ModelConditionCondition_74 := by
  intro logHeightInProof_12 coreInProof_101 hSqImpl naturalInProof_44 X Z G _ _ _ _ C π s L hC hP hL hS mapsToInProof_2
  obtain ⟨⟨Q, hAevalGtElim, hQ⟩, -⟩ := coreInProof_101 X Z G C π hC hP
  obtain ⟨-, -, -, -, -, -, -, -, initInProof_2⟩ := logHeightInProof_12.detIdentityZeroLeOne 1 X C hC
  obtain ⟨hLc, a, K, hK⟩ := initInProof_2 L hL
  obtain ⟨C₀, hC₀⟩ := hS.2
  have hroots : ∀ t, t ∉ aevalIdentity_13 C ↔ Q.eval t ≠ 0 := fun t => by simp only [aevalIdentity_13, Set.mem_ofPred_eq, hQ]
  have nonnegativeLeMax : ∀ x ∈ C.Ω, ∀ A : Finset (π ⁻¹' {x}), ∑ z ∈ A, ‖s z‖ ^ 2 ≤ C₀ * Real.exp (L x) := by
    intro x hx A
    have h := hC₀ x hx (A.map (Function.Embedding.subtype _)) (by
      intro z hz
      obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hz
      exact w.2)
    simpa [Finset.sum_map] using h
  have hsum : ∀ x ∈ C.Ω, Summable fun z : π ⁻¹' {x} => ‖s z‖ ^ 2 :=
    fun x hx => summable_of_sum_le (fun _ => sq_nonneg _) (nonnegativeLeMax x hx)
  have hDisjointUnionIdentity_4 : ∀ x ∈ C.Ω, disjointUnionImpl π s x ≤ C₀ * Real.exp (L x) :=
    fun x hx => Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) (nonnegativeLeMax x hx)
  have hDisjointUnionIdentity_3 : ∀ x ∈ C.Ω, ∀ z, π z = x → s z ≠ 0 → 0 < disjointUnionImpl π s x := fun x hx z hz hs =>
    (hsum x hx).tsum_pos (fun _ => sq_nonneg _) ⟨z, hz⟩ (by positivity)
  have hDisjointUnionIdentity_2 : ∀ x, (∀ z, π z = x → s z = 0) → disjointUnionImpl π s x = 0 := by
    intro x h
    have h0 : (fun z : π ⁻¹' {x} => ‖s z‖ ^ 2) = 0 := funext fun z => by simp [h z z.2]
    simp only [disjointUnionImpl, h0]
    exact tsum_zero
  have hn : ∀ t : ℂ, detIdentity (mvPolynomialEqAeval t) = ‖t‖ ^ 2 := fun t => by simp [detIdentity, mvPolynomialEqAeval]
  have key := fun t (ht : Q.eval t ≠ 0) => differentiableOnEqProd_2 coreInProof_101 hSqImpl hC hP hS hLc ((hroots t).2 ht)
  refine (naturalInProof_44 Q (disjointUnionInProof_2 C π s) (a * C.asIdealEqP) (a * (C.Δ.totalDegree + 1) * C.asIdealEqP)
    ((|C₀| * Real.exp K) ^ C.asIdealEqP) hAevalGtElim ?_ ?_ ?_).subset ?_
  · intro t ht
    obtain ⟨O, hO, hOMembership_3, y, Φ, hΦ, hw⟩ := key t ht
    have appendInProof_8 : O ∈ 𝓝 t := hO.mem_nhds hOMembership_3
    have hcont : ContinuousAt (fun w => ∏ i, ‖Φ i w‖) t :=
      (continuousOn_finsetProd _ fun i _ => (hΦ i).continuousOn.norm).continuousAt appendInProof_8
    exact (hcont.congr (eventually_of_mem appendInProof_8 fun w hw' => ((hw w hw').2.2).symm)).continuousWithinAt
  · intro t ht
    obtain ⟨O, hO, hOMembership_3, y, Φ, hΦ, hw⟩ := key t ht
    obtain ⟨hbij, hnorm, hN⟩ := hw t hOMembership_3
    have appendInProof_8 : O ∈ 𝓝 t := hO.mem_nhds hOMembership_3
    refine ⟨?_, ?_, ?_⟩
    · have elimInProof_170 : 0 < ‖Q.eval t‖ := norm_pos_iff.2 ht
      have hu : 0 < 1 + ‖t‖ ^ 2 := by positivity
      have honeImpl : ∀ i, ‖Q.eval t‖ ^ a * ‖Φ i t‖ ^ 2 ≤
          |C₀| * Real.exp K * (1 + ‖t‖ ^ 2) ^ (a * (C.Δ.totalDegree + 1)) := by
        intro i
        obtain ⟨hx, hpx⟩ := hbij.mapsTo (mem_univ i)
        have hEvalEqInvInv : C.p (y i t) = mvPolynomialEqAeval t := hpx
        have hKx : L (y i t) ≤ a * ((C.Δ.totalDegree + 1) * Real.log (1 + ‖t‖ ^ 2) - Real.log ‖Q.eval t‖) + K := by
          have := hK (y i t) hx
          simpa only [SpaceMvPolynomialIsCoveringMapOnData.α, hEvalEqInvInv, hn, ← hQ] using this
        have h2 := expBound_210 elimInProof_170 hu hKx
        rw [hnorm i]
        calc ‖Q.eval t‖ ^ a * disjointUnionImpl π s (y i t) ≤ ‖Q.eval t‖ ^ a * (|C₀| * Real.exp (L (y i t))) := by
              gcongr
              exact (hDisjointUnionIdentity_4 _ hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
          _ = |C₀| * (‖Q.eval t‖ ^ a * Real.exp (L (y i t))) := by ring
          _ ≤ |C₀| * (Real.exp K * (1 + ‖t‖ ^ 2) ^ (a * (C.Δ.totalDegree + 1))) := by gcongr
          _ = _ := by ring
      calc ‖Q.eval t‖ ^ (a * C.asIdealEqP) * disjointUnionInProof_2 C π s t ^ 2 = ∏ i, (‖Q.eval t‖ ^ a * ‖Φ i t‖ ^ 2) := by
            rw [hN, Finset.prod_mul_distrib, Fin.prod_const, ← pow_mul, Finset.prod_pow]
        _ ≤ ∏ _i : Fin C.asIdealEqP, (|C₀| * Real.exp K * (1 + ‖t‖ ^ 2) ^ (a * (C.Δ.totalDegree + 1))) :=
            Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => honeImpl i
        _ = _ := by rw [Fin.prod_const, mul_pow, ← pow_mul]
    · choose ℓ hℓ hTendstoIdentity_10 using fun i => exists_dual_vector'' ℂ (Φ i t)
      refine ⟨fun w => ∏ i, ℓ i (Φ i w), ?_, ?_, ?_⟩
      · have hd : DifferentiableOn ℂ (∏ i, fun w => ℓ i (Φ i w)) O :=
          DifferentiableOn.finsetProd fun i _ => (ℓ i).differentiable.comp_differentiableOn (hΦ i)
        have he : (∏ i, fun w => ℓ i (Φ i w)) = fun w => ∏ i, ℓ i (Φ i w) := by
          ext w
          simp [Finset.prod_apply]
        exact (he ▸ hd).analyticAt appendInProof_8
      · simp only [norm_prod, hTendstoIdentity_10, hN]
        exact Finset.prod_congr rfl fun i _ => by simp
      · filter_upwards [appendInProof_8] with w hw'
        rw [(hw w hw').2.2, norm_prod]
        exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ =>
          ((ℓ i).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hℓ i))
    · intro h0
      rw [hN] at h0
      obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h0
      have hi0Impl : Φ i t = 0 := norm_eq_zero.1 hi
      obtain ⟨c, hc⟩ := ((hΦ i).differentiableAt appendInProof_8).hasFDerivAt.isBigO_sub.bound
      have valuationAlgebraMap_5 : ∀ᶠ w in 𝓝 t, ∀ j, ‖Φ j w‖ < ‖Φ j t‖ + 1 := eventually_all.2 fun j =>
        ((hΦ j).differentiableAt appendInProof_8).continuousAt.norm.eventually_lt continuousAt_const (lt_add_one _)
      refine ⟨c * ∏ j ∈ Finset.univ.erase i, (‖Φ j t‖ + 1), ?_⟩
      filter_upwards [appendInProof_8, hc, valuationAlgebraMap_5] with w hw' algebraMapInProof_149 hLe_49
      rw [hi0Impl, sub_zero] at algebraMapInProof_149
      rw [(hw w hw').2.2, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      calc ‖Φ i w‖ * ∏ j ∈ Finset.univ.erase i, ‖Φ j w‖
          ≤ (c * ‖w - t‖) * ∏ j ∈ Finset.univ.erase i, (‖Φ j t‖ + 1) :=
            mul_le_mul algebraMapInProof_149 (Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => (hLe_49 j).le)
              (Finset.prod_nonneg fun j _ => norm_nonneg _) ((norm_nonneg _).trans algebraMapInProof_149)
        _ = _ := by ring
  · obtain ⟨t, ht, hPrincipal⟩ := mapsToInProof_2
    have elimInProof_170 := (hroots t).1 ht
    obtain ⟨O, hO, hOMembership_3, y, Φ, hΦ, hw⟩ := key t elimInProof_170
    obtain ⟨hbij, hnorm, hN⟩ := hw t hOMembership_3
    refine ⟨t, elimInProof_170, ?_⟩
    rw [hN, Finset.prod_ne_zero_iff]
    intro i _
    obtain ⟨z, hz, heightLeFinrank⟩ := hPrincipal _ (hbij.mapsTo (mem_univ i))
    have hpos := hDisjointUnionIdentity_3 _ (hbij.mapsTo (mem_univ i)).1 z hz heightLeFinrank
    rw [← hnorm i] at hpos
    intro h
    rw [h] at hpos
    simp at hpos
  · intro t ht
    simp only [Set.mem_ofPred_eq, ChartPushforward] at ht
    push Not at ht
    obtain ⟨x, hx, hzeroImpl⟩ := ht
    have hpx : C.p x = mvPolynomialEqAeval t := hx.2
    have elimInProof_170 : Q.eval t ≠ 0 := by rw [hQ, ← hpx]; exact hC.2.1 x hx.1
    obtain ⟨O, hO, hOMembership_3, y, Φ, hΦ, hw⟩ := key t elimInProof_170
    obtain ⟨hbij, hnorm, hN⟩ := hw t hOMembership_3
    obtain ⟨i, -, hi⟩ := hbij.surjOn hx
    have hi' : y i t = x := hi
    refine ⟨elimInProof_170, ?_⟩
    rw [hN]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have h0 : disjointUnionImpl π s x = 0 := hDisjointUnionIdentity_2 x hzeroImpl
    rw [← hi', ← hnorm i] at h0
    exact pow_eq_zero_iff two_ne_zero |>.1 h0

end Arithmetic.MilnorWood.Order
