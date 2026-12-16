import P.MilnorWoodMethod.L2RiemannRoch.SaturationPointCount

noncomputable section

namespace Arithmetic.MilnorWood.CountImpl

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic (Space detIdentity)

namespace topIdentity_40

theorem orderNonpos {X : Type} (Ω : Set X) (σ : ℂ → X) (θ : X → ℝ) (t K : ℝ)
    (mvPowerSeriesPderiv : ∀ᶠ s in 𝓝[≠] (0 : ℂ), σ s ∈ Ω) (hK : ∀ x ∈ Ω, 0 ≤ θ x + K)
    (ht : LogCondition_2 σ θ t) : t ≤ 0 := by
  by_contra h
  replace h := not_le.mp h
  obtain ⟨c, hc⟩ := ht
  have differentiableOnEqExp : Tendsto (fun s : ℂ => Real.log (‖s‖ ^ 2)) (𝓝[≠] (0 : ℂ)) atBot := by
    simp_rw [Real.log_pow]
    push_cast
    exact (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).const_mul_atBot two_pos
  obtain ⟨s, hs1, hs2Impl, hEquivIdentity⟩ :=
    ((differentiableOnEqExp.eventually_lt_atBot ((-K - c - 1) / t)).and (hc.and mvPowerSeriesPderiv)).exists
  have h1 := (lt_div_iff₀ h).mp hs1
  have h2 := (abs_le.mp hs2Impl).2
  have h3 := hK _ hEquivIdentity
  nlinarith

theorem andMono_2 {X : Type} (σ : ℂ → X) (κ θ : X → ℝ) (a t ε : ℝ) (hκ : LogCondition_2 σ κ a)
    (hθ : LogCondition_2 σ θ t) : LogCondition_2 σ (fun x => κ x - ε * θ x) (a - ε * t) := by
  obtain ⟨c1, h1⟩ := hκ
  obtain ⟨c2, h2⟩ := hθ
  refine ⟨c1 + |ε| * c2, ?_⟩
  filter_upwards [h1, h2] with s hs1 hs2Impl
  have e : κ (σ s) - ε * θ (σ s) - (a - ε * t) * Real.log (‖s‖ ^ 2) =
      (κ (σ s) - a * Real.log (‖s‖ ^ 2)) - ε * (θ (σ s) - t * Real.log (‖s‖ ^ 2)) := by ring
  rw [e]
  calc _ ≤ |κ (σ s) - a * Real.log (‖s‖ ^ 2)| + |ε * (θ (σ s) - t * Real.log (‖s‖ ^ 2))| :=
        abs_sub _ _
    _ ≤ c1 + |ε| * c2 := by rw [abs_mul]; gcongr

theorem addBound_571 (a t o : ℤ) (ε : ℝ) (ht : t ≤ 0)
    (h : -1 < (a : ℝ) - ε * t + o) : (1 + ε) * (t : ℝ) ≤ (a : ℝ) + o := by
  rcases lt_or_eq_of_le ht with ht' | ht'
  · have h1 : t ≤ 0 - 1 := Int.le_sub_one_of_lt ht'
    have h2 : (t : ℝ) ≤ -1 := by exact_mod_cast h1
    nlinarith
  · subst ht'
    have h1 : (-1 : ℝ) < ((a + o : ℤ) : ℝ) := by push_cast; simpa using h
    have h2 : (-1 : ℤ) < a + o := by exact_mod_cast h1
    have h3 : (0 : ℤ) ≤ a + o := by omega
    have h4 : (0 : ℝ) ≤ ((a + o : ℤ) : ℝ) := by exact_mod_cast h3
    push_cast at h4
    simpa using h4

end topIdentity_40

theorem topIdentity_40 : ModelConditionCondition_84 := by
  intro l fixInProof_3 hECImpl X _ C κ θ ε hC hκ hθ hValuePos_26 hε hENNRealGt
  obtain ⟨k, β, e, σ, r, hE⟩ := l.topIdentity X C hC
  obtain ⟨hr, -, hEi, -⟩ := id hE
  obtain ⟨-, -, hInt, -, lKCondition, -, -⟩ := l.sliceInProof_2 X C k β e σ r hC hE
  obtain ⟨-, -, -, -, -, hTendstoNormZero_2, -, -, hTendstoNormZero_3⟩ := l.detIdentityZeroLeOne 1 X C hC
  obtain ⟨hHV_2, -, -, -, hDegree_6⟩ := l.degree X C hC
  have powDvdIdeal : ∀ φ, C.IsCoveringMapOnCondition φ → C.ContinuousOnClosedBallCondition φ := by
    rintro φ ⟨B, B', hB, hB', rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')
  have hCardLeR_2 := (hTendstoNormZero_3 κ (powDvdIdeal κ hκ)).1
  have hCoeffIdentity_6 := (hTendstoNormZero_3 θ (powDvdIdeal θ hθ)).1
  choose analyticAtInProof_76 hMulLeMulOfNonnegLeftIdentity_19 using fun i => hInt κ i hκ
  choose hSubalgebraEqAevalIdentity hLe_117 using fun i => hInt θ i hθ
  have hφc : ContinuousOn (fun x => κ x - ε * θ x) C.Ω := hCardLeR_2.sub (continuousOn_const.mul hCoeffIdentity_6)
  have hordImpl := (fixInProof_3 X C k β e σ r (fun x => κ x - ε * θ x) hC hE hφc).1
    (fun i => (analyticAtInProof_76 i : ℝ) - ε * hSubalgebraEqAevalIdentity i)
    (fun i => topIdentity_40.andMono_2 _ _ _ _ _ _ (hMulLeMulOfNonnegLeftIdentity_19 i) (hLe_117 i))
  have hlt := hordImpl.mp hENNRealGt
  obtain ⟨K, hK⟩ : ∃ K, ∀ x ∈ C.Ω, (0 : X → ℝ) x ≤ θ x + K := hValuePos_26
  have hFinrankEqLeAbsSelf : ∀ i, hSubalgebraEqAevalIdentity i ≤ 0 := by
    intro i
    have hinImpl : ∀ᶠ s in 𝓝[≠] (0 : ℂ), σ i s ∈ C.Ω := by
      have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 := self_mem_nhdsWithin
      have hc : Continuous fun s : ℂ => ‖s‖ ^ e i := continuous_norm.pow _
      have h0 : ‖(0 : ℂ)‖ ^ e i < r := by
        rw [norm_zero, zero_pow (ne_of_gt (hEi i).1)]
        exact hr
      have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e i < r := (hc.tendsto 0).eventually (gt_mem_nhds h0)
      filter_upwards [h1, nhdsWithin_le_nhds h2] with s hs1 hs2Impl
      have hs : s ∈ arithmeticInProof_5 (e i) r := by
        exact ⟨hs1, hs2Impl⟩
      exact ((hEi i).2.2.2 s hs).1
    have := topIdentity_40.orderNonpos C.Ω (σ i) θ (hSubalgebraEqAevalIdentity i) K hinImpl (fun x hx => hK x hx) (hLe_117 i)
    exact_mod_cast this
  have hstepImpl : ∀ i, (1 + ε) * (hSubalgebraEqAevalIdentity i : ℝ) ≤ analyticAtInProof_76 i + elimInProof_54 (β i) (e i) := fun i =>
    topIdentity_40.addBound_571 _ _ _ ε (hFinrankEqLeAbsSelf i) (hlt i)
  have hSumIdentity_6 : C.transcendentalEqFinrank κ = -∑ i, (analyticAtInProof_76 i : ℝ) :=
    hHV_2 _ _ (lKCondition κ (fun i => (analyticAtInProof_76 i : ℝ)) hCardLeR_2 hMulLeMulOfNonnegLeftIdentity_19)
  have groupInProof_4 : C.transcendentalEqFinrank θ = -∑ i, (hSubalgebraEqAevalIdentity i : ℝ) :=
    hHV_2 _ _ (lKCondition θ (fun i => (hSubalgebraEqAevalIdentity i : ℝ)) hCoeffIdentity_6 hLe_117)
  have hg := hECImpl X C k β e σ r 0 1 hC hE hTendstoNormZero_2 le_rfl
  have d0 : C.transcendentalEqFinrank 0 = 0 := by
    have := (hDegree_6 0 (Submodule.zero_mem _)).2.1 0
    simpa using this
  simp only [Nat.cast_one, one_smul, zero_add, d0] at hg
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hstepImpl i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  unfold SpaceMvPolynomialIsCoveringMapOnData.genusImpl
  rw [hSumIdentity_6, groupInProof_4]
  push_cast
  linarith

end Arithmetic.MilnorWood.CountImpl
