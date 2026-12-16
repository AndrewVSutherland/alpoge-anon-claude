import P.MilnorWoodMethod.TowerVolumeBounds.OrderOneCentersIsolated

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic.MilnorWood.Core

private lemma meromorphicAtInProof_2 (β : Option ℂ) (e : ℕ) : MeromorphicAt (elimInProof_11 β e) 0 := by
  cases β with
  | none =>
    have h := ((MeromorphicAt.id (0 : ℂ)).pow e).inv
    exact h.congr (Eventually.of_forall fun s => by simp [elimInProof_11])
  | some b =>
    have h : AnalyticAt ℂ (fun s : ℂ => b + s ^ e) 0 := analyticAt_const.add (analyticAt_id.pow e)
    exact h.meromorphicAt.congr (Eventually.of_forall fun s => by simp [elimInProof_11])

private lemma cDistinct_24 (β : Option ℂ) {e : ℕ} (he : 0 < e) (c : ℂ) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), elimInProof_11 β e s ≠ c := by
  have hpowImpl : Tendsto (fun s : ℂ => s ^ e) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have h := (continuous_pow e).tendsto (0 : ℂ)
    rw [zero_pow he.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hNeInProof : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 := self_mem_nhdsWithin
  cases β with
  | none =>
    have finsuppSingle_53 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s ^ e‖ < 1 / (‖c‖ + 1) :=
      (tendsto_norm_zero.comp hpowImpl).eventually (gt_mem_nhds (by positivity))
    filter_upwards [hNeInProof, finsuppSingle_53] with s hs hsmImpl h
    simp only [elimInProof_11, Option.elim] at h
    have constantZeroNumberField : s ^ e ≠ 0 := pow_ne_zero _ hs
    have hc : c ≠ 0 := by rintro rfl; exact inv_ne_zero constantZeroNumberField h
    have h' : s ^ e = c⁻¹ := by rw [← h, inv_inv]
    rw [h', norm_inv] at hsmImpl
    have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    rw [inv_eq_one_div, div_lt_div_iff₀ hcpos (by positivity)] at hsmImpl
    linarith
  | some b =>
    by_cases hcb : c = b
    · filter_upwards [hNeInProof] with s hs h
      simp only [elimInProof_11, Option.elim, hcb, add_eq_left] at h
      exact pow_ne_zero _ hs h
    · have hpos : 0 < ‖c - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hcb)
      have finsuppSingle_53 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s ^ e‖ < ‖c - b‖ :=
        (tendsto_norm_zero.comp hpowImpl).eventually (gt_mem_nhds hpos)
      filter_upwards [finsuppSingle_53] with s hsmImpl h
      simp only [elimInProof_11, Option.elim] at h
      rw [← h, add_sub_cancel_left] at hsmImpl
      exact lt_irrefl _ hsmImpl

private lemma sMembership_46 {e : ℕ} (he : 0 < e) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ arithmeticInProof_5 e r := by
  have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 := self_mem_nhdsWithin
  have hc : Continuous fun s : ℂ => ‖s‖ ^ e := continuous_norm.pow _
  have h0 : ‖(0 : ℂ)‖ ^ e < r := by rw [norm_zero, zero_pow he.ne']; exact hr
  have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e < r := (hc.tendsto 0).eventually (gt_mem_nhds h0)
  filter_upwards [h1, nhdsWithin_le_nhds h2] with s hs1 hs2Impl
  exact ⟨hs1, hs2Impl⟩

private lemma subGt_45 {X : Type} (σ : ℂ → X) {κ θ : X → ℝ} {a t : ℝ} (m : ℝ) (hκ : LogCondition_2 σ κ a)
    (hθ : LogCondition_2 σ θ t) : LogCondition_2 σ (fun x => κ x - θ x / m) (a - t / m) := by
  obtain ⟨c₁, h₁⟩ := hκ
  obtain ⟨c₂, h₂⟩ := hθ
  refine ⟨c₁ + |m⁻¹| * c₂, ?_⟩
  filter_upwards [h₁, h₂] with s hs₁ hs₂
  have e : κ (σ s) - θ (σ s) / m - (a - t / m) * Real.log (‖s‖ ^ 2) =
      (κ (σ s) - a * Real.log (‖s‖ ^ 2)) - m⁻¹ * (θ (σ s) - t * Real.log (‖s‖ ^ 2)) := by ring
  rw [e]
  calc _ ≤ |κ (σ s) - a * Real.log (‖s‖ ^ 2)| + |m⁻¹ * (θ (σ s) - t * Real.log (‖s‖ ^ 2))| := abs_sub _ _
    _ ≤ c₁ + |m⁻¹| * c₂ := by rw [abs_mul]; gcongr

private lemma mulLeAdd_73 (a o : ℤ) {t m : ℝ} (hm : 0 < m) (ht : t = 0 ∨ t ≤ -m)
    (h : -1 < (a : ℝ) - t / m + o) : 2 * t / m ≤ (a : ℝ) + o := by
  rcases ht with rfl | ht
  · have h1 : (-1 : ℝ) < ((a + o : ℤ) : ℝ) := by push_cast; simpa using h
    have h2 : (-1 : ℤ) < a + o := by exact_mod_cast h1
    have h3 : (0 : ℝ) ≤ ((a + o : ℤ) : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ a + o by omega)
    push_cast at h3
    simpa using h3
  · have hq : t / m ≤ -1 := by rw [div_le_iff₀ hm]; linarith
    have e : 2 * t / m = 2 * (t / m) := by ring
    rw [e]
    linarith

theorem singleIdentityTopIdentity : ModelConditionCondition_32 := by
  intro l singleIdentity X _ C κ θ m hC hκ hθ hm hordImpl hENNRealGt
  obtain ⟨k, β, e, σ, r, hE⟩ := l.topIdentity X C hC
  obtain ⟨hr, -, hEi, -⟩ := id hE
  obtain ⟨-, -, hInt, initInProof_2, lKCondition, -, -⟩ := l.sliceInProof_2 X C k β e σ r hC hE
  obtain ⟨-, -, -, -, -, hTendstoNormZero_2, -, -, hTendstoNormZero_3⟩ := l.detIdentityZeroLeOne 1 X C hC
  obtain ⟨hHV_2, -, -, -, hDegree_6⟩ := l.degree X C hC
  have hByIdentity_232 : C.ContinuousOnClosedBallCondition κ := by
    obtain ⟨B, B', hB, hB', rfl⟩ := hκ
    exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')
  have hCardLeR_2 := (hTendstoNormZero_3 κ hByIdentity_232).1
  have hCoeffIdentity_6 := (hTendstoNormZero_3 θ hθ).1
  choose analyticAtInProof_76 hMulLeMulOfNonnegLeftIdentity_19 using fun i => hInt κ i hκ
  choose hSubalgebraEqAevalIdentity hLe_117 using fun i => initInProof_2 θ i hθ
  have hinImpl : ∀ i, ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ arithmeticInProof_5 (e i) r := fun i =>
    sMembership_46 (hEi i).1 hr
  have lmulCharpoly_4 : ∀ i, C.PowerSeriesCoeffCondition (σ i) := by
    intro i
    have hopen : IsOpen (arithmeticInProof_5 (e i) r) :=
      isOpen_ne.inter (isOpen_lt (continuous_norm.pow _) continuous_const)
    refine ⟨?_, fun j => ?_⟩
    · filter_upwards [hinImpl i] with s hs
      exact ⟨(hEi i).2.2.1.continuousAt (hopen.mem_nhds hs), ((hEi i).2.2.2 s hs).1⟩
    · rw [Subsingleton.elim j 0]
      refine (meromorphicAtInProof_2 (β i) (e i)).congr ?_
      filter_upwards [hinImpl i] with s hs
      exact ((hEi i).2.2.2 s hs).2.symm
  have hCardDistinct : ∀ i ξ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), C.p (σ i s) ≠ ξ := by
    intro i ξ
    filter_upwards [hinImpl i, cDistinct_24 (β i) (hEi i).1 (ξ 0)] with s hs hNeInProof h
    exact hNeInProof (by rw [← ((hEi i).2.2.2 s hs).2, h])
  have hTendstoNormZero : ∀ i, hSubalgebraEqAevalIdentity i = 0 ∨ hSubalgebraEqAevalIdentity i ≤ -m := fun i => hordImpl (σ i) (hSubalgebraEqAevalIdentity i) (lmulCharpoly_4 i) (hCardDistinct i) (hLe_117 i)
  have hφc : ContinuousOn (fun x => κ x - θ x / m) C.Ω := hCardLeR_2.sub (hCoeffIdentity_6.div_const m)
  have hmo := (singleIdentity.countInProof_2 X C k β e σ r (fun x => κ x - θ x / m) hC hE hφc).1
    (fun i => (analyticAtInProof_76 i : ℝ) - hSubalgebraEqAevalIdentity i / m) (fun i => subGt_45 (σ i) m (hMulLeMulOfNonnegLeftIdentity_19 i) (hLe_117 i))
  have hlt := hmo.mp hENNRealGt
  have hstepImpl : ∀ i, 2 * hSubalgebraEqAevalIdentity i / m ≤ (analyticAtInProof_76 i : ℝ) + CountImpl.elimInProof_54 (β i) (e i) := fun i =>
    mulLeAdd_73 _ _ hm (hTendstoNormZero i) (hlt i)
  have hSumIdentity_6 : C.transcendentalEqFinrank κ = -∑ i, (analyticAtInProof_76 i : ℝ) := hHV_2 _ _ (lKCondition κ (fun i => (analyticAtInProof_76 i : ℝ)) hCardLeR_2 hMulLeMulOfNonnegLeftIdentity_19)
  have groupInProof_4 : C.transcendentalEqFinrank θ = -∑ i, hSubalgebraEqAevalIdentity i := hHV_2 _ _ (lKCondition θ hSubalgebraEqAevalIdentity hCoeffIdentity_6 hLe_117)
  have hg := singleIdentity.countInProof_7 X C k β e σ r 0 1 hC hE hTendstoNormZero_2 le_rfl
  have d0 : C.transcendentalEqFinrank 0 = 0 := by
    have := (hDegree_6 0 (Submodule.zero_mem _)).2.1 0
    simpa using this
  simp only [Nat.cast_one, one_smul, zero_add, d0] at hg
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hstepImpl i)
  rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  unfold SpaceMvPolynomialIsCoveringMapOnData.genusImpl
  rw [hSumIdentity_6, groupInProof_4]
  push_cast
  have e2 : (2 * -∑ i, hSubalgebraEqAevalIdentity i) / m = -((2 * ∑ i, hSubalgebraEqAevalIdentity i) / m) := by ring
  rw [e2]
  linarith

end Arithmetic.MilnorWood.Core
