module

public import P.MetricUltralimits.CAT0Ultralimits.SeparationQuotientMetricSpace

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.SurjectiveMkSeparationQuotientTheory
open separationQuotientUltrafilter
variable {I : Type*} {𝒰 : Ultrafilter I} {X Y : I → Type*} [∀ i, MetricSpace (X i)]
  [∀ i, MetricSpace (Y i)] {o : ∀ i, X i} {o' : ∀ i, Y i} {s s' : I → ℝ}

theorem filterLeC (x : UltrafilterMetricSpaceBddData 𝒰 X o s) {y : ∀ i, X i} {D : ℝ}
    (h : ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (y i) (x.val i) ≤ D) :
    ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (y i) (o i) ≤ C := by
  obtain ⟨C, hC⟩ := x.bdd
  refine ⟨D + C, (h.and hC).mono fun i ⟨h1, h2⟩ => ?_⟩
  have e := mul_le_mul_of_nonneg_left (dist_triangle (y i) (x.val i) (o i)) (abs_nonneg (s i))
  rw [mul_add] at e
  linarith

theorem tendstoGtDist (x y : UltrafilterMetricSpaceBddData 𝒰 X o s) :
    Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 (dist (mk x) (mk y))) := by
  obtain ⟨EncArrTopEncData, hx⟩ := x.bdd
  obtain ⟨submoduleMatrix_23, hy⟩ := y.bdd
  rw [separationQuotientUltrafilter.distIdentity_35]
  refine tendstoTendstoGt (C := EncArrTopEncData + submoduleMatrix_23) 𝒰 ((hx.and hy).mono fun i ⟨h1, h2⟩ => ?_)
  have e := mul_le_mul_of_nonneg_left (dist_triangle_right (x.val i) (y.val i) (o i))
    (abs_nonneg (s i))
  rw [mul_add] at e
  rw [abs_of_nonneg (by positivity)]
  linarith

theorem distBound_108 (x y : UltrafilterMetricSpaceBddData 𝒰 X o s) :
    ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (x.val i) (y.val i) ≤ dist (mk x) (mk y) + 1 :=
  (tendstoGtDist x y).eventually (Iic_mem_nhds (lt_add_one _))

theorem mk_eq_mkImpl {x y : UltrafilterMetricSpaceBddData 𝒰 X o s} :
    mk x = mk y ↔ Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 0) := by
  rw [← dist_eq_zero]
  exact ⟨fun h => h ▸ tendstoGtDist x y, fun h => tendsto_nhds_unique (tendstoGtDist x y) h⟩

theorem mk_congrImpl {x y : UltrafilterMetricSpaceBddData 𝒰 X o s} (h : ∀ᶠ i in (𝒰 : Filter I), x.val i = y.val i) :
    mk x = mk y :=
  mk_eq_mkImpl.2 <| tendsto_const_nhds.congr' (h.mono fun i hi => by simp [hi])

theorem lipschitzWithIdentity (f : ∀ i, X i → Y i) (K : ℝ≥0)
    (hf : ∀ᶠ i in (𝒰 : Filter I), ∀ a b, |s' i| * dist (f i a) (f i b) ≤ K * (|s i| * dist a b))
    (ho : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s' i| * dist (f i (o i)) (o' i) ≤ C) :
    ∃ F : separationQuotientUltrafilter 𝒰 X o s → separationQuotientUltrafilter 𝒰 Y o' s', LipschitzWith K F ∧
      (∀ x : UltrafilterMetricSpaceBddData 𝒰 X o s, ∃ y : UltrafilterMetricSpaceBddData 𝒰 Y o' s', ∀ i, y.val i = f i (x.val i)) ∧
      ∀ (x : UltrafilterMetricSpaceBddData 𝒰 X o s) (y : UltrafilterMetricSpaceBddData 𝒰 Y o' s'),
        (∀ᶠ i in (𝒰 : Filter I), y.val i = f i (x.val i)) →
        F (mk x) = mk y := by
  obtain ⟨C₀, hC₀⟩ := ho
  let g : UltrafilterMetricSpaceBddData 𝒰 X o s → UltrafilterMetricSpaceBddData 𝒰 Y o' s' := fun x =>
    { val := fun i => f i (x.val i)
      bdd := by
        obtain ⟨C, hC⟩ := x.bdd
        refine ⟨K * C + C₀, (hf.and (hC.and hC₀)).mono fun i ⟨h1, h2, h3⟩ => ?_⟩
        have e1 := mul_le_mul_of_nonneg_left
          (dist_triangle (f i (x.val i)) (f i (o i)) (o' i)) (abs_nonneg (s' i))
        have e2 := mul_le_mul_of_nonneg_left h2 K.coe_nonneg
        have e3Impl := h1 (x.val i) (o i)
        rw [mul_add] at e1
        linarith }
  have key : ∀ x y, dist (mk (g x)) (mk (g y)) ≤ K * dist (mk x) (mk y) := fun x y =>
    le_of_tendsto_of_tendsto (tendstoGtDist (g x) (g y)) ((tendstoGtDist x y).const_mul (K : ℝ))
      (hf.mono fun i hi => hi (x.val i) (y.val i))
  let F : separationQuotientUltrafilter 𝒰 X o s → separationQuotientUltrafilter 𝒰 Y o' s' :=
    SeparationQuotient.lift (fun x => mk (g x)) fun x y h => by
      have hxy : mk x = mk y := SeparationQuotient.mk_eq_mk.2 h
      have := key x y
      rw [hxy, dist_self, mul_zero] at this
      exact dist_le_zero.1 this
  refine ⟨F, LipschitzWith.of_dist_le_mul fun p q => ?_, fun x => ⟨g x, fun _ => rfl⟩,
    fun x y h => ?_⟩
  · obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk p
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q
    exact key x y
  · show mk (g x) = mk y
    exact mk_congrImpl (h.mono fun i hi => hi.symm)

end ArithmeticProofFramework.SurjectiveMkSeparationQuotientTheory
