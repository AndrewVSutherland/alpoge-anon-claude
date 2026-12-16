import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities

namespace ExplicitAbelianVarieties.ThetaHeights

open AbelianSetting NumberField Height

private theorem valueNonneg_3 {K : Ground} [NumberField K] {A : AbelianVariety K} {m} {X : A.Charts m} {P q}
    (h : X.TendstoHeightCondition P q) : 0 ≤ q :=
  have key (Q) : 0 ≤ X.heightImpl Q := Real.sInf_nonneg fun _ ⟨_, _, e⟩ =>
    e ▸ div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  ge_of_tendsto' h fun _ => div_nonneg (add_nonneg (key _) (key _)) (by positivity)

private theorem gcongrInProof_8 {g C C' : ℕ} {x : ℝ} {Ω : SiegelImpl g} (h : GroundNumberFieldCondition_3 Ω C (C * x)) (hC : C ≤ C') (hx : 0 ≤ x) :
    GroundNumberFieldCondition_3 Ω C' (C' * x) := by
  obtain ⟨L, _, i, y, κ, a, b, c⟩ := h
  exact ⟨L, ‹_›, i, y, κ, a, b.trans hC, c.trans (by gcongr)⟩

theorem monotoneLam : RealCondition_7 := fun c c' le => by
  refine ⟨fun h K _ A m X P q hq => ?_, fun h K _ A m X P q hq g₀ o => ?_, fun h K _ A m X P q hq g₀ o σ Λ hΛ => ?_,
    fun h K _ A m X P q hq g₀ o σ Λ hΛ => ?_⟩
  all_goals
    have q₀ := valueNonneg_3 hq
    have hC := le A.dimension (Module.finrank ℚ K)
  · exact (h K A m X P q hq).imp (.imp fun _ k => ⟨k.1, k.2.1.trans hC, k.2.2⟩) fun k => k.trans (by gcongr)
  · exact (h K A m X P q hq g₀ o).imp fun _ k => ⟨k.1, k.2.trans (by gcongr)⟩
  · obtain ⟨g, hg, Ω, k, k₀, hk, a, b⟩ := h K A m X P q hq g₀ o σ Λ hΛ
    exact ⟨g, hg, Ω, k, k₀, hk.trans hC, a, gcongrInProof_8 b hC q₀⟩
  · have x₀ : 0 ≤ q + Real.log |(discr K : ℝ)| := add_nonneg q₀ (by
      rw [Real.log_abs]
      exact Real.log_intCast_nonneg _)
    obtain ⟨a, b⟩ := h K A m X P q hq g₀ o σ Λ hΛ
    exact ⟨a.imp fun _ k => ⟨k.1, gcongrInProof_8 k.2 hC x₀⟩, fun Ω k => gcongrInProof_8 (b Ω k) hC x₀⟩

end ExplicitAbelianVarieties.ThetaHeights
