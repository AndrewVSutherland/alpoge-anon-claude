import P.PointedCurveHeights.CurvesDiscsAndForms.TopologicalSpaceCondition
import P.PointedCurveHeights.CurvesDiscsAndForms.IsForm

open Set Filter Topology Metric

namespace Arithmetic.MilnorWood.GenusImpl

theorem IdealMvPolynomialCutMoveData.congr {g N : ℕ} {e : ℤ} {C C₁ D : ℂ → MvPolynomialPolynomialConstBallData ℂ g} (h : IdealMvPolynomialCutMoveData C N e D)
    (hc : ∀ᶠ s in 𝓝[≠] (0 : ℂ), C₁ s = C s) : IdealMvPolynomialCutMoveData C₁ N e D := by
  obtain ⟨hN, r, hr, hd, hvImpl, Φ, hcont, hiso⟩ := h
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hc)
  have hsub : ball (0 : ℂ) (min r (min δ 1)) ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have key : ∀ s : ℂ, ‖s‖ < min r (min δ 1) → s ≠ 0 → C₁ (s ^ N) = C (s ^ N) := fun s hs h0 => by
    simp only [lt_min_iff] at hs
    refine hb ?_ (pow_ne_zero _ h0)
    rw [dist_zero_right, norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) hs.2.2.le hN.ne').trans_lt hs.2.1
  refine ⟨hN, min r (min δ 1), by positivity, fun j w => (hd j w).mono hsub, fun s hs => hvImpl s (hsub hs), Φ,
    fun j l => ((hcont j l).mono (diff_subset_diff_left hsub)).congr fun s hs => ?_, fun s hs => ?_⟩
  · simp only [key s (mem_ball_zero_iff.1 hs.1) hs.2]
  · rw [key s hs s.ne_zero]
    exact hiso s (hs.trans_le (min_le_left _ _))

theorem effectiveForm_17 {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} {β β' : X → ℝ} (h : U.EffectiveFormImpl β)
    (he : ∀ x ∈ U.Ω, β x = β' x) : U.EffectiveFormImpl β' := by
  obtain ⟨k, hk, f, ⟨h1, h2, c, h3⟩, h0⟩ := h
  exact ⟨k, hk, f, ⟨h1, h2, c, fun x hx => by simpa only [Pi.smul_apply, he x hx] using h3 x hx⟩, h0⟩

theorem effectiveForm_16 {X : Type} [TopologicalSpace X] {U : SpaceMvPolynomialIsCoveringMapOnData X 0} (hU : U.IsConnectedCondition) (β : X → ℝ) : U.EffectiveFormImpl β := by
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have hf : U.Ω.Finite := (hU.1.2.2.2 0).subset fun x hx => ⟨hx, Subsingleton.elim _ _⟩
  obtain ⟨c, hc⟩ := (hf.image fun x => Real.exp (-β x)).bddAbove
  refine ⟨1, one_pos, U.Ω.indicator 1, ⟨fun O σ _ => ?_, fun x hx => indicator_of_notMem hx _, c, fun x hx => ?_⟩,
    fun h => ?_⟩
  · exact (differentiableOn_const (U.Ω.indicator 1 (σ 0))).congr fun ξ _ => by rw [Subsingleton.elim ξ 0]; rfl
  · have := mul_le_mul_of_nonneg_right (hc (mem_image_of_mem _ hx)) (Real.exp_pos (β x)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
    simpa [indicator_of_mem hx] using this
  · simpa [indicator_of_mem hx₀] using congrFun h x₀

def rangeIccInProof_3 (g : ℕ) : Finset (ℕ × ℕ) := Finset.range (4 * g + 2) ×ˢ Finset.Icc 1 ((4 * g + 2) ^ 2)

theorem expEqLog_3 {X : Type} {g : ℕ} (C : X → MvPolynomialPolynomialConstBallData ℂ g) (x : X) :
    expInProof_48 C (rangeIccInProof_3 g) (small g) x = Real.log (C x).eNNRealLeMetric := by
  unfold expInProof_48 MvPolynomialPolynomialConstBallData.eNNRealLeMetric MilnorWood.sNeMass Hyperbolic.detIdentity
  congr 1
  rw [Finset.sum_coe_sort (rangeIccInProof_3 g) fun p => ‖(C x).c p.1 p.2 ^ (small g / p.2)‖ ^ 2]
  refine Finset.sum_nbij' (fun p => (p.1, (p.2 : ℤ))) (fun p => (p.1, p.2.toNat)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j, w⟩ h
    simp only [rangeIccInProof_3, rangeIccInProof, Finset.mem_product, Finset.mem_Icc, Finset.mem_filter] at h ⊢
    exact ⟨⟨h.1, by omega, by exact_mod_cast h.2.2⟩, by omega⟩
  · rintro ⟨j, w⟩ h
    simp only [rangeIccInProof_3, rangeIccInProof, Finset.mem_product, Finset.mem_Icc, Finset.mem_filter] at h ⊢
    exact ⟨h.1.1, by omega, Int.toNat_le.2 (by exact_mod_cast h.1.2.2)⟩
  · rintro ⟨j, w⟩ _
    simp
  · rintro ⟨j, w⟩ h
    simp only [Finset.mem_filter] at h
    simp [h.2.le]
  · rintro ⟨j, w⟩ _
    simp only [norm_pow, Int.toNat_natCast, ← pow_mul, mul_comm]

theorem rangeIccSmall (constantInProof : IsAdmissibleNotInPrimeCondition) {X : Type} [TopologicalSpace X] {n g : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n}
    {C : X → MvPolynomialPolynomialConstBallData ℂ g} {G : Finset ℕ} {ψ : X → ℝ} (h : TopologicalSpacePosFibreData U C G ψ) :
    ArithmeticGenusCondition_6 U C (rangeIccInProof_3 g) (small g) := by
  refine ⟨Nat.factorial_pos _, fun p hp => ?_, fun x _ => ?_⟩
  · simp only [rangeIccInProof_3, Finset.mem_product, Finset.mem_Icc] at hp
    exact Nat.dvd_factorial hp.2.1 (hp.2.2.trans (Nat.pow_le_pow_right (by omega) (by norm_num)))
  · obtain ⟨hvImpl, -, hn, -, hi⟩ := h.fibre x
    by_contra! h0
    obtain ⟨h1, h2, -⟩ := constantInProof ℂ g (C x) h.pos hvImpl
    refine h1 (h2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) hn fun p hp => ?_) hi
    simp only [icc_3, Finset.mem_product, Finset.mem_Icc] at hp
    have := h0 (p.1, p.2.toNat) (by
      simp only [rangeIccInProof_3, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
      exact ⟨by omega, by omega, Int.toNat_le.2 (by exact_mod_cast hp.2.2)⟩)
    rwa [Int.toNat_of_nonneg (by omega)] at this

theorem hformHC (bGt : ModelCondition) (constantInProof : IsAdmissibleNotInPrimeCondition) (factorialBound : TopologicalSpaceEffectiveForm) (normLePadicAlgCl : TopologicalSpaceCondition_5) : TopologicalSpaceEvalIdentity := by
  intro g n S₀ X _ U C ψ hg hU hψ hmodImpl hform hBaseChangeIdentity_3
  classical
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  obtain ⟨C', hC', hallImpl⟩ : ∃ C' : X → MvPolynomialPolynomialConstBallData ℂ g, (∀ x ∈ U.Ω, C' x = C x) ∧ ∀ x, ∃ y ∈ U.Ω, C' x = C y :=
    ⟨fun x => if x ∈ U.Ω then C x else C x₀, fun x hx => if_pos hx, fun x => by
      by_cases hx : x ∈ U.Ω
      exacts [⟨x, hx, if_pos hx⟩, ⟨x₀, hx₀, if_neg hx⟩]⟩
  have evalEqZero_3 : TopologicalSpacePosFibreData U C' S₀ ψ := by
    refine ⟨hg, fun x => ?_, fun j w => (bGt.detIdentityZeroLeOne n X U hU.1).2.2.1 _ _ (hmodImpl j w) fun x hx => ?_, hψ,
      fun σ hσ => ?_⟩
    · obtain ⟨y, hy, e⟩ := hallImpl x
      obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hform y hy
      exact e ▸ ⟨h1, h2, h3, h4, h5⟩
    · simp only [hC' x hx]
    · obtain ⟨N, e, D, hD, ho⟩ := hBaseChangeIdentity_3 σ hσ
      exact ⟨N, e, D, hD.congr (hσ.1.mono fun s hs => hC' _ hs.2), ho⟩
  refine ⟨fun ε hε => ?_, ?_⟩
  · cases n with
    | zero => exact effectiveForm_16 hU _
    | succ n =>
      refine effectiveForm_17 (factorialBound n g _ X U C' S₀ ψ _ hU evalEqZero_3 (rangeIccSmall constantInProof evalEqZero_3) ε hε) fun x hx => ?_
      rw [Nat.cast_smul_eq_nsmul]
      simp only [Pi.add_apply, Pi.sub_apply, expEqLog_3, hC' x hx]
  · rintro rfl hle -
    exact ⟨C' x₀, fun x hx => hC' x hx ▸ normLePadicAlgCl g X U C' S₀ ψ hU evalEqZero_3 hle x hx x₀ hx₀⟩

end Arithmetic.MilnorWood.GenusImpl
