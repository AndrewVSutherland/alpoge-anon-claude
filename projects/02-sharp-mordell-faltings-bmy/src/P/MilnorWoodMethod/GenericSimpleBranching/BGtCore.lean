import P.MilnorWoodMethod.GenericSimpleBranching.ContainsSpecialLinear

noncomputable section

namespace Arithmetic.MilnorWood.MarkedCurves.CardNatAbsCondition

open Set Filter Topology Metric
open GenusImpl (small IsAdmissibleNotInPrimeCondition)
open FormsL2Norm (adjugateEqPerm aIdentity PosDefOrderCondition)
open GenusImpl (small IsAdmissibleNotInPrimeCondition)
open FormsL2Norm (adjugateEqPerm aIdentity PosDefOrderCondition)

namespace bGtCore_2

theorem hcontMetric {g n N : ℕ} {e : ℤ} {M M₁ D : ℂ → CellData ℂ g n} (h : IdealMvPolynomialCutMoveData M N e D)
    (hc : ∀ᶠ s in 𝓝[≠] (0 : ℂ), M₁ s = M s) : IdealMvPolynomialCutMoveData M₁ N e D := by
  obtain ⟨hN, r, hr, hd, hvImpl, Φ, hcont, hiso⟩ := h
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hc)
  have hsub : ball (0 : ℂ) (min r (min δ 1)) ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have key : ∀ s : ℂ, ‖s‖ < min r (min δ 1) → s ≠ 0 → M₁ (s ^ N) = M (s ^ N) := fun s hs h0 => by
    simp only [lt_min_iff] at hs
    refine hb ?_ (pow_ne_zero _ h0)
    rw [dist_zero_right, norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) hs.2.2.le hN.ne').trans_lt hs.2.1
  refine ⟨hN, min r (min δ 1), by positivity, fun p => (hd p).mono hsub,
    fun s hs => hvImpl s (hsub hs), Φ,
    fun j l => ((hcont j l).mono (sdiff_subset_sdiff_left hsub)).congr fun s hs => ?_,
    fun s hs => ?_⟩
  · simp only [key s (mem_ball_zero_iff.1 hs.1) hs.2]
  · rw [key s hs s.ne_zero]
    exact hiso s (hs.trans_le (min_le_left _ _))

theorem effectiveForm_17 {X : Type} [TopologicalSpace X] {n : ℕ} {U : SpaceMvPolynomialIsCoveringMapOnData X n} {β β' : X → ℝ}
    (h : U.EffectiveFormImpl β) (he : ∀ x ∈ U.Ω, β x = β' x) : U.EffectiveFormImpl β' := by
  obtain ⟨k, hk, f, ⟨h1, h2, c, h3⟩, h0⟩ := h
  exact ⟨k, hk, f, ⟨h1, h2, c, fun x hx => by
    simpa only [Pi.smul_apply, he x hx] using h3 x hx⟩, h0⟩

theorem effectiveForm_16 {X : Type} [TopologicalSpace X] {U : SpaceMvPolynomialIsCoveringMapOnData X 0} (hU : U.IsConnectedCondition)
    (β : X → ℝ) : U.EffectiveFormImpl β := by
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  have hf : U.Ω.Finite := (hU.1.2.2.2 0).subset fun x hx => ⟨hx, Subsingleton.elim _ _⟩
  obtain ⟨c, hc⟩ := (hf.image fun x => Real.exp (-β x)).bddAbove
  refine ⟨1, one_pos, U.Ω.indicator 1,
    ⟨fun O σ _ => ?_, fun x hx => indicator_of_notMem hx _, c, fun x hx => ?_⟩, fun h => ?_⟩
  · exact (differentiableOn_const (U.Ω.indicator 1 (σ 0))).congr fun ξ _ => by
      rw [Subsingleton.elim ξ 0]; rfl
  · have := mul_le_mul_of_nonneg_right (hc (mem_image_of_mem _ hx)) (Real.exp_pos (β x)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
    simpa [indicator_of_mem hx] using this
  · simpa [indicator_of_mem hx₀] using congrFun h x₀

theorem mIdentity_35 {g n : ℕ} {M M' : CellData ℂ g n} (hg : M.cardLeDistBound = M'.cardLeDistBound)
    (he : ∀ p, M.evalIdentity_2 p = M'.evalIdentity_2 p) : M = M' := by
  obtain ⟨⟨S, f⟩, v⟩ := M
  obtain ⟨⟨S', f'⟩, v'⟩ := M'
  simp only at hg
  subst hg
  have hf : f = f' := by
    funext j
    ext m
    have := he (Sum.inl (j, m + j))
    simpa [CellData.evalIdentity_2, GenusImpl.MvPolynomialPolynomialConstBallData.c] using this
  have hvImpl : v = v' := by
    funext i j
    exact he (Sum.inr (i, j))
  subst hf
  subst hvImpl
  rfl

theorem expBoundDvdSmall {g n : ℕ} (p : CardCarrier n) (hp : p ∈ (rangeIccInProof g n).filter fun p => 0 < p.expBound) :
    p.expBound.toNat ∣ small g := by
  have hB : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h1 : 4 * g + 1 ≤ (4 * g + 2) ^ 2 := by nlinarith
  rw [Finset.mem_filter] at hp
  obtain ⟨hp, hw⟩ := hp
  rcases p with ⟨j, w⟩ | ⟨i, j⟩
  · rw [rangeIccInProof, Finset.inl_mem_disjSum, GenusImpl.rangeIccInProof, Finset.mem_product, Finset.mem_Icc] at hp
    simp only [CardCarrier.expBound, Sum.elim_inl] at hw ⊢
    have hw2Impl : w ≤ (((4 * g + 2) ^ 2 : ℕ) : ℤ) := by push_cast; exact hp.2.2
    have := Int.toNat_le.2 hw2Impl
    exact Nat.dvd_factorial (by omega) (by omega)
  · rw [rangeIccInProof, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc] at hp
    simp only [CardCarrier.expBound, Sum.elim_inr, Int.toNat_natCast]
    exact Nat.dvd_factorial (by omega) (by omega)

end bGtCore_2

theorem bGtCore_2 : ContainsSpecialLinearCondition_16 := by
  intro bGt coreInProof_3 integralIdentityCoeffIdentity factorialBound constant g n k S₀ X _ U M ψ hg hU hψ hmodImpl hform hBaseChangeIdentity_3
  classical
  obtain ⟨x₀, hx₀⟩ := hU.2.nonempty
  let M' : X → CellData ℂ g n := fun x => if x ∈ U.Ω then M x else M x₀
  have hM' : ∀ x ∈ U.Ω, M' x = M x := fun x hx => by simp [M', hx]
  have hallImpl : ∀ x, (M' x).IsFormImpl S₀ ∧ IsIntegrallyClosed (M' x).ring := fun x => by
    by_cases hx : x ∈ U.Ω
    · rw [hM' x hx]; exact hform x hx
    · have e : M' x = M x₀ := by simp [M', hx]
      rw [e]; exact hform x₀ hx₀
  have discriminantInProof_6 : ∀ p, U.MvPolynomialEvalCondition_3 fun x => (M' x).evalIdentity_2 p := fun p =>
    (bGt.detIdentityZeroLeOne k X U hU.1).2.2.1 _ _ (hmodImpl p) fun x hx => by simp only [hM' x hx]
  have lmulCharpoly_4 : ∀ σ, U.PowerSeriesCoeffCondition σ → ∃ N e D, IdealMvPolynomialCutMoveData (M' ∘ σ) N e D ∧ LogCondition_2 σ ψ (-e / N) := by
    intro σ hσ
    obtain ⟨N, e, D, hD, ho⟩ := hBaseChangeIdentity_3 σ hσ
    exact ⟨N, e, D, bGtCore_2.hcontMetric hD (hσ.1.mono fun s hs => hM' _ hs.2), ho⟩
  have hctrl : ∀ C : SpaceMvPolynomialIsCoveringMapOnData X 1, C.MvPolynomialEvalCondition → (∀ f, U.MvPolynomialEvalCondition_3 f → C.MvPolynomialEvalCondition_3 f) →
      (∀ σ, C.PowerSeriesCoeffCondition σ → U.PowerSeriesCoeffCondition σ) →
        ValuationFrameCondition C ψ (fun p x => (M' x).evalIdentity_2 p) (fun p => p.expBound.toNat) (∑ i ∈ S₀, i) :=
    fun C hC hm ha => integralIdentityCoeffIdentity g n S₀ X C M' ψ hg hC (fun p => hm _ (discriminantInProof_6 p)) hallImpl
      fun σ hσ => lmulCharpoly_4 σ (ha σ hσ)
  refine ⟨fun ε hε => ?_, ?_⟩
  · obtain _ | k := k
    · exact bGtCore_2.effectiveForm_16 hU _
    have hnz : ∀ x ∈ U.Ω, ∃ p ∈ (rangeIccInProof g n).filter (fun p => 0 < p.expBound),
        (fun p x => (M' x).evalIdentity_2 p) p x ≠ 0 := by
      intro x hx
      simp only [hM' x hx]
      obtain ⟨⟨⟨hvImpl, -, hn, -⟩, -⟩, hi⟩ := hform x hx
      by_contra! h0
      obtain ⟨h1, h2, -⟩ := coreInProof_3.constantInProof ℂ g (M x).toMvPolynomialPolynomialConstBallData hg hvImpl
      refine h1 (h2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) hn fun p hp => ?_) hi
      simp only [GenusImpl.icc_3, Finset.mem_product, Finset.mem_Icc] at hp
      have := h0 (Sum.inl p) (Finset.mem_filter.2 ⟨Finset.inl_mem_disjSum.2
        (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_Icc.2 ⟨by omega, hp.2.2⟩⟩),
        by simp only [CardCarrier.expBound, Sum.elim_inl]; omega⟩)
      simpa [CellData.evalIdentity_2] using this
    refine bGtCore_2.effectiveForm_17 (factorialBound k (small g) (∑ i ∈ S₀, i) X (CardCarrier n) U ψ
      (fun p x => (M' x).evalIdentity_2 p) (fun p => p.expBound.toNat)
      ((rangeIccInProof g n).filter fun p => 0 < p.expBound) hU hψ discriminantInProof_6 (Nat.factorial_pos _)
      bGtCore_2.expBoundDvdSmall hnz hctrl ε hε) fun x hx => ?_
    simp only [Pi.add_apply, Pi.sub_apply, CellData.eNNRealLeMetric, hM' x hx]
  · rintro rfl hle -
    have hc := constant (∑ i ∈ S₀, i) X (CardCarrier n) U ψ (fun p x => (M' x).evalIdentity_2 p)
      (fun p => p.expBound.toNat) hU discriminantInProof_6 (integralIdentityCoeffIdentity g n S₀ X U M' ψ hg hU.1 discriminantInProof_6 hallImpl lmulCharpoly_4) hle
    refine ⟨M x₀, fun x hx => bGtCore_2.mIdentity_35 ?_ fun p => ?_⟩
    · exact (hform x hx).1.1.2.2.2.trans (hform x₀ hx₀).1.1.2.2.2.symm
    · simpa only [hM' x hx, hM' x₀ hx₀] using hc p x hx x₀ hx₀

end Arithmetic.MilnorWood.MarkedCurves.CardNatAbsCondition
