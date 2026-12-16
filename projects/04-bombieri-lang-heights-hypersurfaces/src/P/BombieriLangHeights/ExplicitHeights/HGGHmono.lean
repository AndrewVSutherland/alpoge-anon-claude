module
public import P.BombieriLangHeights.ExplicitHeights.Regular

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm

private lemma boundedDegree {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g')
    (hp : Bounded g p) :
    Bounded g' p :=
  ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private lemma exceptionalInProof {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, boundedDegree h hb, hz⟩

private lemma quotOfSize {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : QuotOfSize g w x) : QuotOfSize g' w x := by
  obtain ⟨a, b, ha, hb, hNeInProof, he⟩ := hx
  exact ⟨a, b, boundedDegree h ha, boundedDegree h hb, hNeInProof, he⟩

private lemma hsizeExceptional {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {m k N : ℕ}
    {f : Fin N → P.K} (h : g ≤ g') (hf : QuotOfSizeMatrixDetCondition g P T m k f) : QuotOfSizeMatrixDetCondition g' P T m k f := by
  obtain ⟨⟨hM, hind, halg, hg⟩, hs, hq⟩ := hf
  exact ⟨⟨hM.trans h, hind, fun b => exceptionalInProof h (halg b),
    fun j => boundedDegree h (hg j)⟩, hs.trans h,
    fun i => quotOfSize h (hq i)⟩

private lemma hframeInProof {g g' : ℕ} {P : Pair} {m k N : ℕ} {f : Fin N → P.K} (h : g ≤ g')
    (hf : TagMatrixIccData g P m k f) : TagMatrixIccData g' P m k f := by
  obtain ⟨t, ht, u, hu, hfr⟩ := hf
  exact ⟨t, ht.trans h, u, fun l => quotOfSize h (hu l), hfr⟩

private lemma powBoundInProof_1735 (b : ℕ) : b + 2 * (b + 1) ^ 2 ≤ (b + 2) ^ (b + 2) := by
  rcases b with _ | b
  · norm_num
  · have h3 : (b + 1 + 2) ^ 3 ≤ (b + 1 + 2) ^ (b + 1 + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    refine le_trans ?_ h3
    ring_nf
    nlinarith

private lemma valueEqZero_572 {P : Pair} (hP : ∃ j, P.g j = 1) {F : Type} [Field F]
    [NumberField F]
    (y : Fin (P.M + 1) → F) : P.heightOneSpectrumValuation y = 0 := by
  obtain ⟨j, hj⟩ := hP
  have hdegImpl : P.deg j = 0 := by
    have h1 := P.homogeneous j
    rw [hj] at h1
    exact h1.inj_right (isHomogeneous_one _ _) one_ne_zero
  unfold Pair.heightOneSpectrumValuation
  refine div_eq_zero_iff.2 (Or.inl (finsum_eq_zero_of_forall_eq_zero fun v => ?_))
  have : IsEmpty (∀ j, ∃ b, v.valuation F (aeval y (P.g j)) < v.valuation F (y b) ^ P.deg j) := by
    refine ⟨fun hvImpl => ?_⟩
    obtain ⟨b, hb⟩ := hvImpl j
    rw [hj, hdegImpl] at hb
    simp at hb
  exact finsum_of_isEmpty _

theorem hGGHmono : LiftSchemeSettingCondition := by
  intro hreg G G' hGG' hL g P T m f distCone hR hind F _ _ y hy
  obtain ⟨⟨hmono, hpowImpl⟩, hitImpl⟩ := hGG'
  have heightLeFinrank : ∀ b, b + 2 * (b + 1) ^ 2 ≤ G b := fun b => (powBoundInProof_1735 b).trans (hpowImpl b)
  have hidImpl : id ≤ G := fun b => le_trans (Nat.le_add_right _ _) (heightLeFinrank b)
  have liftInProof_38 : ∀ b, G (G b) ≤ G' b := fun b =>
    le_trans (Function.monotone_iterate_of_id_le hidImpl (show 2 ≤ 99 by norm_num) b) (hitImpl b)
  have hM : P.M ≤ g := le_trans (Nat.le_add_right _ _) distCone.1.1
  have hg' : ∀ d, g + 2 * (P.M + 1) ^ 2 + d ≤ G (g + d) := fun d => by
    have : (P.M + 1) ^ 2 ≤ (g + d + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have := heightLeFinrank (g + d)
    omega
  have hLinearIndependentGt := hframeInProof (show 2 * (P.M + 1) ^ 2 ≤ g + 2 * (P.M + 1) ^ 2 by omega)
    (hreg P m 0 _ f hR)
  have hCardEqBy_47 := hsizeExceptional (show g ≤ g + 2 * (P.M + 1) ^ 2 by omega) distCone
  rcases hL _ P T m f hCardEqBy_47 hLinearIndependentGt hind F y hy with hE | hH
  · exact Or.inl (exceptionalInProof (le_trans (hmono (by simpa using hg' 0)) (liftInProof_38 g)) hE)
  · right
    beta_reduce at hH ⊢
    rw [valueEqZero_572 hR.1] at hH
    rw [valueEqZero_572 hR.1]
    have hL0Impl : 0 ≤ Real.log |(discr F : ℝ)| :=
      Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
    have hc : (G (g + 2 * (P.M + 1) ^ 2 + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast (hmono (hg' _)).trans (liftInProof_38 _)
    simp only [Nat.cast_zero, mul_zero, zero_add] at hH ⊢
    exact hH.trans (mul_le_mul_of_nonneg_right hc (by linarith))

end Arithmetic.ExplicitHeights
