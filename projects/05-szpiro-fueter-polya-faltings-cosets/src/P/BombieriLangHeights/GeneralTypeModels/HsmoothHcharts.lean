module

public import P.BombieriLangHeights.GeneralTypeModels.LiftConditionDualConditionCondition

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open NumberField Module Arithmetic.V.EffectiveForm

private lemma boundedDegree {σ : Type} {g g' : ℕ} (hg : g ≤ g') {P : MvPolynomial σ ℤ}
    (h : Bounded g P) : Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private lemma exceptionalInProof {σ F : Type} [CommRing F] {e e' : ℕ} (he : e ≤ e') {t : σ → F}
    (h : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, boundedDegree he hb, hz⟩

private lemma logNonneg_6 (F : Type) [Field F] [NumberField F] :
    0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  have := Real.log_nonneg h1
  linarith

private lemma valueNonneg_40 (P : AbcStatement.Pair) {F : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) : 0 ≤ P.heightOneSpectrumValuation y := by
  unfold AbcStatement.Pair.heightOneSpectrumValuation
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)

private lemma monotoneRangeFind (h : RangeFindCondition) : Monotone (rangeFind h) := by
  intro a b hab
  unfold rangeFind
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hab))

private lemma hcardExceptional {G G' : ℕ → ℕ} (hG : ∀ b, G b ≤ G' b) (h : CharZeroCardCondition_3 G) :
    CharZeroCardCondition_3 G' := by
  intro g K ι _ _ _ a n Y w hcard hind hw htop
  obtain ⟨J, hJImpl, A, hA, hj⟩ := h g K ι a n Y w hcard hind hw htop
  refine ⟨J, hJImpl.trans (hG g), A, hA, fun j => ?_⟩
  obtain ⟨hs, hx, hρ, hinv⟩ := hj j
  exact ⟨hs.trans (hG g), fun i => exceptionalInProof (hG g) (hx i),
    fun i => boundedDegree (hG g) (hρ i), boundedDegree (hG g) hinv⟩

private lemma unfoldInl_5 {G G' : ℕ → ℕ} (hG : ∀ b, G b ≤ G' b)
    (h : BombieriLangWith G) : BombieriLangWith G' := by
  unfold BombieriLangWith at h ⊢
  intro g k _ _ θ V b hb n m T f w t hθ hg ht hw hf hbig F _ _ _ x hx hxb
  rcases h g k θ V b hb n m T f hθ hg ht hw hf hbig F x hx hxb with h1 | h1
  · exact Or.inl (exceptionalInProof (hG g) h1)
  · refine Or.inr (h1.trans ?_)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG _) (logNonneg_6 F)

private lemma regularCondition_10 {G G' : ℕ → ℕ} (hG : ∀ b, G b ≤ G' b)
    (h : ExplicitHeights.RegularCondition G) : ExplicitHeights.RegularCondition G' := by
  unfold ExplicitHeights.RegularCondition ExplicitHeights.PairAlgebraicIndependentCondition at h ⊢
  intro g P T m f hb hQ hind F _ _ y hy
  rcases h g P T m f hb hQ hind F y hy with h1 | h1
  · exact Or.inl (exceptionalInProof (hG g) h1)
  · refine Or.inr (h1.trans (add_le_add ?_ ?_))
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG g) (valueNonneg_40 P y)
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG _) (logNonneg_6 F)

theorem hsmoothHcharts : LiftConditionDualConditionCondition_2 := by
  intro hclImpl hcp hscImpl hsmoothHcharts_3 hsmoothHcharts_6 hsmoothHcharts_2 hsmoothHcharts_7 hsmoothHcharts_4 hsmooth hsmoothHcharts_5 hcharts hSpanGtWithLp htrImpl hderImpl
    hform hreg hLinearIndependent_4 hframesInProof hjc hwe hmonImpl fderivInProof_21
  refine ⟨hsmoothHcharts_6 hclImpl (hsmoothHcharts_3 hcharts), fun h => ?_⟩
  obtain ⟨hHsmooth_6, -, hHsmooth_8⟩ := hwe
  obtain ⟨-, -, hHsmooth_9, -, -, -, -, -, hwjImpl, -, -⟩ := hframesInProof _ hHsmooth_6
  have hValuePos_33 : ∀ b, EffectiveLogDerivatives.ackInProof b ≤ ExplicitHeights.jumpVojtaConst b := fun b => by
    have := hwjImpl 0 (Nat.zero_le _) b
    rw [pow_zero, Function.iterate_one] at this
    exact this
  let G₀ : ℕ → ℕ := fun b => ExplicitHeights.jumpVojtaConst b + rangeFind h b
  have filterInProof_55 : ValuationCondition G₀ := ⟨fun a b hab => add_le_add (hHsmooth_9.1 hab) (monotoneRangeFind h hab),
    fun b => (hHsmooth_9.2 b).trans (Nat.le_add_right _ _)⟩
  obtain ⟨-, -, -, hiterImpl, -, -, -, hlift, lamTop, -, -⟩ := hframesInProof G₀ filterInProof_55
  have hle : ∀ j, 1 ≤ j → ∀ b, G₀ b ≤ G₀^[j] b := fun j hj b => by
    have := hiterImpl 1 j b b hj le_rfl
    rwa [Function.iterate_one] at this
  have hModelConditionIdentity : ∀ j, 1 ≤ j → SizeCalculus.ModelCondition G₀^[j] := fun j hj =>
    (hHsmooth_8 _ fun b => (hValuePos_33 b).trans ((Nat.le_add_right _ _).trans (hle j hj b))).existsLift.1
  have hModelConditionIdentity_3 : SizeCalculus.ModelCondition G₀ :=
    (hHsmooth_8 _ fun b => (hValuePos_33 b).trans (Nat.le_add_right _ _)).existsLift.1
  have hLiftEqLeRfl : Lift G₀ G₀^[99] := ⟨filterInProof_55, fun _ => le_rfl⟩
  have hLiftEqHlift : Lift G₀^[99] G₀^[99 ^ 2] := by
    have := hlift 1 2 (by norm_num)
    rwa [pow_one] at this
  have hLiftEqHlift_2 : Lift G₀^[99 ^ 2] G₀^[99 ^ 3] := hlift 2 3 (by norm_num)
  have hres : CharZeroCardCondition_3 G₀^[99 ^ 2] :=
    hsmoothHcharts_4 hSpanGtWithLp hclImpl h _ _ hLiftEqHlift (fun b => (Nat.le_add_left _ _).trans (hle 99 (by norm_num) b))
      (hModelConditionIdentity 99 (by norm_num)) (hmonImpl _ _ hLiftEqLeRfl hModelConditionIdentity_3) (hsmoothHcharts_7 _ _ hLiftEqLeRfl)
      (hsmoothHcharts_2 hclImpl _ _ hLiftEqLeRfl)
  have hlv : ExplicitHeights.RegularCondition G₀^[99 ^ 2] :=
    regularCondition_10 (fun b => (Nat.le_add_right _ _).trans (hle _ (by norm_num) b)) fderivInProof_21.2.2.1
  have hbl : BombieriLangWith G₀^[99 ^ 3] :=
    hsmoothHcharts_5 htrImpl hderImpl hform hsmooth hreg hLinearIndependent_4 _ _ hLiftEqHlift_2 (hModelConditionIdentity _ (by norm_num)) hres hlv
  have hcomp : Computable G₀ := Primrec.nat_add.to_comp.comp fderivInProof_21.1 (hscImpl hcp h)
  exact ⟨hjc G₀ hcomp, hcardExceptional (fun b => lamTop 2 (by norm_num) b) hres,
    unfoldInl_5 (fun b => lamTop 3 (by norm_num) b) hbl⟩

end Arithmetic.V.SchemeSetting
