import P.PointedCurveHeights.FamilyHeightBounds.ArithmeticSmoothCurveCondition
import P.PointedCurveHeights.FamilyHeightBounds.BirationalData
import P.PointedCurveHeights.FamilyHeightBounds.HahnSeries

noncomputable section
namespace Arithmetic.SmoothCurve.lamInProof
open MilnorWood Module NumberField MarkedCurves.ValuationSubringSubfieldDerivation SmoothCurve.FamilyHeightBounds hahnSeries_2
open LaurentSeries (derivative)
open scoped LaurentSeries

private theorem infinitePlaceLeFinrank_11 {F : Type} [Field F] [NumberField F] {g n m : ℕ} {A : Subalgebra F F⸨X⸩}
    {χ : Fin n → A →ₐ[F] F} {h c : ℝ} (hh : MarkedHeightLe g χ h) (a : InfinitePlace F → F)
    (a' : FinitePlace F → F) (ha : ∀ v, a v ≠ 0) (ha' : ∀ v, a' v ≠ 0)
    (hinf : ∀ (E : Type) [Field E] [Algebra F E] (σ : E →+* ℂ) (ι : A →ₐ[F] E⸨X⸩) (μ : E),
      IsMarkedDisc g χ (InfinitePlace.mk σ).1 ι μ →
        ‖σ (μ ^ m * algebraMap F E (a (InfinitePlace.mk (σ.comp (algebraMap F E)))))‖ ≤ c)
    (hfin : ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (v : FinitePlace F) (w : FinitePlace E)
      (ι : A →ₐ[F] E⸨X⸩) (μ : E), (∀ a, w (algebraMap F E a) ≤ 1 ↔ v a ≤ 1) → IsMarkedDisc g χ w.1 ι μ →
        w (μ ^ m * algebraMap F E (a' v)) ≤ 1)
    (finitePlace_20 : {v : FinitePlace F | v (a' v) ≠ 1}.Finite) :
    ∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) + ∑ᶠ v : FinitePlace F, Real.log (v (a' v)) ≤
      m * h + finrank ℚ F * Real.log c := by
  obtain ⟨E, _, _, _, μ, ν, hμ, hν, hSupportEqBy_4, hsum⟩ := hh
  obtain ⟨hInfinitePlaceMult, r, hr, hHfinite⟩ := DiscFormComparison.projectiveVarietiesMap F E
  have hI : ∀ w : InfinitePlace E, (w.mult : ℝ) * Real.log ((w.comap (algebraMap F E))
      (a (w.comap (algebraMap F E)))) ≤ w.mult * (Real.log c - m * Real.log (w (μ w))) := by
    intro w
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    obtain ⟨ι, hι⟩ := hμ w
    have hσ : InfinitePlace.mk (w.embedding.comp (algebraMap F E)) = w.comap (algebraMap F E) := by
      rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
    have hdisc : IsMarkedDisc g χ (InfinitePlace.mk w.embedding).1 ι (μ w) := by rwa [InfinitePlace.mk_embedding]
    have hb := hinf E w.embedding ι (μ w) hdisc
    rw [hσ, map_mul, map_pow, norm_mul, norm_pow, InfinitePlace.norm_embedding_eq,
      InfinitePlace.norm_embedding_eq] at hb
    have h1 : 0 < w (μ w) := InfinitePlace.pos_iff.2 hι.1
    have h2 : 0 < w (algebraMap F E (a (w.comap (algebraMap F E)))) :=
      InfinitePlace.pos_iff.2 ((map_ne_zero _).2 (ha _))
    have hl := Real.log_le_log (by positivity) hb
    rw [Real.log_mul (by positivity) h2.ne', Real.log_pow] at hl
    rw [InfinitePlace.comap_apply]
    linarith
  have hF : ∀ w : FinitePlace E, Real.log (w (algebraMap F E (a' (r w)))) ≤ -(m * Real.log (w (ν w))) := by
    intro w
    obtain ⟨ι, hι⟩ := hν w
    have hb := hfin E (r w) w ι (ν w) (fun x => hr w x) hι
    have h1 : 0 < w (ν w) := FinitePlace.pos_iff.2 hι.1
    have h2 : 0 < w (algebraMap F E (a' (r w))) := FinitePlace.pos_iff.2 ((map_ne_zero _).2 (ha' _))
    have hb' : w (ν w) ^ m * w (algebraMap F E (a' (r w))) ≤ 1 := by
      simpa only [show ∀ x : E, w x = w.1 x from fun _ => rfl, map_mul, map_pow] using hb
    have hl := Real.log_le_log (by positivity) hb'
    rw [Real.log_mul (by positivity) h2.ne', Real.log_pow, Real.log_one] at hl
    linarith
  obtain ⟨hfinite, hfeq⟩ := hHfinite a' finitePlace_20
  have hsupp : ∀ {ι : Type} (f : ι → ℝ) (s : Set ι), s.Finite → (∀ i ∉ s, f i = 0) →
      Function.HasFiniteSupport f := fun f s hs hf =>
    hs.subset (Function.support_subset_iff'.2 hf)
  have hFinitePlaceBound : ∑ᶠ w : FinitePlace E, Real.log (w (algebraMap F E (a' (r w)))) ≤
      -(m * ∑ᶠ w : FinitePlace E, Real.log (w (ν w))) := by
    rw [mul_finsum, ← finsum_neg_distrib]
    refine finsum_le_finsum (hsupp _ _ hfinite fun w hw => ?_) (hsupp _ _ hSupportEqBy_4 fun w hw => ?_) hF
    · simp only [Set.mem_ofPred_eq, not_not] at hw; simp [hw]
    · simp only [Set.mem_ofPred_eq, not_not] at hw; simp [hw]
  have hInfinitePlaceMult_2 : ∑ w : InfinitePlace E, (w.mult : ℝ) * Real.log ((w.comap (algebraMap F E))
      (a (w.comap (algebraMap F E)))) ≤
      Real.log c * finrank ℚ E - m * ∑ w : InfinitePlace E, (w.mult : ℝ) * Real.log (w (μ w)) := by
    refine (Finset.sum_le_sum fun w _ => hI w).trans_eq ?_
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => by ring
  have hMultIdentity := hInfinitePlaceMult fun v => Real.log (v (a v))
  have hdegImpl : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    rw [← Module.finrank_mul_finrank ℚ F E, Nat.cast_mul]
  have hpos : (0 : ℝ) < finrank F E := Nat.cast_pos.2 Module.finrank_pos
  have houseInProof_8 : (m : ℝ) * -(∑ w : InfinitePlace E, (w.mult : ℝ) * Real.log (w (μ w)) +
      ∑ᶠ w : FinitePlace E, Real.log (w (ν w))) ≤ m * (finrank F E * h) :=
    mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg m)
  rw [hdegImpl] at hInfinitePlaceMult_2
  refine le_of_mul_le_mul_left ?_ hpos
  linarith

theorem logTopFilterMap : DualDualConditionExpansionData → OrderAlgebraMapCondition → AbsoluteValueSubalgebraCondition → SubalgebraValuationSubringCondition_3 → PadicValNatCondition_2 → ArithmeticSmoothCurveCondition_62 := by
  intro hK hE hBallMembership errInProof_14 metricStrictBound g n hg m M N hm
  have hG := hK.toPowersChainRestrictData
  obtain ⟨c, -, hc⟩ := metricStrictBound g m M N hg
  refine ⟨Real.log c, fun F₀ F _ _ _ _ _ P σ h hgen hh => ?_⟩
  obtain ⟨j₀, hj⟩ := (hG.dimensionInProof_6 F₀ P.C).1 P.x
  obtain ⟨hA, I, hI, h0, -, -⟩ := hG.topFilter_2 F₀ P j₀ hj
  have := MarkedCurves.EqnLocallyOpensToBaseData.algebraMapXSubCNeZero hG.cells F₀ _ _ I hA h0
  obtain ⟨i, j, L, χ, -, hχ, hk⟩ := injectiveEqZero hG hE σ hj hI
  have hMatrixBound : DiscFormComparison.OrderEncardCondition g (regularOff j) := by
    rw [L.ring, ← hgen]
    exact (filterInProof_2.convergentInProof hG.cells DiscFormComparison.projectiveVarietiesMap F₀ F _ 0 _ Fin.elim0 hA.2).1
  have finrankBoundIffToSubring := finrankInProof_7 DiscFormComparison.projectiveVarietiesMap L.ring hA.2.1 hk (hh.2 j₀ I (hgen ▸ hg) hj hI)
  rw [hgen] at finrankBoundIffToSubring
  have computablePredGt_6 : NumberFieldSubalgebraCondition_23 := filterInProof_2.convergentInProof_2 (DiscFormComparison.cellsHCring GenusImpl.NormalForms.framePre) DiscFormComparison.localSubringOfPrime
    filterInProof_2.convergentInProof_3 filterInProof_2.clear
  rw [σ.divisor]
  have logHeightInProof_9 : IsFunctionFieldImpl F σ.C.field := (hG.words' F σ.C).1
  obtain ⟨-, e, heImpl⟩ := hG.dimensionInProof_2 F σ.C
  have he : ∀ x, (e x).1.toSubring = localRing x := fun x => (heImpl x).1
  have hPx := hG.restrictInProof_87 F σ.C σ.x j L.above
  let Q : Fin n → ValuationSubring σ.C.field := fun i => (e (σ.y i).valuationLtOne_4).1
  have hPc : ∀ i, Over F (Q i) ∧ ∀ f (c : regularOff j), j f = c.1 →
      (Q i).valuation (f - algebraMap F σ.C.field (χ i c)) < 1 := fun i =>
    ⟨(e (σ.y i).valuationLtOne_4).2, fun f c hf => valuationLtOne_32 e he _ (hχ i f c hf)⟩
  have hplImpl := submoduleMembership_88 e he (fun i => (σ.y i).valuationLtOne_4) m
  intro t s a s' a' ht hs hs' hfin
  have ht1Impl := (hPx.1 t).1 ht
  obtain ⟨hw0, hw, hwc, hc0⟩ := derivativeIdentity_14 (F := F) ht1Impl m
  have httImpl : Transcendental F t := by
    intro halg
    obtain ⟨b, rfl⟩ := logHeightInProof_9.2 t halg
    have := hMatrixBound.1 _ ((regularOff j).algebraMap_mem b)
    rw [AlgHom.commutes] at ht1Impl
    omega
  have hFieldIdentity_4 := errInProof_14 F σ.C.field logHeightInProof_9 j t m ⟨t, ht1Impl⟩ httImpl hm n χ Q hPc
  have hFieldIdentity_8 := hBallMembership F σ.C.field logHeightInProof_9 j t m ⟨t, ht1Impl⟩ httImpl hm
  have key : ∀ (g : σ.C.field) (b : F), VanishesAt σ.x.valuationLtOne_4 (g - algebraMap F _ b) →
      (j g * derivative F (j t) ^ m).coeff 0 = b * (j t).coeff 1 ^ m := by
    intro g b hvImpl
    obtain ⟨h1, h2⟩ := (hPx.2 g b).1 hvImpl
    rw [(coeffIdentity_54 hw0 hw h1).2, hwc, h2]
  have hle := infinitePlaceLeFinrank_11 (m := m) (c := c) finrankBoundIffToSubring (fun v => a v * (j t).coeff 1 ^ m) (fun v => a' v * (j t).coeff 1 ^ m)
    (fun v => mul_ne_zero (hs v).1.2.2 (pow_ne_zero _ hc0)) (fun v => mul_ne_zero (hs' v).1.2.2 (pow_ne_zero _ hc0))
    (fun E _ _ ρ ι μ hd => by
      rw [← key _ _ (hs _).1.2.1]
      exact hc F _ logHeightInProof_9 E j n χ ρ ι μ _ t ht1Impl hMatrixBound hd ((hFieldIdentity_4 _).2 ⟨_, rfl, (hplImpl _).1 (hs _).1.1⟩) ((hs _).2 _ rfl))
    (fun E _ _ _ v w ι μ hvw hd => by
      rw [← key _ _ (hs' v).1.2.1]
      exact computablePredGt_6 F E g n m _ χ v.1 w ι μ _ hg hm hMatrixBound hvw hd ((hFieldIdentity_4 _).2 ⟨_, rfl, (hplImpl _).1 (hs' v).1.1⟩)
        ((hFieldIdentity_8 v.1 (s' v)).2 (hs' v).2))
    ((finitePlaceIff_2 hc0 m a').2 hfin)
  rw [infinitePlaceIdentity hc0 m a a' (fun v => (hs v).1.2.2) (fun v => (hs' v).1.2.2) hfin] at hle
  refine hle.trans_eq ?_
  rw [← Module.finrank_mul_finrank ℚ F₀ F, Nat.cast_mul]
  ring

end Arithmetic.SmoothCurve.lamInProof
