import P.MixedShimuraVarieties.MixedSiegelBounds.NumberFieldLieCondition
import P.MixedShimuraVarieties.MixedSiegelBounds.InfinitePlaceSymCondition
import P.MixedShimuraVarieties.MixedSiegelBounds.SpanMonoAll
import P.MumfordTateHeights.EffectiveLieBounds.SmoothHypersurfaces

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.UniformizingMaps
open SiegelModularVarieties SiegelModularVarieties.SequenceOfBlowupsCondition
theorem _root_.ModSpecTheory.insertLeSpan {infinitePlaceInProof : ℕ} (r : TruncCarrier) (e : Ext) (go : InfinitePlaceValuationCondition infinitePlaceInProof) : InfinitePlaceSymCondition infinitePlaceInProof :=
  have extInProof_40 : MvPolynomialElimCardCondition := r.extInProof_40
  have extInProof_17 : OfAddZModCondition := r.extInProof_17 e.idealCondition e.extInProof_63
  have extInProof_38 : IsOpenConvexCondition_2 := r.extInProof_38
  have extInProof_24 : ValuationConditionSymCondition := r.extInProof_24 e.hL2 e.extInProof_10 e.extInProof_8 e.extInProof_9 e.extInProof_3 e.extInProof_86 e.extInProof_2 e.extInProof_5 extInProof_38 extInProof_40 extInProof_17
  have extInProof_39 : PolynomialDifferentiableCondition := r.extInProof_39
  have extInProof_42 : MvPolynomialSubgroupCondition_12 := r.extInProof_42 e.extInProof_86 e.extInProof_73
  have extInProof_36 : MvPolynomialAnalyticOnNhdCondition := r.extInProof_36 e.extInProof_90
  have extInProof_45 : MvPolynomialSubgroupCondition_29 := r.extInProof_45 e.extInProof_86 e.extInProof_90 extInProof_42 extInProof_36
  have extInProof_50 : MatrixIsPreconnectedCondition_2 := r.extInProof_50 e.elimCondition_5 e.extInProof_32 e.extInProof_31 e.extInProof_82 e.hF1Impl e.hMap_2 e.hmapSpan extInProof_39 extInProof_45
  have extInProof_47 : SubmoduleAnalyticOnNhdCondition_2 := r.extInProof_47
  have symCondition : MatrixIsPreconnectedCondition := r.symCondition e.extInProof_30 e.extInProof_31 e.hMap_2
  have extInProof_37 : SubmoduleSpanBoundCondition := r.extInProof_37 e.submoduleMatrix_88 e.hJ2 e.extInProof_86
  have extInProof_41 : AnalyticOnNhdMapsToCondition_2 := r.extInProof_41 e.hJ1 e.hJ2 e.idealCondition e.extInProof_62
  have extInProof_43 : FiniteDimensionalNumberField := r.extInProof_43 e.extInProof_8 extInProof_41
  have extInProof_33 : ValuationConditionContainsSpecial := r.extInProof_33 e.extInProof_63 extInProof_38 extInProof_17 extInProof_37 extInProof_43 extInProof_50
  have extInProof_49 : SubmoduleInrSubmoduleCondition := r.extInProof_49 e.extInProof_26 e.extInProof_44 e.extInProof_34 e.extInProof_48
  have extInProof_27 : ValuationConditionSubgroupCondition := r.extInProof_27 e.hL2 e.extInProof_10 e.extInProof_8 e.extInProof_86 e.extInProof_91 e.extInProof_63 e.extInProof_2 extInProof_17 extInProof_49
  have hInlInrIdentity : MatrixSubmoduleCondition_10 := submoduleMatrix_72 e.extInProof_86 e.extInProof_91 e.inlInr
  have extInProof_52 : SubmonoidMatrixSubmoduleCondition := r.extInProof_52 e.inlInr extInProof_47
  infinitePlaceInProof_28 go e.extInProof_63 e.extInProof_2 e.extInProof_35 extInProof_17 extInProof_24 extInProof_33 extInProof_49 extInProof_27 hInlInrIdentity extInProof_52 symCondition
end OptimalSubvarieties.UniformizingMaps
namespace ModSpecTheory
open MvPolynomial MixedSiegelBounds Filter
open SiegelModularVarieties.IntegralClosureBounds (submoduleInProof_10)
variable {k : ℕ}
theorem monoImp_3 (l : OptimalSubvarieties.submoduleFrame) (h : ∀ g, SubringSubCondition_4 k g (OptimalSubvarieties.ThetaGaloisOrbits.NumberFieldFinrankCondition_74 g)) : NumberFieldLieCondition_3 k := fun g => SubringSubCondition_4.mono (h g) fun _ _ h r => (h r).imp fun _ h T k _ y p =>
  (h T k y p).elim fun N u => ⟨_, N, (OptimalSubvarieties.ThetaGaloisOrbits.lieBound l OptimalSubvarieties.ThetaGaloisOrbits.subInProof_68 p.1).1, le_rfl, u⟩
theorem monoLeRfl_3 (h : SubringSubCondition_5) (hk : 8 ≤ k) : NumberFieldLieCondition k := fun g M l r => by
  obtain ⟨c, -, h⟩ := h g M (l.mono hk le_rfl) r (SiegelOptimalBounds.E 95 M + (g + r)) ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  refine ⟨c, fun A a => ⟨_, fun 𝔲 T T' k _ y y' s p p' => by
    simpa only [and_true, true_and] using h A a (_ + ⌈A⌉₊) (Nat.le_add_right _ _)
      ((Nat.le_ceil A).trans (Nat.cast_le.2 (Nat.le_add_left _ _))) 𝔲 T T' k y y' s p p'⟩⟩
theorem filterAtTop_3 {σ : Type} (f : MvPolynomial σ ℤ) : ∀ᶠ b in atTop, submoduleInProof_10 f b (2 ^ b) := by
  have up : ∀ {P : ℕ → Prop}, (∀ᶠ b in atTop, P (b + 1)) → ∀ᶠ b in atTop, P b := fun h => by
    rwa [← map_add_atTop_eq_nat 1, eventually_map]
  induction f using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [eventually_ge_atTop a.natAbs] with b hb t ρ h _
    have : |(a : ℝ)| ≤ 2 ^ b := by
      rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast hb.trans Nat.lt_two_pow_self.le
    simpa using this.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h))
  | add p q hp hq =>
    refine up ?_
    filter_upwards [hp, hq] with b hp hq t ρ h u
    have : 0 ≤ (2 : ℝ) ^ b * ρ ^ b := by positivity
    rw [map_add, pow_succ, pow_succ]
    nlinarith [norm_add_le (aeval t p) (aeval t q), hp t ρ h u, hq t ρ h u]
  | mul_X p i hp =>
    refine up ?_
    filter_upwards [hp] with b hp t ρ h u
    have : 0 ≤ (2 : ℝ) ^ b * ρ ^ b := by positivity
    rw [map_mul, aeval_X, norm_mul, pow_succ, pow_succ]
    nlinarith [mul_le_mul (hp t ρ h u) (u i) (norm_nonneg _) this]
theorem atTopInProof_32 {g r M : ℕ} {𝔲 : OptimalSubvarieties.Sub r} (D : OptimalSubvarieties.distLeAdd g r M 𝔲) : ∀ᶠ R in atTop, MatrixPosCardBitsData D R := by
  obtain ⟨N, h⟩ := OptimalSubvarieties.PolynomialBounds.existsIsNoetherianNoetherian_2 𝔲
  filter_upwards [eventually_ge_atTop (SiegelOptimalBounds.E 95 M), eventually_ge_atTop (g + r), eventually_ge_atTop D.n,
    eventually_all.2 fun i => eventually_ge_atTop (D.α i).degree, eventually_ge_atTop N] with R a b c d e
  exact ⟨⟨a, b⟩, c, d, h.trans (Submodule.span_mono fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Nat.cast_le.2 e), c⟩)⟩
theorem hbpImpl (h : SubringConditionMvPolynomial_2) (hk : 7 ≤ k) : InfinitePlaceMvPolynomialCondition k := fun g M l r 𝔲 D μ _ 𝒢 hG => by
  let e := Fintype.equivFin μ
  obtain ⟨R, finiteTypeEqSpec, le, psImpl⟩ := ((atTopInProof_32 D).and ((eventually_ge_atTop (Fintype.card μ)).and
    ((eventually_all_finset 𝒢).2 fun F _ => filterAtTop_3 (rename (Sum.map e id) F)))).exists
  refine ⟨SiegelOptimalBounds.E 30 R, fun k k₁ _ _ a V hV T hT y t a1 a2 a3 a4Impl ackBound_2 ackBound_3 => ?_⟩
  have eVImpl : V = ZModTailDistSigData (OptimalSubvarieties.detEqUniv g r) D.θ (rename (Sum.map e id) '' 𝒢) fun i => (a (e.symm i) : ℂ) := by
    refine hV.trans (Set.ext fun p => and_congr_right fun _ => ?_)
    have : Sum.elim (fun i => (a (e.symm i) : ℂ)) (D.θ p) ∘ Sum.map e id = Sum.elim (fun i => (a i : ℂ)) (D.θ p) :=
      funext fun i => by cases i <;> simp
    exact (Set.forall_mem_image.trans (forall₂_congr fun F _ => by rw [aeval_rename, this])).symm
  have submoduleGt_4 : OptimalSubvarieties.ThetaGaloisOrbits.ht (a ∘ e.symm) = OptimalSubvarieties.ThetaGaloisOrbits.ht a := congrArg (· / _) (e.symm.sum_comp fun i => Height.logHeight₁ (a i))
  refine submoduleGt_4 ▸ h g M (l.mono hk le_rfl) r 𝔲 D R finiteTypeEqSpec _ le _ ?_ k k₁ (a ∘ e.symm) T (eVImpl ▸ hT) y t a1 a2 a3 a4Impl (eVImpl ▸ ackBound_2) ackBound_3
  rintro _ ⟨F, u, rfl⟩
  refine ⟨psImpl F u, (hG F u).imp fun n w d hd => ?_⟩
  obtain ⟨v, rfl, hvImpl⟩ := coeff_rename_ne_zero _ _ _ hd
  rw [← w hvImpl, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  exact Finsupp.sum_congr fun i _ => by cases i <;> rfl
end ModSpecTheory
