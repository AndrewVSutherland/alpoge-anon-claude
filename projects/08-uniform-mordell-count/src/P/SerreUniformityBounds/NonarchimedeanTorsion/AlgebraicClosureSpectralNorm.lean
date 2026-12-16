module
public import P.SerreUniformityBounds.NonarchimedeanTorsion.CorollariesCondition2

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField Polynomial WithZeroMulInt

section Construction

variable {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F))

private theorem withZeroMulIntEqPow {e : NNReal} (he : e ≠ 0) (n : ℤ) :
    toNNReal he (WithZero.exp n) = e ^ n := by
  rw [toNNReal_neg_apply _ WithZero.exp_ne_zero]
  rfl

private theorem adicCompletionEqToNNReal (x : F) :
    ‖(x : w.adicCompletion F)‖ =
      (toNNReal (HeightOneSpectrum.absNorm_ne_zero w) (w.valuation F x) : ℝ) := by
  rw [FinitePlace.norm_def, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']

@[instance_reducible]
private noncomputable def nontriviallyNormedFieldAdic :
    NontriviallyNormedField (w.adicCompletion F) :=
  { (inferInstance : NormedField (w.adicCompletion F)) with
    non_trivial := by
      obtain ⟨π, hπ⟩ := HeightOneSpectrum.valuation_exists_uniformizer F w
      refine ⟨((π⁻¹ : F) : w.adicCompletion F), ?_⟩
      rw [adicCompletionEqToNNReal, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg, withZeroMulIntEqPow,
        zpow_one]
      exact_mod_cast HeightOneSpectrum.one_lt_absNorm_nnreal w }

attribute [local instance] nontriviallyNormedFieldAdic

private theorem charZeroAdicCompletion : CharZero (w.adicCompletion F) :=
  charZero_of_injective_algebraMap (algebraMap F (w.adicCompletion F)).injective

attribute [local instance] charZeroAdicCompletion

private theorem algebraMapEqNorm_4 (k : w.adicCompletion F) :
    ∃ c : F, ‖algebraMap F (w.adicCompletion F) c‖ = ‖k‖ := by
  by_cases hk : k = 0
  · exact ⟨0, by simp [hk]⟩
  obtain ⟨π, hπ⟩ := HeightOneSpectrum.valuation_exists_uniformizer F w
  have hvImpl : Valued.v k ≠ 0 := by simpa using hk
  refine ⟨π ^ (-WithZero.log (Valued.v k)), ?_⟩
  rw [show algebraMap F (w.adicCompletion F) (π ^ (-WithZero.log (Valued.v k))) =
    ((π ^ (-WithZero.log (Valued.v k)) : F) : w.adicCompletion F) from rfl,
    adicCompletionEqToNNReal, FinitePlace.norm_def w k, map_zpow₀, hπ, ← WithZero.exp_zsmul]
  simp [WithZero.exp_log hvImpl]

private abbrev algebraicClosureAdicCompletion_3 := AlgebraicClosure (w.adicCompletion F)

private noncomputable def algebraicClosureAdicCompletion_2 :
    AlgebraicClosure F →ₐ[F] algebraicClosureAdicCompletion_3 w :=
  IsAlgClosed.lift

private theorem injectiveInProof_245 : Function.Injective (algebraicClosureAdicCompletion_2 w) :=
  (algebraicClosureAdicCompletion_2 w).toRingHom.injective

private theorem zMemRange_2 {q : F[X]} (hq : q ≠ 0) {z : algebraicClosureAdicCompletion_3 w}
    (hz : aeval z q = 0) : z ∈ Set.range (algebraicClosureAdicCompletion_2 w) := by
  have hs : (q.map (algebraMap F (AlgebraicClosure F))).Splits := IsAlgClosed.splits _
  have oneLeExpExp : ((q.map (algebraMap F (AlgebraicClosure F))).map
      (algebraicClosureAdicCompletion_2 w).toRingHom).IsRoot z := by
    rw [Polynomial.map_map]
    erw [AlgHom.comp_algebraMap]
    rw [IsRoot.def, eval_map_algebraMap, hz]
  obtain ⟨y, hy⟩ := hs.mem_range_of_isRoot (Polynomial.map_ne_zero hq) oneLeExpExp
  exact ⟨y, hy⟩

private theorem powerSeriesIdentity_2 (τ : algebraicClosureAdicCompletion_3 w ≃ₐ[w.adicCompletion F]
    algebraicClosureAdicCompletion_3 w) :
    ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      ∀ a, algebraicClosureAdicCompletion_2 w (σ a) = τ (algebraicClosureAdicCompletion_2 w a) := by
  let ι := algebraicClosureAdicCompletion_2 w
  let g : AlgebraicClosure F →ₐ[F] algebraicClosureAdicCompletion_3 w :=
    ((τ.restrictScalars F : algebraicClosureAdicCompletion_3 w ≃ₐ[F] _) : _ →ₐ[F] _).comp ι
  have hg : ∀ a, g a ∈ ι.range := by
    intro a
    have hq : minpoly F a ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral a)
    obtain ⟨y, hy⟩ := zMemRange_2 w hq (z := g a) (by
      simp only [g, AlgHom.comp_apply, aeval_algHom_apply, minpoly.aeval, map_zero])
    exact ⟨y, hy⟩
  let e := AlgEquiv.ofInjective ι (injectiveInProof_245 w)
  let σ₀ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F :=
    (e.symm : ι.range →ₐ[F] AlgebraicClosure F).comp (g.codRestrict ι.range hg)
  refine ⟨AlgEquiv.ofBijective σ₀ (Algebra.IsAlgebraic.algHom_bijective σ₀), fun a => ?_⟩
  have h := AlgEquiv.ofInjective_apply ι (injectiveInProof_245 w) (e.symm ⟨g a, hg a⟩)
  rw [AlgEquiv.apply_symm_apply] at h
  exact h.symm

private noncomputable def absoluteValueAlgebraicClosure_2 : AbsoluteValue (AlgebraicClosure F) ℝ where
  toFun a := spectralNorm (w.adicCompletion F) (algebraicClosureAdicCompletion_3 w) (algebraicClosureAdicCompletion_2 w a)
  map_mul' a b := by
    simp only [map_mul]
    exact map_mul (spectralMulAlgNorm (w.adicCompletion F) (algebraicClosureAdicCompletion_3 w)) _ _
  nonneg' a := spectralNorm_nonneg _
  eq_zero' a := by
    change spectralMulAlgNorm (w.adicCompletion F) (algebraicClosureAdicCompletion_3 w) _ = 0 ↔ _
    rw [map_eq_zero_iff_eq_zero, map_eq_zero_iff _ (injectiveInProof_245 w)]
  add_le' a b := by
    simp only [map_add]
    exact (isNonarchimedean_spectralNorm _ _).trans (max_le_add_of_nonneg
      (spectralNorm_nonneg _) (spectralNorm_nonneg _))

private theorem spectralNormUnfoldEq {a b : AlgebraicClosure F}
    (h : minpoly (w.adicCompletion F) (algebraicClosureAdicCompletion_2 w a) =
      minpoly (w.adicCompletion F) (algebraicClosureAdicCompletion_2 w b)) :
    absoluteValueAlgebraicClosure_2 w a = absoluteValueAlgebraicClosure_2 w b := by
  change spectralNorm _ _ _ = spectralNorm _ _ _
  unfold spectralNorm
  rw [h]

private def algebraicClosureInProof_13 : Set (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :=
  {σ | ∀ a, minpoly (w.adicCompletion F) (algebraicClosureAdicCompletion_2 w (σ a)) =
    minpoly (w.adicCompletion F) (algebraicClosureAdicCompletion_2 w a)}

private theorem algebraMapIdentity_426 (x : F) :
    absoluteValueAlgebraicClosure_2 w (algebraMap F (AlgebraicClosure F) x) =
      ‖algebraMap F (w.adicCompletion F) x‖ := by
  change spectralNorm _ _ _ = _
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply F (w.adicCompletion F)
    (algebraicClosureAdicCompletion_3 w), spectralNorm_extends]

private theorem algebraicClosureEqAlgebraMap (x : AlgebraicClosure F) :
    ∃ (s : Finset (AlgebraicClosure F)) (c : F),
      (∀ y, y ∈ s ↔ ∃ σ ∈ algebraicClosureInProof_13 w, σ x = y) ∧
        absoluteValueAlgebraicClosure_2 w (∏ y ∈ s, y) = absoluteValueAlgebraicClosure_2 w (algebraMap F _ c) := by
  classical
  set K := w.adicCompletion F
  set ι := algebraicClosureAdicCompletion_2 w
  set P := minpoly K (ι x) with hP
  set q := minpoly F x
  have hq : q ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
  have hIsIntegralIdentity_12 : IsIntegral K (ι x) := Algebra.IsIntegral.isIntegral _
  let s := (q.aroots (AlgebraicClosure F)).toFinset.filter (fun y => minpoly K (ι y) = P)
  have hmem : ∀ y, y ∈ s ↔ ∃ σ ∈ algebraicClosureInProof_13 w, σ x = y := by
    intro y
    simp only [s, Finset.mem_filter, Multiset.mem_toFinset, mem_aroots]
    constructor
    · rintro ⟨-, hy⟩
      obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit (algebraicClosureAdicCompletion_3 w)).mp hy
      obtain ⟨σ, hσ⟩ := powerSeriesIdentity_2 w τ
      refine ⟨σ, fun a => by rw [hσ, minpoly.algEquiv_eq], injectiveInProof_245 w ?_⟩
      rw [hσ]
      exact hτ
    · rintro ⟨σ, hσ, rfl⟩
      refine ⟨⟨hq, ?_⟩, hσ x⟩
      rw [aeval_algEquiv, AlgHom.comp_apply, minpoly.aeval, map_zero]
  have hroots : s.map ⟨ι, injectiveInProof_245 w⟩ =
      (P.aroots (algebraicClosureAdicCompletion_3 w)).toFinset := by
    ext z
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Multiset.mem_toFinset, mem_aroots]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hyP := (Finset.mem_filter.mp hy).2
      exact ⟨minpoly.ne_zero hIsIntegralIdentity_12, by rw [← hyP]; exact minpoly.aeval _ _⟩
    · rintro ⟨-, hz⟩
      have hdvd : P ∣ q.map (algebraMap F K) := minpoly.dvd K (ι x) (by
        rw [aeval_map_algebraMap, aeval_algHom_apply, minpoly.aeval, map_zero])
      have hZcLeLog_2 : aeval z q = 0 := by
        rw [← aeval_map_algebraMap K]
        exact aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hz
      obtain ⟨y, rfl⟩ := zMemRange_2 w hq hZcLeLog_2
      refine ⟨y, ?_, rfl⟩
      simp only [s, Finset.mem_filter, Multiset.mem_toFinset, mem_aroots]
      refine ⟨⟨hq, injectiveInProof_245 w ?_⟩, ?_⟩
      · rw [← aeval_algHom_apply, hZcLeLog_2, map_zero]
      · exact (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hIsIntegralIdentity_12) hz
          (minpoly.monic hIsIntegralIdentity_12)).symm
  have hcard : s.card = P.natDegree := by
    rw [← Finset.card_map ⟨ι, injectiveInProof_245 w⟩, hroots,
      ← card_rootSet_eq_natDegree (K := algebraicClosureAdicCompletion_3 w)
        (minpoly.irreducible hIsIntegralIdentity_12).separable (IsAlgClosed.splits _)]
    simp [rootSet_def, hP]
  obtain ⟨c, hc⟩ := algebraMapEqNorm_4 w (P.coeff 0)
  refine ⟨s, c, hmem, ?_⟩
  have hallImpl : ∀ y ∈ s, absoluteValueAlgebraicClosure_2 w y = absoluteValueAlgebraicClosure_2 w x := fun y hy =>
    spectralNormUnfoldEq w (Finset.mem_filter.mp hy).2
  rw [algebraMapIdentity_426, hc, map_prod, Finset.prod_congr rfl hallImpl, Finset.prod_const, hcard]
  change spectralNorm K (algebraicClosureAdicCompletion_3 w) (ι x) ^ _ = _
  rw [spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, one_div,
    Real.rpow_inv_natCast_pow (norm_nonneg _) (minpoly.natDegree_pos hIsIntegralIdentity_12).ne']

theorem algebraicClosureSpectralNorm : NumberFieldHeightOneSpectrum_46 := by
  intro F _ _ w
  refine ⟨absoluteValueAlgebraicClosure_2 w, algebraicClosureInProof_13 w, ?_, fun a => rfl, ?_, ?_, algebraicClosureEqAlgebraMap w⟩
  · intro a b
    change spectralNorm _ _ _ ≤ max (spectralNorm _ _ _) (spectralNorm _ _ _)
    rw [map_add]
    exact isNonarchimedean_spectralNorm _ _
  · intro x hx
    have hvImpl : w.valuation F x ≠ 0 := by simpa using hx
    rw [algebraMapIdentity_426, show algebraMap F (w.adicCompletion F) x = (x : w.adicCompletion F)
      from rfl, adicCompletionEqToNNReal, ← WithZero.exp_log hvImpl, withZeroMulIntEqPow, vAdd, neg_neg,
      NNReal.coe_zpow, NNReal.coe_natCast]
  · intro σ hσ a
    exact spectralNormUnfoldEq w (hσ a)

end Construction

end Corollaries
