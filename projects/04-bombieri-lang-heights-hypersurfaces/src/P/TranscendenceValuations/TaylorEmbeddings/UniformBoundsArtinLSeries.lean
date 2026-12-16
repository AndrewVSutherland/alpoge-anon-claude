import P.TranscendenceValuations.TaylorEmbeddings.ArtinLSeries
import P.TranscendenceValuations.TaylorEmbeddings.ToDegLexDegLex

set_option autoImplicit false
noncomputable section
namespace UniformBounds.IsLowerSetToDegLexTheory
open MvPowerSeries Set

section
variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] {τ : F →ₐ[k] MvPowerSeries σ F}

theorem equivFinRangeSubsetIffMem {ι : Type} [Fintype ι] {U : Set K} (u : ι → K) (c : ι → F) (h : ∀ i, u i ∈ U) : freeAlgebraLePow τ u c ∈ mvPowerSeries_2 τ U := by
  refine ⟨Fintype.card ι, u ∘ (Fintype.equivFin ι).symm, c ∘ (Fintype.equivFin ι).symm, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact h _
  · exact ((Fintype.equivFin ι).symm.sum_comp fun i => C (u i) * map (algebraMap F K) (τ (c i))).symm

theorem mulMembership_3 {U U' : Submodule k K} {s s' : MvPowerSeries σ K} (h : s ∈ mvPowerSeries_2 τ (U : Set K)) (h' : s' ∈ mvPowerSeries_2 τ (U' : Set K)) :
    s * s' ∈ mvPowerSeries_2 τ ((U * U' :) : Set K) := by
  obtain ⟨n, u, c, hu, rfl⟩ := h
  obtain ⟨n', u', c', hu', rfl⟩ := h'
  have e : freeAlgebraLePow τ u c * freeAlgebraLePow τ u' c' = freeAlgebraLePow τ (fun p : Fin n × Fin n' => u p.1 * u' p.2) fun p => c p.1 * c' p.2 := by
    simp only [freeAlgebraLePow, Finset.sum_mul_sum, Fintype.sum_prod_type, map_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e]
  exact equivFinRangeSubsetIffMem _ _ fun p => Submodule.mul_mem_mul (hu ⟨_, rfl⟩) (hu' ⟨_, rfl⟩)

theorem mvPowerSeriesMembership : (1 : MvPowerSeries σ K) ∈ mvPowerSeries_2 τ ((1 : Submodule k K) : Set K) := by
  have e : (1 : MvPowerSeries σ K) = freeAlgebraLePow τ (fun _ : Unit => (1 : K)) fun _ => 1 := by simp [freeAlgebraLePow]
  rw [e]
  exact equivFinRangeSubsetIffMem _ _ fun _ => Submodule.one_le.1 le_rfl

theorem condEqMonomial {ι : Type} (T : Finset ι) {U : Submodule k K} {s : ι → MvPowerSeries σ K} (h : ∀ i, s i ∈ mvPowerSeries_2 τ (U : Set K)) :
    ∏ i ∈ T, s i ∈ mvPowerSeries_2 τ ((U ^ T.card :) : Set K) := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, pow_zero]; exact mvPowerSeriesMembership
  | insert a T ha ih => rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']; exact mulMembership_3 (h a) ih

theorem coeffIdentity_254 [Fintype σ] [DecidableEq σ] {t : σ → F} {D : σ → Derivation k F F} (T : SubringDerivationMvPowerSeriesData t D τ) {ι : Type} [Fintype ι] (u : ι → K) (c : ι → F) (i : σ) (α : σ →₀ ℕ) :
    coeff α (freeAlgebraLePow τ u fun j => D i (c j)) = (α i + 1) * coeff (α + Finsupp.single i 1) (freeAlgebraLePow τ u c) := by
  simp only [freeAlgebraLePow, map_sum, coeff_C_mul, coeff_map, T.aevalEqPolynomial, Finset.mul_sum, map_mul, map_add, map_natCast, map_one]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring
end

theorem natDegreeEqCoeff {K ι : Type} [Field K] {q : ℕ} (T : Finset ι) {s : ι → MvPowerSeries (Fin q) K} {γ : ι → Fin q →₀ ℕ} (h : ∀ i, TotalDegreeCondition_2 (s i) (γ i)) :
    TotalDegreeCondition_2 (∏ i ∈ T, s i) (∑ i ∈ T, γ i) := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact subLeMvPolynomial
  | insert a T ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha]; exact (h a).mul ih

theorem uniformBoundsArtinLSeries : UniformBounds.ArtinLSeriesImpl := by
  intro k F K _ _ _ _ _ _ _ _ _ _ q t D τ U T _
  haveI := zeroLocusGt k K
  have low : IsLowerSet (coeffToDegLex τ (U : Set K)) := by
    refine finitePlaceLeInfinitePlace ?_
    rintro γ i ⟨_, ⟨n, u, c, hu, rfl⟩, h⟩
    exact ⟨_, ⟨n, u, fun j => D i (c j), hu, rfl⟩, TotalDegreeCondition_2.aevalEqPolynomial h (coeffIdentity_254 T u c i)⟩
  refine ⟨low, fun s hs h0 => ?_, fun B N hB hN => ?_⟩
  · obtain ⟨γ, h⟩ := existsDegLexCoeff h0
    exact ⟨γ, ⟨s, hs, h⟩, h.order⟩
  have axImpl : ∀ i, ∃ s ∈ mvPowerSeries_2 τ (U : Set K), TotalDegreeCondition_2 s (Finsupp.single i N) := by
    intro i
    obtain ⟨γ, hγ, l⟩ := tendstoGtAtTop_3 hB hN i
    exact low (Finsupp.single_le_iff.2 l) hγ
  choose s hs hl using axImpl
  have L := natDegreeEqCoeff Finset.univ hl
  have S := condEqMonomial Finset.univ hs
  rw [Finset.card_univ, Fintype.card_fin] at S
  obtain ⟨ω, hω, hw⟩ := weightStrictBound (∑ i : Fin q, Finsupp.single i N)
  refine ⟨Fin q, inferInstance, inferInstance, t, D, τ, ω, _, T, fun i => ⟨hω i, ?_⟩, _, S, L.1, fun γ' hNeInProof h => hw γ' ?_⟩
  · simp [Finsupp.finset_sum_apply, Finsupp.single_apply]
  · exact lt_of_le_of_ne (L.2 γ' h) fun e => hNeInProof (toDegLex.injective e).symm

end UniformBounds.IsLowerSetToDegLexTheory
