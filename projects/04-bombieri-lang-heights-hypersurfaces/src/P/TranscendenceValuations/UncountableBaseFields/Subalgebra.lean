import P.TranscendenceValuations.UncountableBaseFields.UncountableOver
set_option autoImplicit false
noncomputable section
namespace UniformPoints.RangeSubsetIffTowerTopOfSubalgebraTheory.W
open IntermediateField Set UniformPoints.W
open UniformBounds (subringInProof_4 IsTranscendenceBasisValuation DifferentiableOnIccCondition)
open ValuationHeightToolkit (Over)
section
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]
def subalgebraInProof_46 (A : Finset K) : Subalgebra k K where
  carrier := {a | subalgebraInProof k A a}
  mul_mem' := fun a b O o m => O.mul_mem _ _ (a O o m) (b O o m)
  add_mem' := fun a b O o m => O.add_mem _ _ (a O o m) (b O o m)
  algebraMap_mem' := fun c _ o _ => o c
variable {k}
theorem subalgebraInProof_87 {A : Finset K} {b : K} (h : b ∈ A) : subalgebraInProof k A b := fun _ _ m => m b h
theorem subalgebraCast {A : Finset K} {x : K} (h : IsIntegral (subalgebraInProof_46 k A) x) : subalgebraInProof k A x := fun O o m => by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O)
    (h.map_of_comp_eq ((algebraMap (subalgebraInProof_46 k A) K).codRestrict O fun r => r.2 O o m) (RingHom.id K) rfl)
  exact y.2
theorem adjoinEqTop_10 {σ : Type} {A : Finset K} {h : σ → K} (tb : IsTranscendenceBasis k h) (m : ∀ i, h i ∈ A) : adjoin k (subalgebraInProof_46 k A : Set K) = ⊤ := eq_top_iff.2 fun x _ => by
  obtain ⟨b, b0Impl, hb⟩ := ((tb.isAlgebraic.isAlgebraic x).tower_top_of_subalgebra_le (B := subalgebraInProof_46 k A)
    (Algebra.adjoin_le (range_subset_iff.2 fun i => subalgebraInProof_87 (m i)))).exists_integral_multiple
  have b1Impl : (b : K) ≠ 0 := fun e => b0Impl (Subtype.ext e)
  have := div_mem (subset_adjoin k (subalgebraInProof_46 k A : Set K) (subalgebraCast hb)) (subset_adjoin k (subalgebraInProof_46 k A : Set K) b.2)
  rwa [Subalgebra.smul_def, smul_eq_mul, mul_div_cancel_left₀ _ b1Impl] at this
theorem overInProof_15 {σ : Type} [Fintype σ] [DecidableEq σ] {O : ValuationSubring K} {u : σ → K} {i : σ} (h : IsTranscendenceBasisValuation k O u i) : Over k O := fun c => by
  rcases eq_or_ne c 0 with rfl | c0
  · rw [map_zero]; exact O.zero_mem
  · have := h.2.2 (MvPolynomial.C c) (MvPolynomial.C_ne_zero.2 c0) (by simp [MvPolynomial.vars_C])
    rw [MvPolynomial.aeval_C] at this
    exact (O.valuation_le_one_iff _).1 this.le
end

theorem symGt (ht2Impl : UniformPoints.W.IsAlgebraicAdjoinCondition) (subgroupInProof_5 : UniformPoints.W.AddSubgroupRowCondition) (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) : UniformPoints.W.SubalgebraValuationCondition_3 := by
  intro k K _ _ _ _ fg σ _ _ h D isHomogeneousIdentity T A β ⟨⟨m1, prodEqMul, maxLeMaxRightMap⟩, un, D', hUniformBoundsEqBy, de⟩
  obtain rfl : D = D' := (vEqZero k K fg σ h isHomogeneousIdentity.tb).1.unique isHomogeneousIdentity hUniformBoundsEqBy
  have pMemIdeal : ∀ O, Pa k σ A O → Over k O := fun O ⟨_, _, _, d, _⟩ => overInProof_15 d
  have mvPolynomialIff : ∀ O, Pa k σ A O → ∀ i, ∀ a ∈ O, h i * D i a ∈ O := fun O pa i a ha =>
    (subgroupInProof_5 k K fg σ A O (h i • D i) pa).1 (subalgebraInProof_46 k A) (fun b => subalgebraInProof_87) (adjoinEqTop_10 isHomogeneousIdentity.tb maxLeMaxRightMap) (fun a ha => ⟨ha O (pMemIdeal O pa) pa.1, (de i).2 a ha⟩) a trivial ha
  have logLeNatAbs : ∀ O, Pa k σ A O → O.valuation β < 1 → ∀ i c, O.valuation (h i * D i c) ≤ O.valuation c := fun O pa l i =>
    (subgroupInProof_5 k K fg σ A O (h i • D i) pa).2 β prodEqMul l (fun b hb => mvPolynomialIff O pa i b (pa.1 b hb)) ((de i).1 O (pMemIdeal O pa) pa.1)
  refine ⟨fun i τ hτ => ht2Impl k K fg σ h D isHomogeneousIdentity A ⟨fun x => (isHomogeneousIdentity.tb.isAlgebraic.isAlgebraic x).tower_top_of_subalgebra_le (B := (adjoin k (A : Set K)).toSubalgebra)
    (Algebra.adjoin_le (range_subset_iff.2 fun i => subset_adjoin k (A : Set K) (maxLeMaxRightMap i)))⟩ _ fun O pa => ?_,
    fun O pa => ⟨fun e => ⟨fun i => pa.1 _ (maxLeMaxRightMap i), D, isHomogeneousIdentity, fun i a _ ha => ?_⟩, logLeNatAbs O pa⟩⟩
  · rw [← O.valuation_le_one_iff, map_div₀]
    refine div_le_one_of_le₀ ?_ zero_le'
    rcases ((O.valuation_le_one_iff _).2 (pa.1 β m1)).eq_or_lt with e | l
    · have u := un O (pMemIdeal O pa) pa.1 e τ (.inl hτ)
      rw [u]
      exact (O.valuation_le_one_iff _).2 (mvPolynomialIff O pa i τ ((O.valuation_le_one_iff _).1 u.le))
    · exact logLeNatAbs O pa l i τ
  · have := (O.valuation_le_one_iff _).2 (mvPolynomialIff O pa i a ha)
    rwa [map_mul, un O (pMemIdeal O pa) pa.1 e _ (.inr ⟨i, rfl⟩), one_mul, O.valuation_le_one_iff] at this
end UniformPoints.RangeSubsetIffTowerTopOfSubalgebraTheory.W
