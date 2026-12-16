module
public import P.FaltingsHeightBounds.GaussValuationResidues.ValuationFiniteDimensionalCondition

noncomputable section
namespace Arithmetic.AbelianHeights.Dual.ValuationFinrankCondition
open IntermediateField
open scoped NNReal

namespace ValuationFiniteDimensionalCondition

variable {F : Type} [Field F] [Algebra AlgebraicClosureCarrier F]

theorem kaehlerDifferentialIdentity_8 (y : F) (n : ℕ) :
    KaehlerDifferential.D AlgebraicClosureCarrier F (y ^ n) = ((n : F) * y ^ (n - 1)) • KaehlerDifferential.D AlgebraicClosureCarrier F y := by
  rw [Derivation.leibniz_pow, mul_smul, Nat.cast_smul_eq_nsmul]

def ValuationCondition (v : Valuation F ℝ≥0) (N : Submodule v.integer Ω[F⁄AlgebraicClosureCarrier]) (x : F) : Prop :=
  v x ≤ 1 ∧ KaehlerDifferential.D AlgebraicClosureCarrier F x ∈ N

variable {v : Valuation F ℝ≥0} {N : Submodule v.integer Ω[F⁄AlgebraicClosureCarrier]}

theorem cardEqPow {x : F} (hx : v x ≤ 1) {ω : Ω[F⁄AlgebraicClosureCarrier]} (hω : ω ∈ N) : x • ω ∈ N :=
  N.smul_mem (⟨x, (Valuation.mem_integer_iff v x).2 hx⟩ : v.integer) hω

theorem ValuationCondition.add {x z : F} (hx : ValuationCondition v N x) (hz : ValuationCondition v N z) : ValuationCondition v N (x + z) :=
  ⟨(v.map_add x z).trans (max_le hx.1 hz.1), by rw [map_add]; exact N.add_mem hx.2 hz.2⟩

theorem ValuationCondition.mul {x z : F} (hx : ValuationCondition v N x) (hz : ValuationCondition v N z) : ValuationCondition v N (x * z) :=
  ⟨by rw [map_mul]; exact mul_le_one' hx.1 hz.1,
    by rw [Derivation.leibniz]; exact N.add_mem (cardEqPow hx.1 hz.2) (cardEqPow hz.1 hx.2)⟩

theorem valuationConditionAlgebraMap_3 {c : AlgebraicClosureCarrier} (hc : v (algebraMap AlgebraicClosureCarrier F c) ≤ 1) : ValuationCondition v N (algebraMap AlgebraicClosureCarrier F c) :=
  ⟨hc, by rw [Derivation.map_algebraMap]; exact N.zero_mem⟩

theorem ValuationCondition.pow {x : F} (hx : ValuationCondition v N x) (n : ℕ) : ValuationCondition v N (x ^ n) := by
  induction n with
  | zero => simpa using valuationConditionAlgebraMap_3 (N := N) (c := 1) (by simp)
  | succ n ih => rw [pow_succ]; exact ih.mul hx

theorem algebIdentityMembership {ι : Type} (s : Finset ι) (f : ι → F) (h : ∀ j ∈ s, ValuationCondition v N (f j)) :
    ValuationCondition v N (∑ j ∈ s, f j) :=
  Finset.sum_induction f (ValuationCondition v N) (fun _ _ ha hb => ha.add hb)
    (by simpa using valuationConditionAlgebraMap_3 (N := N) (c := 0) (by simp)) h

end ValuationFiniteDimensionalCondition

open ValuationFiniteDimensionalCondition in
public theorem powerSeriesAlgebraMap : ValuationFiniteDimensionalCondition := by
  intro E F _ _ _ _ _ _ v g p T i y β distCone hfin hT hy hβ heq hrep
  set powerSeries : Fin g → F := algebraMap E F ∘ T with hT0Impl
  set T' : Fin g → F := Function.update powerSeries i y with hT'
  let N : Submodule v.integer Ω[F⁄AlgebraicClosureCarrier] := Submodule.span v.integer (Set.range fun k => KaehlerDifferential.D AlgebraicClosureCarrier F (T' k))
  have hmem : ∀ k, v (T' k) ≤ 1 := by
    intro k
    by_cases hk : k = i
    · subst hk; simpa [hT'] using hy
    · simpa [hT', Function.update_of_ne hk, hT0Impl, Valuation.comap_apply] using hT.mem k
  have hValuationConditionEqSubmodule : ∀ k, ValuationCondition v N (T' k) := fun k => ⟨hmem k, Submodule.subset_span ⟨k, rfl⟩⟩
  have hValuationConditionEqHT : ValuationCondition v N y := by simpa [hT'] using hValuationConditionEqSubmodule i
  have hValuationConditionEqBy_4 : ValuationCondition v N (powerSeries i) := by
    have : powerSeries i = algebraMap E F (T i) := rfl
    rw [this, ← heq]
    exact (hValuationConditionEqHT.pow p).add (algebIdentityMembership _ _ fun j hj =>
      (valuationConditionAlgebraMap_3 (hβ j (Finset.mem_range.1 hj))).mul (hValuationConditionEqHT.pow j))
  have hValuationConditionEqBy : ∀ k, ValuationCondition v N (powerSeries k) := by
    intro k
    by_cases hk : k = i
    · subst hk; exact hValuationConditionEqBy_4
    · have := hValuationConditionEqSubmodule k
      rwa [hT', Function.update_of_ne hk] at this
  have hValuationConditionEqBy_3 : ∀ a : E, v (algebraMap E F a) ≤ 1 → ValuationCondition v N (algebraMap E F a) := by
    intro a ha
    obtain ⟨b, hb, hd⟩ := hT.span a (by simpa [Valuation.comap_apply] using ha)
    refine ⟨ha, ?_⟩
    have := congrArg (KaehlerDifferential.map AlgebraicClosureCarrier AlgebraicClosureCarrier E F) hd
    simp only [map_sum, map_smul, KaehlerDifferential.map_D] at this
    rw [this]
    refine N.sum_mem fun k _ => ?_
    rw [← algebraMap_smul F (b k)]
    exact cardEqPow (by simpa [Valuation.comap_apply] using hb k) (hValuationConditionEqBy k).2
  set h : F := (p : F) * y ^ (p - 1) + ∑ j ∈ Finset.range p, algebraMap AlgebraicClosureCarrier F (β j) * ((j : F) * y ^ (j - 1))
  have isHomogeneousTotalDegree_4 : KaehlerDifferential.D AlgebraicClosureCarrier F (powerSeries i) = h • KaehlerDifferential.D AlgebraicClosureCarrier F y := by
    have : powerSeries i = algebraMap E F (T i) := rfl
    rw [this, ← heq, map_add, map_sum, kaehlerDifferentialIdentity_8, add_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, kaehlerDifferentialIdentity_8]
    simp only [mul_smul]
  have hAlgebraicIndependentIdentity_20 : AlgebraicIndependent AlgebraicClosureCarrier powerSeries :=
    hT.basis.1.map' (f := IsScalarTower.toAlgHom AlgebraicClosureCarrier E F) (algebraMap E F).injective
  have hPowerSeriesEqBy_3 : BijectiveOfRealCondition AlgebraicClosureCarrier powerSeries := by
    refine ⟨hAlgebraicIndependentIdentity_20, ?_⟩
    have := hT.basis.2
    have : Module.Finite (adjoin AlgebraicClosureCarrier (Set.range T)) F := Module.Finite.trans E F
    have e : (adjoin AlgebraicClosureCarrier (Set.range T)).map (IsScalarTower.toAlgHom AlgebraicClosureCarrier E F) = adjoin AlgebraicClosureCarrier (Set.range powerSeries) := by
      rw [adjoin_map, hT0Impl, Set.range_comp]
      rfl
    exact Module.Finite.of_equiv_equiv (((adjoin AlgebraicClosureCarrier (Set.range T)).equivMap
      (IsScalarTower.toAlgHom AlgebraicClosureCarrier E F)).trans (equivOfEq e)).toRingEquiv (RingEquiv.refl F) (RingHom.ext fun _ => rfl)
  set d : Fin g → F := Function.update (fun _ => 1) i h
  have hrel : ∀ k, KaehlerDifferential.D AlgebraicClosureCarrier F (powerSeries k) =
      ∑ j, Matrix.diagonal d k j • KaehlerDifferential.D AlgebraicClosureCarrier F (T' j) := by
    intro k
    simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases hk : k = i
    · subst hk; simp [d, hT', isHomogeneousTotalDegree_4]
    · simp [d, hT', Function.update_of_ne hk]
  have hform := (distCone AlgebraicClosureCarrier F g T').1 1 powerSeries (Matrix.diagonal d) hrel
  have hNeInProof : natDegreeIdentity AlgebraicClosureCarrier 1 powerSeries ≠ 0 := (distCone AlgebraicClosureCarrier F g powerSeries).2.1.1 hAlgebraicIndependentIdentity_20
  have hne' : natDegreeIdentity AlgebraicClosureCarrier 1 T' ≠ 0 := by
    intro h0
    apply hNeInProof
    rw [hform]
    simp only [natDegreeIdentity, one_smul] at h0 ⊢
    rw [h0, smul_zero]
  have hAlgebraicIndependentEqHne : AlgebraicIndependent AlgebraicClosureCarrier T' := (distCone AlgebraicClosureCarrier F g T').2.1.2 hne'
  refine ⟨((distCone AlgebraicClosureCarrier F g powerSeries).2.2 hPowerSeriesEqBy_3).2.1 T' hAlgebraicIndependentEqHne, hmem, fun f hf => ?_⟩
  obtain ⟨a, rfl, ha⟩ := hrep f hf
  have hgood : ValuationCondition v N (∑ j, algebraMap E F (a j) * y ^ (j : ℕ)) :=
    algebIdentityMembership _ _ fun j _ => (hValuationConditionEqBy_3 (a j) (ha j)).mul (hValuationConditionEqHT.pow j)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun v.integer).1 hgood.2
  exact ⟨fun k => (c k : F), fun k => (c k).2, hc.symm⟩

end Arithmetic.AbelianHeights.Dual.ValuationFinrankCondition
