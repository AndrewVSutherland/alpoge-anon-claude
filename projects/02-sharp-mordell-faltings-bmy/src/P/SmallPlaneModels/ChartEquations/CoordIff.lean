module
public import P.SmallPlaneModels.ChartEquations.NumMapRingHom
import P.SmallPlaneModels.ChartEquations.Isomorphic2

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {κ : Type} [Fintype κ] {N n m : ℕ} {k K : Type} [Field k] [Field K] [Algebra k K] {L : SubgroupZModOnePointZModPairAddData κ k}
  {t : NumData κ N k} {x y : K}

omit [Fintype κ] in
private theorem SubgroupZModOnePointZModPairAddData.coordEqAlgebraMap (L : SubgroupZModOnePointZModPairAddData κ k) (x : K) :
    L.coordImpl x = algebraMap k K L.numInProof * (aeval x L.π - algebraMap k K L.b) := by
  rw [SubgroupZModOnePointZModPairAddData.coordImpl, SubgroupZModOnePointZModPairAddData.toAffinePoint_8, map_mul, map_sub, aeval_C, aeval_C]

omit [Fintype κ] in
private theorem SubgroupZModOnePointZModPairAddData.UnitNumData.aevalIdentity_853 (hL : L.UnitNumData n m) (x : K) :
    aeval x L.π = aeval (L.coordImpl x) (C L.ρ * X + C L.b) := by
  rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, SubgroupZModOnePointZModPairAddData.coordEqAlgebraMap, ← mul_assoc, ← map_mul, hL.unit,
    map_one, one_mul, sub_add_cancel]

omit [Fintype κ] in
theorem SubgroupZModOnePointZModPairAddData.UnitNumData.intermediateFieldEqFunctionField (hL : L.UnitNumData n m) (x : K) : k⟮L.coordImpl x⟯ = k⟮aeval x L.π⟯ := by
  refine le_antisymm ((adjoin_simple_le_iff).2 ?_) ((adjoin_simple_le_iff).2 ?_)
  · rw [SubgroupZModOnePointZModPairAddData.coordEqAlgebraMap]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (sub_mem (mem_adjoin_simple_self k _) (IntermediateField.algebraMap_mem _ _))
  · rw [hL.aevalIdentity_853, map_add, map_mul, aeval_C, aeval_C, aeval_X]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self k _)) (IntermediateField.algebraMap_mem _ _)

omit [Fintype κ] in
theorem SubgroupZModOnePointZModPairAddData.UnitNumData.transcendentalAeval_2 (hL : L.UnitNumData n m) (hm : 0 < m) (h : TranscendentalTranscendentalMonic x y L.G) :
    Transcendental k (L.coordImpl x) := by
  have H := h.transcendentalAeval hm hL.numInProof_3
  rw [hL.aevalIdentity_853 x] at H
  exact (transcendental_aeval_iff.1 H).1

omit [Fintype κ] in
theorem SubgroupZModOnePointZModPairAddData.UnitNumData.finrankEqMul_4 (hL : L.UnitNumData n m) (hn : 0 < n) (hm : 0 < m)
    (h : TranscendentalTranscendentalMonic x y L.G) : finrank k⟮L.coordImpl x⟯ K = n * m := by
  rw [hL.intermediateFieldEqFunctionField x]
  exact h.finrankEqMul_3 hL.numInProof_2 hn hm hL.numInProof_3

private theorem algebraMapIdentity_327 {M M' : IntermediateField k K} (e : M = M') (v : K) :
    algebraMap M K (Algebra.trace M K v) = algebraMap M' K (Algebra.trace M' K v) := by
  subst e
  rfl

omit [Fintype κ] in
private theorem SubgroupZModOnePointZModPairAddData.wittVectorIff (h : TranscendentalTranscendentalMonic x y L.G) (hD : aeval (L.coordImpl x) L.D ≠ 0) {e : ℕ}
    {χ : k[X][Y]} (hχ : CoeffNatDegreeCondition e χ) (c : κ) :
    L.G ∣ ∑ j ∈ Finset.range (e + 1), C ((χ.coeff j).comp L.toAffinePoint_8) * L.num c ^ j *
      C (L.D.comp L.toAffinePoint_8) ^ (L.wt c * (e - j)) ↔ aevalAeval (L.coordImpl x) (L.valueImpl x y c) χ = 0 := by
  have hcoord : aeval x L.toAffinePoint_8 = L.coordImpl x := rfl
  rw [← h.mvPolynomialIffPowerSeries]
  conv_rhs => rw [as_sum_range_C_mul_X_pow' χ (Nat.lt_succ_of_le hχ.2)]
  simp only [map_sum, map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_comp, hcoord]
  suffices hs : (∑ j ∈ Finset.range (e + 1), aeval (L.coordImpl x) (χ.coeff j) * aevalAeval x y (L.num c) ^ j *
      aeval (L.coordImpl x) L.D ^ (L.wt c * (e - j))) = aeval (L.coordImpl x) L.D ^ (L.wt c * e) *
      ∑ j ∈ Finset.range (e + 1), aeval (L.coordImpl x) (χ.coeff j) * L.valueImpl x y c ^ j by
    rw [hs, mul_eq_zero, or_iff_right (pow_ne_zero _ hD)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hje : j ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hw : L.wt c * e = L.wt c * (e - j) + L.wt c * j := by rw [← mul_add, Nat.sub_add_cancel hje]
  have hDj : aeval (L.coordImpl x) L.D ^ (L.wt c * j) ≠ 0 := pow_ne_zero _ hD
  rw [SubgroupZModOnePointZModPairAddData.valueImpl, div_pow, ← pow_mul, hw, pow_add]
  field_simp

private theorem SubgroupZModOnePointZModPairAddData.valueEqAevalAeval (x y : K) (γ : κ → Fin N) :
    ∏ c, L.valueImpl x y c ^ (γ c : ℕ) = aevalAeval x y (∏ c, L.num c ^ (γ c : ℕ)) /
      aeval (L.coordImpl x) L.D ^ (∑ c, L.wt c * (γ c : ℕ)) := by
  simp only [SubgroupZModOnePointZModPairAddData.valueImpl, div_pow, ← pow_mul, Finset.prod_div_distrib, map_prod, map_pow,
    Finset.prod_pow_eq_pow_sum]

private theorem SubgroupZModOnePointZModPairAddData.algebraMapEqAeval_22 (hL : L.UnitNumData n m) (hn : 0 < n) (hm : 0 < m)
    (h : TranscendentalTranscendentalMonic x y L.G) (γ : κ → Fin N) :
    algebraMap k⟮L.coordImpl x⟯ K (Algebra.trace k⟮L.coordImpl x⟯ K (∏ c, L.valueImpl x y c ^ (γ c : ℕ))) =
      (aeval (L.coordImpl x) L.D ^ (∑ c, L.wt c * (γ c : ℕ)))⁻¹ *
        aeval (L.coordImpl x) ((rangeCoeff_5 n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b)) := by
  have hd : algebraMap k⟮L.coordImpl x⟯ K (aeval (AdjoinSimple.gen k (L.coordImpl x)) L.D ^ (∑ c, L.wt c * (γ c : ℕ))) =
      aeval (L.coordImpl x) L.D ^ (∑ c, L.wt c * (γ c : ℕ)) := by
    rw [map_pow, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  conv_lhs => rw [L.valueEqAevalAeval, div_eq_inv_mul, ← hd, ← map_inv₀, ← Algebra.smul_def, map_smul, smul_eq_mul,
    map_mul, map_inv₀, hd]
  rw [algebraMapIdentity_327 (hL.intermediateFieldEqFunctionField x), h.algebraMapEqAeval_7 hL.numInProof_2 hn hm hL.numInProof_3, aeval_comp,
    ← hL.aevalIdentity_853]

private theorem SubgroupZModOnePointZModPairAddData.numIffTrace (hL : L.UnitNumData n m) (hn : 0 < n) (hm : 0 < m) (h : TranscendentalTranscendentalMonic x y L.G)
    (hD : aeval (L.coordImpl x) L.D ≠ 0) (hT : Transcendental k (L.coordImpl x)) (τ : k[X]) (γ : κ → Fin N) :
    τ * L.D ^ (∑ c, L.wt c * (γ c : ℕ)) =
        (rangeCoeff_5 n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b) ↔
      Algebra.trace k⟮L.coordImpl x⟯ K (∏ c, L.valueImpl x y c ^ (γ c : ℕ)) =
        aeval (AdjoinSimple.gen k (L.coordImpl x)) τ := by
  rw [← (algebraMap k⟮L.coordImpl x⟯ K).injective.eq_iff, L.algebraMapEqAeval_22 hL hn hm h γ,
    ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hD),
    ← map_pow, ← map_mul, (transcendental_iff_injective.1 hT).eq_iff]
  exact ⟨fun e => by rw [← e, mul_comm], fun e => by rw [e, mul_comm]⟩

theorem NumData.coordIff_3 (hL : L.UnitNumData n m) (hn : 0 < n) (hm : 0 < m) (h : TranscendentalTranscendentalMonic x y L.G)
    (hD : L.D ≠ 0) :
    t.MonicEqnRangeNumData L n m ↔ (∀ c, CoeffNatDegreeCondition (n * m) (t.χ c)) ∧ t.ValuationConditionConjCondition (L.coordImpl x) (L.valueImpl x y) := by
  have hT := hL.transcendentalAeval_2 hm h
  have hDx : aeval (L.coordImpl x) L.D ≠ 0 := fun h0 => hD (transcendental_iff.1 hT _ h0)
  constructor
  · intro hc
    exact ⟨hc.monic, fun c => (L.wittVectorIff h hDx (hc.monic c) c).1 (hc.eqn c),
      fun γ => (L.numIffTrace hL hn hm h hDx hT (t.τ γ) γ).1 (hc.trace γ)⟩
  · rintro ⟨hmonImpl, hh⟩
    exact ⟨hmonImpl, fun c => (L.wittVectorIff h hDx (hmonImpl c) c).2 (hh.eqn c),
      fun γ => (L.numIffTrace hL hn hm h hDx hT (t.τ γ) γ).2 (hh.trace γ)⟩

end Arithmetic.CurveReduction
