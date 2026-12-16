module
public import P.SmallPlaneModels.ChartEquations.NumMapRingHom

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {κ : Type} {N n m : ℕ} {R S : Type} [CommRing R] [CommRing S] {L : SubgroupZModOnePointZModPairAddData κ R} {t : NumData κ N R}

theorem SubgroupZModOnePointZModPairAddData.polynomialMapMulEq_2 (L : SubgroupZModOnePointZModPairAddData κ R) (f : R →+* S) : (L.toFunAdditive f).toAffinePoint_8 = L.toAffinePoint_8.map f := by
  simp [SubgroupZModOnePointZModPairAddData.toAffinePoint_8, SubgroupZModOnePointZModPairAddData.toFunAdditive, Polynomial.map_mul, Polynomial.map_sub]

theorem SubgroupZModOnePointZModPairAddData.UnitNumData.map (h : L.UnitNumData n m) (f : R →+* S) : (L.toFunAdditive f).UnitNumData n m := by
  refine ⟨h.numInProof_2.map (mapRingHom f), h.numInProof_3.map f, ?_⟩
  simp only [SubgroupZModOnePointZModPairAddData.toFunAdditive]
  rw [← map_mul, h.unit, map_one]

theorem NumData.hIdentity {T : Type} [CommRing T] (t : NumData κ N R) (f : R →+* S) (g : S →+* T) :
    (t.toFunAdditive f).toFunAdditive g = t.toFunAdditive (g.comp f) := by
  simp only [NumData.toFunAdditive, Polynomial.map_map, mapRingHom_comp]

theorem NumData.matrixInProof_601 [Finite κ] (t : NumData κ N R) : t.matrixInProof_74.Finite := by
  exact (Set.finite_iUnion fun c => rangeCoeff_8 (t.χ c)).union
    (Set.finite_iUnion fun γ => finiteIicNatDegree (t.τ γ))

theorem NumData.matrixIdentity_765 (t : NumData κ N R) (f : R →+* S) : (t.toFunAdditive f).matrixInProof_74 = f '' t.matrixInProof_74 := by
  simp only [NumData.matrixInProof_74, NumData.toFunAdditive, rangeCoeffIdentity_4, coeffMapEq, Set.image_union, Set.image_iUnion]

theorem NumData.subtypeEqQ {A : Subring R} (h : t.matrixInProof_74 ⊆ A) :
    ∃ t' : NumData κ N A, t'.toFunAdditive A.subtype = t := by
  choose χ' hχ' using fun c => mapRingHomEqQ (A := A) (q := t.χ c) fun x hx =>
    h (Set.mem_union_left _ (Set.mem_iUnion.2 ⟨c, hx⟩))
  choose τ' hτ' using fun γ => Arithmetic.CurveReduction.subtypeEqQ (A := A) (q := t.τ γ) fun x hx =>
    h (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨γ, hx⟩))
  refine ⟨⟨χ', τ'⟩, ?_⟩
  cases t
  simp only [NumData.toFunAdditive, hχ', hτ']

private theorem rangeIdentity_149 (t : NumData κ N R) (L : SubgroupZModOnePointZModPairAddData κ R) (f : R →+* S) (c : κ) :
    (∑ j ∈ Finset.range (n * m + 1), C (((t.χ c).coeff j).comp L.toAffinePoint_8) * L.num c ^ j *
      C (L.D.comp L.toAffinePoint_8) ^ (L.wt c * (n * m - j))).map (mapRingHom f) =
    ∑ j ∈ Finset.range (n * m + 1), C ((((t.toFunAdditive f).χ c).coeff j).comp (L.toFunAdditive f).toAffinePoint_8) *
      (L.toFunAdditive f).num c ^ j *
        C ((L.toFunAdditive f).D.comp (L.toFunAdditive f).toAffinePoint_8) ^ ((L.toFunAdditive f).wt c * (n * m - j)) := by
  rw [SubgroupZModOnePointZModPairAddData.polynomialMapMulEq_2]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_C, coe_mapRingHom,
    Polynomial.map_comp, NumData.toFunAdditive, SubgroupZModOnePointZModPairAddData.toFunAdditive, coeff_map]

private theorem sumEqRangeCoeff [Fintype κ] (hm : 0 < m) (hL : L.UnitNumData n m) (t : NumData κ N R)
    (f : R →+* S) (γ : κ → Fin N) :
    (t.τ γ * L.D ^ (∑ c, L.wt c * γ c)).map f =
      (t.toFunAdditive f).τ γ * (L.toFunAdditive f).D ^ (∑ c, (L.toFunAdditive f).wt c * γ c) ∧
    ((rangeCoeff_5 n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b)).map f =
      (rangeCoeff_5 n m (L.toFunAdditive f).G (L.toFunAdditive f).π (∏ c, (L.toFunAdditive f).num c ^ (γ c : ℕ))).comp
        (C (L.toFunAdditive f).ρ * X + C (L.toFunAdditive f).b) := by
  refine ⟨by simp only [Polynomial.map_mul, Polynomial.map_pow, NumData.toFunAdditive, SubgroupZModOnePointZModPairAddData.toFunAdditive], ?_⟩
  have hP : (∏ c, (L.toFunAdditive f).num c ^ (γ c : ℕ)) = (∏ c, L.num c ^ (γ c : ℕ)).map (mapRingHom f) := by
    simp only [Polynomial.map_prod, Polynomial.map_pow, SubgroupZModOnePointZModPairAddData.toFunAdditive]
  rw [hP, show (L.toFunAdditive f).G = L.G.map (mapRingHom f) from rfl, show (L.toFunAdditive f).π = L.π.map f from rfl,
    rangeCoeffIdentity_3 f hm hL.numInProof_2.orderEqLeadingCoeff hL.numInProof_3, Polynomial.map_comp]
  simp [SubgroupZModOnePointZModPairAddData.toFunAdditive]

variable [Fintype κ]

theorem NumData.MonicEqnRangeNumData.map (hm : 0 < m) (hL : L.UnitNumData n m) (h : t.MonicEqnRangeNumData L n m) (f : R →+* S) :
    (t.toFunAdditive f).MonicEqnRangeNumData (L.toFunAdditive f) n m := by
  refine ⟨fun c => (h.monic c).map (mapRingHom f), fun c => ?_, fun γ => ?_⟩
  · rw [← rangeIdentity_149]
    exact Polynomial.map_dvd _ (h.eqn c)
  · obtain ⟨h1, h2⟩ := sumEqRangeCoeff hm hL t f γ
    rw [← h1, ← h2, h.trace γ]

theorem NumData.MonicEqnRangeNumData.polynomialMonic {Ω : Type*} {T : Ω → Type} [∀ o, CommRing (T o)] {f : ∀ o, R →+* T o}
    (hf : LiftsIffSetRangeCondition f) (hm : 0 < m) (hL : L.UnitNumData n m)
    (h : ∀ o, (t.toFunAdditive (f o)).MonicEqnRangeNumData (L.toFunAdditive (f o)) n m) : t.MonicEqnRangeNumData L n m := by
  refine ⟨fun c => hf.polynomial.transitionMapMinpolyBound fun o => (h o).monic c, fun c => ?_, fun γ => ?_⟩
  · refine hf.polynomial.mulIdentity_10 hL.numInProof_2.orderEqLeadingCoeff fun o => ?_
    rw [rangeIdentity_149]
    exact (h o).eqn c
  · refine hf.polynomial.eq fun o => ?_
    obtain ⟨h1, h2⟩ := sumEqRangeCoeff hm hL t (f o) γ
    simp only [coe_mapRingHom]
    rw [h1, h2]
    exact (h o).trace γ

end Arithmetic.CurveReduction
