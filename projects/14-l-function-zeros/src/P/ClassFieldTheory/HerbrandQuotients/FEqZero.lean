import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex
import P.ClassFieldTheory.HerbrandQuotients.SubmoduleFieldCondition
import P.ClassFieldTheory.HerbrandQuotients.AddMonoidEnd
import P.ClassFieldTheory.HerbrandQuotients.UnitsMemSubgroup
import P.ClassFieldTheory.HerbrandQuotients.AddMonoidHomMemKerMem
import P.ClassFieldTheory.HerbrandQuotients.ExistsInfinitePlaceLog
import P.ClassFieldTheory.HerbrandQuotients.XEqZero

namespace DeductionImpl

namespace ArtinReciprocity

namespace NormIndex

namespace FieldIdentitySubmatrixCondition

open NumberField NumberField.InfinitePlace AddMonoidEndTheory

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private theorem unitsIdentity_10 (σ : Gal(M/K)) (x : Mˣ) :
    ((unitsInProof K M σ x : Mˣ) : M) = σ (x : M) := rfl

private noncomputable def infinitePlaceInProof_12 (w : InfinitePlace M) : InfinitePlace M :=
  (Quotient.mk (MulAction.orbitRel Gal(M/K) (InfinitePlace M)) w).out

private theorem existsGalInfinitePlace (w : InfinitePlace M) :
    ∃ g : Gal(M/K), g • infinitePlaceInProof_12 (K := K) w = w := by
  have h := Quotient.mk_out (s := MulAction.orbitRel Gal(M/K) (InfinitePlace M)) w
  rw [MulAction.orbitRel_apply] at h
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp h
  refine ⟨g⁻¹, ?_⟩
  simp only [infinitePlaceInProof_12, ← hg, inv_smul_smul]

private theorem infinitePlaceInProof_36 (σ : Gal(M/K)) (w : InfinitePlace M) :
    infinitePlaceInProof_12 (K := K) (σ • w) = infinitePlaceInProof_12 (K := K) w := by
  unfold infinitePlaceInProof_12
  congr 1
  exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit w σ))

private noncomputable def galInProof_2 (w : InfinitePlace M) : Gal(M/K) :=
  (existsGalInfinitePlace (K := K) w).choose

private theorem galInProof_7 (w : InfinitePlace M) : galInProof_2 (K := K) w • infinitePlaceInProof_12 (K := K) w = w :=
  (existsGalInfinitePlace (K := K) w).choose_spec

private noncomputable def unitsAlgebraMap_2 (v : InfinitePlace M) : Mˣ :=
  Units.map (algebraMap (𝓞 M) M : 𝓞 M →* M) (existsInfinitePlaceLog (K := K) v).choose

private theorem logInProof_128 (v w : InfinitePlace M) (h : w ≠ v) :
    Real.log (w ((unitsAlgebraMap_2 (K := K) v : Mˣ) : M)) < 0 :=
  (existsInfinitePlaceLog (K := K) v).choose_spec.1 w h

private theorem galInProof_8 (v : InfinitePlace M) (g : Gal(M/K)) (h : g • v = v) :
    g ((unitsAlgebraMap_2 (K := K) v : Mˣ) : M) = (unitsAlgebraMap_2 (K := K) v : Mˣ) :=
  (existsInfinitePlaceLog (K := K) v).choose_spec.2 g h

private noncomputable def inlEqOne (w : InfinitePlace M) : Mˣ :=
  unitsInProof K M (galInProof_2 (K := K) w) (unitsAlgebraMap_2 (K := K) (infinitePlaceInProof_12 (K := K) w))

private theorem subgroupInProof_91 (w : InfinitePlace M) : inlEqOne (K := K) w ∈ subgroupInProof_41 M :=
  unitsGalRestrictMem _ _ ⟨_, rfl⟩

private theorem infinitePlaceUnits (w : InfinitePlace M) (g : Gal(M/K)) (hg : g • infinitePlaceInProof_12 (K := K) w = w) :
    inlEqOne (K := K) w = unitsInProof K M g (unitsAlgebraMap_2 (K := K) (infinitePlaceInProof_12 (K := K) w)) := by
  apply Units.ext
  rw [inlEqOne, unitsIdentity_10, unitsIdentity_10]
  have hfix : (g⁻¹ * galInProof_2 (K := K) w) • infinitePlaceInProof_12 (K := K) w = infinitePlaceInProof_12 (K := K) w := by
    rw [mul_smul, galInProof_7, inv_smul_eq_iff]
    exact hg.symm
  have h1 := congrArg g (galInProof_8 (K := K) _ _ hfix)
  rw [AlgEquiv.mul_apply] at h1
  simpa [AlgEquiv.aut_inv] using h1

private theorem galInfinitePlace (σ : Gal(M/K)) (w : InfinitePlace M) :
    unitsInProof K M σ (inlEqOne (K := K) w) = inlEqOne (K := K) (σ • w) := by
  rw [infinitePlaceUnits (σ • w) (σ * galInProof_2 (K := K) w) (by rw [infinitePlaceInProof_36, mul_smul, galInProof_7]), infinitePlaceInProof_36]
  apply Units.ext
  rw [inlEqOne, unitsIdentity_10, unitsIdentity_10, unitsIdentity_10, AlgEquiv.mul_apply]

private theorem logInProof_136 (w w' : InfinitePlace M) (h : w' ≠ w) :
    Real.log (w' ((inlEqOne (K := K) w : Mˣ) : M)) < 0 := by
  have hNeInProof : (galInProof_2 (K := K) w)⁻¹ • w' ≠ infinitePlaceInProof_12 (K := K) w := by
    intro h'
    apply h
    rw [← galInProof_7 (K := K) w, ← h', smul_inv_smul]
  have := logInProof_128 (K := K) (infinitePlaceInProof_12 (K := K) w) _ hNeInProof
  rw [InfinitePlace.smul_apply] at this
  simpa [inlEqOne, unitsIdentity_10, AlgEquiv.aut_inv] using this

private noncomputable def galInProof_10 (f : InfinitePlace M → ℤ) : Mˣ := ∏ w, inlEqOne (K := K) w ^ f w

private theorem subgroupProdMem (f : InfinitePlace M → ℤ) : galInProof_10 (K := K) f ∈ subgroupInProof_41 M :=
  Subgroup.prod_mem _ fun w _ => zpow_mem (subgroupInProof_91 w) _

private noncomputable def toAffinePoint_21 : addSubgroupInProof_24 (InfinitePlace M) →+ Additive (subgroupInProof_41 M) :=
  AddMonoidHom.mk' (fun f => Additive.ofMul ⟨galInProof_10 (K := K) (f : InfinitePlace M → ℤ), subgroupProdMem (K := K) _⟩) (by
    intro f g
    apply Additive.toMul.injective
    apply Subtype.ext
    change galInProof_10 (K := K) ((f : InfinitePlace M → ℤ) + (g : InfinitePlace M → ℤ)) =
      galInProof_10 (K := K) (f : InfinitePlace M → ℤ) * galInProof_10 (K := K) (g : InfinitePlace M → ℤ)
    simp only [galInProof_10, Pi.add_apply, zpow_add, Finset.prod_mul_distrib])

private theorem additiveToMul_2 (f : addSubgroupInProof_24 (InfinitePlace M)) :
    ((Additive.toMul (toAffinePoint_21 (K := K) f) : subgroupInProof_41 M) : Mˣ) = galInProof_10 (K := K) (f : InfinitePlace M → ℤ) := rfl

private theorem logInProof_133 (f : InfinitePlace M → ℤ) (w' : InfinitePlace M) :
    Real.log (w' ((galInProof_10 (K := K) (f : InfinitePlace M → ℤ) : Mˣ) : M)) =
      ∑ w, (f w : ℝ) * Real.log (w' ((inlEqOne (K := K) w : Mˣ) : M)) := by
  rw [galInProof_10, Units.coe_prod, map_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, Real.log_zpow]
  · intro w _
    exact (InfinitePlace.pos_iff.mpr (Units.ne_zero _)).ne'

theorem fEqZero_24 (σ : Gal(M/K)) :
    ∃ ψ : addSubgroupInProof_24 (InfinitePlace M) →+ Additive (subgroupInProof_41 M),
      (∀ f, ψ (addMonoidEndInProof_4 (addMonoidEndInProof_2 (equivPerm_15 K M σ)) (addSubgroupInProof_24 (InfinitePlace M))
          (addMonoidHomMemKerMem _) f) =
        addMonoidEndInProof_3 (unitsInProof K M σ) (subgroupInProof_41 M) (unitsGalRestrictMem σ) (ψ f)) ∧
      ∀ f, IsOfFinAddOrder (ψ f) → f = 0 := by
  refine ⟨toAffinePoint_21 (K := K), ?_, ?_⟩
  · intro f
    apply Additive.toMul.injective
    apply Subtype.ext
    change galInProof_10 (K := K) (fun w => (f : InfinitePlace M → ℤ) (equivPerm_15 K M σ w)) =
      unitsInProof K M σ (galInProof_10 (K := K) (f : InfinitePlace M → ℤ))
    rw [galInProof_10, galInProof_10, map_prod]
    simp only [map_zpow, galInfinitePlace]
    symm
    refine Fintype.prod_equiv (MulAction.toPerm σ) _ _ fun w => ?_
    simp [equivPerm_15, MulAction.toPerm_apply]
  · intro f hfin
    have h1 : IsOfFinOrder (galInProof_10 (K := K) (f : InfinitePlace M → ℤ)) := by
      have h0 : IsOfFinOrder (Additive.toMul (toAffinePoint_21 (K := K) f)) :=
        (isOfFinAddOrder_ofMul_iff (x := Additive.toMul (toAffinePoint_21 (K := K) f))).mp hfin
      exact (subgroupInProof_41 M).subtype.isOfFinOrder h0
    obtain ⟨n, hn, hxn⟩ := h1.exists_pow_eq_one
    have hw : ∀ w' : InfinitePlace M, Real.log (w' ((galInProof_10 (K := K) (f : InfinitePlace M → ℤ) : Mˣ) : M)) = 0 := by
      intro w'
      have hp : w' ((galInProof_10 (K := K) (f : InfinitePlace M → ℤ) : Mˣ) : M) ^ n = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, hxn, Units.val_one, map_one]
      rw [(pow_eq_one_iff_of_nonneg (apply_nonneg w' _) hn.ne').mp hp, Real.log_one]
    have hsum : ∑ w, (f : InfinitePlace M → ℤ) w = 0 := f.2
    have hx := xEqZero_38
      (fun w' w => (w'.mult : ℝ) * Real.log (w' ((inlEqOne (K := K) w : Mˣ) : M)))
      (fun w' w h => mul_neg_of_pos_of_neg (by exact_mod_cast InfinitePlace.mult_pos)
        (logInProof_136 w w' h))
      (fun w => by
        obtain ⟨v, hvImpl⟩ := subgroupInProof_91 (K := K) w
        rw [← hvImpl]
        exact NumberField.Units.sum_mult_mul_log v)
      (fun w => ((f : InfinitePlace M → ℤ) w : ℝ))
      (by exact_mod_cast hsum)
      (fun w' => by
        have h2 := logInProof_133 (K := K) (f : InfinitePlace M → ℤ) w'
        rw [hw w'] at h2
        calc ∑ w, (w'.mult : ℝ) * Real.log (w' ((inlEqOne (K := K) w : Mˣ) : M)) *
              ((f : InfinitePlace M → ℤ) w : ℝ)
            = (w'.mult : ℝ) * ∑ w, ((f : InfinitePlace M → ℤ) w : ℝ) *
              Real.log (w' ((inlEqOne (K := K) w : Mˣ) : M)) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun w _ => by ring
          _ = 0 := by rw [← h2, mul_zero])
    apply Subtype.ext
    funext w
    have := congrFun hx w
    simpa using this

end FieldIdentitySubmatrixCondition

end NormIndex

end ArtinReciprocity

end DeductionImpl
