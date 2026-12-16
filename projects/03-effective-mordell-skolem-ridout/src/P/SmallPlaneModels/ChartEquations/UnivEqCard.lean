module
public import P.SmallPlaneModels.ChartEquations.AddSubmonoidTotalDegreeConditionPow
public import P.SmallPlaneModels.ChartEquations.IsIntegralTrace

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

namespace Frame

variable {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K}

private theorem fMemO_2 {a : K} (ha : a ∈ Algebra.adjoin F {η.T}) : a ∈ F⟮η.T⟯ :=
  algebra_adjoin_le_adjoin F {η.T} ha

private theorem RelIndexCondition.trace {u : K} (hu : η.RelIndexCondition u) :
    η.RelIndexCondition (Algebra.trace F⟮η.T⟯ K u : K) :=
  isIntegralTrace (η := η) (Algebra.adjoin F {η.T}).toSubring (fun _ ha => fMemO_2 ha) hu

private theorem aevalIdentity_552 (Q : F[X]) : aeval η.T Q = (aeval (AdjoinSimple.gen F η.T) Q : K) :=
  (AdjoinSimple.coe_aeval_gen_apply F η.T Q).symm

theorem RelIndexCondition.algebraMapEqAeval_2 {u : K} (hu : η.RelIndexCondition u) :
    Algebra.trace F⟮η.T⟯ K u = aeval (AdjoinSimple.gen F η.T) (η.aevalIdentityTrace u) := by
  
  exact (aevalEqMvPolynomial_3 hu.trace).symm

theorem qIdentity_21 {u : K} {Q : F[X]}
    (h : Algebra.trace F⟮η.T⟯ K u = aeval (AdjoinSimple.gen F η.T) Q) : η.aevalIdentityTrace u = Q := by
  
  rw [aevalIdentityTrace, h, aevalIdentityEqQ]

theorem AddSubmonoidTotalDegreeCondition.natDegreeLeD_2 {D : ℕ} {u : K} (hu : η.AddSubmonoidTotalDegreeCondition D u) :
    (η.aevalIdentityTrace u).natDegree ≤ D := by
  
  refine natDegreeLeD_3 (η := η) ⟨?_, ?_⟩
  · rw [aevalIdentity_552, ← hu.1.algebraMapEqAeval_2]; exact hu.1.trace
  rw [aevalIdentity_552, ← hu.1.algebraMapEqAeval_2]
  have hT : ((AdjoinSimple.gen F η.T ^ D)⁻¹ : F⟮η.T⟯) • u = u / η.T ^ D := by
    rw [Algebra.smul_def, map_inv₀, map_pow, AdjoinSimple.algebraMap_gen, div_eq_inv_mul]
  have hA : ∀ a ∈ (Algebra.adjoin F {η.T⁻¹}).toSubring, a ∈ F⟮η.T⟯ := fun _ ha =>
    Algebra.adjoin_le (S := F⟮η.T⟯.toSubalgebra)
      (Set.singleton_subset_iff.2 (F⟮η.T⟯.inv_mem (mem_adjoin_simple_self F η.T))) ha
  have h := isIntegralTrace _ hA (u := u / η.T ^ D) hu.2
  rw [← hT, map_smul, smul_eq_mul, IntermediateField.coe_mul] at h
  rwa [div_eq_inv_mul, ← AdjoinSimple.algebraMap_gen F η.T, ← map_pow, ← map_inv₀]

theorem addIdentity_907 {u w : K} (hu : η.RelIndexCondition u) (hw : η.RelIndexCondition w) :
    η.aevalIdentityTrace (u + w) = η.aevalIdentityTrace u + η.aevalIdentityTrace w := by
  
  apply qIdentity_21
  rw [map_add, hu.algebraMapEqAeval_2, hw.algebraMapEqAeval_2, map_add]

theorem aevalEqMul_2 {u : K} (hu : η.RelIndexCondition u) (Q : F[X]) :
    η.aevalIdentityTrace (aeval η.T Q * u) = Q * η.aevalIdentityTrace u := by
  
  apply qIdentity_21
  rw [aevalIdentity_552, ← IntermediateField.algebraMap_apply, ← Algebra.smul_def, map_smul, hu.algebraMapEqAeval_2, smul_eq_mul, map_mul]

theorem aevalAevalCEq {u : K} (hu : η.RelIndexCondition u) (c : F) : η.aevalIdentityTrace (c • u) = c • η.aevalIdentityTrace u := by
  
  have h : c • u = aeval η.T (C c) * u := by rw [aeval_C, Algebra.smul_def]
  rw [h, aevalEqMul_2 hu, smul_eq_C_mul]

theorem sumIdentity_198 {ι : Type*} (s : Finset ι) (c : ι → F) {u : ι → K} (hu : ∀ i ∈ s, η.RelIndexCondition (u i)) :
    η.aevalIdentityTrace (∑ i ∈ s, c i • u i) = ∑ i ∈ s, c i • η.aevalIdentityTrace (u i) := by
  
  apply qIdentity_21
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [LinearMap.map_smul_of_tower, (hu i hi).algebraMapEqAeval_2, map_smul]

theorem univEqCard_2 {m : ℕ} (c : Fin m → F) {u : Fin m → K} (hu : ∀ a, η.RelIndexCondition (u a)) {w : K}
    (hw : η.RelIndexCondition w) (j : ℕ) :
    η.aevalIdentityTrace (w * (∑ a, c a • u a) ^ j) =
      ∑ τ : Fin j → Fin m, (∏ i, c (τ i)) •
        η.aevalIdentityTrace (w * ∏ a, u a ^ (Finset.univ.filter fun i => τ i = a).card) := by
  
  classical
  have h : w * (∑ a, c a • u a) ^ j = ∑ τ : Fin j → Fin m, (∏ i, c (τ i)) •
      (w * ∏ a, u a ^ (Finset.univ.filter fun i => τ i = a).card) := by
    rw [Fintype.sum_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp_rw [Finset.prod_smul, ← Finset.prod_const, Finset.prod_fiberwise' Finset.univ τ u]
    rw [mul_smul_comm]
  rw [h, sumIdentity_198]
  intro τ _
  exact hw.mul (IsIntegral.prod _ fun a _ => (hu a).pow _)

end Frame

end Arithmetic.CurveReduction
