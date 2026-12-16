module
public import P.VarietiesOverNumberFields.RegularFunctions.ArithmeticCondition2
public import P.VarietiesOverNumberFields.RegularFunctions.LocalRing
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

noncomputable section

open IsLocalRing

namespace Arithmetic.CompleteVarieties.IsRegularLocalRingAdicCompletion

variable {S : Type} [CommRing S] [IsLocalRing S]

private theorem submoduleEqTop_29 {n : ℕ} (y : Fin n → S)
    (hmem : ∀ i, y i ∈ maximalIdeal S) (hy : Ideal.span (Set.range y) = maximalIdeal S) :
    Submodule.span (ResidueField S)
      (Set.range fun i => (maximalIdeal S).toCotangent ⟨y i, hmem i⟩) = ⊤ := by
  refine eq_top_iff.mpr fun v _ => ?_
  obtain ⟨⟨a, ha⟩, rfl⟩ := Ideal.toCotangent_surjective _ v
  have ha' : a ∈ Submodule.span S (Set.range y) := by
    change a ∈ Ideal.span (Set.range y)
    rwa [hy]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp ha'
  have hsum : (⟨a, ha⟩ : maximalIdeal S) = ∑ i, c i • (⟨y i, hmem i⟩ : maximalIdeal S) :=
    Subtype.ext (by simp [← hc])
  rw [hsum, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul, ← algebraMap_smul (ResidueField S)]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private theorem linearIndependentResidueField_2 {n : ℕ} (y : Fin n → S)
    (hmem : ∀ i, y i ∈ maximalIdeal S) (hy : Ideal.span (Set.range y) = maximalIdeal S)
    (hn : (maximalIdeal S).spanFinrank = n) :
    LinearIndependent (ResidueField S)
      (fun i => (maximalIdeal S).toCotangent ⟨y i, hmem i⟩ : Fin n → CotangentSpace S) := by
  classical
  have fg : (maximalIdeal S).FG := ⟨Finset.univ.image y, by simpa using hy⟩
  refine linearIndependent_of_top_le_span_of_card_eq_finrank
    (submoduleEqTop_29 y hmem hy).ge ?_
  rw [Fintype.card_fin, ← spanFinrank_maximalIdeal_eq_finrank_cotangentSpace_of_fg fg, hn]

private theorem maximalIdealIdeal_2 {r : ℕ} (z : Fin r → S)
    (hmem : ∀ i, z i ∈ maximalIdeal S)
    (hli : LinearIndependent (ResidueField S)
      (fun i => (maximalIdeal S).toCotangent ⟨z i, hmem i⟩ : Fin r → CotangentSpace S)) :
    IsPartOfParameters z := by
  refine ⟨hmem, fun c hc i => ?_⟩
  have hs : ∑ j, c j * z j ∈ maximalIdeal S :=
    Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hmem j)
  have h0 : (maximalIdeal S).toCotangent ⟨_, hs⟩ = 0 := (Ideal.toCotangent_eq_zero _ _).mpr hc
  have hsum : (⟨_, hs⟩ : maximalIdeal S) = ∑ j, c j • (⟨z j, hmem j⟩ : maximalIdeal S) :=
    Subtype.ext (by simp)
  rw [hsum, map_sum] at h0
  simp_rw [map_smul, ← algebraMap_smul (ResidueField S) (c _)] at h0
  have := Fintype.linearIndependent_iff.mp hli (fun j => algebraMap S (ResidueField S) (c j)) h0 i
  exact (residue_eq_zero_iff _).mp this

end Arithmetic.CompleteVarieties.IsRegularLocalRingAdicCompletion

namespace Arithmetic.CompleteVarieties

open Arithmetic.CompleteVarieties.IsRegularLocalRingAdicCompletion

theorem hassocMaximalIdeal : IsRegularLocalRingAdicCompletion := by
  intro A _ _ h n y J hdim hy hassoc
  have hmem : ∀ i, y i ∈ maximalIdeal (AdicCompletion (maximalIdeal A) A) :=
    fun i => hy ▸ Ideal.subset_span ⟨i, rfl⟩
  have hn : (maximalIdeal (AdicCompletion (maximalIdeal A) A)).spanFinrank = n := by
    have h1 := IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)
    rw [← hdim, ← AdicCompletion.spanFinrank_maximalIdeal_eq] at h1
    exact_mod_cast h1
  have hli := linearIndependentResidueField_2 y hmem hy hn
  let e : Fin J.card ≃ J := J.equivFin.symm
  let f : Fin J.card → Fin n := fun i => (e i : Fin n)
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  refine ⟨A, inferInstance, inferInstance, inferInstance, Algebra.id A, Module.Flat.self,
    inferInstance, by simp, J.card, y ∘ f,
    maximalIdealIdeal_2 _ (fun i => hmem (f i)) (hli.comp f hf), ?_⟩
  have hprodImpl : ∏ i, (y ∘ f) i = ∏ i ∈ J, y i := by
    simp only [Function.comp_apply, f]
    rw [e.prod_comp (fun j : J => y j), Finset.prod_coe_sort]
  rw [hprodImpl]
  exact hassoc

end Arithmetic.CompleteVarieties
