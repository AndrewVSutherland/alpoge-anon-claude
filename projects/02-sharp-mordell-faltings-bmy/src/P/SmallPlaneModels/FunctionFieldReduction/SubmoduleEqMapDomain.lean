module
public import P.SmallPlaneModels.FunctionFieldReduction.TranscendentalTranscendental
public import P.SmallPlaneModels.FunctionFieldReduction.SubmoduleEqOfLeOfFinrankLeEq

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open AlgebraicFunctionFields.V FunctionFieldDifferentials IntermediateField Module Polynomial

namespace NumberFieldFinrankCondition

variable {k L cardFactorial FrameCondition : Type} [Field k] [Field L] [Algebra k L] [Field cardFactorial] [Field FrameCondition] [Algebra cardFactorial FrameCondition]
  {R : NumberFieldFinrankCondition k L cardFactorial FrameCondition}
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

private theorem algebraMapIdentity_592 (c : F) (x : K) :
    algebraMap K L (c • x) = algebraMap F k c • algebraMap K L x := by
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, Algebra.smul_def,
    ← IsScalarTower.algebraMap_apply]

theorem UnivSupCondition_3.algebraMapIff_21 {ι : Type} [Fintype ι] {u : ι → K}
    (hu : R.UnivSupCondition_3 fun i => algebraMap K L (u i)) (c : ι → F) :
    algebraMap K L (∑ i, c i • u i) ∈ R.W ↔ ∀ i, algebraMap F L (c i) ∈ R.W := by
  rw [map_sum]
  simp only [algebraMapIdentity_592 (k := k)]
  rw [hu.sumIff_2 Finset.univ fun i => algebraMap F k (c i)]
  simp only [Finset.mem_univ, true_implies, ValuationSubring.mem_comap,
    ← IsScalarTower.algebraMap_apply]

variable [Algebra.IsPushout F K k L] [IsAlgClosed k] [submoduleInProof_4 k L] [IsAlgClosed cardFactorial] [submoduleInProof_4 cardFactorial FrameCondition]
  {sp : valuationSubringInProof k L → valuationSubringInProof cardFactorial FrameCondition} {D : Dv k L}

variable (F) in
theorem MapDomainCondition.algebraMapEqSum_6 (hspImpl : R.MapDomainCondition sp) (h : R.IsSmoothIsSaturatedCondition)
    (hD : 2 * (genusImpl k L : ℤ) - 1 ≤ D.degree) {ι : Type} {u : ι → K} (hu : ∀ i, algebraMap K L (u i) ∈ pImpl D)
    (hW : ∀ i, algebraMap K L (u i) ∈ R.W)
    (hs : pImpl (D.mapDomain sp) ≤ Submodule.span cardFactorial (Set.range fun i => R.existsPresheafStalk (algebraMap K L (u i))))
    {f : K} (hf : algebraMap K L f ∈ pImpl D) (hfW : algebraMap K L f ∈ R.W) :
    ∃ c : ι →₀ F, (∀ i, algebraMap F L (c i) ∈ R.W) ∧ f = c.sum fun i a => a • u i := by
  classical
  obtain ⟨κ, a, ha, hspanImpl, hli⟩ :=
    exists_linearIndependent' cardFactorial fun i => R.existsPresheafStalk (algebraMap K L (u i))
  have hon : R.UnivSupCondition_3 fun j => algebraMap K L (u (a j)) := ⟨fun j => hW (a j), hli⟩
  have hSLeMul : Submodule.span k (Set.range fun j => algebraMap K L (u (a j))) ≤ pImpl D :=
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hu (a j))
  have : FiniteDimensional k (Submodule.span k (Set.range fun j => algebraMap K L (u (a j)))) :=
    Submodule.finiteDimensional_of_le hSLeMul
  have hres : R.submoduleCardFactorial (Submodule.span k (Set.range fun j => algebraMap K L (u (a j)))) =
      pImpl (D.mapDomain sp) := by
    rw [hon.submoduleIdentity_102]
    refine le_antisymm (Submodule.span_le.mpr ?_) (hs.trans_eq hspanImpl.symm)
    rintro _ ⟨j, rfl⟩
    exact hspImpl D _ (hu (a j))
  have hS : Submodule.span k (Set.range fun j => algebraMap K L (u (a j))) = pImpl D := by
    refine Submodule.eq_of_le_of_finrank_eq hSLeMul ?_
    obtain ⟨t, ht⟩ := h.algebraMapInProof_15
    rw [← (ht.finiteDimensionalEqFinrank_3 _).2, hres]
    exact h.canonicalHeightsIdentity_10 hD
  have hFMemIntermediateField : f ∈ Submodule.span F (Set.range fun j => u (a j)) :=
    wMemSubmodule_2 (k := k) (L := L) (u := fun j => u (a j)) (hS ▸ hf)
  obtain ⟨d, hd⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hFMemIntermediateField
  have hmapImpl : algebraMap K L f =
      ∑ j ∈ d.support, algebraMap F k (d j) • algebraMap K L (u (a j)) := by
    rw [← hd, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => algebraMapIdentity_592 _ _
  have hint : ∀ j ∈ d.support, algebraMap F k (d j) ∈ R.valuationSubringInProof_11 :=
    (hon.sumIff_2 _ _).mp (hmapImpl ▸ hfW)
  refine ⟨Finsupp.embDomain ⟨a, ha⟩ d, fun i => ?_, ?_⟩
  · by_cases h0 : Finsupp.embDomain ⟨a, ha⟩ d i = 0
    · rw [h0, map_zero]
      exact R.W.zero_mem
    rw [← Ne, ← Finsupp.mem_support_iff, Finsupp.support_embDomain, Finset.mem_map] at h0
    obtain ⟨j, hj, rfl⟩ := h0
    have := hint j hj
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply] at this
    rwa [Finsupp.embDomain_apply_self]
  · rw [Finsupp.sum_embDomain]
    exact hd.symm

variable (F) in
theorem MapDomainCondition.algebraMapEqSum_4 (hspImpl : R.MapDomainCondition sp) (h : R.IsSmoothIsSaturatedCondition)
    (hD : 2 * (genusImpl k L : ℤ) - 1 ≤ D.degree) {ι : Type} [Fintype ι] {u : ι → K}
    (hu : ∀ i, algebraMap K L (u i) ∈ pImpl D) (hW : ∀ i, algebraMap K L (u i) ∈ R.W)
    (hs : pImpl (D.mapDomain sp) ≤ Submodule.span cardFactorial (Set.range fun i => R.existsPresheafStalk (algebraMap K L (u i))))
    {f : K} (hf : algebraMap K L f ∈ pImpl D) (hfW : algebraMap K L f ∈ R.W) :
    ∃ c : ι → F, (∀ i, algebraMap F L (c i) ∈ R.W) ∧ f = ∑ i, c i • u i := by
  obtain ⟨c, hc, hfc⟩ := hspImpl.algebraMapEqSum_6 F h hD hu hW hs hf hfW
  exact ⟨c, hc, by rw [hfc, Finsupp.sum_fintype _ _ fun i => zero_smul F (u i)]⟩

theorem MapDomainCondition.algebraMapEqMapDomain (hspImpl : R.MapDomainCondition sp) (h : R.AlgebraMapGenusIdentityGenusSpanEq K)
    (hD : 2 * (genusImpl k L : ℤ) - 1 ≤ D.degree) {E : Submodule F K}
    (hE : Submodule.span k (algebraMap K L '' (E : Set K)) = pImpl D) :
    ∃ e : Basis (Fin (finrank F E)) F E, (R.UnivSupCondition_3 fun a => algebraMap K L (e a)) ∧
      Submodule.span cardFactorial (Set.range fun a => R.existsPresheafStalk (algebraMap K L (e a))) = pImpl (D.mapDomain sp) := by
  have hmem : ∀ x ∈ E, algebraMap K L x ∈ pImpl D := fun x hx =>
    hE ▸ Submodule.subset_span ⟨x, hx, rfl⟩
  have : FiniteDimensional F E := by
    let b := Basis.ofVectorSpace F E
    have hli : LinearIndependent k fun i => algebraMap K L ((b i : E) : K) :=
      linearIndependentGtAlgebraMap k L
        (b.linearIndependent.map' E.subtype (Submodule.ker_subtype E))
    have linearIndependentInProof_54 : LinearIndependent k fun i => (⟨_, hmem _ (b i).2⟩ : pImpl D) :=
      LinearIndependent.of_comp (pImpl D).subtype hli
    have := linearIndependentInProof_54.finite_of_isNoetherian
    exact Module.Finite.of_basis b
  obtain ⟨e, he⟩ := h.algebraMapGt_12 E
  have hspanImpl : Submodule.span k (Set.range fun a => algebraMap K L (e a : K)) = pImpl D := by
    rw [← hE]
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨a, rfl⟩
      exact ⟨_, (e a).2, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hx' : x = ∑ a, e.repr ⟨x, hx⟩ a • (e a : K) := by
        have hsum := congrArg Subtype.val (e.sum_repr ⟨x, hx⟩)
        rw [Submodule.coe_sum] at hsum
        simp only [Submodule.coe_smul] at hsum
        exact hsum.symm
      rw [hx', map_sum]
      refine Submodule.sum_mem _ fun a _ => ?_
      rw [algebraMapIdentity_592 (k := k)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  refine ⟨e, he, ?_⟩
  rw [← he.submoduleIdentity_102, hspanImpl, hspImpl.mapDomainIdentity_5 h.hcommCells hD]

theorem MapDomainCondition.submoduleEqMapDomain (hspImpl : R.MapDomainCondition sp) (h : R.AlgebraMapGenusIdentityGenusSpanEq K)
    (hD : 2 * (genusImpl k L : ℤ) - 1 ≤ D.degree) {E : Submodule F K}
    (hE : Submodule.span k (algebraMap K L '' (E : Set K)) = pImpl D) {ι : Type} [Fintype ι] {u : ι → K}
    (hu : ∀ i, u i ∈ E) (hW : ∀ i, algebraMap K L (u i) ∈ R.W)
    (hgen : ∀ f ∈ E, algebraMap K L f ∈ R.W →
      ∃ c : ι → F, (∀ i, algebraMap F L (c i) ∈ R.W) ∧ f = ∑ i, c i • u i) :
    Submodule.span cardFactorial (Set.range fun i => R.existsPresheafStalk (algebraMap K L (u i))) = pImpl (D.mapDomain sp) := by
  obtain ⟨e, he, hspanImpl⟩ := hspImpl.algebraMapEqMapDomain h hD hE
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact hspImpl D _ (hE ▸ Submodule.subset_span ⟨u i, hu i, rfl⟩)
  rw [← hspanImpl, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  obtain ⟨c, hc, hce⟩ := hgen (e a) (e a).2 (he.mem a)
  have hm : ∀ i ∈ Finset.univ, algebraMap K L (c i • u i) ∈ R.W ∧
      R.existsPresheafStalk (algebraMap K L (c i • u i)) =
        R.cardFactorial_5 (algebraMap F k (c i)) • R.existsPresheafStalk (algebraMap K L (u i)) := by
    intro i _
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    exact algebraMapIdentity_244 (iffValuationLeOneIff.mp (hc i)) (hW i)
  simp only [SetLike.mem_coe]
  rw [hce, map_sum, sumIdentity_50 fun i hi => (hm i hi).1]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [(hm i hi).2]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end NumberFieldFinrankCondition

end Arithmetic.CurveReduction
