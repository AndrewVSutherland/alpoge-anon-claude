module
public import P.SmallPlaneModels.DifferentialsAndResidues.AddEqLinearMap

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V IntermediateField
open scoped WithZero

namespace FunctionFieldDifferentials

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

private theorem canonicalHeightsIdentity_15 {W D : Dv k F} (hW : BaseBaseIsAlgebraicYData W) (P : valuationSubringInProof k F)
    (hD : (W - D + mvPolynomialEqAeval P).degree < 0) : canonicalHeights_2 (D - mvPolynomialEqAeval P) + 1 = canonicalHeights_2 D := by
  have hptImpl : (mvPolynomialEqAeval P).degree = 1 := by simp
  have e1 : canonicalHeights_2 (W - D) = 0 := by
    rw [canonicalHeights_2, botIdentity_4 ?_, finrank_bot]
    rw [map_add, hptImpl] at hD
    omega
  have e2 : canonicalHeights_2 (W - (D - mvPolynomialEqAeval P)) = 0 := by
    rw [canonicalHeights_2, botIdentity_4 ?_, finrank_bot]
    rwa [sub_sub_eq_add_sub, add_sub_right_comm]
  have h1 := hW D
  have h2 := hW (D - mvPolynomialEqAeval P)
  rw [e1] at h1
  rw [e2, map_sub, hptImpl] at h2
  omega

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
private theorem valuationIdentityIdentity_75 {D : Dv k F} {P : valuationSubringInProof k F} {f : F} (hf : f ∈ pImpl D)
    (hP : f ∉ pImpl (D - mvPolynomialEqAeval P)) : P.valuationIdentity f = -D P := by
  have pairIdentity : f ≠ 0 := by
    rintro rfl
    exact hP (zero_mem _)
  rw [valuationIdentityIff_3 pairIdentity] at hf
  by_contra hNeInProof
  refine hP ((valuationIdentityIff_3 pairIdentity).2 fun Q => ?_)
  by_cases hQ : Q = P
  · subst hQ
    have := hf Q
    simp
    omega
  · simpa [Finsupp.single_apply, Ne.symm hQ] using hf Q

private theorem pMemSupport {D : Dv k F} {P : valuationSubringInProof k F} {f : F} (pairIdentity : f ≠ 0)
    (h : f ∈ pImpl (D - mvPolynomialEqAeval P)) : P ∈ (natDegreeBound k f + D).support := by
  rw [Finsupp.mem_support_iff, Finsupp.add_apply, valuationIdentityIdentity_3]
  have := (valuationIdentityIff_3 pairIdentity).1 h P
  simp at this
  omega

theorem valuationSubringDistinct_4 {x : F} (hx : CoeffSubfieldCondition k x) {n : ℕ} (hn : 2 ≤ n)
    (hg : 2 ≤ genusImpl k F) :
    ∃ s ∈ submoduleInProof_62 k x n, ∃ s' ∈ submoduleInProof_62 k x n, s ≠ 0 ∧ s' ≠ 0 ∧
      ∀ P : valuationSubringInProof k F, P.valuationIdentity s = -((n : ℤ) • supportValuationSubring k x) P ∨ P.valuationIdentity s' = -((n : ℤ) • supportValuationSubring k x) P := by
  have hW := canonInProof_2 hx
  obtain ⟨hdegImpl, -⟩ := hW.asIdealEqP
  set W := supportValuationSubring k x
  set D : Dv k F := (n : ℤ) • W with hD
  have hneg (P : valuationSubringInProof k F) : (W - D + mvPolynomialEqAeval P).degree < 0 := by
    have e : (W - D + mvPolynomialEqAeval P).degree = (1 - (n : ℤ)) * W.degree + 1 := by
      simp [D, map_sub]
      ring
    rw [e, hdegImpl]
    have h1 : (2 : ℤ) ≤ n := by exact_mod_cast hn
    have h2 : (2 : ℤ) ≤ genusImpl k F := by exact_mod_cast hg
    nlinarith
  have hprop (P : valuationSubringInProof k F) : ¬ pImpl D ≤ pImpl (D - mvPolynomialEqAeval P) := fun h => by
    have a := Submodule.finrank_mono h
    have b := canonicalHeightsIdentity_15 hW P (hneg P)
    unfold canonicalHeights_2 at b
    omega
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (valuationSubringInProof k F))
  have hbot : pImpl D ≠ ⊥ := fun h => hprop P₀ (h ▸ bot_le)
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  let p : Option (natDegreeBound k s + D).support → Submodule k (pImpl D) := fun i =>
    i.elim ⊥ fun P => (pImpl (D - mvPolynomialEqAeval P.1)).comap (pImpl D).subtype
  have hcov : ⋃ i, (p i : Set (pImpl D)) ≠ Set.univ := fun h => by
    obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ h
    rcases i with _ | P
    · have : (⟨s, hs⟩ : pImpl D) ∈ (⊥ : Submodule k (pImpl D)) := by
        simp only [p, Option.elim] at hi
        rw [hi]
        trivial
      exact hs0 (by simpa using this)
    · exact hprop P.1 (Submodule.comap_subtype_eq_top.1 hi)
  obtain ⟨v, hvImpl⟩ := (Set.ne_univ_iff_exists_notMem _).1 hcov
  simp only [Set.mem_iUnion, not_exists, SetLike.mem_coe] at hvImpl
  have hv0Impl : (v : F) ≠ 0 := fun h => hvImpl none (by simp [p, Subtype.ext_iff, h])
  refine ⟨s, hs, v, v.2, hs0, hv0Impl, fun P => ?_⟩
  by_cases h : s ∈ pImpl (D - mvPolynomialEqAeval P)
  · right
    refine valuationIdentityIdentity_75 v.2 fun hv' => hvImpl (some ⟨P, pMemSupport hs0 h⟩) ?_
    simpa [p] using hv'
  · exact Or.inl (valuationIdentityIdentity_75 hs h)

theorem submoduleEqAdd_5 {x : F} (hx : CoeffSubfieldCondition k x) {n m : ℕ} (hn : 2 ≤ n) (hm : n + 2 ≤ m)
    (hg : 2 ≤ genusImpl k F) :
    Submodule.span k (Set.image2 (· * ·) (submoduleInProof_62 k x n : Set F) (submoduleInProof_62 k x m)) = submoduleInProof_62 k x (n + m) := by
  obtain ⟨s, hs, s', hs', hs0, hs0Impl, transcendentalAlgebraMap_9⟩ := valuationSubringDistinct_4 hx hn hg
  have hW := canonInProof_2 hx
  obtain ⟨hdegImpl, -⟩ := hW.asIdealEqP
  set W := supportValuationSubring k x
  have hsum : (m : ℤ) • W + (n : ℤ) • W = ((n + m : ℕ) : ℤ) • W := by
    push_cast
    rw [← add_smul, add_comm (m : ℤ)]
  have hvan : canonicalHeights_2 (W - (m : ℤ) • W + (n : ℤ) • W) = 0 := by
    rw [canonicalHeights_2, botIdentity_4 ?_, finrank_bot]
    have e : (W - (m : ℤ) • W + (n : ℤ) • W).degree = (1 - (m : ℤ) + n) * W.degree := by
      simp [map_sub]
      ring
    rw [e, hdegImpl]
    have h1 : (n : ℤ) + 2 ≤ m := by exact_mod_cast hm
    have h2 : (2 : ℤ) ≤ genusImpl k F := by exact_mod_cast hg
    nlinarith
  have key := addEqLinearMap (D := (m : ℤ) • W) (D' := (n : ℤ) • W) hW hs hs' hs0 hs0Impl transcendentalAlgebraMap_9 hvan
  rw [hsum] at key
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have := mulMemAdd_2 ha hb
    rwa [add_comm, hsum] at this
  · change pImpl _ ≤ _
    rw [key]
    refine sup_le ?_ ?_
    · rintro _ ⟨b, hb, rfl⟩
      exact Submodule.subset_span ⟨s, hs, b, hb, rfl⟩
    · rintro _ ⟨b, hb, rfl⟩
      exact Submodule.subset_span ⟨s', hs', b, hb, rfl⟩

end FunctionFieldDifferentials
