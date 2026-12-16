import P.CanonicalClassInequality.LatticeChernInequality.StatementEqProofType
import P.CanonicalClassInequality.LatticeChernInequality.FixedDegree

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace sumNonnegFinsupp

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]

theorem valuationEqIdeal (hl : ProjectiveVarietiesCondition_8) : Nonempty (PlaceImpl Ω F) := by
  obtain ⟨x, hx, -⟩ := (inferInstance : IrreducibleSubmoduleCondition Ω F).heightOneSpectrumEqAsIdeal
  have hm : AlgebraMapCondition_6 Ω [x] := by
    intro u hu c e
    simp only [List.mem_singleton] at hu
    subst hu
    exact hx (e ▸ isAlgebraic_algebraMap c)
  have hd := ((hl Ω F).2.2 x hm).2
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : natDegreeBound Ω ({1, x} : Finset F) = 0 := Finsupp.ext fun P => (IsEmpty.false P).elim
  rw [h0] at hd
  simp [EqnLocallyOpensToBaseData.asIdealEqP] at hd

theorem submoduleIdentity_266 (hb : Base) (hl : ProjectiveVarietiesCondition_8) (E : EqnLocallyOpensToBaseData Ω F)
    (hE : 2 * (genusImpl Ω F : ℤ) ≤ E.asIdealEqP) :
    ∃ S₀ : Finset F, rootsInProof S₀ ∧ Submodule.span Ω (S₀ : Set F) = pImpl Ω E ∧
      natDegreeBound Ω S₀ = E := by
  have := hb.1.ratFunc_5 Ω F E
  have hiff := hb.1.placeCondition Ω F
  obtain ⟨P₀⟩ := valuationEqIdeal (Ω := Ω) (F := F) hl
  set b := Module.finBasis Ω (pImpl Ω E)
  set S₀ : Finset F := Finset.univ.image fun i => ((b i : pImpl Ω E) : F) with hCardIdentity_4
  have hmem : ∀ s ∈ S₀, s ∈ pImpl Ω E := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
    exact (b i).2
  have hspanImpl : Submodule.span Ω (S₀ : Set F) = pImpl Ω E := by
    apply le_antisymm (Submodule.span_le.2 hmem)
    intro f hf
    have h1 : (⟨f, hf⟩ : pImpl Ω E) ∈ Submodule.span Ω (Set.range b) := by
      rw [b.span_eq]; trivial
    have h2 := Submodule.mem_map_of_mem (f := (pImpl Ω E).subtype) h1
    rw [← Submodule.span_image] at h2
    refine Submodule.span_mono ?_ h2
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hrank := (hb.1.ratFunc_14 Ω F E P₀ hE)
  have hnz : rootsInProof S₀ := by
    have hpos : 0 < Module.finrank Ω (pImpl Ω E) := by omega
    let i : Fin (Module.finrank Ω (pImpl Ω E)) := ⟨0, hpos⟩
    refine ⟨(b i : F), Finset.mem_image_of_mem _ (Finset.mem_univ i), fun h => b.ne_zero i ?_⟩
    exact Subtype.ext h
  refine ⟨S₀, hnz, hspanImpl, ?_⟩
  obtain ⟨hlength, -, hlowImpl⟩ := (hl Ω F).1 S₀ hnz
  ext P
  apply le_antisymm
  · obtain ⟨s, hs, hs0, hordImpl⟩ := (hlowImpl P).2
    rcases (hiff E s).1 (hmem s hs) P with h | h
    · exact absurd h hs0
    · omega
  · by_contra hlt
    rw [not_le] at hlt
    have hsub : ∀ s ∈ S₀, s ∈ pImpl Ω (E - Finsupp.single P 1) := by
      intro s hs
      refine (hiff _ s).2 fun P' => ?_
      rcases eq_or_ne P' P with rfl | hNeInProof
      · rcases (hiff _ s).1 (hlength s hs) P' with h | h
        · exact Or.inl h
        · right
          simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same]
          omega
      · rcases (hiff E s).1 (hmem s hs) P' with h | h
        · exact Or.inl h
        · right
          simpa [Finsupp.single_apply, hNeInProof.symm] using h
    have := hb.1.ratFunc_5 Ω F (E - Finsupp.single P 1)
    have hle : pImpl Ω E ≤ pImpl Ω (E - Finsupp.single P 1) := hspanImpl ▸ Submodule.span_le.2 hsub
    have h1 := Submodule.finrank_mono hle
    have h2 := hb.1.ratFunc_14 Ω F E P hE
    omega

end sumNonnegFinsupp

theorem sumNonnegFinsupp : BaseTopCondition_3 := by
  intro hb hl Ω F _ _ _ _ J _ S hS
  obtain ⟨P⟩ := sumNonnegFinsupp.valuationEqIdeal (Ω := Ω) (F := F) hl
  have hsum : 0 ≤ ∑ j, (natDegreeBound Ω (S j)).asIdealEqP := Finset.sum_nonneg fun j _ => (hS j).2.le
  have hE : EqnLocallyOpensToBaseData.asIdealEqP (Finsupp.single P (2 * (genusImpl Ω F : ℤ) + ∑ j, (natDegreeBound Ω (S j)).asIdealEqP) :
      EqnLocallyOpensToBaseData Ω F) = 2 * (genusImpl Ω F : ℤ) + ∑ j, (natDegreeBound Ω (S j)).asIdealEqP := finsuppEqMul _ _
  obtain ⟨S₀, hnz, hspanImpl, hRangeNotMem⟩ := sumNonnegFinsupp.submoduleIdentity_266 hb hl _ (by rw [hE]; omega)
  refine ⟨S₀, fun j => ⟨hnz, (hS j).1, by rw [hRangeNotMem, hspanImpl], (hS j).2, ?_⟩⟩
  rw [hRangeNotMem, hE]
  have := Finset.single_le_sum (f := fun j => (natDegreeBound Ω (S j)).asIdealEqP)
    (fun j _ => (hS j).2.le) (Finset.mem_univ j)
  omega

end Arithmetic.Parshin.LatticeChernInequality
