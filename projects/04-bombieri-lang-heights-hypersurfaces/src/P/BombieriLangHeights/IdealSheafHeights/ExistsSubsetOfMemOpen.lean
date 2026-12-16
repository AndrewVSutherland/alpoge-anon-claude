module
public import P.BombieriLangHeights.IdealSheafHeights.ArithmeticCondition
public import P.VarietiesOverNumberFields.RegularFunctions.LocalRing

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.IdealSheafHeights
open AlgebraicGeometry Arithmetic.V.SchemeSetting Variety

namespace IsCMConditionCardConditionCondition
variable {k : Type} [Field k] {V : Variety k}

def existsSubsetOfMemOpen : V.LocalHeight := fun _ _ _ => 0

theorem fromSpecEqZ (x : V.X) : ∃ U : V.X.affineOpens, x ∈ U.1 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    V.X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, hxU⟩

theorem idealSheafDataIffRegAt (x : V.X) (f : V.K) : f ∈ affineOpensIdeal (⊤ : V.X.IdealSheafData) x ↔ RegAt x f := by
  constructor
  · rintro ⟨U, hx, a, -, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨U, hxU, a, rfl⟩ := V.X.presheaf.exists_germ_eq s
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ := V.X.isBasis_affineOpens.exists_subset_of_mem_open hxU U.isOpen
    refine ⟨⟨W, hW⟩, hxW, V.X.presheaf.map (CategoryTheory.homOfLE (show W ≤ U from hWU)).op a, by simp, ?_⟩
    rw [TopCat.Presheaf.germ_res_apply]

theorem idealSheafDataGt (U : V.X.affineOpens) :
    RegAtCondition_2 (⊤ : V.X.IdealSheafData) U fun _ : Fin 1 => (1 : V.K) := by
  intro x _ f
  rw [idealSheafDataIffRegAt]
  constructor
  · exact fun hf => ⟨fun _ => f, fun _ => hf, by simp⟩
  · rintro ⟨c, hc, rfl⟩
    simpa using hc 0

theorem idealSheafData_5 (hPL : NumberFieldPlaceCondition) (hCE : AffineOpensCondition) :
    AffineOpensEqnConditionCondition (⊤ : V.X.IdealSheafData) (existsSubsetOfMemOpen (V := V)) := by
  intro x
  obtain ⟨U, hxU⟩ := fromSpecEqZ x
  obtain ⟨s, t, ht⟩ := hCE k V U ⟨x, hxU⟩
  refine ⟨U, 1, fun _ => 1, s, t, hxU, idealSheafDataGt U, ht, fun N => ⟨N, fun F _ _ _ P w _ _ _ => ?_⟩⟩
  have hvImpl : P.value 1 = 1 := by
    rw [← map_one (algebraMap (V.X.presheaf.stalk P.pt) V.K), P.valueEqEval, map_one]
  have hn : w.norm 1 = 1 := by
    have hm := ((hPL F).1 w 1 1).1
    have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero (((hPL F).1 w 1 1).2.2.2.1.1 h)
    rw [mul_one] at hm
    exact (mul_left_cancel₀ h0 (by rw [mul_one, ← hm])).symm
  simp only [existsSubsetOfMemOpen, Pi.zero_apply, hvImpl, hn, ciSup_const, Real.log_one, add_zero, abs_zero]
  exact Real.log_nonneg ((hPL F).2.1 w N N).1

end IsCMConditionCardConditionCondition

open IsCMConditionCardConditionCondition in
theorem hmainSubmoduleSubfield : IsCMConditionCardConditionCondition := by
  intro hPL hCE frInProof_3 k _ _ V K A p Y c hK hA hY r ε hε
  obtain ⟨Z, hZImpl, hmainImpl⟩ := frInProof_3 k V K A p Y (fun _ => ⊤) c hK hA hY r ε hε
  refine ⟨Z, hZImpl, fun hXIdentity_3 submoduleSubfield_3 naturalInProof_2 hValueNonneg_38 hlAImpl hLLeY => ?_⟩
  obtain ⟨C, hC⟩ := hmainImpl hXIdentity_3 submoduleSubfield_3 naturalInProof_2 (fun _ => existsSubsetOfMemOpen) hValueNonneg_38 hlAImpl hLLeY fun _ => idealSheafData_5 hPL hCE
  refine ⟨C, fun F _ _ _ hr P hP T j => ?_⟩
  simpa [existsSubsetOfMemOpen] using hC F hr P hP T j

end Arithmetic.CompleteVarieties.IdealSheafHeights
