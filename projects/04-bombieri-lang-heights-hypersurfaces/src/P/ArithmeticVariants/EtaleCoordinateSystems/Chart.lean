module
public import P.ArithmeticVariants.EtaleCoordinateSystems.Subst

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field

namespace EtaleCoordinatesCondition_7

abbrev algebraMapIdentity : IntermediateField ℚ ℚ := IntermediateField.adjoin ℚ (Set.range fun e : Empty => e.elim)

theorem algebraMapMemAdjoin (s : Set ℚ) (x : ℚ) : x ∈ IntermediateField.adjoin ℚ s := by
  simpa using (IntermediateField.adjoin ℚ s).algebraMap_mem x

theorem isTranscendenceBasisInProof_31 : IsTranscendenceBasis algebraMapIdentity (Fin.elim0 : Fin 0 → ℚ) := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨algebraicIndependent_empty_type, ⟨fun x => ?_⟩⟩
  have h := Subalgebra.algebraMap_mem (Algebra.adjoin algebraMapIdentity (Set.range (Fin.elim0 : Fin 0 → ℚ)))
    (⟨x, algebraMapMemAdjoin _ x⟩ : algebraMapIdentity)
  exact isAlgebraic_algebraMap (⟨x, h⟩ : Algebra.adjoin algebraMapIdentity (Set.range (Fin.elim0 : Fin 0 → ℚ)))

theorem intermediateFieldInProof_123 : (⊤ : IntermediateField algebraMapIdentity ℚ).FG := by
  refine ⟨∅, ?_⟩
  rw [Finset.coe_empty, IntermediateField.adjoin_empty, eq_comm, eq_bot_iff]
  intro x _
  exact (⊥ : IntermediateField algebraMapIdentity ℚ).algebraMap_mem ⟨x, algebraMapMemAdjoin _ x⟩

abbrev intermediateFieldAdjoin_5 : FieldCharZeroCharZeroContractionData where
  K := ℚ
  κ := algebraMapIdentity
  contractionInProof := ⟨∅, by
    show _ = IntermediateField.adjoin ℚ _
    rw [Finset.coe_empty, Set.range_eq_empty, IntermediateField.adjoin_empty]⟩
  fg := intermediateFieldInProof_123
  s := 0
  T := Fin.elim0
  basis := isTranscendenceBasisInProof_31
  D := Fin.elim0
  vertical := fun i => i.elim0
  dual := fun i => i.elim0

abbrev chartImpl : EtaleCoordinates where
  toFieldCharZeroCharZeroContractionData := intermediateFieldAdjoin_5
  γ := Empty
  ι := Empty
  c := fun e => e.elim
  w := fun e => e.elim
  m := 0
  j := Fin.elim0
  z := ⟨⊤, (⊤ : Subring ℚ).subtype⟩
  isLocal := fun f _ _ => Subring.mem_top f⁻¹
  mem := ⟨fun e => e.elim, fun e => e.elim, fun i => i.elim0⟩

theorem rEqZero_5 {σ R : Type} [CommRing R] [Algebra R ℚ] [IsEmpty σ] (H : MvPolynomial σ R)
    (t : σ → ℚ) (hR : Function.Injective (algebraMap R ℚ)) (h : aeval t H = 0) : H = 0 := by
  rw [MvPolynomial.eq_C_of_isEmpty H] at h ⊢
  rw [aeval_C] at h
  rw [hR (h.trans (map_zero _).symm), map_zero]

theorem size (g : ℕ) : chartImpl.CardNatAbsCondition g where
  indep := algebraicIndependent_empty_type
  base := rfl
  top := by
    rw [eq_top_iff]
    intro x _
    exact algebraMapMemAdjoin _ x
  card_le := by simp
  size := ⟨fun e => e.elim, fun e => e.elim, fun i => i.elim0⟩

theorem notChart (e : ℕ) (r : ℝ) : ¬ chartImpl.SystemLeadCondition_3 e r := by
  rintro (⟨H, hH, -, h⟩ | ⟨H, hH, -, -, h⟩)
  · exact hH (rEqZero_5 (σ := Fin 0 ⊕ Fin 0) H _ (algebraMap ℤ ℚ).injective_int h)
  · exact hH (rEqZero_5 (σ := Fin 0) H _ (algebraMap ℚ ℚ).injective h)

end EtaleCoordinatesCondition_7

open EtaleCoordinatesCondition_7 in
theorem chartSize : EtaleCoordinatesCondition_7 :=
  ⟨chartImpl, fun _ g _ hJImpl => ⟨size g, ⟨fun e => e.elim, fun i => i.elim0⟩, g, le_rfl, ⟨hJImpl, fun e => e.elim⟩,
    notChart _ _⟩⟩

end Arithmetic.V.EffectiveLogDerivatives.TopologicalSpaceENNRealCondition
