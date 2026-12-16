import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AlgebraicNumbers3

namespace AlgebraicNumberSetting.PadicAlgClNormedFieldTheory

open NumberField Module IntermediateField

noncomputable def ringAutAlgebraicNumbers (k : snocLast) : DualCondition k →* (AlgebraicNumbers ≃ₐ[ℚ] AlgebraicNumbers) where
  toFun g := { g.1 with commutes' := fun q => by simp }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem injectiveInProof_140 (k : snocLast) : Function.Injective (ringAutAlgebraicNumbers k) := fun _ _ h =>
  Subtype.ext (RingEquiv.ext fun z => DFunLike.congr_fun h z)

theorem rangeEqFixingSubgroup (k : snocLast) : (ringAutAlgebraicNumbers k).range = k.fixingSubgroup := by
  ext f
  rw [IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun ⟨g, hg⟩ x hx => hg ▸ g.2 x hx, fun h => ⟨⟨f.toRingEquiv, h⟩, rfl⟩⟩

theorem fixedFieldIdentity_2 {k : snocLast} [NumberField k] {N : Subgroup (DualCondition k)} (hN : AlgebraicNumbersCondition_5 N) :
    (fixedField (N.map (ringAutAlgebraicNumbers k))).fixingSubgroup = N.map (ringAutAlgebraicNumbers k) := by
  have : IsAlgClosure ℚ AlgebraicNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgebraicNumbers := IsAlgClosure.isGalois ℚ AlgebraicNumbers
  obtain ⟨S, hS⟩ := hN
  have : FiniteDimensional ℚ (adjoin ℚ (S : Set AlgebraicNumbers)) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have h1 : (k ⊔ adjoin ℚ (S : Set AlgebraicNumbers)).fixingSubgroup ≤ N.map (ringAutAlgebraicNumbers k) := by
    intro f hf
    rw [IntermediateField.mem_fixingSubgroup_iff] at hf
    exact ⟨⟨f.toRingEquiv, fun x hx => hf x (le_sup_left (a := k) hx)⟩,
      hS _ fun z hz => hf z (le_sup_right (a := k) (subset_adjoin ℚ _ hz)), rfl⟩
  exact InfiniteGalois.fixingSubgroup_fixedField ⟨N.map (ringAutAlgebraicNumbers k), Subgroup.isClosed_of_isOpen _
    (Subgroup.isOpen_mono h1 (IntermediateField.fixingSubgroup_isOpen _))⟩

end AlgebraicNumberSetting.PadicAlgClNormedFieldTheory
