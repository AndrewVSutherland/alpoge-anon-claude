import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.FinrankBound

namespace AlgebraicNumberSetting.MkLeftMkHomTheory

open CategoryTheory AlgebraicGeometry MonObj
variable {F Ω : Type} [Field F] [Field Ω] {A B : OverSpecGrpGaloisData F} {i : F →+* Ω}

noncomputable def overSpec (ψ : submoduleMatrix_2 (Set.range i)) :
    Over.mk (Spec.map (CommRingCat.ofHom i)) ⟶ Over.mk (Spec.map (CommRingCat.ofHom i)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (ψ.1 : Ω →+* Ω))) (by
    simp only [Over.mk_left, Over.mk_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun z => ψ.2 _ ⟨z, rfl⟩)

noncomputable def arithmeticActionImpl (A : OverSpecGrpGaloisData F) (ψ : submoduleMatrix_2 (Set.range i)) : A.MvPolynomialAevalCondition i →* A.MvPolynomialAevalCondition i where
  toFun P := overSpec ψ ≫ P
  map_one' := MonObj.comp_one _
  map_mul' := MonObj.comp_mul _

theorem transcendentalIff (ψ : submoduleMatrix_2 (Set.range i)) {P Q : A.MvPolynomialAevalCondition i} : MatrixAlgCondition ψ.1 P Q ↔ arithmeticActionImpl A ψ P = Q :=
  ⟨fun h => Over.OverMorphism.ext h, fun h => by subst h; rfl⟩

variable (l : ℕ) [hl : Fact l.Prime] {d : ℕ}
end AlgebraicNumberSetting.MkLeftMkHomTheory
