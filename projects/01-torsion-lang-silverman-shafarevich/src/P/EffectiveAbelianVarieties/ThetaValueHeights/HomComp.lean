import P.EffectiveAbelianVarieties.ThetaValueHeights.ActionCover

namespace ExplicitAbelianVarieties.SubgroupRingAutMatrixActionData

open ThetaCharacteristics.K ChartsAndUniformization Matrix

variable {g k g' k' g'' k'' : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : SubgroupRingAutMatrixActionData g k Γ} {Y : SubgroupRingAutMatrixActionData g' k' Γ}
  {W : SubgroupRingAutMatrixActionData g'' k'' Γ}

theorem latticeIff {x : V (Fin g)} : x ∈ X.addSubgroupInProof_3 ↔ ∃ a ∈ X.lattice, existsEncArr a = x := Iff.rfl

theorem Hom.realMemAddSubgroup (φ : Hom Y X) {x : V (Fin g')} (h : x ∈ Y.addSubgroupInProof_3) : φ.real x ∈ X.addSubgroupInProof_3 := by
  obtain ⟨a, ha, rfl⟩ := latticeIff.1 h
  exact ⟨_, φ.lattice a ha, (φ.hRealIdentity a).symm⟩

def Hom.comp (χ : Hom X W) (φ : Hom Y X) : Hom Y W where
  mvPolynomialDistinct := χ.mvPolynomialDistinct ∘ₗ φ.mvPolynomialDistinct
  real := χ.real ∘ₗ φ.real
  hRealIdentity a := by simp [φ.hRealIdentity, χ.hRealIdentity]
  linear := by
    obtain ⟨M, hM⟩ := χ.linear
    obtain ⟨N, hN⟩ := φ.linear
    exact ⟨M * N, fun a => by rw [LinearMap.comp_apply, hM, hN, mulVec_mulVec]⟩
  lattice a h := χ.lattice _ (φ.lattice a h)
  action σ a a' h := χ.action σ _ _ (φ.action σ a a' h)

theorem Hom.IsometrySymRealActionData.comp {χ : Hom X W} {φ : Hom Y X} (h : χ.IsometrySymRealActionData) (h' : φ.IsometrySymRealActionData) :
    (χ.comp φ).IsometrySymRealActionData :=
  ⟨fun a b => (h.isometry _ _).trans (h'.isometry a b), fun a o => h'.reflects a (h.reflects _ o)⟩

variable (X) in
def Hom.idImpl : Hom X X := ⟨.id, .id, fun _ => rfl, ⟨1, fun _ => (one_mulVec _).symm⟩, fun _ h => h, fun _ _ _ h => h⟩

theorem Hom.reflectsInProof : (Hom.idImpl X).IsometrySymRealActionData := ⟨fun _ _ => rfl, fun _ h => h⟩

end ExplicitAbelianVarieties.SubgroupRingAutMatrixActionData
