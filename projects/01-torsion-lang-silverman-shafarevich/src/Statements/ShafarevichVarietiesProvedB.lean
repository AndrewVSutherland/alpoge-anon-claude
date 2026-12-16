import Statements.ShafarevichVarieties
import P.ShafarevichVarieties.EffectiveVarietyCounts.Varieties

namespace ShafarevichVarietiesProofB

theorem definitions_agree :
    @ShafarevichVarieties.SmoothHypersurfaces.subst = @_root_.SmoothHypersurfaces.subst ∧
    @ShafarevichVarieties.SmoothHypersurfaces.EffectiveCase.cond = @_root_.SmoothHypersurfaces.EffectiveCase.cond ∧
    @ShafarevichVarieties.BirationalTypes.Regular = @_root_.GT.Regular ∧
    @ShafarevichVarieties.BirationalTypes.GeneralType = @_root_.GT.GeneralType ∧
    @ShafarevichVarieties.ProjectiveVarieties.IsSaturated = @_root_.ProjectiveVarieties.IsSaturated ∧
    @ShafarevichVarieties.ProjectiveVarieties.tangent = @_root_.ProjectiveVarieties.tangent ∧
    @ShafarevichVarieties.ProjectiveVarieties.move = @_root_.ProjectiveVarieties.move ∧
    @ShafarevichVarieties.ProjectiveVarieties.BirationalCase.IsFunctionField = @_root_.ProjectiveVarieties.BirationalCase.IsFunctionField ∧
    @ShafarevichVarieties.ProjectiveVarieties.BirationalCase.Birational = @_root_.ProjectiveVarieties.BirationalCase.Birational ∧
    @ShafarevichVarieties.ProjectiveVarieties.FieldCase.Smooth = @_root_.ProjectiveVarieties.FieldCase.Smooth ∧
    @ShafarevichVarieties.ProjectiveVarieties.FieldCase.GoodOutside = @_root_.ProjectiveVarieties.FieldCase.GoodOutside ∧
    @ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.Local = @_root_.ProjectiveVarieties.GeneralTypeCase.Local ∧
    @ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.SameModel = @_root_.ProjectiveVarieties.GeneralTypeCase.SameModel ∧
    @ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.Generate = @_root_.ProjectiveVarieties.GeneralTypeCase.Generate ∧
    @ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.Isomorphic = @_root_.ProjectiveVarieties.GeneralTypeCase.Isomorphic :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem shafarevichVarietiesIffRoot {N : ℕ} {A : Type} [CommRing A] (n : ℕ) (I : Ideal (MvPolynomial (Fin N) A)) :
    ShafarevichVarieties.ProjectiveVarieties.SmoothCase.IsSmooth n I ↔ _root_.ProjectiveVarieties.SmoothCase.IsSmooth n I :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem shafarevichVarietiesIffRoot_6 {N : ℕ} {K : Type} [Field K] (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) :
    ShafarevichVarieties.ProjectiveVarieties.FieldCase.IsGeneral n d I ↔ _root_.ProjectiveVarieties.FieldCase.IsGeneral n d I :=
  and_congr (shafarevichVarietiesIffRoot n I) Iff.rfl

theorem shafarevichVarietiesIffRoot_3 {N : ℕ} {K : Type} [Field K] (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) :
    ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.IsCanonicallyPolarised n d I ↔ _root_.ProjectiveVarieties.GeneralTypeCase.IsCanonicallyPolarised n d I :=
  and_congr (shafarevichVarietiesIffRoot n I) Iff.rfl

theorem shafarevichVarietiesIffRoot_5 {N : ℕ} {K : Type} [Field K] (d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) :
    ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.IsMinimalSurface d I ↔ _root_.ProjectiveVarieties.GeneralTypeCase.IsMinimalSurface d I :=
  and_congr (shafarevichVarietiesIffRoot_6 2 d I) Iff.rfl

theorem shafarevichVarietiesIffRoot_4 {N : ℕ} {K : Type} [Field K] (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) :
    ShafarevichVarieties.ProjectiveVarieties.GeneralTypeCase.IsRigid n d I ↔ _root_.ProjectiveVarieties.GeneralTypeCase.IsRigid n d I :=
  or_congr (shafarevichVarietiesIffRoot_3 n d I) (and_congr Iff.rfl (shafarevichVarietiesIffRoot_5 d I))

theorem shafarevichVarietiesIffRoot_2 : ShafarevichVarieties.ProjectiveVarieties.GeneralCase.General ↔ _root_.ProjectiveVarieties.GeneralCase.General := by
  constructor
  · rintro ⟨G, hG, h⟩
    refine ⟨G, hG, fun N n d K _ _ S κ hκ => ?_⟩
    obtain ⟨h1, ⟨T, hT, h2⟩, T', hT', h3⟩ := h N n d K S κ hκ
    exact ⟨fun I hI => h1 I ((shafarevichVarietiesIffRoot_6 n d I).2 hI), ⟨T, hT, fun I hI => h2 I ((shafarevichVarietiesIffRoot_6 n d I).2 hI)⟩,
      T', hT', fun I hI => h3 I ((shafarevichVarietiesIffRoot_4 n d I).2 hI)⟩
  · rintro ⟨G, hG, h⟩
    refine ⟨G, hG, fun N n d K _ _ S κ hκ => ?_⟩
    obtain ⟨h1, ⟨T, hT, h2⟩, T', hT', h3⟩ := h N n d K S κ hκ
    exact ⟨fun I hI => h1 I ((shafarevichVarietiesIffRoot_6 n d I).1 hI), ⟨T, hT, fun I hI => h2 I ((shafarevichVarietiesIffRoot_6 n d I).1 hI)⟩,
      T', hT', fun I hI => h3 I ((shafarevichVarietiesIffRoot_4 n d I).1 hI)⟩

theorem iff : ShafarevichVarieties.Varieties ↔ (type_of% @BaseTheory.varieties) :=
  shafarevichVarietiesIffRoot_2

theorem theoremProved : ShafarevichVarieties.Varieties :=
  iff.2 BaseTheory.varieties

end ShafarevichVarietiesProofB
