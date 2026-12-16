import P.TranscendenceValuations.TranscendenceBasisExistence.MvPowerSeriesPowersHom

set_option autoImplicit false
namespace UniformBounds.CertFiniteEmptyTheory
theorem aevalIdentity_6 : UniformBounds.AlgebrCondition :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ h => ⟨ext h, fun _ h => sumIffAeval h⟩, fun _ _ _ _ _ _ _ _ _ _ _ _ g _ _ _ _ _ h _ _ u c => evalEqSum g h u c⟩
end UniformBounds.CertFiniteEmptyTheory
