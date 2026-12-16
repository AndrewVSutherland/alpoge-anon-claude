import P.EffectiveFaltingsCosets.GroupSchemeLogForms.RangeIffAeval
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.YSubsetZ

namespace AbelianSetting

theorem abelianSetting : SpaceIsOpenCondition_5 := fun _ _ _ c =>
  ⟨fun q m hq => SpaceIsOpenCondition_5.rangeIffAeval_2 c q m hq, fun _ _ hY hZImpl h => SpaceIsOpenCondition_5.ySubsetZ hY hZImpl h⟩

end AbelianSetting
