import P.GaussianGeometryEstimates.LevelPackages.SubmoduleEqAevalDistinct
import P.GaussianGeometryEstimates.LevelPackages.ExistsDepFinrankBound
import P.GaussianGeometryEstimates.LevelPackages.IdealBoundLevel
import P.GaussianGeometryEstimates.LevelPackages.EvalGt
import P.GaussianGeometryEstimates.LevelPackages.DistConditionInr
import P.GaussianGeometryEstimates.LevelPackages.ForAllDataMemFlatMap

namespace ExplicitBounds.PrimeLevels

theorem zModIdentity_88 {N q k e : ℕ} {y y' : ℤ} (he : e ≤ k)
    (h : (q : ℤ) ^ e * y' ≡ y [ZMOD (N : ℤ)]) :
    (q : ZMod N) ^ k * ((y' : ℤ) : ZMod N) = ((y * (q : ℤ) ^ (k - e) : ℤ) : ZMod N) := by
  have h₂ := (ZMod.intCast_eq_intCast_iff _ _ N).2 h
  push_cast at h₂ ⊢
  rw [← Nat.sub_add_cancel he, pow_add, mul_assoc, h₂, Nat.add_sub_cancel, mul_comm]

end ExplicitBounds.PrimeLevels
