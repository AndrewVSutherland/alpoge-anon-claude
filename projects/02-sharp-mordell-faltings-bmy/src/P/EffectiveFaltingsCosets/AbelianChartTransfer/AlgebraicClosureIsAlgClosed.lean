module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.AevalEqZero

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic.AmpleCotangent

theorem algebraicClosureIsAlgClosed_2 : CorollariesLogCotangentCondition_17 := by
  intro hC _ S hΛ K _ _ o ζ hgen ι ρ₁ _ hdefImpl L _ _ x y b hxy hxb hyb c hc
  let Ω := AlgebraicClosure L
  let hMap_297 : S.E →ₐ[S.k] Ω := IsAlgClosed.lift
  letI : Algebra S.E Ω := hMap_297.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun c => (hMap_297.commutes c).symm
  have hm : ∀ (u : Fin (S.r + 1) → L) (p : MvPolynomial (Fin (S.r + 1)) S.k),
      aeval (fun m => algebraMap L Ω (u m)) p = algebraMap L Ω (aeval u p) := fun u p =>
    CharZeroMvPolynomialCondition.aevalIdentity_21 (IsScalarTower.toAlgHom S.k L Ω) u p
  have hxy' : Tangent ρ₁ (fun m => algebraMap L Ω (x m)) (fun m => algebraMap L Ω (y m)) := by
    refine ⟨fun h => hxy.1 (funext fun m => (algebraMap L Ω).injective (by simpa using congrFun h m)),
      fun i => ⟨by rw [hm, (hxy.2 i).1, map_zero], ?_⟩⟩
    simp only [hm, ← map_mul, ← map_sum, (hxy.2 i).2, map_zero]
  have key := CorollariesLogCotangentCondition_17.aevalEqZero_42 S hC hgen hdefImpl (hΛ b) c hc hxy'
    (by simp [hxb]) (by simp [hyb])
  apply (algebraMap L Ω).injective
  rw [map_zero, ← key, map_sum]
  simp only [map_mul, hm]

end Corollaries.LogCotangent
