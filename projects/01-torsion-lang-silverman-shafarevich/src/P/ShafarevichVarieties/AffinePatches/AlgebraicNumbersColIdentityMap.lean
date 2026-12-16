import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.TranscendenceValuations.ResidueMaps.ValuationLeIffComap
import P.TranscendenceValuations.ResidueMaps.PermIsAlgebraic

set_option autoImplicit false

namespace ProjectiveVarieties
open MvPolynomial SmoothHypersurfaces UniformBounds UniformBounds.NonemptyOfCardLeIsAlgebraicFieldTheory ProjectiveVarieties.IsTranscendenceBasisEquivProdLeTheory

theorem algebraicNumbersColIdentityMap : CramerGeneratesSolutionsGlobalData → UniformBoundsValuationIffUniformData → IsAlgebraicIntermediateField → UniformBoundsAlgebraicNumbers := by
  intro _ u hL E R τ κ' _ _ _ _ _ _ _ _ _ _ t y D submoduleZMod tb isHomogeneousIdentity ge gt va q κ w
  have := zeroLocusGt AlgebraicNumbersImpl E
  obtain ⟨m, hm, c, l, r, b, ψ, bi, hb⟩ := u.colIdentity E R τ κ' t y D submoduleZMod tb isHomogeneousIdentity ge gt
  obtain ⟨s₀, hs⟩ := va r ψ bi
  obtain ⟨B, _, _, j, pj⟩ := u.pow.1 E R isHomogeneousIdentity.fg (Fin s₀ × Fin r)
  let _ : Algebra AlgebraicNumbersImpl B := ((algebraMap E B).comp (algebraMap AlgebraicNumbersImpl E)).toAlgebra
  have : IsScalarTower AlgebraicNumbersImpl E B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let z : Equiv.Perm (Fin s₀ × Fin r) → B := fun π => colIdentity ψ (j ∘ π) / colIdentity ψ j
  obtain ⟨P, n, n0, P0, hP⟩ := hL AlgebraicNumbersImpl B _ _ z (algebraMap E B ∘ Sum.elim b w) fun i => hs B j pj _
  obtain ⟨g, g0Impl, hg⟩ := hb (Fin (c * n + κ * (n * m)) × Fin s₀)
  obtain ⟨L, _, _, ι, p'⟩ := u.pow.1 E R isHomogeneousIdentity.fg (Fin (Fintype.card ((Fin (c * n + κ * (n * m)) × Fin s₀) × Fin r)))
  let _ : Algebra AlgebraicNumbersImpl L := ((algebraMap E L).comp (algebraMap AlgebraicNumbersImpl E)).toAlgebra
  have : IsScalarTower AlgebraicNumbersImpl E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨ε⟩ : Nonempty ((Fin (c * n + κ * (n * m)) × Fin s₀) × Fin r ≃ Fin _) := ⟨Fintype.equivFin _⟩
  have permInProof_14 := iSupCompFieldRange p' ε
  choose α β hα hα' hβ using algebraMapIdentity_18 (F := AlgebraicNumbersImpl) u.pow u.valuationInProof_5 isHomogeneousIdentity.fg ge bi pj permInProof_14
  have b0Impl : colIdentity ψ (ι ∘ ε) ≠ 0 := (u.valuationInProof_5 AlgebraicNumbersImpl E R isHomogeneousIdentity.fg ge r ψ bi _ L _ permInProof_14).1
  have z1Impl : z 1 = 1 := div_self (u.valuationInProof_5 AlgebraicNumbersImpl E R isHomogeneousIdentity.fg ge r ψ bi _ B _ pj).1
  refine ⟨_, n * m, L, inferInstance, inferInstance, inferInstance, inferInstance, ι, (g • colIdentity ψ (ι ∘ ε)) ^ n * ∏ ν, α ν (aeval z P),
    Nat.mul_pos n0 hm, p', mul_ne_zero (pow_ne_zero _ (smul_ne_zero g0Impl b0Impl)) (Finset.prod_ne_zero_iff.2 fun ν _ =>
      (map_ne_zero_iff _ (α ν).toRingHom.injective).2 P0), fun D' mvPolynomialLam i O o => ?_⟩
  have ex : ∀ ν, ∃ π, O.valuation (α ν (z π)) = ht ((α ν : B →+* L) ∘ z) O := fun ν => by
    obtain ⟨x, hx, -, e⟩ := valuationDistinct ((α ν : B →+* L) ∘ z) O
    rcases hx with rfl | ⟨π, rfl⟩
    · exact ⟨1, by rw [z1Impl, map_one, e]⟩
    · exact ⟨π, e⟩
  choose π hπ using ex
  obtain ⟨v, hvImpl, le⟩ := valuationCondition_29 ε (valuationCondition_29 (equivPerm_5 π) (hg L _ (iSupCompFieldRange permInProof_14 (equivPerm_5 π)))) D' mvPolynomialLam O o
  have e1 : g • colIdentity ψ ((ι ∘ ε) ∘ equivPerm_5 π) = g • colIdentity ψ (ι ∘ ε) * ∏ ν, α ν (z (π ν)) := by
    rw [prodIdentity_2 α hα π, smul_mul_assoc, mul_div_cancel₀ _ b0Impl]
  rw [e1, map_mul, map_prod] at le
  refine ⟨v, hvImpl, ?_⟩
  rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_prod]
  refine algebraMapMemEval (H := ht (algebraMap E L ∘ Sum.elim b w) O) (valuePos_14 _ _) (logHeightBound_2 ?_) ?_ (fun ν => ?_) le
  · rintro _ ⟨a, rfl⟩
    exact ⟨.inl a, rfl⟩
  · refine Fin.cases ?_ (fun a => heightBound (algebraMap E L ∘ Sum.elim b w) O (.inr a)) i
    rw [show ackMembership w 0 = 1 from rfl, map_one, map_one]
    exact oneBound_2 _ _
  · have := IsTranscendenceBasisEquivProdLeTheory.move (α ν : B →+* L) O (hP _ fun a => by
      show α ν (algebraMap AlgebraicNumbersImpl B a) ∈ O
      rw [(α ν).commutes]
      exact o.2 a)
    rw [show (α ν : B →+* L) ∘ algebraMap E B ∘ Sum.elim b w = algebraMap E L ∘ Sum.elim b w from _root_.funext fun a => hα' ν _] at this
    rw [hπ]
    exact this

end ProjectiveVarieties
