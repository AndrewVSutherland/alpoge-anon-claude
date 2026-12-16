import P.ShafarevichVarieties.RegularPluriforms.TangentTangentSmoothHypersurfaces
import P.ShafarevichVarieties.RegularPluriforms.MapRenameSubtypeInjective
import P.ShafarevichVarieties.RegularPluriforms.AevalIdentity
import P.ShafarevichVarieties.AlternantForms.KerLiftOneLe
set_option autoImplicit false

namespace ProjectiveVarieties.B
open MvPolynomial NumberField SmoothHypersurfaces SmoothHypersurfaces.matrixCondition_9

theorem hMap_21.up {N n c c' : ℕ} {H H' : ℝ} {K J : Type} [Field K] [NumberField K] {G : J → AddSubmonoidSubmoduleCarrier N K} (l : c ≤ c') (l' : H ≤ H') :
    NumberFieldFinrankCondition_76 n c H G → NumberFieldFinrankCondition_76 n c' H' G := fun ⟨L, R, i1Impl, i2Impl, i3Impl, i4Impl, powBoundInProof_12, x, t, χ, a, b, d, e, f, g, h⟩ =>
  ⟨L, R, i1Impl, i2Impl, i3Impl, i4Impl, powBoundInProof_12, x, t, χ, a.trans l, b, d, e, f, g.trans l, fun α => LieMatrixCondition.finsuppAntidiagIffDegree l' (h α)⟩

theorem hMap_21.fderivEqAdd {N : ℕ} {A B J : Type} [CommRing A] [CommRing B] (f : A →+* B) (G : J → AddSubmonoidSubmoduleCarrier N A) (P) : mvPolynomialInProof_133 (toAffinePoint f G) P = f (mvPolynomialInProof_133 G P) :=
  DFunLike.congr_fun (ringHom_ext' (RingHom.ext_int _ _) fun u => by simp [mvPolynomialInProof_133, toAffinePoint, coeff_map] : mvPolynomialInProof_133 (toAffinePoint f G) = f.comp (mvPolynomialInProof_133 G)) P

theorem aevalIdentityOneLeMap : RingsProductRootAdaptData → ProjectiveVarietiesCondition_10 → CharZeroAlgebraicClosureCondition_2 → MvPolynomialAevalCondition_21 → CharZeroIsHomogeneousCondition_2 → MvPolynomialAevalCondition_22 → MvPolynomialAlgebraicClosure_3 → NumberFieldFinrankCondition_154 := by
  intro o eeImpl fb polynomialMvPolynomial existsCastSubmatrix gt sp N n d q r
  obtain ⟨ι, _, G, hom, cf, surjectiveMulVec⟩ := ContainsSpecialLinearCondition_4.aevalIdentity_23 (Fin N) (Fin q) d
  obtain ⟨e⟩ := eeImpl N (N - (n + 1)) d (Fin q)
  have one_le : ∀ (F : Type) [Field F] [NumberField F], (1 : ℝ) ≤ |(discr F : ℝ)| := fun F _ _ => by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have valuationLtOne : ∀ (F : Type) [Field F] [CharZero F] (O : ValuationSubring F) (y : ι → F), SubtypeCondition (N - (n + 1)) O (ringHomBound G y) ↔
      (∀ j α, aeval y ((G j).coeff α) ∈ O) ∧ ∃ l, O.valuation (aeval y (mvPolynomialInProof_133 G (e.φ l))) = 1 := fun F _ _ O y => by
    rw [e.good F O (ringHomBound G y) fun j => (hom j).map _]
    exact and_congr (forall₂_congr fun j α => by rw [ringHomBound, toAffinePoint, coeff_map]; rfl) (exists_congr fun l => by rw [ringHomBound, hMap_21.fderivEqAdd]; rfl)
  obtain ⟨c, hc⟩ := o.existsIdealIsPrime ι (fun c F _ _ y => Module.finrank ℚ F = r → ∀ M : ℕ, 0 < M → BaseConditionTrdegCondition n d (ringHomBound G y) →
    (E.subalgebraMvPolynomial M fun O => SubtypeCondition (N - (n + 1)) O (ringHomBound G y)) → NumberFieldFinrankCondition_76 n c (c * ((M : ℝ) * |(discr F : ℝ)|) ^ c) (ringHomBound G y))
    (fun c c' le F _ _ y h hr M M0 p go => by
      have t : (1 : ℝ) ≤ M * |(discr F : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) (one_le F)
      exact hMap_21.up le (mul_le_mul (Nat.cast_le.2 le) (pow_le_pow_right₀ t le) (pow_nonneg (zero_le_one.trans t) _) c'.cast_nonneg)
        (h hr M M0 p go)) (by
    intro K _ _ y top
    by_cases pxImpl : BaseConditionTrdegCondition n d (ringHomBound G y)
    swap
    · obtain ⟨u, u0, h⟩ := gt N n d K (Fin q) ι y G top hom
      exact ⟨u, 0, u0, fun F _ _ y' k ne _ _ _ p => absurd (h F y' k ne p) pxImpl⟩
    obtain ⟨fa, R, _, _, x, g1, g2, continuousLinearMapInProof, subgroupInProof_2⟩ := pxImpl
    obtain ⟨pt, -, -, up⟩ := existsCastSubmatrix N d K R (Fin q) _ x fa.1 g1
    obtain ⟨⟨R', _, _, j, valuationEqMatrix⟩, up⟩ := up (AlgebraicClosure K) (algebraMap K _)
    obtain ⟨p, m, τ, π, ind, hAlgebraMapNeZero_2, differentiableOnGtEval, fr⟩ := fb N n d K R R' (Fin q) ι y _ x j top fa pt g2 continuousLinearMapInProof subgroupInProof_2 valuationEqMatrix
    obtain ⟨u₀, w, u0, hw⟩ := MvPolynomialContainsSpecialLinear.den top τ
    replace hw : ∀ a, aeval y (w a) = aeval y u₀ * τ a := fun a => (hw a).symm.trans (mul_comm _ _)
    obtain ⟨u', a', primrecGtUnpair, h1⟩ := polynomialMvPolynomial K ι e.t p m y (fun l => mvPolynomialInProof_133 G (e.φ l)) τ π top ind hAlgebraMapNeZero_2 (fun O v => by
      have t : ((∀ i, y i ∈ O) ∧ SubtypeCondition (N - (n + 1)) O (ringHomBound G y)) ↔
          (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (mvPolynomialInProof_133 G (e.φ l))) = 1 :=
        and_congr_right fun h => (valuationLtOne K O y).trans (and_iff_right fun _ _ => zModIff v h _)
      have := fr O v
      rwa [t] at this) u₀ w r hw
    obtain ⟨u, u1, h2⟩ := sp N n d K (Fin q) ι y G top hom p τ u₀ w R' _ hw (up R' j continuousLinearMapInProof valuationEqMatrix).1 (valuationEqMatrix.2.2.trans g2) differentiableOnGtEval
    obtain ⟨b', h2⟩ := h2 r
    obtain ⟨c, hToBlocks, h3⟩ := ackBound a' one_pos b'
    refine ⟨u * u' * u₀, c, by rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero u1 primrecGtUnpair) u0, fun F _ _ y' h ne hr M M0 p' go => ?_⟩
    rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at ne
    obtain ⟨H, H1, l1, l2Impl⟩ := h3 M |(discr F : ℝ)| M0 (one_le F)
    rw [Nat.mul_one] at l1
    refine hMap_21.up hToBlocks l2Impl (h2 F y' H hr H1 h (by rw [map_mul]; exact mul_ne_zero ne.1.1 ne.2) (fun a => LieMatrixCondition.finsuppAntidiagIffDegree (l1 _ (h1 F y' M hr M0 h
      (by rw [map_mul]; exact mul_ne_zero ne.1.2 ne.2) (fun O v => ((valuationLtOne F O y').1 (go O v)).imp_left fun k i => ?_) a))
      (o.smoothHypersurfaces_3 F _).1) p')
    obtain ⟨j, α, t⟩ := cf i
    have := k j α
    rwa [t, aeval_X] at this)
  refine ⟨c, fun K _ _ hr M G' M0 p go => ?_⟩
  obtain ⟨y, rfl⟩ := surjectiveMulVec K G' p.1.1
  exact hc K y hr M M0 p go

end ProjectiveVarieties.B
