import P.EffectiveAbelianVarieties.ThetaValueHeights.HomComp
import P.EffectiveAbelianVarieties.ThetaValueHeights.ExplicitInequalities
import P.EffectiveAbelianVarieties.ThetaValueHeights.IdealEqRingHom
import P.EffectiveAbelianVarieties.ThetaValueHeights.MatrixPosDef
import P.EffectiveAbelianVarieties.ThetaValueHeights.AEqSym
import P.EffectiveAbelianVarieties.ComplexTori.SuccNsmulTwoStepInduction
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.GoodIsAlgebraicNe

namespace ExplicitAbelianVarieties.ThetaHeights

open ThetaCharacteristics.K GaloisIsCommMonObjOfIsProperOfTheory Matrix CategoryTheory
open scoped ComplexOrder

namespace RealCondition

variable {g m : ℕ} {Ω N H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → Fin m → ℂ}

noncomputable def natDegreeIdentity (Ω N H : Matrix (Fin g) (Fin g) ℂ) (ϑ : (Fin g → ℂ) → Fin m → ℂ) (i : Fin m)
    (a : V (Fin g)) : ℂ :=
  Complex.exp (-(Real.pi / 2) * ComplexTori.T.relIndexIdentity H (N *ᵥ mapsToIdentity Ω a) (N *ᵥ mapsToIdentity Ω a)) * ϑ (N *ᵥ mapsToIdentity Ω a) i

theorem mulIdentity_1398 (z y : Fin g → ℂ) :
    ComplexTori.T.relIndexIdentity ((16 : ℂ) • (Nᴴ * H * N)) z y = 16 * ComplexTori.T.relIndexIdentity H (N *ᵥ z) (N *ᵥ y) := by
  simp only [ComplexTori.T.relIndexIdentity, smul_mulVec, ← mulVec_mulVec, dotProduct_smul, dotProduct_mulVec, star_mulVec, smul_eq_mul]

theorem differentiableAtGtTop (mvPowerSeriesPderiv : subringMvPolynomial Ω) (wIdentity_2 : H.IsHermitian) (diff : Differentiable ℂ ϑ)
    (hs : ∀ a b, (ComplexTori.T.relIndexIdentity H (N *ᵥ mapsToIdentity Ω a) (N *ᵥ mapsToIdentity Ω b)).im = sym a b) (i : Fin m) : OpensDifferentiableAtToMulData Ω 1 (natDegreeIdentity Ω N H ϑ i) := by
  have hIsHermitianEqBy_3 : ((16 : ℂ) • (Nᴴ * H * N)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, (isHermitian_conjTranspose_mul_mul N wIdentity_2).eq, star_ofNat]
  obtain ⟨f, f1, f2⟩ := ComplexTori.T.StarDotProductStarTwoStepInductionTheory.differentiableAtGtTop mvPowerSeriesPderiv hIsHermitianEqBy_3 fun a b => by
    rw [mulIdentity_1398, Complex.mul_im, hs]
    norm_num
  refine ⟨fun z => Complex.exp (-(Real.pi / 32) * f z) * ϑ (N *ᵥ z) i,
    ((f1.const_mul _).cexp).mul ((differentiable_pi.1 diff i).comp
      (LinearMap.toContinuousLinearMap (mulVecLin N)).differentiable), fun a => ?_⟩
  simp only [natDegreeIdentity, f2, mulIdentity_1398, ex, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring_nf

theorem existsHsSym {Λ : AddSubgroup (Fin g → ℂ)} (aevalMemSubmodule_2 : ComplexTori.T.AddSubgroupMatrixWIdentityData Λ H ϑ)
    (hs : ∀ a b, (ComplexTori.T.relIndexIdentity H (N *ᵥ mapsToIdentity Ω a) (N *ᵥ mapsToIdentity Ω b)).im = sym a b) {l : V (Fin g)}
    (hl : N *ᵥ mapsToIdentity Ω l ∈ Λ) : ∃ χ : ℂ, ∀ i, algebraicIndependentEqZero 1 l (natDegreeIdentity Ω N H ϑ i) = χ • natDegreeIdentity Ω N H ϑ i := by
  obtain ⟨χ, -, h⟩ := aevalMemSubmodule_2.mapsToIdentity _ hl
  refine ⟨χ, fun i => funext fun a => ?_⟩
  set x := N *ᵥ mapsToIdentity Ω a
  set y := N *ᵥ mapsToIdentity Ω l
  have hs' : (ComplexTori.T.relIndexIdentity H x y).im = sym a l := hs a l
  have e : N *ᵥ mapsToIdentity Ω (a + l) = x + y := by rw [addIdentity_23, mulVec_add]
  have key : ex (1 * sym l a) * Complex.exp (-(Real.pi / 2) * ComplexTori.T.relIndexIdentity H (x + y) (x + y)) *
      Complex.exp (Real.pi * (ComplexTori.T.relIndexIdentity H x y + ComplexTori.T.relIndexIdentity H y y / 2)) =
        Complex.exp (-(Real.pi / 2) * ComplexTori.T.relIndexIdentity H x x) := by
    rw [ex, ← Complex.exp_add, ← Complex.exp_add, ComplexTori.T.StarDotProductStarTwoStepInductionTheory.addIdentity_80, ComplexTori.T.StarDotProductStarTwoStepInductionTheory.starRingEndIdentity aevalMemSubmodule_2.wIdentity_2 x y]
    congr 1
    have c := Complex.sub_conj (ComplexTori.T.relIndexIdentity H x y)
    have s : sym l a = -sym a l := by simp only [sym, dotProduct_comm l.1, dotProduct_comm l.2]; ring
    rw [s, ← hs']
    push_cast at c ⊢
    linear_combination (Real.pi / 2 : ℂ) * c
  simp only [algebraicIndependentEqZero, natDegreeIdentity, e, h, Pi.smul_apply, smul_eq_mul]
  linear_combination (χ * ϑ x i) * key

end RealCondition

theorem neZeroKer : RealCondition := by
  intro K _ A e m c U t u hu
  have hΛ := RealCondition.kerInProof hu
  obtain ⟨H, ϑ, aevalMemSubmodule_2, co⟩ := RealCondition.idealEqRingHom_2 c hu hΛ
  have ne : ϑ ≠ 0 := fun z => by
    obtain ⟨j, -, hj, -⟩ := co 0
    exact hj.ne_zero (by rw [z]; rfl)
  obtain ⟨Ω, N, k, mvPowerSeriesPderiv, hN, k₀, ker, exp, hs⟩ :=
    RealCondition.aEqSym hΛ (RealCondition.matrixPosDef_5 c hΛ aevalMemSubmodule_2 co) (ComplexTori.T.AddSubgroupMatrixWIdentityData.aIdentity aevalMemSubmodule_2 hΛ ne).2.1
  let cover : V (Fin (dim A)) →+ Pt A (e.comp (algebraMap K AlgebraicNumbers)) :=
    .mk' (fun a => u (N *ᵥ mapsToIdentity Ω a)) fun a b => by rw [addIdentity_23, mulVec_add, map_add]
  exact ⟨k, ⟨{
    Ω := Ω
    linear := N
    cover := cover
    form := RealCondition.natDegreeIdentity Ω N H ϑ
    pNeEval := mvPowerSeriesPderiv
    det_ne_zero := hN
    ne_zero := k₀
    baseIdentity := fun _ => rfl
    kernel := fun a h => ker a h
    exponent := fun l => exp l
    valueIdentity := fun a => (MatrixLinearIndependentCondition.AevalIdentityCondition.iffInvSmulSmulToPIdentity (co (N *ᵥ mapsToIdentity Ω a))).2
      ⟨Units.mk0 _ (Complex.exp_ne_zero (-(Real.pi / 2) * ComplexTori.T.relIndexIdentity H (N *ᵥ mapsToIdentity Ω a) (N *ᵥ mapsToIdentity Ω a))),
        funext fun _ => rfl⟩
    subalgebraBall := RealCondition.differentiableAtGtTop mvPowerSeriesPderiv aevalMemSubmodule_2.wIdentity_2 aevalMemSubmodule_2.diff hs
    periodic := fun l h => RealCondition.existsHsSym aevalMemSubmodule_2 hs h }⟩⟩

end ExplicitAbelianVarieties.ThetaHeights
