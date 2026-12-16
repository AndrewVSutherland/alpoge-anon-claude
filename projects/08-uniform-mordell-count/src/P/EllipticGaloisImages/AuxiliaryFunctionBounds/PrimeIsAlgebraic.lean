module
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.NumberFieldWeierstrassCurveCondition
public import P.EllipticGaloisImages.AuxiliaryFunctionBounds.PowIdentity

@[expose] public section

namespace Corollaries

open NumberField Matrix
open scoped MatrixGroups Classical

namespace CorollariesCondition_280

section Torsion

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]

theorem weierstrassCurveAffineEq (σ σ' : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : AlgebraMapCarrier W) :
    pointsAlgebraicClosure W (σ.trans σ') P = pointsAlgebraicClosure W σ' (pointsAlgebraicClosure W σ P) := by
  simp only [pointsAlgebraicClosure]
  rw [WeierstrassCurve.Affine.Point.map_map]
  rfl

theorem isUnitEqFinsupp {e₁ : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W} (h₁ : InjectiveRangeCondition W p e₁)
    (e₂ : (Fin 2 → ZMod p) →+ AlgebraMapCarrier W) :
    ∃ C : Matrix (Fin 2) (Fin 2) (ZMod p), ∀ a, e₂ a = e₁ (C *ᵥ a) := by
  have hmem : ∀ a, ∃ b, e₁ b = e₂ a := by
    intro a
    apply h₁.2
    have : p • a = 0 := by funext i; simp
    rw [← map_nsmul, this, map_zero]
  choose f hf using hmem
  let φ : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    { toFun := f
      map_zero' := h₁.1 (by rw [hf, map_zero, map_zero])
      map_add' := fun a b => h₁.1 (by rw [hf, map_add, map_add, hf, hf]) }
  refine ⟨LinearMap.toMatrix' (φ.toZModLinearMap p), fun a => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact (hf a).symm

theorem mulEqDiagonal_14 (t : ZMod p) (a : Fin 2 → ZMod p) (G : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ![a 0, t * a 1] ᵥ* G = (Gᵀ * diagonal ![1, t]) *ᵥ a := by
  rw [← mulVec_mulVec, mulVec_transpose]
  congr 1
  ext i
  fin_cases i <;> simp [mulVec_diagonal]

theorem existsEqOneOrSelfOfDvdDvdOfModEqZero (q : ℕ) (hq : q.Prime) (memComplSingletonIff : 20 ≤ q) : ∃ n s k, CorollariesCondition_3 q n s k := by
  have h2 : q % 2 = 1 := by
    by_contra h
    have := hq.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  have h3 : q % 3 ≠ 0 := by
    intro h
    have := hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  unfold CorollariesCondition_3
  have h8Impl : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by omega
  rcases (show q % 3 = 1 ∨ q % 3 = 2 by omega) with h3Impl | h3Impl <;> rcases h8Impl with h8Impl | h8Impl | h8Impl | h8Impl
  · exact ⟨7, 17, 10, by omega, by omega, by omega⟩
  · exact ⟨13, 17, 10, by omega, by omega, by omega⟩
  · exact ⟨19, 17, 10, by omega, by omega, by omega⟩
  · exact ⟨1, 17, 10, by omega, by omega, by omega⟩
  · exact ⟨7, 1, 2, by omega, by omega, by omega⟩
  · exact ⟨13, 1, 2, by omega, by omega, by omega⟩
  · exact ⟨19, 1, 2, by omega, by omega, by omega⟩
  · exact ⟨1, 1, 2, by omega, by omega, by omega⟩

end Torsion

end CorollariesCondition_280

open CorollariesCondition_280 CyclotomicCoeLtDegreeTheory in
theorem primeIsAlgebraic : CorollariesCondition_280 := by
  intro schemeInProof_20 argumentInProof_28 finrankInProof_25 hMod F _ _ W p hΔ hp hPBound_4 hd containsSpecialLinearLog
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, s, k, placeInProof_30⟩ := existsEqOneOrSelfOfDvdDvdOfModEqZero p hp hPBound_4
  obtain ⟨κ, hκ⟩ := argumentInProof_28 n placeInProof_30.1
  obtain ⟨ρ, hρ⟩ := finrankInProof_25 p (by omega)
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  let ι : AlgebraicClosure F →+* ℂ :=
    (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := AlgebraicClosure F)).toRingHom
  have hc : ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
    intro h
    have hrel := congrArg (fun x => ι (algebraMap F (AlgebraicClosure F) x)) W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
    rw [h, sub_self, mul_eq_zero] at hrel
    rcases hrel with h' | h'
    · norm_num at h'
    · exact hΔ (by simpa using h')
  obtain ⟨τ, μ, -, hmodImpl, -⟩ := hMod _ _ hc
  obtain ⟨eg, f₀, ζ, hbg, -, hζ, hact⟩ := schemeInProof_20 F W p n s k κ ρ ι τ μ hΔ (by omega) placeInProof_30 hκ hρ hmodImpl
  have hprim : IsPrimitiveRoot ζ p := by
    refine IsPrimitiveRoot.of_map_of_injective (f := ι) ?_ ι.injective
    rw [hζ, ← Int.cast_one, ZMod.stdAddChar_coe, Int.cast_one, mul_one]
    exact Complex.isPrimitiveRoot_exp p hp.ne_zero
  obtain ⟨e, he, hslImpl⟩ := containsSpecialLinearLog
  refine ⟨e, he, fun g => ?_⟩
  obtain ⟨C, hC⟩ := isUnitEqFinsupp hbg e
  obtain ⟨D, hD⟩ := isUnitEqFinsupp he eg
  have hCD : C * D = 1 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun w => ?_)
    apply hbg.1
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, one_mulVec, ← mulVec_mulVec, ← hC, ← hD]
  have hDetEqDetMul : C.det * D.det = 1 := by rw [← det_mul, hCD, det_one]
  set u : ZMod p := (g : Matrix (Fin 2) (Fin 2) (ZMod p)).det with hu
  have hunit : IsUnit u := (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
  have hcop : u.val.Coprime p := by
    have := ZMod.val_coe_unit_coprime hunit.unit
    rwa [IsUnit.unit_spec] at this
  obtain ⟨σ₀, hValuationGt⟩ := powIdentity_350 p hp hd hprim hcop
  obtain ⟨t, g₀, hLatticeIdentity, hg₀, -⟩ := hact σ₀
  have ht : t = u := by
    rw [hValuationGt] at hLatticeIdentity
    exact ZMod.val_injective p (hprim.pow_inj (ZMod.val_lt u) (ZMod.val_lt t) hLatticeIdentity).symm
  set N := D * (((g₀.1)ᵀ * diagonal ![1, t]) * C) with hXIdentity_2
  have hN : ∀ v, pointsAlgebraicClosure W σ₀ (e v) = e (N *ᵥ v) := by
    intro v
    rw [hC, hg₀, mulEqDiagonal_14, hD, hXIdentity_2]
    simp only [mulVec_mulVec]
  have hEvalEqMatrix : N.det = u := by
    rw [hXIdentity_2, det_mul, det_mul, det_mul, det_transpose, g₀.2, det_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    rw [ht]
    linear_combination u * hDetEqDetMul
  have hIsUnitEqHunit : IsUnit N.det := hEvalEqMatrix ▸ hunit
  let h : SL(2, ZMod p) := ⟨N⁻¹ * g, by
    rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv', hEvalEqMatrix, ← hu]
    exact inv_mul_cancel₀ hunit.ne_zero⟩
  obtain ⟨σ₁, hPowIdentity_12⟩ := hslImpl h
  refine ⟨σ₁.trans σ₀, fun v => ?_⟩
  rw [weierstrassCurveAffineEq, hPowIdentity_12, hN, mulVec_mulVec]
  congr 2
  exact mul_nonsing_inv_cancel_left _ _ hIsUnitEqHunit

end Corollaries
