module
public import P.EllipticGaloisImages.LargeImageFrames.WeierstrassCurvePrimeNumberFieldData
import P.EllipticGaloisImages.LargeImageFrames.PosHACardCondition
import P.EllipticGaloisImages.FrickeFunctions.ExistsOfFiniteSubring
import P.EllipticGaloisImages.FrickeFunctions.SubringIdentity

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private theorem isPrimitiveRoot_3 : IsPrimitiveRoot (zModStdAddChar p) p := by
  have hpowImpl : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  show IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by rw [hpowImpl, ZMod.natCast_self, AddChar.map_zero_eq_one], fun l hl => ?_⟩
  rw [hpowImpl, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p)),
    ZMod.injective_stdAddChar.eq_iff] at hl
  exact (ZMod.natCast_eq_zero_iff l p).1 hl

private theorem cNePow_6 (σ : ℂ ≃+* ℂ) :
    ∃ c : ZMod p, c ≠ 0 ∧ σ (zModStdAddChar p) = zModStdAddChar p ^ c.val := by
  have hζ : IsPrimitiveRoot (zModStdAddChar p) p := isPrimitiveRoot_3
  have hξ : IsPrimitiveRoot (σ (zModStdAddChar p)) p := hζ.map_of_injective σ.injective
  obtain ⟨i, hi, hk⟩ := hζ.eq_pow_of_pow_eq_one hξ.pow_eq_one
  refine ⟨i, fun h0 => ?_, ?_⟩
  · rw [ZMod.natCast_eq_zero_iff] at h0
    obtain rfl : i = 0 := Nat.eq_zero_of_dvd_of_lt h0 hi
    rw [pow_zero] at hk
    have h1 : zModStdAddChar p = 1 := σ.injective (by rw [map_one]; exact hk.symm)
    exact hζ.ne_one (Fact.out : p.Prime).one_lt h1
  · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi, hk]

private theorem detIdentity_5 (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2, map_one] at h
  exact h.symm

private theorem castIdentity_2 (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map ((↑) : ℤ → ZMod p) * h.1.map ((↑) : ℤ → ZMod p) := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private theorem zModNeZero_9 (g : SL(2, ℤ)) {v : Fin 2 → ZMod p} (hvImpl : v ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec v ≠ 0 := by
  intro h
  apply hvImpl
  calc v = ((g.1.map ((↑) : ℤ → ZMod p)).adjugate * g.1.map ((↑) : ℤ → ZMod p)).mulVec v := by
        rw [Matrix.adjugate_mul, detIdentity_5, one_smul, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

private theorem matrixEqMul_102 (c : ZMod p) (v : Fin 2 → ZMod p) :
    (!![c, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v = ![c * v 0, v 1] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem denNeZero_4 {c : ZMod p} (hc : c ≠ 0) {v : Fin 2 → ZMod p} (hvImpl : v ≠ 0) :
    ![c * v 0, v 1] ≠ 0 := by
  intro h
  apply hvImpl
  ext i
  fin_cases i
  · simpa [hc] using congrFun h 0
  · simpa using congrFun h 1

@[ext]
private structure ZModStdAddCharData (p : ℕ) where
  v : Fin 2 → ZMod p
  ne : v ≠ 0
  k : Fin 3

private instance ZModStdAddCharData.instFiniteInProof : Finite (ZModStdAddCharData p) :=
  Finite.of_injective (fun a : ZModStdAddCharData p => (a.v, a.k)) fun a b h => by
    simp only [Prod.mk.injEq] at h
    exact ZModStdAddCharData.ext h.1 h.2

private noncomputable instance ZModStdAddCharData.instMulActionInProof_2 : MulAction SL(2, ℤ) (ZModStdAddCharData p) where
  smul g a := ⟨(g.1.map ((↑) : ℤ → ZMod p)).mulVec a.v, zModNeZero_9 g a.ne, a.k⟩
  one_smul a := by
    refine ZModStdAddCharData.ext ?_ rfl
    change ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec a.v = a.v
    simp
  mul_smul g h a := by
    refine ZModStdAddCharData.ext ?_ rfl
    change ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec a.v =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec a.v)
    rw [Matrix.mulVec_mulVec, castIdentity_2]

private noncomputable def periodPair_33 (a : ZModStdAddCharData p) (τ : ℍ) : ℂ :=
  (corollariesInProof_2 a.k p : ℂ) * periodPair_2 a.k p a.v τ

private noncomputable def toFunInvFun_9 {c : ZMod p} (hc : c ≠ 0) : ZModStdAddCharData p ≃ ZModStdAddCharData p where
  toFun a := ⟨![c * a.v 0, a.v 1], denNeZero_4 hc a.ne, a.k⟩
  invFun a := ⟨![c⁻¹ * a.v 0, a.v 1], denNeZero_4 (inv_ne_zero hc) a.ne, a.k⟩
  left_inv a := ZModStdAddCharData.ext (funext fun i => by fin_cases i <;> simp [hc]) rfl
  right_inv a := ZModStdAddCharData.ext (funext fun i => by fin_cases i <;> simp [hc]) rfl

theorem existsMatrixZMod_3 (σ : ℂ ≃+* ℂ) (τ₁ τ₂ : ℍ) (h : σ (modularFormDiscriminant τ₁) = modularFormDiscriminant τ₂) :
    ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), DetCondition_6 σ τ₁ τ₂ S := by
  classical
  obtain ⟨-, -, -, -, formalMultilinearSeries_3, -⟩ := cardCondition_2
  obtain ⟨-, fieldRangeInProof_4, cardCondition_61, schemeInProof_20, -⟩ := cardCondition_4
  obtain ⟨c, hc0, hc⟩ := cNePow_6 (p := p) σ
  let s : (⊤ : Subfield ℂ) →+* ℂ := σ.toRingHom.comp (⊤ : Subfield ℂ).subtype
  obtain ⟨hAlgebraMapIdentity_44, cardInProof_127⟩ := subringIdentity_6 (p := p) ⊤ (fun _ _ => trivial) s
  choose β hβ effectiveForm_25 using fun a : ZModStdAddCharData p => cardCondition_61 a.k p a.v a.ne
  let β' : ZModStdAddCharData p → ℕ → subringInProof_6 p := fun a n => ⟨β a n, hβ a n⟩
  have hf : ∀ a, MDiffHasSumCondition p p (periodPair_33 a) fun n => (β' a n : ℂ) := effectiveForm_25
  have hinv : ∀ (g : SL(2, ℤ)) (a : ZModStdAddCharData p) τ, periodPair_33 (g • a) (g • τ) = periodPair_33 a τ := by
    intro g a τ
    change (corollariesInProof_2 a.k p : ℂ) *
        periodPair_2 a.k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a.v) (g • τ) = _
    rw [fieldRangeInProof_4]
    rfl
  have hl : ∀ a n, hAlgebraMapIdentity_44 (β' a n) = β' (toFunInvFun_9 hc0 a) n := by
    intro a n
    apply Subtype.ext
    rw [← cardInProof_127 _ (hβ a n)]
    exact schemeInProof_20 a.k p a.v c σ (β a) (β (toFunInvFun_9 hc0 a)) a.ne hc0 hc (effectiveForm_25 a)
      (effectiveForm_25 (toFunInvFun_9 hc0 a)) n
  obtain ⟨g, hg⟩ := existsOfFiniteSubring univFilterModularForm formalMultilinearSeries_3 periodPair_33 β' p hf hinv hAlgebraMapIdentity_44
    (toFunInvFun_9 hc0) hl ⊤ (fun _ _ => trivial) s cardInProof_127 τ₁ τ₂ (fun _ => trivial) trivial h.symm
  let gi := (g⁻¹).1.map ((↑) : ℤ → ZMod p)
  refine ⟨!![c, 0; 0, 1] * gi, ?_, fun k w => ?_⟩
  · rw [det_mul, detIdentity_5, mul_one, Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]
    exact hc
  by_cases hw : w = 0
  · subst hw
    rw [Matrix.mulVec_zero, valueEqZero_210, valueEqZero_210, map_zero]
  have hvImpl : gi.mulVec w ≠ 0 := zModNeZero_9 g⁻¹ hw
  have hgvImpl : (g.1.map ((↑) : ℤ → ZMod p)).mulVec (gi.mulVec w) = w := by
    rw [Matrix.mulVec_mulVec, ← castIdentity_2, mul_inv_cancel]
    simp
  have h1 : σ ((corollariesInProof_2 k p : ℂ) *
      periodPair_2 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec (gi.mulVec w)) τ₁) =
      (corollariesInProof_2 k p : ℂ) * periodPair_2 k p ![c * gi.mulVec w 0, gi.mulVec w 1] τ₂ :=
    hg ⟨gi.mulVec w, hvImpl, k⟩
  rw [map_mul, map_natCast, hgvImpl] at h1
  have hM : (corollariesInProof_2 k p : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero))
  rw [← Matrix.mulVec_mulVec, matrixEqMul_102]
  exact mul_left_cancel₀ hM h1

end Corollaries.LargeModPImage
