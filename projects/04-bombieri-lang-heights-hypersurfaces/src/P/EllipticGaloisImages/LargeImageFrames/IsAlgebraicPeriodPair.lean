module
public import P.EllipticGaloisImages.LargeImageFrames.WeierstrassCurvePrimeNumberFieldData
import P.EllipticGaloisImages.LargeImageFrames.PosHACardCondition
import P.EllipticGaloisImages.FrickeFunctions.MonicEqZero

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private abbrev ZModCarrier_7 (p : ℕ) : Type := {v : Fin 2 → ZMod p // v ≠ 0}

private theorem zModNeZero_9 {p : ℕ} (g : SL(2, ℤ)) {v : Fin 2 → ZMod p} (hvImpl : v ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec v ≠ 0 := by
  intro h
  apply hvImpl
  have hdetImpl : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have := (Int.castRingHom (ZMod p)).map_det g.1
    rw [g.2, map_one] at this
    exact this.symm
  calc v = ((g.1.map ((↑) : ℤ → ZMod p)).adjugate * g.1.map ((↑) : ℤ → ZMod p)).mulVec v := by
        rw [Matrix.adjugate_mul, hdetImpl, one_smul, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

private noncomputable instance ZModCarrier_7.instMulActionInProof_2 (p : ℕ) :
    MulAction SL(2, ℤ) (ZModCarrier_7 p) where
  smul g a := ⟨(g.1.map ((↑) : ℤ → ZMod p)).mulVec a.1, zModNeZero_9 g a.2⟩
  one_smul a := by
    refine Subtype.ext ?_
    change ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec a.1 = a.1
    simp
  mul_smul g h a := by
    refine Subtype.ext ?_
    change ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec a.1 =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec a.1)
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    congr 1
    exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private theorem isAlgebraicAdjoin_16 {z : ℂ} {P : Polynomial ℂ} (hP : P.Monic)
    (hc : ∀ i, P.coeff i ∈ (algebraicClosure ℚ ℂ).toSubfield) (hz : P.eval z = 0) :
    IsAlgebraic ℚ z := by
  have hl : P ∈ Polynomial.lifts (algebraMap (algebraicClosure ℚ ℂ) ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun n => ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hP
  have hi : IsIntegral (algebraicClosure ℚ ℂ) z := ⟨q, hqm, by rw [← Polynomial.eval_map, hq, hz]⟩
  exact (isIntegral_trans _ hi).isAlgebraic

variable {p : ℕ} [Fact p.Prime]

theorem isAlgebraicInProof_44 : IsAlgebraic ℚ (zModStdAddChar p) := by
  refine IsAlgebraic.of_pow (Fact.out : p.Prime).pos ?_
  rw [zModStdAddChar, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
    AddChar.map_zero_eq_one]
  exact isAlgebraic_one

private theorem xMemAlgebraicClosure_4 {x : ℂ} (hx : x ∈ subringInProof_6 p) :
    x ∈ (algebraicClosure ℚ ℂ).toSubfield := by
  have hle : subringInProof_6 p ≤ (algebraicClosure ℚ ℂ).toSubalgebra.toSubring := by
    rw [subringInProof_6, Subring.closure_le, Set.singleton_subset_iff]
    exact mem_algebraicClosure_iff.2 (isAlgebraicInProof_44 (p := p))
  exact hle hx

theorem isAlgebraicPeriodPair (k : Fin 3) (v : Fin 2 → ZMod p) {τ : ℍ}
    (h : IsAlgebraic ℚ (modularFormDiscriminant τ)) : IsAlgebraic ℚ (periodPair_2 k p v τ) := by
  classical
  by_cases hvImpl : v = 0
  · rw [hvImpl, valueEqZero_210]
    exact isAlgebraic_zero
  let f : ZModCarrier_7 p → ℍ → ℂ := fun w σ => (corollariesInProof_2 k p : ℂ) * periodPair_2 k p w.1 σ
  have hexpImpl : ∀ w : ZModCarrier_7 p, ∃ β : ℕ → ℂ, (∀ n, β n ∈ subringInProof_6 p) ∧
      MDiffHasSumCondition p p (f w) β := fun w => cardCondition_4.2.2.1 k p w.1 w.2
  have hinv : ∀ (g : SL(2, ℤ)) w σ, f (g • w) (g • σ) = f w σ := by
    intro g w σ
    change (corollariesInProof_2 k p : ℂ) *
      periodPair_2 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec w.1) (g • σ) = _
    rw [cardCondition_4.2.1 k p g w.1 σ]
  obtain ⟨P, hSubringGtMvPolynomial, hPc, hPe⟩ := monicEqZero_4 univFilterModularForm f p hexpImpl hinv
    (algebraicClosure ℚ ℂ).toSubfield (fun x hx => xMemAlgebraicClosure_4 hx) τ
    (mem_algebraicClosure_iff.2 h) ⟨v, hvImpl⟩
  have hm : (corollariesInProof_2 k p : ℂ) * periodPair_2 k p v τ ∈ algebraicClosure ℚ ℂ :=
    mem_algebraicClosure_iff.2 (isAlgebraicAdjoin_16 hSubringGtMvPolynomial hPc hPe)
  have hNeInProof : (corollariesInProof_2 k p : ℂ) ≠ 0 := by
    simp [corollariesInProof_2, (Fact.out : p.Prime).ne_zero]
  rw [← inv_mul_cancel_left₀ hNeInProof (periodPair_2 k p v τ)]
  exact mem_algebraicClosure_iff.1 (mul_mem (inv_mem (natCast_mem _ _)) hm)

end Corollaries.LargeModPImage
