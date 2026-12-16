module

public import P.EllipticGaloisImages.ModularPolynomials.RangeCard
public import P.EllipticGaloisImages.ModularPolynomials.DiscriminantIdentity2
public import P.EllipticGaloisImages.ModularPolynomials.Subalgebra
public import P.EllipticGaloisImages.ModularPolynomials.NDivisibility
public import P.EllipticGaloisImages.ModularPolynomials.NatDegreeEqPolynomial
public import P.EllipticGaloisImages.ModularPolynomials.SizeBound

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace UpperHalfPlaneMatrixGroupsTheory_2

variable {l : ℕ}

theorem natDegreeEqMul (hl : l.Prime) :
    (rangeCard_3 l).natDegree = 2 * l := by
  obtain ⟨c, hc, he⟩ := discriminantIdentity_4 hl
  obtain ⟨hdegImpl, hcoeff⟩ := natDegreeIdentity_10
    (P := (rangeCard_3 l).map (Int.castRingHom ℂ))
    (fun τ ↦ (rangeCardEqDiscriminant l τ).symm) he
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  rw [← Polynomial.natDegree_map_eq_of_injective hinj]
  exact le_antisymm hdegImpl (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff, hc]; norm_num))

theorem leadingCoeffIdentity (hl : l.Prime) :
    (rangeCard_3 l).leadingCoeff = -1 := by
  obtain ⟨c, hc, he⟩ := discriminantIdentity_4 hl
  obtain ⟨-, hcoeff⟩ := natDegreeIdentity_10
    (P := (rangeCard_3 l).map (Int.castRingHom ℂ))
    (fun τ ↦ (rangeCardEqDiscriminant l τ).symm) he
  rw [Polynomial.leadingCoeff, natDegreeEqMul hl]
  rw [Polynomial.coeff_map, hc] at hcoeff
  exact Int.cast_injective (α := ℂ) (by simpa using hcoeff)

theorem castRingHomEqPow_2 (hl : l.Prime) :
    (rangeCard_3 l).map (Int.castRingHom (ZMod l)) = -(X ^ l - X) ^ 2 := by
  classical
  have : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨ζ, hζ, c, hc, he⟩ := integralClosureMemIdeal hl
  set E : ℤ[X] := rangeCard_3 l + (X ^ l - X) ^ 2 with hE
  have hg : ∀ τ : ℍ, (∏ x ∈ divisorsAntidiagonalBiUnion l, (discriminantInProof_2 τ - discriminantInProof_2 (ofComplexInProof_2 x τ))) +
      (discriminantInProof_2 τ ^ l - discriminantInProof_2 τ) ^ 2 = (E.map (Int.castRingHom ℂ)).eval (discriminantInProof_2 τ) := by
    intro τ
    rw [← rangeCardEqDiscriminant]
    simp [hE]
  have hinv : ∀ (γ : SL(2, ℤ)) (τ : ℍ),
      (fun τ ↦ (∏ x ∈ divisorsAntidiagonalBiUnion l, (discriminantInProof_2 τ - discriminantInProof_2 (ofComplexInProof_2 x τ))) +
        (discriminantInProof_2 τ ^ l - discriminantInProof_2 τ) ^ 2) (γ • τ) =
      (fun τ ↦ (∏ x ∈ divisorsAntidiagonalBiUnion l, (discriminantInProof_2 τ - discriminantInProof_2 (ofComplexInProof_2 x τ))) +
        (discriminantInProof_2 τ ^ l - discriminantInProof_2 τ) ^ 2) τ := by
    intro γ τ
    dsimp only
    rw [hg, hg, discriminantIdentity]
  have hd := ModularForm.HasSumAlgebraMapCondition.sizeBound hl.pos (fun τ ↦ hinv _ τ) he
  obtain ⟨P, -, qParamInProof_5, hP⟩ := natDegreeEqPolynomial_2 (Ideal.span {1 - ζ}) one_pos hinv
    (fun n ↦ hc _) hd
  have hpreimageSub : P.map (algebraMap (integralClosure ℤ ℂ) ℂ) = E.map (Int.castRingHom ℂ) :=
    pEqQ_4 fun τ ↦ by
      rw [Polynomial.eval_map, ← Polynomial.aeval_def, ← hP, hg]
  have hdvd : ∀ n, (l : ℤ) ∣ E.coeff n := by
    intro n
    apply nDivisibility_2 hl hζ
    have h1 := congrArg (fun Q : ℂ[X] ↦ Q.coeff n) hpreimageSub
    simp only [Polynomial.coeff_map] at h1
    have h2 : ((E.coeff n : ℤ) : integralClosure ℤ ℂ) = P.coeff n := by
      apply Subtype.ext
      simpa using h1.symm
    rw [h2]
    exact qParamInProof_5 n
  have hzeroImpl : E.map (Int.castRingHom (ZMod l)) = 0 := by
    ext n
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hdvd n)
  have hsum : (rangeCard_3 l).map (Int.castRingHom (ZMod l)) + (X ^ l - X) ^ 2 = 0 := by
    simpa [hE, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X]
      using hzeroImpl
  exact eq_neg_of_add_eq_zero_left hsum

end UpperHalfPlaneMatrixGroupsTheory_2
