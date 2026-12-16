import P.CurvesOverFunctionFields.AutomorphismAge.SchemeSetting
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset
open scoped NNReal Classical

theorem matrixMean_3 : LiftCountCondition := by
  intro hA hB hM hP hS hc hpo hJImpl hL hK L Ω F _ _ _ _ _ _ t hb hg C hbig r d₀ d a₀ a hs
  have matrixInProof_89 := hA.mean L Ω t hb
  have matrixIdentityToLieHom := hA.degree L Ω t hb F F F
  have hI := matrixInProof_89.vInProof
  obtain ⟨hν, hh, -, hle, -⟩ := hB L Ω F t hb hg C 2 le_rfl
  obtain ⟨hSBound_13, -, -⟩ := hM L Ω F t hb hg C
  obtain ⟨hka, hde, -, -⟩ := hP L Ω F t hb hg C
  obtain ⟨sc, matrixInProof_8⟩ := hc L Ω t hb C.N
  obtain ⟨hvImpl, -, ⟨f, hf, hft⟩, ⟨e, he⟩, hj⟩ := hJImpl L Ω F t hb hg C r d₀ d a₀ a hs
  obtain ⟨hi, hj0, -⟩ := hj e he
  have hl := hL L Ω F t hb hg C r d₀ d a₀ a hs hbig e he
  obtain ⟨mvPolynomialInProof_9, mv, -, -⟩ := matrixIdentityToLieHom.basis (C.ν 2) _ e (he ▸ hν) hi
  rw [he] at mv
  obtain ⟨sj, measurableGtMvPolynomial⟩ := matrixInProof_89.product _ hj0
  have lin : ∀ (x y : ℝ) (φ ψ : FieldPointAbsoluteValueStrictData L t → ℝ), SubmoduleColIdentityCondition φ → SubmoduleColIdentityCondition ψ →
      SubmoduleColIdentityCondition (fun b => x * φ b + y * ψ b) ∧ eNNRealLeBall (fun b => x * φ b + y * ψ b) = x * eNNRealLeBall φ + y * eNNRealLeBall ψ := by
    intro x y φ ψ h1 h2
    refine ⟨matrixInProof_89.map₂ (fun u v => x * u + y * v) φ ψ (by simp) h1 h2, ?_⟩
    rw [← hI.smul x φ h1, ← hI.smul y ψ h2]
    exact hI.add (x • φ) (y • ψ) (matrixInProof_89.map₂ (fun u _ => x * u) φ φ (by simp) h1 h1)
      (matrixInProof_89.map₂ (fun u _ => y * u) ψ ψ (by simp) h2 h2)
  obtain ⟨s1, m1⟩ := lin 1 (-1) _ _ mvPolynomialInProof_9 sj
  obtain ⟨s2, prodEqMul⟩ := lin 1 (-1) _ _ s1 sc
  have e2 : (fun b => 1 * (1 * logLeNatAbs (integralIdentity Ω (C.ν 2 b) e) + -1 * logLeNatAbs (b.1 (arithmeticEqMvPolynomial C.X a₀ a e))) + -1 * canonInProof C.N b) =
      polynomialMvPolynomial_2 C a₀ a e := by
    funext b
    simp only [polynomialMvPolynomial_2]
    ring
  rw [e2] at s2 prodEqMul
  rw [m1, ← mv, measurableGtMvPolynomial, matrixInProof_8] at prodEqMul
  have slope := hS L Ω F t hb hg C (le_trans (by norm_num) hbig) hvImpl _ s2 fun b => (hl b).1
  have hk : C.isNonarchimedeanFactorial = 12 * ((integralIdentity_2 (C.ν 2) (C.X.R 2 0) + C.existsFderivContDiff) / 13) - C.existsFderivContDiff := rfl
  have hd : eNNRealLeBall (fun b : FieldPointAbsoluteValueStrictData L t => delta L C.X b.1) = C.existsFderivContDiff := rfl
  obtain ⟨sd, minpolyIdentity⟩ := matrixIdentityToLieHom.drop_eq _ _ _ hν hh
  obtain ⟨s3Impl, maxLeMaxRightMap⟩ := lin (2000 * 10 ^ 12) (-4000) _ _ hSBound_13 s2
  have h3 := hI.mono matrixInProof_89.both sd s3Impl fun b => ((hl b).2.1).trans (le_of_eq (by ring))
  obtain ⟨s4Impl, modelInProof⟩ := lin (10 ^ 12) (-1) _ _ hSBound_13 s2
  obtain ⟨cardGt, sizeInProof⟩ := lin 1 1 _ _ sc s4Impl
  have h5 := hK L Ω F t hb (C.hat 2) _ f _ hh hft cardGt fun b v hvImpl => by
    rw [hf v hvImpl]
    refine ((hl b).2.2 v hvImpl).trans (mul_le_mul (le_of_eq ?_) (by exact_mod_cast (hle b v hvImpl).1) (by positivity)
      (by positivity))
    congr 1
    ring
  have hW : Submodule.span Ω {q | q ∈ C.X.R 2 0 ∧ flipCondition C.X a₀ q = 0} = C.X.R 2 0 ⊓ LinearMap.ker f := by
    rw [← Submodule.span_eq (C.X.R 2 0 ⊓ LinearMap.ker f)]
    congr 1
    ext q
    exact and_congr_right fun hq => by simp [hf q hq]
  rw [maxLeMaxRightMap, hd, ← minpolyIdentity] at h3
  rw [sizeInProof, modelInProof, matrixInProof_8, hd] at h5
  rw [hW]
  refine ⟨by linarith, by linarith, by linarith, fun b i q hq h0 => ?_⟩
  obtain ⟨-, ⟨w, hw, hwu⟩, -⟩ := matrixInProof_89.valuationIdentity_2 C.N b
  simpa [h0] using (hpo L Ω F t hb hg C r d₀ d a₀ a hs b w hw hwu q hq).2 i

end Arithmetic.FunctionFieldCurves.AutomorphismAge
