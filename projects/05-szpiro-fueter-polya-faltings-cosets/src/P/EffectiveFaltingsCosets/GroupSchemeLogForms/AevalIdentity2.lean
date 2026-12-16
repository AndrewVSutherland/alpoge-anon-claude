module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.AevalEqLogValue
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.MvPolynomial

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial TrivSqZeroExt PrimeCharPCondition_21 LiftPairCondition

namespace MvPolynomialGroupMapIdDualNumberData
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : MvPolynomialGroupMapIdDualNumberData ρ)
  {L : Type} [Field L] [Algebra k L] {o : Fin (r + 1)} {e : Fin (r + 1) → k}
  {c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}


theorem aevalIdentity_311 (hρ : Homogeneous ρ) (groupInProof_3 : T.DualNumberRelativeInequalityAt o e c)
    {x y : Fin (r + 1) → L} (hxy : Arithmetic.AmpleCotangent.Tangent ρ x y) {b b' : Fin (r + 1)} (hb : x b ≠ 0)
    (hb' : x b' ≠ 0) (hc : T.CommGroupTopologicalSpaceOpenData b) (hc' : T.CommGroupTopologicalSpaceOpenData b') (a : Fin (r + 1)) :
    ∑ l, aeval ((x b)⁻¹ • x) (c a b l) * ((y l * x b - x l * y b) / x b ^ 2) =
      ∑ l, aeval ((x b')⁻¹ • x) (c a b' l) * ((y l * x b' - x l * y b') / x b' ^ 2) := by
  obtain ⟨-, hInlAlgHom⟩ := hxy
  let Z : Fin (r + 1) → DualNumber L := fun l => inl (x l) + inr (y l)
  have hZImpl : ∀ i, aeval Z (ρ i) = 0 := fun i => by
    rw [aevalEqInl, (hInlAlgHom i).1, (hInlAlgHom i).2]
    simp
  let s : Fin (r + 1) → DualNumber L := fun j => inl (x j)⁻¹ + inr (-y j / x j ^ 2)
  have hs : ∀ j, x j ≠ 0 → s j * Z j = 1 := fun j hj => by
    ext
    · simp [s, Z, hj]
    · simp only [s, Z, snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr, smul_eq_mul, op_smul_eq_mul,
        snd_one]
      field_simp
      ring
  have hsZ : ∀ j, x j ≠ 0 →
      s j • Z = fun l => inl (((x j)⁻¹ • x) l) + inr ((y l * x j - x l * y j) / x j ^ 2) := fun j hj => by
    funext l
    ext
    · simp [s, Z]
    · simp only [s, Z, Pi.smul_apply, smul_eq_mul, snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr,
        op_smul_eq_mul, snd_inl, snd_inr]
      field_simp
      ring
  have hLogEqS : ∀ j i, aeval (s j • Z) (ρ i) = 0 := fun j i => by
    obtain ⟨d, hd⟩ := hρ i
    rw [aevalEqAlgebraMap_2 hd, hZImpl, mul_zero]
  obtain ⟨P, hP⟩ := T.existsRelativeInequalityAt (x := s b • Z) (hc) (by simpa using hs b hb) (hLogEqS b)
  have hw : (s b' * Z b) * (s b • Z) b' = 1 := by
    calc (s b' * Z b) * (s b • Z) b' = (s b * Z b) * (s b' * Z b') := by simp only [Pi.smul_apply, smul_eq_mul]; ring
      _ = 1 := by rw [hs b hb, hs b' hb', one_mul]
  have hP' : T.RelativeInequalityAt P b' (s b' • Z) := by
    have h := T.smul (hc') hP hw
    have hIsIntegralIdentity_3 : (s b' * Z b) • s b • Z = s b' • Z := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination (s b' * Z l) * hs b hb
    rwa [hIsIntegralIdentity_3] at h
  have hu : ∀ i, aeval ((x b)⁻¹ • x) (ρ i) = 0 := fun i => by
    obtain ⟨d, hd⟩ := hρ i
    rw [aevalEqAlgebraMap_2 hd, (hInlAlgHom i).1, mul_zero]
  obtain ⟨Q, hQ⟩ := T.existsRelativeInequalityAt (x := (x b)⁻¹ • x) (hc) (by simp [hb]) hu
  have hQx : T.SrcCompatAevalIffTgtData Q x := by simpa [smul_smul, hb] using constInProof_3 T (oneNeZeroInProof_3 T hQ) hb
  have hQ' := MvPolynomialLawCondition.relativeInequalityAt_4 T hQx (hc') hb'
  have e1 := groupInProof_3 L b ((x b)⁻¹ • x) (fun l => (y l * x b - x l * y b) / x b ^ 2) P (T.map (inlAlgHom k L L) Q)
    (by rw [← hsZ b hb]; exact hP) (T.relativeInequalityAtIff_2 _ hQ)
  have e2 := groupInProof_3 L b' ((x b')⁻¹ • x) (fun l => (y l * x b' - x l * y b') / x b' ^ 2) P (T.map (inlAlgHom k L L) Q)
    (by rw [← hsZ b' hb']; exact hP') (T.relativeInequalityAtIff_2 _ hQ')
  simpa using congrArg TrivSqZeroExt.snd (congrFun (xEqY_13 T e1 e2) a)


end MvPolynomialGroupMapIdDualNumberData
end Corollaries.LogCotangent
