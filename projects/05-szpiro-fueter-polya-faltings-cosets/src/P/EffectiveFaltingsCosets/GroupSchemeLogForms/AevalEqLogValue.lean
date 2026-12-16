module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.ToPointImpl
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.DualNumberAlgebraMapEqInl

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial TrivSqZeroExt PrimeCharPCondition_21

namespace LiftPairCondition
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : MvPolynomialGroupMapIdDualNumberData ρ)
  {L : Type} [Field L] [Algebra k L] {o : Fin (r + 1)} {e : Fin (r + 1) → k}
  {c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}

theorem relativeInequalityAtGtInl_3 (groupInProof_3 : T.DualNumberRelativeInequalityAt o e c) {P : T.Pt L} {b : Fin (r + 1)} {x : Fin (r + 1) → L}
    (hP : T.RelativeInequalityAt P b x) (D : Derivation k L L) :
    T.RelativeInequalityAt (T.map (dualNumber_15 D) P - T.map (inlAlgHom k L L) P) o
      fun a => inl (algebraMap k L (e a)) + inr (∑ l, aeval x (c a b l) * D (x l)) :=
  groupInProof_3 L b x (fun l => D (x l)) _ _ (T.relativeInequalityAtIff_2 _ hP) (T.relativeInequalityAtIff_2 _ hP)

theorem aevalIdentity_88 (h0 : T.RelativeInequalityAt (0 : T.Pt k) o e) (ht : T.DualNumberRelativeInequalityAt_2 o e) (groupInProof_3 : T.DualNumberRelativeInequalityAt o e c)
    {P Q : T.Pt L} {b₁ b₂ b₃ : Fin (r + 1)} {x y z : Fin (r + 1) → L} (hx : T.RelativeInequalityAt P b₁ x) (hy : T.RelativeInequalityAt Q b₂ y)
    (hz : T.RelativeInequalityAt (P - Q) b₃ z) (a : Fin (r + 1)) (D : Derivation k L L) :
    ∑ l, aeval z (c a b₃ l) * D (z l) =
      ∑ l, aeval x (c a b₁ l) * D (x l) - ∑ l, aeval y (c a b₂ l) * D (y l) := by
  have h1 := relativeInequalityAtGtInl_2 T h0 ht (relativeInequalityAtGtInl_3 T groupInProof_3 hx D) (relativeInequalityAtGtInl_3 T groupInProof_3 hy D)
  have h2 := relativeInequalityAtGtInl_3 T groupInProof_3 hz D
  have h3 : T.map (dualNumber_15 D) (P - Q) - T.map (inlAlgHom k L L) (P - Q) =
      T.map (dualNumber_15 D) P - T.map (inlAlgHom k L L) P - (T.map (dualNumber_15 D) Q - T.map (inlAlgHom k L L) Q) := by
    rw [map_sub, map_sub]
    abel
  rw [h3] at h2
  simpa using congrArg TrivSqZeroExt.snd (congrFun (xEqY_13 T h2 h1) a)

theorem dEqZero (h0 : T.RelativeInequalityAt (0 : T.Pt k) o e) (groupInProof_3 : T.DualNumberRelativeInequalityAt o e c) {P : T.Pt L}
    {b : Fin (r + 1)} {x : Fin (r + 1) → L} (hP : T.RelativeInequalityAt P b x) (D : Derivation k L L)
    (hD : ∀ a, ∑ l, aeval x (c a b l) * D (x l) = 0) (l : Fin (r + 1)) : D (x l) = 0 := by
  have h1 := relativeInequalityAtGtInl_3 T groupInProof_3 hP D
  have h2 : T.map (dualNumber_15 D) P - T.map (inlAlgHom k L L) P = 0 :=
    xEqY_19 T h1 (relativeInequalityAtGtAlgebraMap T h0 (DualNumber L)) (by funext a; simp [hD, algebraMap_eq_inl'])
  rw [sub_eq_zero] at h2
  have h4 := T.relativeInequalityAtIff_2 (inlAlgHom k L L) hP
  rw [← h2] at h4
  have h3 := xEqY_13 T (T.relativeInequalityAtIff_2 (dualNumber_15 D) hP) h4
  simpa [dualNumberEqInl] using congrArg TrivSqZeroExt.snd (congrFun h3 l)

theorem linearIndependentIdentity (hρ : Homogeneous ρ) (hT : ∀ j, T.CommGroupTopologicalSpaceOpenData j) (groupInProof_3 : T.DualNumberRelativeInequalityAt o e c)
    {x y : Fin (r + 1) → L} (hxy : Arithmetic.AmpleCotangent.Tangent ρ x y) {b b' : Fin (r + 1)} (hb : x b ≠ 0)
    (hb' : x b' ≠ 0) (a : Fin (r + 1)) :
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
  obtain ⟨P, hP⟩ := T.existsRelativeInequalityAt (x := s b • Z) (hT b) (by simpa using hs b hb) (hLogEqS b)
  have hw : (s b' * Z b) * (s b • Z) b' = 1 := by
    calc (s b' * Z b) * (s b • Z) b' = (s b * Z b) * (s b' * Z b') := by simp only [Pi.smul_apply, smul_eq_mul]; ring
      _ = 1 := by rw [hs b hb, hs b' hb', one_mul]
  have hP' : T.RelativeInequalityAt P b' (s b' • Z) := by
    have h := T.smul (hT b') hP hw
    have hIsIntegralIdentity_3 : (s b' * Z b) • s b • Z = s b' • Z := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination (s b' * Z l) * hs b hb
    rwa [hIsIntegralIdentity_3] at h
  have hu : ∀ i, aeval ((x b)⁻¹ • x) (ρ i) = 0 := fun i => by
    obtain ⟨d, hd⟩ := hρ i
    rw [aevalEqAlgebraMap_2 hd, (hInlAlgHom i).1, mul_zero]
  obtain ⟨Q, hQ⟩ := T.existsRelativeInequalityAt (x := (x b)⁻¹ • x) (hT b) (by simp [hb]) hu
  have hQx : T.SrcCompatAevalIffTgtData Q x := by simpa [smul_smul, hb] using constInProof_3 T (oneNeZeroInProof_3 T hQ) hb
  have hQ' := MvPolynomialLawCondition.relativeInequalityAt_4 T hQx (hT b') hb'
  have e1 := groupInProof_3 L b ((x b)⁻¹ • x) (fun l => (y l * x b - x l * y b) / x b ^ 2) P (T.map (inlAlgHom k L L) Q)
    (by rw [← hsZ b hb]; exact hP) (T.relativeInequalityAtIff_2 _ hQ)
  have e2 := groupInProof_3 L b' ((x b')⁻¹ • x) (fun l => (y l * x b' - x l * y b') / x b' ^ 2) P (T.map (inlAlgHom k L L) Q)
    (by rw [← hsZ b' hb']; exact hP') (T.relativeInequalityAtIff_2 _ hQ')
  simpa using congrArg TrivSqZeroExt.snd (congrFun (xEqY_13 T e1 e2) a)

theorem aevalEqLogValue {M : ℕ} {cbImpl : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hc : ∀ l, (cbImpl l).IsHomogeneous M) (hradImpl : ∑ l, cbImpl l * X l = 0) {x y : Fin (r + 1) → L} {b : Fin (r + 1)}
    (hb : x b ≠ 0) :
    ∑ l, aeval ((x b)⁻¹ • x) (cbImpl l) * ((y l * x b - x l * y b) / x b ^ 2) = logValue M cbImpl ∅ b x y := by
  have h1 : ∑ l, aeval x (cbImpl l) * x l = 0 := by simpa using congrArg (aeval x) hradImpl
  have h2 : ∀ l, aeval ((x b)⁻¹ • x) (cbImpl l) * ((y l * x b - x l * y b) / x b ^ 2) =
      aeval x (cbImpl l) * y l / x b ^ (M + 1) - y b / x b ^ (M + 2) * (aeval x (cbImpl l) * x l) := fun l => by
    rw [aevalEqAlgebraMap_2 (hc l), inv_pow]
    field_simp
    ring
  simp only [h2, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, mul_zero, sub_zero, ← Finset.sum_div, logValue]
  simp

end LiftPairCondition
end Corollaries.LogCotangent
