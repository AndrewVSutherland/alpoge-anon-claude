module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.AevalDistinct

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial

namespace MvPolynomialLawCondition
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : MvPolynomialGroupMapIdDualNumberData ρ)

def idealMvPolynomial_21 (ρ : ι → MvPolynomial (Fin (r + 1)) k) (b b' : Fin (r + 1)) :
    Ideal (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :=
  Ideal.span ({X (Sum.inl b) - 1, X (Sum.inr b') - 1} ∪ Set.range (fun i => rename Sum.inl (ρ i)) ∪
    Set.range (fun i => rename Sum.inr (ρ i)))

theorem mvPolynomialEqIdeal (I : Ideal (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k)) (q) :
    aeval (fun v => Ideal.Quotient.mk I (X v)) q = Ideal.Quotient.mk I q :=
  (DFunLike.congr_fun (aeval_unique (Ideal.Quotient.mkₐ k I)) q).symm

theorem relativeInequalityAtGtIdeal {b b' : Fin (r + 1)} (hb : T.CommGroupTopologicalSpaceOpenData b) :
    ∃ P : T.Pt (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k ⧸ idealMvPolynomial_21 ρ b b'),
      T.RelativeInequalityAt P b fun l => Ideal.Quotient.mk _ (X (Sum.inl l)) := by
  refine T.existsRelativeInequalityAt hb ?_ fun i => ?_
  · rw [← map_one (Ideal.Quotient.mk (idealMvPolynomial_21 ρ b b')), Ideal.Quotient.eq]
    exact Ideal.subset_span (Or.inl (Or.inl (Or.inl rfl)))
  · rw [show (fun l => Ideal.Quotient.mk (idealMvPolynomial_21 ρ b b') (X (Sum.inl l))) =
      (fun v => Ideal.Quotient.mk (idealMvPolynomial_21 ρ b b') (X v)) ∘ Sum.inl from rfl, ← aeval_rename, mvPolynomialEqIdeal,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))

theorem relativeInequalityAtGtIdeal_2 {b b' : Fin (r + 1)} (hb' : T.CommGroupTopologicalSpaceOpenData b') :
    ∃ Q : T.Pt (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k ⧸ idealMvPolynomial_21 ρ b b'),
      T.RelativeInequalityAt Q b' fun l => Ideal.Quotient.mk _ (X (Sum.inr l)) := by
  refine T.existsRelativeInequalityAt hb' ?_ fun i => ?_
  · rw [← map_one (Ideal.Quotient.mk (idealMvPolynomial_21 ρ b b')), Ideal.Quotient.eq]
    exact Ideal.subset_span (Or.inl (Or.inl (Or.inr rfl)))
  · rw [show (fun l => Ideal.Quotient.mk (idealMvPolynomial_21 ρ b b') (X (Sum.inr l))) =
      (fun v => Ideal.Quotient.mk (idealMvPolynomial_21 ρ b b') (X v)) ∘ Sum.inr from rfl, ← aeval_rename, mvPolynomialEqIdeal,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Or.inr ⟨i, rfl⟩)

def mvPolynomialInProof_21 (b b' : Fin (r + 1)) {L : Type} [Field L] [Algebra k L] (x y : Fin (r + 1) → L) (hx : x b = 1)
    (hy : y b' = 1) (aevalInProof_83 : ∀ i, aeval x (ρ i) = 0) (aevalInProof_88 : ∀ i, aeval y (ρ i) = 0) :
    (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k ⧸ idealMvPolynomial_21 ρ b b') →ₐ[k] L :=
  Ideal.Quotient.liftₐ _ (aeval (Sum.elim x y)) fun a ha => by
    have hle : idealMvPolynomial_21 ρ b b' ≤ RingHom.ker (aeval (Sum.elim x y) : _ →ₐ[k] L) := by
      refine Ideal.span_le.mpr ?_
      rintro t (((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · simp [hx]
      · simp [hy]
      · simp [aeval_rename, aevalInProof_83]
      · simp [aeval_rename, aevalInProof_88]
    exact hle ha

theorem relativeInequalityAt_4 {L : Type} [Field L] [Algebra k L] {P : T.Pt L} {x : Fin (r + 1) → L} (h : T.SrcCompatAevalIffTgtData P x)
    {b : Fin (r + 1)} (hb : T.CommGroupTopologicalSpaceOpenData b) (hxb : x b ≠ 0) : T.RelativeInequalityAt P b ((x b)⁻¹ • x) := by
  obtain ⟨j, hj, hP⟩ := h
  have h' := T.smul (u := x j / x b) hb hP (by rw [Pi.smul_apply, smul_eq_mul]; field_simp)
  convert h' using 1
  ext l
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

theorem quotientInProof {L : Type} [Field L] [Algebra k L] {P : T.Pt L} {j : Fin (r + 1)} {v : Fin (r + 1) → L}
    (h : T.RelativeInequalityAt P j v) {u : L} (hu : u ≠ 0) : T.SrcCompatAevalIffTgtData P (u • v) := by
  have hvImpl : v j = 1 := (T.relativeInequalityAtIff h).1
  refine ⟨j, by simp [hvImpl, hu], ?_⟩
  convert h using 1
  ext l
  simp [hvImpl, hu]

end MvPolynomialLawCondition
end Corollaries.LogCotangent
