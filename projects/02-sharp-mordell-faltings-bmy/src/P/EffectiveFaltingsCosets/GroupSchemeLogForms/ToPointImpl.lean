module
public import P.EffectiveFaltingsCosets.GroupSchemeLogForms.MvPolynomial

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial TrivSqZeroExt

namespace LiftPairCondition
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : MvPolynomialGroupMapIdDualNumberData ρ)
  {L : Type} [Field L] [Algebra k L]

theorem aevalEqAlgebraMap_2 {R : Type} [CommRing R] [Algebra k R] {φ : MvPolynomial (Fin (r + 1)) k}
    {n : ℕ} (h : φ.IsHomogeneous n) (c : R) (x : Fin (r + 1) → R) : aeval (c • x) φ = c ^ n * aeval x φ := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl := h (mem_support_iff.mp hd)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at hdegImpl
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

theorem aevalEqInl {R : Type} [CommRing R] [Algebra k R] (x y : Fin (r + 1) → R) (p : MvPolynomial (Fin (r + 1)) k) :
    aeval (fun l => (inl (x l) + inr (y l) : DualNumber R)) p =
      inl (aeval x p) + inr (∑ l, y l * aeval x (pderiv l p)) := by
  induction p using MvPolynomial.induction_on with
  | C a => ext <;> simp [algebraMap_eq_inl']
  | add p q hp hq =>
    rw [map_add, hp, hq]
    ext <;> simp [mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, hp, aeval_X]
    ext
    · simp
    · simp only [snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr, smul_eq_mul, op_smul_eq_mul,
        Derivation.leibniz, pderiv_X, map_add, map_mul, aeval_X, Pi.single_apply, mul_add, Finset.sum_add_distrib]
      simp [Finset.mul_sum, Finset.sum_mul, mul_comm, mul_left_comm, add_comm]

theorem constInProof_3 {P : T.Pt L} {x : Fin (r + 1) → L} (h : T.SrcCompatAevalIffTgtData P x) {u : L} (hu : u ≠ 0) : T.SrcCompatAevalIffTgtData P (u • x) := by
  obtain ⟨j, hj, hP⟩ := h
  refine ⟨j, by simp [hj, hu], ?_⟩
  convert hP using 1
  ext l
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

theorem oneNeZeroInProof_3 {P : T.Pt L} {j : Fin (r + 1)} {v : Fin (r + 1) → L} (h : T.RelativeInequalityAt P j v) : T.SrcCompatAevalIffTgtData P v := by
  simpa using MvPolynomialLawCondition.quotientInProof T h one_ne_zero

theorem uDistinct_2 {P : T.Pt L} {x y : Fin (r + 1) → L} (hx : T.SrcCompatAevalIffTgtData P x) (hy : T.SrcCompatAevalIffTgtData P y) :
    ∃ u : L, u ≠ 0 ∧ y = u • x := by
  obtain ⟨j, hj, hPj⟩ := hx
  obtain ⟨i, hi, hPi⟩ := hy
  have h := T.hXIdentity hPj hPi
  have hxi : x i ≠ 0 := by
    intro h0
    have := congrFun h j
    simp [h0, hj] at this
  refine ⟨y i / x i, div_ne_zero hi hxi, ?_⟩
  ext l
  have hl := congrFun h l
  simp only [Pi.smul_apply, smul_eq_mul] at hl ⊢
  rw [show x l = x j * ((x j)⁻¹ * x l) by field_simp, hl]
  field_simp

theorem pEqQ_7 {P Q : T.Pt L} {x : Fin (r + 1) → L} (hP : T.SrcCompatAevalIffTgtData P x) (hQ : T.SrcCompatAevalIffTgtData Q x) : P = Q := by
  obtain ⟨j, hj, hPj⟩ := hP
  exact T.ext hPj (MvPolynomialLawCondition.relativeInequalityAt_4 T hQ (T.rangeInProof hPj) hj)

variable {ω : LogForms ρ}

theorem mvPolynomialIdentity_10 (hρ : Homogeneous ρ) (hΛ : ∀ b, ω.Λ b = ∅) (P : T.Pt L) :
    ∃ (P' : ω.Point L) (x : Fin (r + 1) → L), P'.SrcCompatAevalIffTgtData x ∧ T.SrcCompatAevalIffTgtData P x := by
  obtain ⟨j, x, hx⟩ := T.cover P
  have h1 := T.relativeInequalityAtIff hx
  obtain ⟨P', hP'⟩ := LogForms.Point.existsPoint (ω := ω) hρ h1.2 ⟨j, hΛ j, by simp [h1.1]⟩
  exact ⟨P', x, hP', oneNeZeroInProof_3 T hx⟩

def toPointImpl (hρ : Homogeneous ρ) (hΛ : ∀ b, ω.Λ b = ∅) (P : T.Pt L) : ω.Point L :=
  (mvPolynomialIdentity_10 T hρ hΛ P).choose

theorem iffPointConst (hρ : Homogeneous ρ) (hΛ : ∀ b, ω.Λ b = ∅) (P : T.Pt L) (x : Fin (r + 1) → L) :
    (toPointImpl T hρ hΛ P).SrcCompatAevalIffTgtData x ↔ T.SrcCompatAevalIffTgtData P x := by
  obtain ⟨x₀, h1, h2⟩ := (mvPolynomialIdentity_10 T hρ hΛ P).choose_spec
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := LogForms.Point.SrcCompatAevalIffTgtData.existsAlgebraMapRange h1 h
    exact constInProof_3 T h2 hu
  · obtain ⟨u, hu, rfl⟩ := uDistinct_2 T h2 h
    exact h1.smul hu

theorem bijectiveInProof_8 (hρ : Homogeneous ρ) (hΛ : ∀ b, ω.Λ b = ∅) (hT : ∀ j, T.CommGroupTopologicalSpaceOpenData j) :
    Function.Bijective (toPointImpl (L := L) T hρ hΛ) := by
  refine ⟨fun P Q hPQ => ?_, fun P' => ?_⟩
  · obtain ⟨x, h1, h2⟩ := (mvPolynomialIdentity_10 T hρ hΛ P).choose_spec
    have h3 : (toPointImpl T hρ hΛ Q).SrcCompatAevalIffTgtData x := hPQ ▸ h1
    exact pEqQ_7 T h2 ((iffPointConst T hρ hΛ Q x).mp h3)
  · have hrep := LogForms.Point.repInProof P'
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hrep.lamNeZero
    have hj' : P'.1.rep j ≠ 0 := hj
    have hvImpl := hrep.smul (inv_ne_zero hj')
    obtain ⟨P, hP⟩ := T.existsRelativeInequalityAt (hT j) (by simp [hj']) (hvImpl.aevalIffEval hρ)
    refine ⟨P, LogForms.Point.SrcCompatAevalIffTgtData.ext ((iffPointConst T hρ hΛ P _).mpr (oneNeZeroInProof_3 T hP)) hvImpl⟩

def toAffinePoint_23 (hρ : Homogeneous ρ) (hΛ : ∀ b, ω.Λ b = ∅) (hT : ∀ j, T.CommGroupTopologicalSpaceOpenData j) : T.Pt L ≃ ω.Point L :=
  Equiv.ofBijective _ (bijectiveInProof_8 T hρ hΛ hT)

theorem iffHj (hρ : Homogeneous ρ) (hΛ : ∀ b, ω.Λ b = ∅) (hT : ∀ j, T.CommGroupTopologicalSpaceOpenData j) (P : T.Pt L)
    (x : Fin (r + 1) → L) : (toAffinePoint_23 T hρ hΛ hT P).SrcCompatAevalIffTgtData x ↔ T.SrcCompatAevalIffTgtData P x :=
  iffPointConst T hρ hΛ P x

end LiftPairCondition
end Corollaries.LogCotangent
