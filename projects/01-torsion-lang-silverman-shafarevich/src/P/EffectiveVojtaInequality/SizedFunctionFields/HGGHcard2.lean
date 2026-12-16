module
public import P.ThetaNullHeights.SymmetricForms.Below
public import P.EffectiveVojtaInequality.SizedFunctionFields.RingHomKer
public import P.EffectiveVojtaInequality.SizedFunctionFields.AevalIff
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Arithmetic2

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight
open MvPolynomial Matrix Arithmetic.V.EffectiveForm

namespace LiftBelowConditionCondition_3

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private def matrixDependent (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ) : Matrix ι ι (MvPolynomial ι ℤ) :=
  Matrix.of fun i l => if i ∈ T then if i = l then 1 else 0 else pderiv l (ρ i)

private lemma aevalIff_43 {F : Type} [Field F] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ) (x v : ι → F) :
    (aeval x).mapMatrix (matrixDependent T ρ) *ᵥ v = 0 ↔
      (∀ l ∈ T, v l = 0) ∧ ∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0 := by
  simp only [_root_.funext_iff, Matrix.mulVec, dotProduct, matrixDependent, AlgHom.mapMatrix_apply,
    Matrix.map_apply]
  refine ⟨fun h => ⟨fun l hl => by simpa [hl] using h l, fun i hi => by
    simpa [hi, mul_comm] using h i⟩, fun ⟨h₁, h₂⟩ i => ?_⟩
  by_cases hi : i ∈ T
  · simpa [hi] using h₁ i hi
  · simpa [hi, mul_comm] using h₂ i hi

private lemma aevalNeZero_10 {F : Type} [Field F] {T : Finset ι} {ρ : ι → MvPolynomial ι ℤ}
    {x : ι → F} (hx : AevalPderivCondition T ρ x) : aeval x (matrixDependent T ρ).det ≠ 0 := by
  rw [AlgHom.map_det, Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  rintro ⟨v, hvImpl, hM⟩
  have key := (aevalIff_43 T ρ x v).1 hM
  exact hvImpl (hx.2 v key.1 key.2)

private theorem mvPolynomialIdentity_9 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)
    (x : ι → K) (q : MvPolynomial ι ℤ) : D (aeval x q) = ∑ l, aeval x (pderiv l q) * D (x l) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, map_add, pderiv_X, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, Pi.single_apply]
    simp [mul_comm, mul_left_comm]

private theorem dEqZero_19 {K : Type} [Field K] [CharZero K] {w : ι → K}
    (hw : gen w = ⊤) (D : Derivation ℚ K K) (hD : ∀ l, D (w l) = 0) : D = 0 := by
  refine Derivation.ext fun a => ?_
  rw [Derivation.zero_apply]
  have ha : a ∈ gen w := hw ▸ IntermediateField.mem_top
  induction ha using IntermediateField.adjoin_induction with
  | mem b hb => obtain ⟨l, rfl⟩ := hb; exact hD l
  | algebraMap q => exact D.map_algebraMap q
  | add b c _ _ hb hc => rw [map_add, hb, hc, add_zero]
  | inv b _ hb => rw [Derivation.leibniz_inv, hb, smul_zero]
  | mul b c _ _ hb hc => rw [Derivation.leibniz, hb, hc, smul_zero, smul_zero, add_zero]

private theorem dEqZero {K : Type} [Field K] [CharZero K] {T : Finset ι}
    {ρ : ι → MvPolynomial ι ℤ} {w : ι → K} (hgen : gen w = ⊤) (hw : AevalPderivCondition T ρ w)
    (D : Derivation ℚ K K) (hD : ∀ l ∈ T, D (w l) = 0) : D = 0 := by
  have hvImpl : (fun l => D (w l)) = 0 := hw.2 _ hD fun i hi => by
    have h := congrArg D (hw.1 i hi)
    rw [map_zero, mvPolynomialIdentity_9] at h
    rw [← h]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  exact dEqZero_19 hgen D fun l => congrFun hvImpl l

private theorem isIntegralDistinct_2 {K : Type} [Field K] [CharZero K] {κ : Type} [Finite κ] [DecidableEq κ]
    {y : κ → K} (hy : IsTranscendenceBasis ℚ y) :
    ∃ D : κ → Derivation ℚ K K, ∀ i j, D i (y j) = if i = j then 1 else 0 := by
  have := Fintype.ofFinite κ
  let e := Fintype.equivFin κ
  have hy' : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) (y ∘ e.symm) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ _).1 ((isTranscendenceBasis_equiv e.symm).2 hy)
  obtain ⟨D, -, hD⟩ := Arithmetic.V.DerivationCharZeroTheory.dualCondition K ⊥ _ (y ∘ e.symm) hy'
  refine ⟨fun i => D (e i), fun i j => ?_⟩
  simpa [e.injective.eq_iff] using hD (e i) (e j)

private theorem isTranscendenceBasisInProof_2 {K : Type} [Field K] [CharZero K] {T : Finset ι}
    {ρ : ι → MvPolynomial ι ℤ} {w : ι → K} (hgen : gen w = ⊤) (hw : AevalPderivCondition T ρ w)
    (hind : AlgebraicIndependent ℚ fun t : T => w t) : IsTranscendenceBasis ℚ fun t : T => w t := by
  classical
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range w)) K := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top,
      show IntermediateField.adjoin ℚ _ = ⊤ from hgen, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨u, hsuImpl, tendstoAtTop_26, hu⟩ := exists_isTranscendenceBasis_between (R := ℚ)
    (Set.range fun t : T => w t) (Set.range w) (by rintro _ ⟨t, rfl⟩; exact ⟨t, rfl⟩)
    hind.to_subtype_range
  have : Finite u := (Set.finite_range w).subset tendstoAtTop_26
  obtain ⟨D, hD⟩ := isIntegralDistinct_2 hu
  have maxInProof_112 : u = Set.range fun t : T => w t := by
    refine Set.Subset.antisymm (fun a ha => ?_) hsuImpl
    by_contra hna
    have h0 := dEqZero hgen hw (D ⟨a, ha⟩) fun l hl => ?_
    · simpa [h0] using hD ⟨a, ha⟩ ⟨a, ha⟩
    · refine (hD ⟨a, ha⟩ ⟨w l, hsuImpl ⟨⟨l, hl⟩, rfl⟩⟩).trans (ite_eq_right_iff.2 fun h => ?_)
      exact absurd ⟨⟨l, hl⟩, (congrArg Subtype.val h).symm⟩ hna
  subst maxInProof_112
  exact (isTranscendenceBasis_subtype_range hind.injective).1 hu

private theorem matrixEqAeval_6 {K : Type} [Field K] [CharZero K] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ) (w : ι → K) (hw : ∀ i ∉ T, aeval w (ρ i) = 0)
    (D : Derivation ℚ K K) {t : ι} (ht : t ∈ T) (hD : ∀ l ∈ T, D (w l) = if l = t then 1 else 0) :
    (aeval w).mapMatrix (matrixDependent T ρ) *ᵥ (fun l => D (w l)) = Pi.single t 1 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, matrixDependent, AlgHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.of_apply, Pi.single_apply]
  by_cases hi : i ∈ T
  · simp [hi, hD i hi]
  · have h := congrArg D (hw i hi)
    rw [map_zero, mvPolynomialIdentity_9] at h
    simpa [hi, show i ≠ t from fun h => hi (h ▸ ht)] using h

private theorem aevalIdentity_440 {K : Type} [Field K] [CharZero K] (T : Finset ι)
    (ρ : ι → MvPolynomial ι ℤ) (w : ι → K) (hw : ∀ i ∉ T, aeval w (ρ i) = 0)
    (D : Derivation ℚ K K) {t : ι} (ht : t ∈ T) (hD : ∀ l ∈ T, D (w l) = if l = t then 1 else 0)
    (l : ι) : aeval w (matrixDependent T ρ).det * D (w l) = aeval w ((matrixDependent T ρ).adjugate l t) := by
  have h := congrArg (fun u => ((aeval w).mapMatrix (matrixDependent T ρ)).adjugate *ᵥ u)
    (matrixEqAeval_6 T ρ w hw D ht hD)
  simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_single_one, Matrix.col_apply] at h
  have hl := congrFun h l
  rw [← AlgHom.map_adjugate] at hl
  rw [AlgHom.map_det]
  simpa [Matrix.col_apply] using hl

private theorem aevalIdentity_49 {J : Type} (d : MvPolynomial ι ℤ) (a : J → MvPolynomial ι ℤ)
    (f : MvPolynomial (ι ⊕ J) ℤ) :
    ∃ (N : ℕ) (g : MvPolynomial ι ℤ), ∀ (L : Type) [CommRing L] (z : ι → L) (u : J → L),
      (∀ j, aeval z d * u j = aeval z (a j)) → aeval z d ^ N * aeval (Sum.elim z u) f = aeval z g := by
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, fun L _ z u _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨N, g, hg⟩ := hp
    obtain ⟨N', g', hg'⟩ := hq
    refine ⟨N + N', d ^ N' * g + d ^ N * g', fun L _ z u hu => ?_⟩
    rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, ← hg L z u hu, ← hg' L z u hu]
    ring
  | mul_X p i hp =>
    obtain ⟨N, g, hg⟩ := hp
    rcases i with l | j
    · refine ⟨N, g * X l, fun L _ z u hu => ?_⟩
      rw [map_mul, aeval_X, map_mul, aeval_X, ← hg L z u hu, Sum.elim_inl]
      ring
    · refine ⟨N + 1, g * a j, fun L _ z u hu => ?_⟩
      rw [map_mul, aeval_X, map_mul, ← hg L z u hu, ← hu j, Sum.elim_inr]
      ring

private theorem specialisesElim_2 {K F J : Type} [Field K] [Field F] {w : ι → K} {x : ι → F}
    (hwx : Specialises w x) (d : MvPolynomial ι ℤ) (a : J → MvPolynomial ι ℤ) (hd : aeval x d ≠ 0)
    (u : J → K) (u' : J → F) (hu : ∀ j, aeval w d * u j = aeval w (a j))
    (hu' : ∀ j, aeval x d * u' j = aeval x (a j)) : Specialises (Sum.elim w u) (Sum.elim x u') := by
  intro f hf
  obtain ⟨N, g, hg⟩ := aevalIdentity_49 d a f
  have h1 : aeval w g = 0 := by rw [← hg K w u hu, hf, mul_zero]
  have h2 := hg F x u' hu'
  rw [hwx g h1] at h2
  exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hd)

private theorem exceptionalInProof {σ L : Type} [CommRing L] {e e' : ℕ} {z : σ → L} (h : e ≤ e')
    (he : Exceptional e z) : Exceptional e' z :=
  let ⟨H, h0, hb, hz⟩ := he
  ⟨H, h0, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

end LiftBelowConditionCondition_3

open LiftBelowConditionCondition_3 in
public theorem hGGHcard_5 : LiftBelowConditionCondition_3 := by
  intro G G' hGG' hT s ι F _ _ _ _ T ρ x a₀ hcard hρ hx hx₀
  obtain ⟨⟨⟨-, -, -, -, -, -, -, -, hnorm, hetale, -, -⟩, -⟩, -⟩ := hT
  obtain ⟨K, _, _, w, hgen, hwx, hLe_83, hind⟩ := Arithmetic.V.EffectiveForm.Field.ringHomKer ι F T ρ x hx
  have hArithmeticIdentity_35 : AevalPderivCondition T ρ w := Arithmetic.V.EffectiveForm.Field.aevalIff_11 ι K F T ρ w x hwx hLe_83 hx
  let E : FieldCharZeroCharZeroQuotData := FieldCharZeroCharZeroQuotData.mk K T (fun t : T => w t) hind
  have hsize : ∀ l, AlgOfSize (G s) E.y (w l) := hetale s ι K T ρ w hcard (fun i _ => hρ i) hArithmeticIdentity_35
  have hMvPolynomialEqZero : G s ≤ G' s := hGG'.le (i := 1) le_rfl (by norm_num)
  have hs : s ≤ G' s := (hGG'.1.valuationStrictBound_2 s).le.trans hMvPolynomialEqZero
  by_cases h1 : w a₀ = 1
  · right
    obtain ⟨aevalEqPolynomial, hderImpl⟩ := isIntegralDistinct_2 (isTranscendenceBasisInProof_2 hgen hArithmeticIdentity_35 hind)
    have hdx := aevalNeZero_10 hx
    refine ⟨K, inferInstance, inferInstance, w, hind, aevalEqPolynomial,
      fun t l => aeval x ((matrixDependent T ρ).adjugate l t) * (aeval x (matrixDependent T ρ).det)⁻¹,
      ⟨⟨(Fintype.card_le_of_injective _ Subtype.val_injective).trans (hcard.trans hs),
        hcard.trans hs, fun l => exceptionalInProof hMvPolynomialEqZero (hsize l)⟩, h1, rfl, hderImpl, ?_⟩⟩
    refine specialisesElim_2 hwx (matrixDependent T ρ).det
      (fun q : T × ι => (matrixDependent T ρ).adjugate q.2 q.1) hdx _ _ (fun q => ?_) (fun q => ?_)
    · refine aevalIdentity_440 T ρ w hLe_83 (aevalEqPolynomial q.1) q.1.2 (fun l hl => ?_) q.2
      refine (hderImpl q.1 ⟨l, hl⟩).trans ?_
      split_ifs with h₁ h₂ h₂
      · rfl
      · exact absurd (congrArg Subtype.val h₁).symm h₂
      · exact absurd (Subtype.ext h₂.symm) h₁
      · rfl
    · change aeval x (matrixDependent T ρ).det * (aeval x ((matrixDependent T ρ).adjugate q.2 q.1) *
        (aeval x (matrixDependent T ρ).det)⁻¹) = _
      rw [mul_comm, mul_assoc, inv_mul_cancel₀ hdx, mul_one]
  · left
    have hb : Bounded (G s) (X a₀ + C (-1) : MvPolynomial ι ℤ) := by
      have hL := boundedDegree_2 ι ι 1 1 (X a₀) (C (-1))
      have h2 : Bounded 2 (X a₀ + C (-1) : MvPolynomial ι ℤ) :=
        hL.2.2.2.2.2.1 (hL.2.2.1 a₀) (hL.2.2.2.1 (-1) (by norm_num))
      exact ⟨h2.1.trans (by have := hGG'.1.addBound_4 s; omega),
        h2.2.trans (Nat.pow_le_pow_right (by norm_num) (by have := hGG'.1.addBound_4 s; omega))⟩
    obtain ⟨H, hH0, boundedDegree_138, hH⟩ := hnorm E (G s) ι w Subtype.val _ rfl hsize hb (by
      simpa [sub_eq_zero, add_neg_eq_zero] using h1)
    exact exceptionalInProof (hGG'.le (i := 2) le_rfl (by norm_num))
      ⟨H, hH0, boundedDegree_138, hH F x hwx (by simp [hx₀])⟩

end Arithmetic.AbelianHeights.ThetaNullHeight
