import P.EffectiveLogDerivatives.TangentVectorBounds.Chart2
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
import P.EffectiveVojtaInequality.IteratedDerivatives.MvPolynomialIdentity
import P.EffectiveLogDerivatives.TangentVectorBounds.HvTangent

noncomputable section

namespace Arithmetic.TangentVectorBounds

open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives
open Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory (valueEqZero_2 algebraMapInProof_2 algebraMapEqSum)
open Arithmetic.Variants.LogDerivativeLemmas.Field.MatrixTranslateIsSymmPhaseCases.CoeEtaCoeSubtypeTheory (mvPolynomialIdentity_16 arithmeticPointEq)

namespace DerivationPointCondition

theorem boundedDegree {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem exceptionalInProof {σ R : Type} [CommRing R] {e e' : ℕ} (h : e ≤ e') {t : σ → R}
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, h0, hb, he⟩ := ht
  exact ⟨H, h0, boundedDegree h hb, he⟩

theorem algOfSize {τ K : Type} [CommRing K] {e e' : ℕ} (h : e ≤ e') {y : τ → K} {x : K}
    (hx : AlgOfSize e y x) : AlgOfSize e' y x :=
  exceptionalInProof h hx

theorem algOfSize_2 {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize 1 y 0 :=
  ⟨X none, X_ne_zero _, (boundedDegree_2 (Option τ) Empty 0 0 0 0).2.2.1 none, by simp⟩

theorem boundedDegreeMvPolynomial_2 {σ : Type} (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  simpa using (boundedDegree_2 σ σ g 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

theorem eqOrNeInvZeroEq {K F : Type} [Field K] [Field F] (z : PointImpl K F) {f : K} (hf : f ∈ z.A) (hi : f⁻¹ ∈ z.A)
    (h0 : f ≠ 0) : z.val f⁻¹ = (z.val f)⁻¹ ∧ z.val f ≠ 0 := by
  have h1 : z.val f * z.val f⁻¹ = 1 := by
    rw [← algebraMapInProof_2 z hf hi, mul_inv_cancel₀ h0, Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.valuationEqOne]
  exact ⟨eq_inv_of_mul_eq_one_right h1, left_ne_zero_of_mul_eq_one h1⟩

theorem mvPolynomialIdentity_9 {K σ : Type} [Field K] [CharZero K] [Fintype σ] (D : Derivation ℚ K K) (x : σ → K)
    (P : MvPolynomial σ ℤ) : D (aeval x P) = ∑ j, aeval x (pderiv j P) * D (x j) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : D (a : K) = 0 := by
      rw [show (a : K) = algebraMap ℚ K (a : ℚ) by simp]
      exact D.map_algebraMap _
    simp [this]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) = D (x i) := by
      simp [pderiv_X, Pi.single_apply]
    have hsum : ∑ j, aeval x (pderiv j (p * X i)) * D (x j) = x i * ∑ j, aeval x (pderiv j p) * D (x j) +
        aeval x p * ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, aeval_X]
      ring
    rw [hsum, hX, ← hp, map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem sumIdentity_9 {K τ : Type} [Field K] [CharZero K] [Fintype τ] (c : τ → K)
    (D : τ → Derivation ℚ K K) (u : K) : (∑ a, c a • D a) u = ∑ a, c a * D a u := by
  simp

theorem isIntegralDistinct_2 (dual : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5) {K : Type} [Field K] [CharZero K] {n : ℕ} {v : Fin n → K}
    (hvImpl : AlgebraicIndependent ℚ v) :
    ∃ δ : Fin n → Derivation ℚ K K, ∀ t s, δ t (v s) = if t = s then 1 else 0 := by
  classical
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range v) hvImpl.to_subtype_range
  have hbot := (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).1 ht
  obtain ⟨D, -, hD⟩ := dual K ⊥ t ((↑) : t → K) hbot
  refine ⟨fun i => D ⟨v i, hst ⟨i, rfl⟩⟩, fun i j => ?_⟩
  rw [hD ⟨v i, hst ⟨i, rfl⟩⟩ ⟨v j, hst ⟨j, rfl⟩⟩]
  simp [Subtype.ext_iff, hvImpl.injective.eq_iff]

theorem ofComplexIdentity (ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3) (E : FieldCharZeroCharZeroQuotData) [DecidableEq E.τ] (D : E.τ → Derivation ℚ E.K E.K)
    (hy : IsTranscendenceBasis ℚ E.y) (hD : ∀ i j, D i (E.y j) = if i = j then 1 else 0)
    (d : Derivation ℚ E.K E.K) : d = ∑ a, d (E.y a) • D a := by
  classical
  have hbot := (Algebra.IsIntegral.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ E.K)).1 hy
  refine sub_eq_zero.1 (ext E.K ⊥ E.K E.τ E.y hbot _ (fun q hq => ?_) fun j => ?_)
  · obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hq
    rw [Derivation.sub_apply, sumIdentity_9]
    simp only [Derivation.map_algebraMap, mul_zero, Finset.sum_const_zero, sub_zero]
  · rw [Derivation.sub_apply, sumIdentity_9]
    simp [hD]

theorem cardLePow {G G' : ℕ → ℕ} (hL : Lift G G') {g k x : ℕ} (hk : k ≤ 98) (hx : x ≤ G^[k] g) : G x ≤ G' g :=
  hL.le (hL.1.powBoundInProof_4 hx) (by omega)

end DerivationPointCondition

open DerivationPointCondition in
theorem dualBGt_2 : LiftHeightTransferCondition_11 := by
  intro dual ext G G' hL bGt cramer E _ g ι F _ _ x D z hy hD hF hgen
  obtain ⟨algOfSizeNatAbs, mvPolynomialDistinct, dependent, -, -, -, -, deriv, -⟩ := bGt
  obtain ⟨hτ, -, hx⟩ := hF
  have hG := hL.1
  have isAlgebraicInProof_2 : ∀ {f : E.K} {e : ℕ}, AlgOfSize e E.y f → e ≤ G' g → f ∈ z.A :=
    fun hf he => hgen _ (algOfSize he hf)
  have hz0Impl := algOfSize_2 E.y
  have h12 : G 1 ≤ G^[2] g := hG.powBoundInProof_4 (i := 1) (Nat.one_le_of_lt (hG.valuationStrictBound_2 g))
  have hint : ∀ m : ℤ, m.natAbs ≤ 2 ^ 1 → AlgOfSize (G^[2] g) E.y (m : E.K) :=
    fun m hm => algOfSize h12 ((algOfSizeNatAbs E 1 0 0 hz0Impl hz0Impl).2.2.2.2.2 m hm)
  have h1 : AlgOfSize (G^[2] g) E.y (1 : E.K) := by simpa using hint 1 (by norm_num)
  have h0 : AlgOfSize (G^[2] g) E.y (0 : E.K) := by simpa using hint 0 (by norm_num)
  have hg2 : g ≤ G^[2] g := hG.bLePow 2 g
  have hDy : ∀ a, E.FamImpl (G^[2] g) fun i => D a (E.y i) := fun a =>
    ⟨hτ.trans hg2, hτ.trans hg2, fun i => by simp only [hD]; split_ifs; exacts [h1, h0]⟩
  have hDx : ∀ a l, AlgOfSize (G (G^[2] g)) E.y (D a (x l)) :=
    fun a l => deriv E (G^[2] g) (D a) (x l) (hDy a) (algOfSize hg2 (hx l))
  have hIsAlgebraicIdentity_26 : ∀ a l, D a (x l) ∈ z.A := fun a l => isAlgebraicInProof_2 (hDx a l) (cardLePow hL (k := 2) (by norm_num) le_rfl)
  have hIsAlgebraicIdentity_25 : ∀ l, x l ∈ z.A := fun l => isAlgebraicInProof_2 (hx l) (hL.le (x := g) (i := 0) le_rfl (by norm_num))
  have hIsTranscendenceBasisIff_2 : ∀ l, (x l)⁻¹ ∈ z.A := fun l =>
    isAlgebraicInProof_2 (algOfSizeNatAbs E g _ _ (hx l) (hx l)).2.2.2.1 (cardLePow hL (k := 0) (by norm_num) le_rfl)
  have hxA : ∀ l, x l ∈ z.A ∧ z.val (x l) = (z.val ∘ x) l := fun l => ⟨hIsAlgebraicIdentity_25 l, rfl⟩
  refine ⟨fun a l => ?_, fun a => ?_, ?_⟩
  ·
    by_cases hl : x l = 0
    · simp [hl, valueEqZero_2]
    · rw [div_eq_mul_inv, algebraMapInProof_2 z (hIsAlgebraicIdentity_26 a l) (hIsTranscendenceBasisIff_2 l), (eqOrNeInvZeroEq z (hIsAlgebraicIdentity_25 l) (hIsTranscendenceBasisIff_2 l) hl).1, div_eq_mul_inv]
  ·
    intro p hp hp0
    have hpx : aeval x p = 0 := by
      by_contra hNeInProof
      have hm := mvPolynomialIdentity_16 z x (z.val ∘ x) hxA p
      have heightLeFinrank : AlgOfSize (G g) E.y (aeval x p) :=
        (mvPolynomialDistinct E g ι).1 x _ hx ⟨p, 1, hp, boundedDegreeMvPolynomial_2 g, by simp, by simp⟩
      have hi : (aeval x p)⁻¹ ∈ z.A :=
        isAlgebraicInProof_2 (algOfSizeNatAbs E (G g) _ _ heightLeFinrank heightLeFinrank).2.2.2.1 (cardLePow hL (k := 1) (by norm_num) le_rfl)
      exact (eqOrNeInvZeroEq z hm.1 hi hNeInProof).2 (hm.2.trans hp0)
    have hc := mvPolynomialIdentity_9 (D a) x p
    rw [hpx, map_zero] at hc
    have hvImpl := congrArg z.val hc
    rw [valueEqZero_2 z, algebraMapEqSum z Finset.univ (fun l => aeval x (pderiv l p) * D a (x l))
      fun l _ => z.A.mul_mem (mvPolynomialIdentity_16 z x _ hxA (pderiv l p)).1 (hIsAlgebraicIdentity_26 a l)] at hvImpl
    refine Eq.trans ?_ hvImpl.symm
    simp only [differentiableOnGtFderiv]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [algebraMapInProof_2 z (mvPolynomialIdentity_16 z x _ hxA (pderiv l p)).1 (hIsAlgebraicIdentity_26 a l), (mvPolynomialIdentity_16 z x _ hxA (pderiv l p)).2,
      mul_comm]
  ·
    intro n hn T
    by_cases hind : AlgebraicIndependent ℚ (x ∘ T)
    · right
      obtain ⟨δ, hδ⟩ := isIntegralDistinct_2 dual hind
      have hLe_2 : ∀ t s, δ t (x (T s)) = if t = s then 1 else 0 := hδ
      have hg3 : g ≤ G (G^[2] g) := hg2.trans (hG.valuationStrictBound_2 _).le
      have aevalElim_16 : ∀ t, ∃ c : E.τ → E.K, ∀ s,
          ∑ a, z.val (D a (x (T s))) * z.val (c a) = if t = s then 1 else 0 := by
        intro t
        obtain ⟨c, hc, hcs⟩ := cramer E (G (G^[2] g)) ⊤ (Fin n) E.τ (fun s a => D a (x (T s)))
          (fun s => if t = s then 1 else 0) (hτ.trans hg3)
          (fun s => ⟨⟨IntermediateField.mem_top, by
            split_ifs
            exacts [algOfSize (hG.valuationStrictBound_2 _).le h1, algOfSize (hG.valuationStrictBound_2 _).le h0]⟩,
            fun a => ⟨IntermediateField.mem_top, hDx a (T s)⟩⟩)
          ⟨fun a => δ t (E.y a), fun s => by
            show ∑ a, D a (x (T s)) * δ t (E.y a) = if t = s then 1 else 0
            have h := DFunLike.congr_fun (ofComplexIdentity ext E D hy hD (δ t)) (x (T s))
            rw [hLe_2 t s, sumIdentity_9] at h
            rw [h]
            exact Finset.sum_congr rfl fun a _ => mul_comm _ _⟩
        have hIsTranscendenceBasisIff : ∀ a, c a ∈ z.A := fun a =>
          isAlgebraicInProof_2 (hc a).2 (cardLePow hL (k := 3) (by norm_num) (hG.powBoundInProof_4 le_rfl))
        refine ⟨c, fun s => ?_⟩
        have h2 : z.val (∑ a, D a (x (T s)) * c a) = z.val (if t = s then (1 : E.K) else 0) := congrArg z.val (hcs s)
        rw [arithmeticPointEq, algebraMapEqSum z Finset.univ (fun a => D a (x (T s)) * c a)
          fun a _ => z.A.mul_mem (hIsAlgebraicIdentity_26 a (T s)) (hIsTranscendenceBasisIff a)] at h2
        rw [← h2]
        exact Finset.sum_congr rfl fun a _ => (algebraMapInProof_2 z (hIsAlgebraicIdentity_26 a (T s)) (hIsTranscendenceBasisIff a)).symm
      choose c hc using aevalElim_16
      rw [Fintype.linearIndependent_iff]
      intro μ hμ t
      have h0Impl : ∀ a, ∑ s, μ s * z.val (D a (x (T s))) = 0 := fun a => by
        simpa [Finset.sum_apply] using congrFun hμ a
      calc μ t = ∑ s, μ s * (if t = s then 1 else 0) := by simp
        _ = ∑ s, μ s * ∑ a, z.val (D a (x (T s))) * z.val (c t a) :=
          Finset.sum_congr rfl fun s _ => by rw [hc t s]
        _ = ∑ a, (∑ s, μ s * z.val (D a (x (T s)))) * z.val (c t a) := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
        _ = 0 := by simp [h0Impl]
    · left
      obtain ⟨H, hH0, boundedDegree_138, hHe⟩ := dependent E g (Fin n) (x ∘ T) ⟨hτ, by simpa using hn, fun s => hx (T s)⟩ hind
      refine ⟨H, hH0, boundedDegree (hL.le (x := G g) (i := 1) le_rfl (by norm_num)) boundedDegree_138, ?_⟩
      have hm := mvPolynomialIdentity_16 z (x ∘ T) (z.val ∘ x ∘ T) (fun s => hxA (T s)) H
      exact hm.2.symm.trans (by rw [hHe, valueEqZero_2])

end Arithmetic.TangentVectorBounds
