module
public import P.VojtaSharpForm.JacobianHeightDescent.SizeDimCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Matrix Height
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition supportCoeff)
open Fintype (card)

namespace OneMatrixCondition

lemma submoduleMatrixRename {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {X b : ℕ}
    {p : MvPolynomial σ ℤ} (h : MatrixDerivationCondition X b p) : MatrixDerivationCondition X b (rename f p) := by
  classical
  refine ⟨(totalDegree_rename_le f p).trans h.1, le_of_eq_of_le ?_ h.2⟩
  unfold supportCoeff
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simp [coeff_rename_mapDomain f hf]

lemma mvPolynomialInProof_762 {τ : Type} (k : τ) {X b : ℕ} (hX : 2 ≤ X) (hb : 1 ≤ b) :
    MatrixDerivationCondition X b (MvPolynomial.X k - 1 : MvPolynomial τ ℤ) := by
  classical
  refine ⟨(totalDegree_sub _ _).trans ?_, ?_⟩
  · simp [totalDegree_X, hb]
  · have hsub : (MvPolynomial.X k - 1 : MvPolynomial τ ℤ).support ⊆ {Finsupp.single k 1, 0} := by
      intro e he
      rw [mem_support_iff] at he
      by_contra hNeInProof
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hNeInProof
      simp [coeff_X, coeff_one, Ne.symm hNeInProof.1, Ne.symm hNeInProof.2] at he
    have hcoeff : ∀ e, ((MvPolynomial.X k - 1 : MvPolynomial τ ℤ).coeff e).natAbs ≤ 1 := by
      intro e
      simp only [coeff_sub, coeff_X, coeff_one]
      split_ifs <;> simp_all
    calc supportCoeff (MvPolynomial.X k - 1 : MvPolynomial τ ℤ)
        ≤ ∑ e ∈ ({Finsupp.single k 1, 0} : Finset (τ →₀ ℕ)),
            ((MvPolynomial.X k - 1 : MvPolynomial τ ℤ).coeff e).natAbs :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ _e ∈ ({Finsupp.single k 1, 0} : Finset (τ →₀ ℕ)), 1 := Finset.sum_le_sum fun e _ => hcoeff e
      _ ≤ 2 := by simp
      _ ≤ X := hX
      _ ≤ X ^ b := Nat.le_self_pow (by omega) X

lemma pderivEqZero_3 {σ τ : Type} {f : σ → τ} {t : τ} (h : ∀ s, f s ≠ t)
    (p : MvPolynomial σ ℤ) : pderiv t (rename f p) = 0 :=
  pderiv_eq_zero_of_notMem_vars fun ht => by
    obtain ⟨s, -, hs⟩ := mem_vars_rename f p ht
    exact h s hs

lemma aevalIdentity_53 {σ τ : Type} [Fintype σ] [Fintype τ] {f : σ → τ}
    (hf : Function.Injective f) (x v : τ → ℚ) (p : MvPolynomial σ ℤ) :
    ∑ t, aeval x (pderiv t (rename f p)) * v t = ∑ s, aeval (x ∘ f) (pderiv s p) * v (f s) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun t ht => ?_) fun s => ?_).symm
  · rw [pderivEqZero_3 (fun s hs => ht ⟨s, hs⟩), map_zero, zero_mul]
  · rw [pderiv_rename hf, aeval_rename]


section System
variable {ι β : Type}

def valuationIdentity_4 (x : ι → ℚ) (I : β → ι) : β ⊕ (ι ⊕ Unit) → ℚ :=
  Sum.elim (x ∘ I) (Sum.elim x fun _ => 1)

def algebraMapIdentity_9 (l : ι) : Option β → β ⊕ (ι ⊕ Unit) := fun o => o.elim (.inr (.inl l)) .inl

def matrixCard (P : ι → MvPolynomial (Option β) ℤ) : ι ⊕ Unit → MvPolynomial (β ⊕ (ι ⊕ Unit)) ℤ :=
  Sum.elim (fun l => rename (algebraMapIdentity_9 l) (P l)) fun _ => MvPolynomial.X (.inr (.inr ())) - 1

def tangentImpl [DecidableEq β] (N : Matrix β ι ℚ) : Matrix β (β ⊕ (ι ⊕ Unit)) ℚ :=
  of fun b => Sum.elim (fun c => if b = c then 1 else 0) (Sum.elim (N b) fun _ => 0)

lemma injectiveLead (l : ι) : Function.Injective (algebraMapIdentity_9 (β := β) l) := by
  rintro (_ | c) (_ | c') h <;> simp_all [algebraMapIdentity_9]

lemma valuationIdentityEqElim_3 (x : ι → ℚ) (I : β → ι) (l : ι) :
    valuationIdentity_4 x I ∘ algebraMapIdentity_9 l = fun o : Option β => o.elim (x l) (x ∘ I) := by
  funext o
  cases o <;> rfl

lemma aevalNeZero_13 [Fintype ι] [DecidableEq ι] (x : ι → ℚ) (I : β → ι)
    (P : ι → MvPolynomial (Option β) ℤ)
    (h : ∀ l, aeval (fun o : Option β => o.elim (x l) (x ∘ I)) (pderiv none (P l)) ≠ 0) :
    aeval (valuationIdentity_4 x I) (Arithmetic.V.GrowthSteps.matrixDependent (matrixCard P)) ≠ 0 := by
  have hdiag : (aeval (valuationIdentity_4 x I)).mapMatrix (of fun i j => pderiv (.inr j) (matrixCard P i)) =
      diagonal (Sum.elim (fun l => aeval (fun o : Option β => o.elim (x l) (x ∘ I))
        (pderiv none (P l))) fun _ => 1) := by
    ext i j
    rcases i with l | ⟨⟩ <;> rcases j with l' | ⟨⟩
    · by_cases hl : l = l'
      · subst hl
        simp only [AlgHom.mapMatrix_apply, map_apply, of_apply, matrixCard, Sum.elim_inl,
          diagonal_apply_eq]
        rw [show (Sum.inr (Sum.inl l) : β ⊕ (ι ⊕ Unit)) = algebraMapIdentity_9 l none from rfl,
          pderiv_rename (injectiveLead l), aeval_rename, valuationIdentityEqElim_3]
      · have hNeInProof : ∀ o, algebraMapIdentity_9 (β := β) l o ≠ .inr (.inl l') := by
          rintro (_ | c) ho <;> simp_all [algebraMapIdentity_9]
        simp [matrixCard, pderivEqZero_3 hNeInProof, hl]
    · have hNeInProof : ∀ o, algebraMapIdentity_9 (β := β) l o ≠ .inr (.inr ()) := by
        rintro (_ | c) ho <;> simp [algebraMapIdentity_9] at ho
      simp [matrixCard, pderivEqZero_3 hNeInProof]
    · simp [matrixCard]
    · simp [matrixCard]
  rw [Arithmetic.V.GrowthSteps.matrixDependent, AlgHom.map_det, hdiag, det_diagonal, Fintype.prod_sum_type]
  simpa using Finset.prod_ne_zero_iff.mpr fun l _ => h l

lemma addEqZero_22 [Fintype β] [DecidableEq β] (U : Matrix β ι ℚ) (I : β → ι)
    (hdetImpl : (of fun b c => U b (I c)).det ≠ 0) (l : ι) (D0Impl : ℚ) (D : β → ℚ)
    (h : ∀ b, D0Impl * U b l + ∑ c, D c * U b (I c) = 0) (a : β) :
    D0Impl * ((of fun b c => U b (I c))⁻¹ * U) a l + D a = 0 := by
  set M := (of fun b c => U b (I c))⁻¹
  have hCoeffEqMulPos : M * of (fun b c => U b (I c)) = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdetImpl)
  have key : ∀ c, ∑ b, M a b * U b (I c) = if a = c then 1 else 0 := fun c => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hCoeffEqMulPos a) c
  have e2 : ∑ b, ∑ c, M a b * (D c * U b (I c)) = D a := by
    rw [Finset.sum_comm]
    simp_rw [show ∀ b c, M a b * (D c * U b (I c)) = D c * (M a b * U b (I c)) from
      fun _ _ => by ring, ← Finset.mul_sum, key]
    simp
  calc D0Impl * (M * U) a l + D a = ∑ b, M a b * (D0Impl * U b l + ∑ c, D c * U b (I c)) := by
        rw [Matrix.mul_apply, Finset.mul_sum, ← e2]
        simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by simp [h]

end System

end OneMatrixCondition

open OneMatrixCondition in
theorem hTypesLog : OneMatrixCondition := by
  classical
  intro hTypesInProof matrixCondition_92 hTypes a X L m J ι β _ _ _ x U I P ha hALeL hι hX hJImpl hx hhx hI hdetImpl hP hT hG
  obtain ⟨hG1Impl, hG2Impl⟩ := matrixCondition_92
  have differentiableOnEqExp : 0 < Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hIdealEqBy : 0 < J := lt_of_lt_of_le (mul_pos (by positivity) differentiableOnEqExp) hT
  rcases isEmpty_or_nonempty β with hβ | hβ
  · exfalso
    have h0 : ComputableFactorialCondition x (matrixEmpty ι) (matrixEmpty ι) (J / a) :=
      hG1Impl ι ι Empty Empty β Empty x id (matrixEmpty ι) U (matrixEmpty ι) (matrixEmpty ι) 0 0 1
        (Equiv.equivOfIsEmpty Empty β) (J / a) (J / a) le_rfl (by ext i; exact i.elim)
        (by ext i; exact i.elim) (by simp) hG
    have h1 := (hG2Impl ι Empty x (matrixEmpty ι) (J / a)).1.1 h0
    have h2 : 0 < J / a := div_pos hIdealEqBy (by exact_mod_cast ha)
    linarith
  set M := (of fun b c => U b (I c))⁻¹ with hMdefImpl
  have hM : M.det ≠ 0 := by
    rw [hMdefImpl, det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hdetImpl
  have hOneEqBy : One.FinitePlaceInfinitePlaceCondition (valuationIdentity_4 x I) (tangentImpl (M * U)) (J / a) := by
    refine (hG2Impl (β ⊕ (ι ⊕ Unit)) β (valuationIdentity_4 x I) (tangentImpl (M * U)) (J / a)).2 ?_
    exact hG1Impl ι (β ⊕ (ι ⊕ Unit)) Empty Empty β β (valuationIdentity_4 x I) (Sum.inr ∘ Sum.inl) (matrixEmpty ι) U
      (matrixEmpty _) (tangentImpl (M * U)) 0 0 M (Equiv.refl β) _ _ le_rfl (by ext i; exact i.elim)
      (by ext b l; simp [tangentImpl]) hM hG
  have hcard : card β + card (ι ⊕ Unit) ≤ 2 * a + 1 := by
    have := Fintype.card_le_of_injective I hI
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  refine hTypes (2 * a + 1) a (2 ^ 2 ^ L) (2 ^ 2 ^ One.arithmeticOne_2 (2 * a + 1) a L) m _
    (hTypesInProof (2 * a + 1) a L m ha hALeL) β (ι ⊕ Unit) X (matrixCard P) (valuationIdentity_4 x I) (tangentImpl (M * U)) J
    Fintype.card_pos (by simp) hcard hX ?_ (aevalNeZero_13 x I P fun l => (hP l).2.2.1) ?_
    (fun b c => by simp [tangentImpl]) ?_ hT ?_ hOneEqBy
  · rintro (l | ⟨⟩)
    · refine ⟨submoduleMatrixRename (injectiveLead l) (hP l).1, ?_⟩
      simp only [matrixCard, Sum.elim_inl]
      rw [aeval_rename, valuationIdentityEqElim_3]
      exact (hP l).2.1
    · exact ⟨mvPolynomialInProof_762 _ hX Nat.one_le_two_pow, by simp [matrixCard, valuationIdentity_4]⟩
  · rintro (b | l | ⟨⟩) <;> simp [valuationIdentity_4, hx]
  · rintro b (l | ⟨⟩)
    · simp only [matrixCard, Sum.elim_inl]
      rw [aevalIdentity_53 (injectiveLead l), valuationIdentityEqElim_3, Fintype.sum_option]
      simp only [algebraMapIdentity_9, Option.elim_none, Option.elim_some, tangentImpl, of_apply, Sum.elim_inr,
        Sum.elim_inl, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact addEqZero_22 U I hdetImpl l _ _ (hP l).2.2.2 b
    · simp [matrixCard, pderiv_X, tangentImpl, Pi.single_apply]
  · have hsub : ∑ b, logHeight₁ (x (I b)) ≤ ∑ l, logHeight₁ (x l) := by
      rw [← Finset.sum_image (f := fun l => logHeight₁ (x l)) fun b _ c _ h => hI h]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun l _ _ => zero_le_logHeight₁ _
    simp only [Fintype.sum_sum_type, valuationIdentity_4, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      logHeight₁_one, Finset.sum_const_zero, add_zero]
    push_cast
    nlinarith

end Arithmetic.V.SharpForm
