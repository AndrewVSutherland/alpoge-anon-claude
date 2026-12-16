import P.NumberFieldHouses.SlopeTwoReduction.SymbolUse

noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

namespace SpacePtsConditionCondition

section SubgroupCoreConditionCondition
variable {K : Type} [Field K]

lemma isHomogeneousInProof_82 {σ : Type} {m n : ℕ} {g q : MvPolynomial σ K} (hg : g.IsHomogeneous m) (hg0 : g ≠ 0)
    (h : (g * q).IsHomogeneous (m + n)) : q.IsHomogeneous n := by
  have key : ∀ k, homogeneousComponent (m + k) (g * q) = g * homogeneousComponent k q := by
    intro k
    conv_lhs => rw [← sum_homogeneousComponent q]
    rw [Finset.mul_sum, map_sum]
    have htermImpl : ∀ j ∈ Finset.range (q.totalDegree + 1),
        homogeneousComponent (m + k) (g * homogeneousComponent j q) =
          if k = j then g * homogeneousComponent k q else 0 := by
      intro j _
      rw [homogeneousComponent_of_mem (hg.mul (homogeneousComponent_isHomogeneous j q))]
      by_cases hjk : k = j
      · subst hjk; simp
      · rw [if_neg (by omega), if_neg hjk]
    rw [Finset.sum_congr rfl htermImpl, Finset.sum_ite_eq]
    split_ifs with hk
    · rfl
    · rw [homogeneousComponent_eq_zero k q (by simp at hk; omega), mul_zero]
  intro d hd
  have hdegImpl : d.degree = (Finsupp.weight 1) d := by rw [Finsupp.degree_eq_weight_one]; rfl
  rw [← hdegImpl]
  by_contra hNeInProof
  have h1 : homogeneousComponent d.degree q = 0 := by
    have h0 : g * homogeneousComponent d.degree q = 0 := by
      rw [← key, homogeneousComponent_of_mem h, if_neg (by omega)]
    exact (mul_eq_zero.mp h0).resolve_left hg0
  have h2 := congrArg (fun P => P.coeff d) h1
  simp only [MvPolynomial.coeff_homogeneousComponent, if_pos rfl] at h2
  exact hd (by simpa using h2)

lemma bindIsHomogeneous_8 {n : ℕ} {P : MvPolynomial (Fin 2) K} (hP : P.IsHomogeneous n)
    {g : Fin 2 → MvPolynomial (Fin 2) K} (hg : ∀ i, (g i).IsHomogeneous 1) : (bind₁ g P).IsHomogeneous n := by
  have h := hP.aeval g hg
  rw [one_mul] at h
  exact h

lemma mvPolynomialIsHomogeneous_39 : ∀ i, (![X 1, X 0] i : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
  intro i; fin_cases i
  · exact isHomogeneous_X K 1
  · exact isHomogeneous_X K 0

lemma mvPolynomialIsHomogeneous_11 : ∀ i, (![X 1, X 0 - X 1] i : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
  intro i; fin_cases i
  · exact isHomogeneous_X K 1
  · exact (isHomogeneous_X K 0).sub (isHomogeneous_X K 1)

variable {S : Type} [CommRing S] [Algebra K S]

lemma aevalIdentity_604 (x y : S) (P : MvPolynomial (Fin 2) K) : aeval ![x, y] (bind₁ ![X 1, X 0] P) = aeval ![y, x] P := by
  have hf : (fun i => aeval ![x, y] (![X 1, X 0] i : MvPolynomial (Fin 2) K)) = ![y, x] := by
    funext i; fin_cases i <;> simp
  rw [aeval_bind₁, hf]

lemma aevalIdentity_410 (x y : S) (P : MvPolynomial (Fin 2) K) :
    aeval ![x, y] (bind₁ ![X 1, X 0 - X 1] P) = aeval ![y, x - y] P := by
  have hf : (fun i => aeval ![x, y] (![X 1, X 0 - X 1] i : MvPolynomial (Fin 2) K)) = ![y, x - y] := by
    funext i; fin_cases i <;> simp
  rw [aeval_bind₁, hf]

end SubgroupCoreConditionCondition

end SpacePtsConditionCondition

open SpacePtsConditionCondition in
theorem sizeValue : CardConditionCondition := by
  intro hSC hunitInProof_7 p _ hp
  obtain ⟨redInProof_15, hframesInProof⟩ := hSC p hp
  obtain ⟨B, A, c, hc, hBA, hdetImpl⟩ := hunitInProof_7 p hp
  choose Q hQ using fun i => (hBA i).2
  have isIntegralInProof_184 : (X 0 + X 1 : MvPolynomial (Fin 2) (PrimeFieldClosure p)) ^ p = X 0 ^ p + X 1 ^ p := add_pow_char _ _ _
  refine ⟨fun i => ![B i, -bind₁ ![X 1, X 0] (B i), -bind₁ ![X 1, X 0 - X 1] (B i)],
    fun i => ![A i, bind₁ ![X 1, X 0] (A i), bind₁ ![X 1, X 0 - X 1] (Q i)], ?_, ?_, ?_⟩
  · intro i v
    obtain ⟨δ, hB, hA, h1, h2⟩ := (hBA i).1
    have hsum : (X 0 + X 1 : MvPolynomial (Fin 2) (PrimeFieldClosure p)).IsHomogeneous 1 :=
      (isHomogeneous_X _ 0).add (isHomogeneous_X _ 1)
    have hg : ((X 0 + X 1 : MvPolynomial (Fin 2) (PrimeFieldClosure p)) ^ p).IsHomogeneous p := by
      have h := hsum.pow p
      rwa [one_mul] at h
    have hg0 : (X 0 + X 1 : MvPolynomial (Fin 2) (PrimeFieldClosure p)) ^ p ≠ 0 := by
      apply pow_ne_zero
      intro h
      have h' := congrArg (eval ![1, 0]) h
      simp at h'
    have multinomialInProof_2 : (Q i).IsHomogeneous δ := by
      refine isHomogeneousInProof_82 hg hg0 ?_
      rw [← hQ i]
      have h3 := (isHomogeneous_X_pow (R := PrimeFieldClosure p) (1 : Fin 2) p).mul hA
      have h4 := hB.mul redInProof_15
      rw [add_comm δ p] at h4
      exact h3.sub h4
    fin_cases v
    · exact ⟨δ, hB, hA, h1, h2⟩
    · exact ⟨δ, (bindIsHomogeneous_8 hB mvPolynomialIsHomogeneous_39).neg, bindIsHomogeneous_8 hA mvPolynomialIsHomogeneous_39, h1, h2⟩
    · exact ⟨δ, (bindIsHomogeneous_8 hB mvPolynomialIsHomogeneous_11).neg, bindIsHomogeneous_8 multinomialInProof_2 mvPolynomialIsHomogeneous_11, h1, h2⟩
  · intro S _ _ a b i v
    fin_cases v
    · rfl
    · change natDegreeLtDerivative (-bind₁ ![X 1, X 0] (B i)) (bind₁ ![X 1, X 0] (A i)) b a = natDegreeLtDerivative (B i) (A i) a b
      simp only [natDegreeLtDerivative, addZeroUnfold, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg, aevalIdentity_604]
      ring
    · change natDegreeLtDerivative (-bind₁ ![X 1, X 0 - X 1] (B i)) (bind₁ ![X 1, X 0 - X 1] (Q i)) (a + b) a =
        natDegreeLtDerivative (B i) (A i) a b
      have haddImpl := ((hframesInProof S a b).1)
      have hF : (a.coeff 0 + b.coeff 0) ^ p = a.coeff 0 ^ p + b.coeff 0 ^ p := by
        have h := congrArg (aeval ![a.coeff 0, b.coeff 0]) isIntegralInProof_184
        simpa using h
      have comapAlgebraMap_11 := congrArg (aeval ![a.coeff 0, b.coeff 0]) (hQ i)
      simp only [map_sub, map_mul, map_pow, map_add, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons] at comapAlgebraMap_11
      simp only [natDegreeLtDerivative, addZeroUnfold, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, map_neg, aevalIdentity_410,
        WittVector.add_coeff_zero, add_sub_cancel_left, haddImpl]
      linear_combination (-(aeval ![a.coeff 0, b.coeff 0] (B i)) * a.coeff 1) * hF - a.coeff 0 ^ p * comapAlgebraMap_11
  · intro a b hu
    by_contra hNeInProof
    push_neg at hNeInProof
    have ha : IsUnit a := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hu)
    have hb : IsUnit b := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hu)
    have hab : IsUnit (a + b) := isUnit_of_mul_isUnit_right hu
    have ha0 : a.coeff 0 ≠ 0 := (ha.map (WittVector.constantCoeff (p := p) (R := PrimeFieldClosure p))).ne_zero
    have hb0Impl : b.coeff 0 ≠ 0 := (hb.map (WittVector.constantCoeff (p := p) (R := PrimeFieldClosure p))).ne_zero
    have hAlgebraMapNeHv : a.coeff 0 + b.coeff 0 ≠ 0 := by
      have h := (hab.map (WittVector.constantCoeff (p := p) (R := PrimeFieldClosure p))).ne_zero
      rwa [WittVector.constantCoeff_apply, WittVector.add_coeff_zero] at h
    have e0 := hNeInProof 0
    have e1 := hNeInProof 1
    simp only [natDegreeLtDerivative, Matrix.cons_val_zero] at e0 e1
    have hRangeNotMem := congrArg (aeval ![a.coeff 0, b.coeff 0]) hdetImpl
    simp only [map_sub, map_mul, map_pow, map_add, aeval_X, aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Algebra.algebraMap_self, RingHom.id_apply] at hRangeNotMem
    have hz : a.coeff 0 ^ p * b.coeff 0 ^ p * c * (a.coeff 0 + b.coeff 0) ^ p = 0 := by
      linear_combination (aeval ![a.coeff 0, b.coeff 0] (B 1)) * e0 - (aeval ![a.coeff 0, b.coeff 0] (B 0)) * e1 -
        (a.coeff 0 ^ p * b.coeff 0 ^ p) * hRangeNotMem
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha0) (pow_ne_zero _ hb0Impl)) hc) (pow_ne_zero _ hAlgebraMapNeHv) hz

end Arithmetic.Flat.SlopeTwoReduction
