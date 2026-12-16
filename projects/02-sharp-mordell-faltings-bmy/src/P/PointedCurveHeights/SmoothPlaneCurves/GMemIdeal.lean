import Mathlib

open MvPolynomial

namespace Arithmetic.MilnorWood.PlaneCurves.IsRelPrimeDvdOfDvdMulRightTheory

variable {L : Type} [Field L]

private noncomputable def matrixZMod_5 (t : L) : MvPolynomial (Fin 3) L :=
  C (t ^ 2) * X 0 + C t * X 1 + X 2

private noncomputable def mvPolynomialInProof_874 (t : L) : MvPolynomial (Fin 3) L →ₐ[L] MvPolynomial (Fin 3) L :=
  aeval fun i => if i = 2 then -(C (t ^ 2) * X 0 + C t * X 1) else X i

private lemma mvPolynomialEqPow_26 (t : L) (i : Fin 3) :
    mvPolynomialInProof_874 t (X i) = if i = 2 then -(C (t ^ 2) * X 0 + C t * X 1) else X i := by
  simp [mvPolynomialInProof_874]

private lemma mvPolynomialIdentity_572 (t a : L) : mvPolynomialInProof_874 t (C a) = C a := by
  simp [mvPolynomialInProof_874, algebraMap_eq]

private lemma mvPolynomialEqZero_64 (t : L) : mvPolynomialInProof_874 t (matrixZMod_5 t) = 0 := by
  simp only [matrixZMod_5, map_add, map_mul, mvPolynomialIdentity_572, mvPolynomialEqPow_26]
  simp

private lemma mvPolynomialIdentity_338 (t : L) (p : MvPolynomial (Fin 3) L) :
    mvPolynomialInProof_874 t (mvPolynomialInProof_874 t p) = mvPolynomialInProof_874 t p := by
  have h : (mvPolynomialInProof_874 t).comp (mvPolynomialInProof_874 t) = mvPolynomialInProof_874 t := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply]
    match i with
    | 0 => simp [mvPolynomialEqPow_26]
    | 1 => simp [mvPolynomialEqPow_26]
    | 2 => simp [mvPolynomialEqPow_26]
  exact DFunLike.congr_fun h p

private lemma mvPolynomialMemIdeal_19 (t : L) (p : MvPolynomial (Fin 3) L) :
    p - mvPolynomialInProof_874 t p ∈ Ideal.span {matrixZMod_5 t} := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have e : p + q - mvPolynomialInProof_874 t (p + q) = (p - mvPolynomialInProof_874 t p) + (q - mvPolynomialInProof_874 t q) := by
      rw [map_add]; ring
    rw [e]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    have hi : X i - mvPolynomialInProof_874 t (X i) ∈ Ideal.span {matrixZMod_5 t} := by
      match i with
      | 0 => simp [mvPolynomialEqPow_26]
      | 1 => simp [mvPolynomialEqPow_26]
      | 2 =>
        have e : X (2 : Fin 3) - mvPolynomialInProof_874 t (X 2) = matrixZMod_5 t := by
          rw [mvPolynomialEqPow_26]; simp only [↓reduceIte, matrixZMod_5]; ring
        rw [e]
        exact Ideal.mem_span_singleton_self _
    have e : p * X i - mvPolynomialInProof_874 t (p * X i) =
        (p - mvPolynomialInProof_874 t p) * X i + mvPolynomialInProof_874 t p * (X i - mvPolynomialInProof_874 t (X i)) := by
      rw [map_mul]; ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ hi)

private lemma mvPolynomialIsHomogeneous_47 (t : L) {A : MvPolynomial (Fin 3) L} {m : ℕ}
    (hA : A.IsHomogeneous m) : (mvPolynomialInProof_874 t A).IsHomogeneous m := by
  have := hA.aeval (fun i => if i = 2 then -(C (t ^ 2) * X 0 + C t * X 1) else X i) (n := 1)
    (fun i => by
      split_ifs
      · exact ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).neg
      · exact isHomogeneous_X _ _)
  simpa [mvPolynomialInProof_874] using this

theorem gMemIdeal_2
    (hz : ∀ {a b : ℕ} {G H : MvPolynomial (Fin 3) L}, 0 < a → 0 < b → G.IsHomogeneous a →
      H.IsHomogeneous b → ∃ x ≠ (0 : Fin 3 → L), eval x G = 0 ∧ eval x H = 0)
    (hcop : ∀ {a b c : ℕ} {A B E : MvPolynomial (Fin 3) L}, A.IsHomogeneous a → B.IsHomogeneous b →
      E.IsHomogeneous c → 0 < c → A ≠ 0 →
      (∀ x, eval x A = 0 → eval x B = 0 → eval x E = 0 → x = 0) → IsRelPrime A B)
    {m : ℕ} (hm : 0 < m) {A B : MvPolynomial (Fin 3) L} (hA : A.IsHomogeneous m)
    (hB : B.IsHomogeneous m) (t : L)
    (h : ∀ x, eval x (C (t ^ 2) * X 0 + C t * X 1 + X 2) = 0 → eval x A = 0 → eval x B = 0 → x = 0)
    {g : MvPolynomial (Fin 3) L} (hg : (C (t ^ 2) * X 0 + C t * X 1 + X 2) * g ∈ Ideal.span {A, B}) :
    g ∈ Ideal.span {A, B} := by
  have canonicalHeights_8 : (C (t ^ 2) * X 0 + C t * X 1 + X 2 : MvPolynomial (Fin 3) L) = matrixZMod_5 t := rfl
  rw [canonicalHeights_8] at h hg
  have hl1Impl : (matrixZMod_5 t).IsHomogeneous 1 :=
    ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).add (isHomogeneous_X _ _)
  have hAlgebraMapNeZero : matrixZMod_5 t ≠ 0 := by
    intro h0
    have := congrArg (eval ![0, 0, 1]) h0
    simp [matrixZMod_5] at this
  have hdec : ∀ p, ∃ k, p = mvPolynomialInProof_874 t p + matrixZMod_5 t * k := by
    intro p
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (mvPolynomialMemIdeal_19 t p)
    exact ⟨k, by rw [← hk]; ring⟩
  have heval : ∀ p x, eval x (matrixZMod_5 t) = 0 → eval x p = eval x (mvPolynomialInProof_874 t p) := by
    intro p x hx
    obtain ⟨k, hk⟩ := hdec p
    conv_lhs => rw [hk]
    simp [hx]
  have hMvPolynomialDistinct_29 : mvPolynomialInProof_874 t A ≠ 0 := by
    intro h0
    obtain ⟨x, hx, hxl, hxB⟩ := hz one_pos hm hl1Impl hB
    exact hx (h x hxl (by rw [heval A x hxl, h0, map_zero]) hxB)
  have hMvPolynomialDistinct_17 : mvPolynomialInProof_874 t B ≠ 0 := by
    intro h0
    obtain ⟨x, hx, hxl, hxA⟩ := hz one_pos hm hl1Impl hA
    exact hx (h x hxl hxA (by rw [heval B x hxl, h0, map_zero]))
  have hrel : IsRelPrime (mvPolynomialInProof_874 t A) (mvPolynomialInProof_874 t B) :=
    hcop (mvPolynomialIsHomogeneous_47 t hA) (mvPolynomialIsHomogeneous_47 t hB) hl1Impl one_pos hMvPolynomialDistinct_29
      (fun x hxA hxB hxl => h x hxl (by rw [heval A x hxl, hxA]) (by rw [heval B x hxl, hxB]))
  obtain ⟨b1Impl, b2Impl, hb⟩ := Ideal.mem_span_pair.mp hg
  have hσ : mvPolynomialInProof_874 t b1Impl * mvPolynomialInProof_874 t A + mvPolynomialInProof_874 t b2Impl * mvPolynomialInProof_874 t B = 0 := by
    have := congrArg (mvPolynomialInProof_874 t) hb
    rwa [map_add, map_mul, map_mul, map_mul, mvPolynomialEqZero_64, zero_mul] at this
  obtain ⟨c0, hc0⟩ := hrel.symm.dvd_of_dvd_mul_right
    (⟨-mvPolynomialInProof_874 t b2Impl, by linear_combination hσ⟩ : mvPolynomialInProof_874 t B ∣ mvPolynomialInProof_874 t b1Impl * mvPolynomialInProof_874 t A)
  have hb1 : mvPolynomialInProof_874 t b1Impl = mvPolynomialInProof_874 t B * mvPolynomialInProof_874 t c0 := by
    have := congrArg (mvPolynomialInProof_874 t) hc0
    rwa [mvPolynomialIdentity_338, map_mul, mvPolynomialIdentity_338] at this
  have hb2 : mvPolynomialInProof_874 t b2Impl = -(mvPolynomialInProof_874 t c0 * mvPolynomialInProof_874 t A) := by
    have e : mvPolynomialInProof_874 t B * (mvPolynomialInProof_874 t b2Impl + mvPolynomialInProof_874 t c0 * mvPolynomialInProof_874 t A) = 0 := by
      rw [hb1] at hσ; linear_combination hσ
    linear_combination (mul_eq_zero.mp e).resolve_left hMvPolynomialDistinct_17
  have hc : mvPolynomialInProof_874 t (mvPolynomialInProof_874 t c0) = mvPolynomialInProof_874 t c0 := mvPolynomialIdentity_338 t c0
  have hu : mvPolynomialInProof_874 t (b1Impl - mvPolynomialInProof_874 t c0 * B) = 0 := by
    rw [map_sub, map_mul, hc, hb1]; ring
  have hvImpl : mvPolynomialInProof_874 t (b2Impl + mvPolynomialInProof_874 t c0 * A) = 0 := by
    rw [map_add, map_mul, hc, hb2]; ring
  obtain ⟨u, hu'⟩ := hdec (b1Impl - mvPolynomialInProof_874 t c0 * B)
  obtain ⟨v, hv'⟩ := hdec (b2Impl + mvPolynomialInProof_874 t c0 * A)
  rw [hu, zero_add] at hu'
  rw [hvImpl, zero_add] at hv'
  have hg' : matrixZMod_5 t * g = matrixZMod_5 t * (u * A + v * B) := by
    rw [← hb]
    linear_combination A * hu' + B * hv'
  rw [mul_left_cancel₀ hAlgebraMapNeZero hg']
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

end Arithmetic.MilnorWood.PlaneCurves.IsRelPrimeDvdOfDvdMulRightTheory
