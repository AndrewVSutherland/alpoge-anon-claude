import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
import P.EffectiveFunctionFields.DivisorialForms.DegreeOfLeE
import P.EffectiveFunctionFields.DivisorialForms.TraceMemAdjoin
import P.EffectiveFunctionFields.DivisorialForms.IntermediateFieldIdentity
import P.EffectiveFunctionFields.DivisorialForms.AvoidsCenters

noncomputable section

namespace Arithmetic.MilnorWood.Cone

open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm TupleHeightInequality
open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm TupleHeightInequality

namespace injectiveTop_5

theorem algOfSize {g g' : ℕ} (h : g ≤ g') {ι L : Type} [CommRing L] {y : ι → L} {x : L}
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, (boundedDegree_2 _ Unit g g' H H).1 h hb, he⟩

theorem unfoldInProof_7 {L : Type} [Field L] [CharZero L] {n s s' : ℕ} {τ : Fin n → L}
    {O : ValuationSubring L} (h : s ≤ s') (hs : ValuationFilterCondition_3 s τ O) : ValuationFilterCondition_3 s' τ O := by
  obtain ⟨z, hz, heightLeFinrank, hp⟩ := hs
  exact ⟨z, hz, fun i => algOfSize h (heightLeFinrank i), hp⟩

theorem powIdentity_1075 {L : Type} [Field L] (x a : L) (s : ℕ) :
    x / a ^ (2 * s + 2) = x / a ^ s * a⁻¹ ^ (s + 2) := by
  simp only [div_eq_mul_inv, inv_pow]
  rw [mul_assoc, ← mul_inv, ← pow_add]
  congr 3
  ring

theorem sqrtLeExp {G G' : ℕ → ℕ} (hL : Lift G G') (s : ℕ) : G (2 * s + 2) ≤ G' s := by
  have h1 : s + 1 ≤ G^[1] s := hL.1.addLeMax 1 s
  have h2 : (s + 1) + (s + 1) ≤ G^[1 + 1] s := hL.1.add_memInProof h1 h1
  have h3 : 2 * s + 2 ≤ G^[1 + 1] s := by
    have : 2 * s + 2 = (s + 1) + (s + 1) := by ring
    rw [this]; exact h2
  exact hL.le (hL.1.powBoundInProof_4 h3) (by norm_num)

end injectiveTop_5

theorem injectiveTop_5 : LiftCutOutInWeightCondition := by
  intro hSpaceHchart_2 G G' hL presheafInProof_2 errInProof_14 hPW argumentInProof_3 s n X hs
  obtain ⟨-, hP⟩ := hSpaceHchart_2 n X
  obtain ⟨d, y, T, hinj, h0, h1, htop, hyT, hfam⟩ := hP s hs
  let C : TupleHeightInequality.LocMeasureCondition d :=
    { K := X.K, n := n, y := y, T := T, D := X.D, injective := hinj, zero := h0, one := h1,
      top := htop, basis := hyT ▸ X.basis, dual := hyT ▸ X.dual }
  have hG : G (2 * s + 2) ≤ G' s := injectiveTop_5.sqrtLeExp hL s
  have hMvPolynomialEqZero_3 : C.FamImpl (2 * s + 2) C.y := ⟨hfam.1, fun i => by
    show AlgOfSize _ (y ∘ T) _
    rw [hyT]; exact hfam.2 i⟩
  have hτ : C.τ = X.τ := hyT
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨H, hH, hB, hO⟩ := presheafInProof_2 (2 * s + 2) d C hMvPolynomialEqZero_3
    rw [hτ] at hO
    exact ⟨H, hH, (boundedDegree_2 _ Unit _ _ H H).1 hG hB,
      fun O hc hvImpl x hx j => (hO O hc hvImpl).2 x hx j⟩
  · obtain ⟨N, e, he, hspImpl⟩ := errInProof_14 (2 * s + 2) d C hMvPolynomialEqZero_3
    rw [hτ] at hspImpl
    refine ⟨N, e, ⟨he.1.trans hG, fun i => ?_⟩, fun x hx hinf => hspImpl x hx fun l O hO => ?_⟩
    · have h := injectiveTop_5.algOfSize hG (he.2 i)
      rw [hτ] at h
      exact h
    · have hinv : (X.τ l)⁻¹ ∈ O := by
        have h := (hO 0).1.2 l
        simpa using h
      rw [injectiveTop_5.powIdentity_1075]
      exact mul_mem (hinf l O hO) (pow_mem hinv _)
  · intro N w O hw
    have hw' : C.FamImpl (2 * s + 2) w := ⟨hw.1.trans (by omega), fun i => by
      have h := injectiveTop_5.algOfSize (by omega : s ≤ 2 * s + 2) (hw.2 i)
      rw [← hτ] at h
      exact h⟩
    refine ⟨fun hgen hc φ hφ => ?_, fun hsmImpl hl => ?_⟩
    · rw [← hτ] at hgen
      obtain ⟨O', h1Impl, h2', h3Impl⟩ := hPW (2 * s + 2) d N C w φ O hMvPolynomialEqZero_3 hw' hgen hc hφ
      rw [hτ] at h1Impl
      exact ⟨O', injectiveTop_5.unfoldInProof_7 hG h1Impl, h2', h3Impl⟩
    · have hsmImpl_2 := injectiveTop_5.unfoldInProof_7 (by omega : s ≤ 2 * s + 2) hsmImpl
      rw [← hτ] at hsmImpl_2
      obtain ⟨a, ha, hab, hc⟩ := argumentInProof_3 (2 * s + 2) d N C w O hMvPolynomialEqZero_3 hw' hsmImpl_2 hl
      exact ⟨a, ha, fun i => (hab i).trans (Nat.pow_le_pow_right (by norm_num) hG), hc⟩

end Arithmetic.MilnorWood.Cone
