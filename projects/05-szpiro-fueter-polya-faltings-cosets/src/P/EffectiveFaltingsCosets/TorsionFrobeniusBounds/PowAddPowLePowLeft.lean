import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.GCondition2
import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.ValuationIdentity
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

noncomputable section
namespace Corollaries.LogCotangent
open NumberField ExplicitBounds.GroundNumberFieldCondition NumberFieldIsAlgClosureCondition MvPolynomial Arithmetic.V.EffectiveForm
namespace PointConditionCondition_6

theorem uniqueAlgEquivEqCoeff (H : MvPolynomial Unit ℤ) (j : ℕ) :
    (uniqueAlgEquiv ℤ Unit H).coeff j = H.coeff (Finsupp.single () j) := by
  induction H using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [uniqueAlgEquiv_monomial, Polynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases h : d = Finsupp.single () j
    · subst h
      simp
    · have h' : d default ≠ j := fun h' => h (Finsupp.ext fun u => by cases u; simpa using h')
      simp [h, h']
  | add P Q hP hQ =>
    rw [map_add, Polynomial.coeff_add, hP, hQ]
    rfl

theorem cNeNatAbs {E : Type} [Field E] {g : ℕ} {t : E} (h : Exceptional g fun _ : Unit => t) :
    ∃ c : ℤ, c ≠ 0 ∧ c.natAbs ≤ 2 ^ g ∧ IsIntegral ℤ (c • t) := by
  obtain ⟨H, hH0, ⟨-, hHs⟩, hHt⟩ := h
  set P := uniqueAlgEquiv ℤ Unit H
  have hP0 : P ≠ 0 := (map_ne_zero_iff _ (AlgEquiv.injective _)).2 hH0
  have hEvalGtElim : Polynomial.aeval t P = 0 := by
    rw [Polynomial.aeval_def, eval₂_const_uniqueAlgEquiv, ← MvPolynomial.aeval_def]
    exact hHt
  refine ⟨P.leadingCoeff, Polynomial.leadingCoeff_ne_zero.2 hP0, ?_, isIntegral_leadingCoeff_smul (p := P) (x := t) hEvalGtElim⟩
  rw [Polynomial.leadingCoeff, uniqueAlgEquivEqCoeff]
  refine le_trans ?_ hHs
  by_cases hm : Finsupp.single () P.natDegree ∈ H.support
  · exact Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm
  · rw [MvPolynomial.notMem_support_iff.1 hm]
    simp

end PointConditionCondition_6

open PointConditionCondition_6 in
theorem powAddPowLePowLeft : PointConditionCondition_6 := by
  intro G G' hJImpl g k E _ _ _ _ _ V hV
  have hG : 2 * 2 ^ g ≤ G' g := by
    have h1 : 2 * 2 ^ g ≤ (g + 2) ^ (g + 2) :=
      calc 2 * 2 ^ g ≤ 2 ^ (g + 2) := by rw [pow_add]; omega
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_left (by omega) _
    exact h1.trans ((hJImpl.1.2 g).trans ((hJImpl.1.xLeJump g).trans (by simpa using hJImpl.2 g)))
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : Algebra.IsAlgebraic k E := IsAlgClosure.isAlgebraic
  have : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.trans ℚ k E
  have : IsAlgClosure ℚ E := ⟨IsAlgClosure.isAlgClosed k, inferInstance⟩
  let φ : E ≃ₐ[ℚ] algebraicClosureInProof := IsAlgClosure.equiv ℚ E algebraicClosureInProof
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ g) (pow_ne_zero _ two_ne_zero)
  have : Fact p.Prime := ⟨hp⟩
  let eA : algebraicClosureInProof →+* PadicAlgCl p := (IsAlgClosed.lift : algebraicClosureInProof →ₐ[ℚ] PadicAlgCl p).toRingHom
  let cardInProof_2 := eA.comp (φ : E →+* algebraicClosureInProof)
  refine ⟨p, valuationSubringInProof_35 cardInProof_2, hp, g.lt_two_pow_self.trans hlo, hhi.trans hG, ?_, fun t ht => ?_, fun F hF => ⟨?_, ?_⟩⟩
  · rw [valuationSubringIff, map_natCast]
    exact EmbeddingInProof.padicAlgClIff_2.2 dvd_rfl
  · obtain ⟨c, hc0, hcg, hci⟩ := cNeNatAbs (hV.2 t ht)
    have := normLeOneInProof_4 (hci.map cardInProof_2.toIntAlgHom)
    rw [map_zsmul, zsmul_eq_mul, norm_mul, padicAlgClEqOne_4 p hc0 (hcg.trans_lt hlo), one_mul] at this
    exact this
  · have : FiniteDimensional ℚ F := Module.Finite.trans k F
    have : NumberField F := ⟨⟩
    have : IsAlgClosure F E := ⟨IsAlgClosure.isAlgClosed k, Algebra.IsAlgebraic.tower_top (K := k) F⟩
    obtain ⟨σ, q, hq, hqp, hσ⟩ := normLtOne_10 F cardInProof_2
    refine ⟨σ.restrictScalars k, (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => σ.commutes ⟨x, hx⟩,
      q, hq, ?_, valuationSubringInProof_47 cardInProof_2 _ q hσ⟩
    rwa [Module.finrank_mul_finrank ℚ k F]
  · exact valuationIdentity_113 F φ eA

end Corollaries.LogCotangent
