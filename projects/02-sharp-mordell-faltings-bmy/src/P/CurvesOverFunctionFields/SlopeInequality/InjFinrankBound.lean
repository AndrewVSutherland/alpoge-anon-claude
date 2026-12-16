import P.CurvesOverFunctionFields.SlopeInequality.Inter
import P.CurvesOverFunctionFields.SlopeInequality.AddMonoidHomMk

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal Classical

theorem injFinrankBound : ArithmeticValuationCondition_18 := by
  intro cl hK hSK extInProof_4 hMem_2 depInProof_133 hCr k F _ _ _ _ X hg Q hS Δ hΔ o m i hm s hs hs0 P hP
  have evalEqPow := (hK k F X).2
  obtain ⟨inj, finrankBound_4, -⟩ := extInProof_4 k F X hg Q
  obtain ⟨K0, -, unit, -⟩ := (hSK k F X hg Q).2 P hP
  have singleEqDiagonal := (hMem_2 k F X hg Q Δ hΔ i).1
  have hg' : (2 : ℤ) ≤ genusImpl k F := by exact_mod_cast hg
  have hι : Q.ι s ≠ 0 := (map_ne_zero_iff _ inj).2 hs0
  have reg : ∀ R, Q.AlgebraMapCondition_6 R → ∀ t, R.oneLeFinrank 0 (Q.ι t) := fun R hR t => submoduleISupInduction (p := fun t => R.oneLeFinrank 0 (Q.ι t))
    (fun u _ q _ => by simpa [Q.algebraMapIdentity_38] using R.algebraMapInProof_3 cl.unfoldVAdd (R.algebraMapInProof_4 cl.ratFunc (Q.i u)) (hR q))
    (fun s s' h h' => by rw [map_add]; exact cl.addValuationWithTop _ _ R 0 _ _ h h') (sMemBox t)
  have lift : ∀ (n : ℤ) (E : EqnLocallyOpensToBaseData k F), ∀ t ∈ box (pImpl k E) (pImpl k E), genusImpl k F + E.asIdealEqP ≤ n * (2 * genusImpl k F - 2) →
      Δ.oneLeFinrank i (Q.ι t) → Q.ι t ≠ 0 → ∃ s' ∈ SSImpl X n n i, s' ≠ 0 ∧ P.valuationIdentity (Q.ι s') = P.valuationIdentity (Q.ι t) := by
    intro n E t ht hd h1 h2
    obtain ⟨η, hη, hValueNonneg_21⟩ := (evalEqPow (n • X.K + 0 - E)).2.2.2.1 (by rw [aevalLeTotalDegree, add_zero, mulIdentity_59, cl.ratFunc_7]; omega)
    have mul : ∀ f ∈ pImpl k E, η * f ∈ X.R n 0 := fun f hf => by
      simpa only [sub_add_cancel, Frame.R] using (evalEqPow _).2.1 E η hη f hf
    have h3 : Q.j η ≠ 0 := by simpa using hValueNonneg_21
    have h4 : Q.i η ≠ 0 := by simpa using hValueNonneg_21
    refine ⟨η ⊗ₜ η * t, ⟨mulMemBox mul mul ht, (singleEqDiagonal _).2 ?_⟩, fun h => ?_, ?_⟩
    · simpa only [map_mul, zero_add] using Δ.algebraMapInProof_3 cl.unfoldVAdd (reg Δ hΔ.1 (η ⊗ₜ η)) h1
    · have := congrArg Q.ι h
      simp [Q.algebraMapIdentity_38, hValueNonneg_21, h2] at this
    · rw [map_mul, Q.algebraMapIdentity_38, mul_assoc, P.valuationIdentityIdentity_7 cl.unfoldVAdd cl.ratFunc h4, cl.unfoldVAdd _ _ P _ _ h3 h2, unit,
        zero_add]
  have low := (P.valuationIdentityIff hι).1 (reg P hP s)
  have high : P.valuationIdentity (Q.ι s) ≤ 6 * genusImpl k F - 6 := by
    obtain ⟨s', h1, h2, h3⟩ := lift 3 _ s hs.1 (by rw [finsuppEqMul]; omega) ((singleEqDiagonal _).1 hs.2) hι
    have := ((hK _ _ Q.Y).2 _).2.2.2.2.2.1 _ (finrankBound_4 3 s' (boxInclusion le_top le_rfl h1.1))
      ((map_ne_zero_iff _ inj).2 h2) {P}
    rw [Finset.sum_singleton, add_zero, mulIdentity_59, cl.ratFunc_7, Q.genusIdentity, Finsupp.smul_apply, K0, smul_zero, h3] at this
    omega
  refine ⟨⟨low, high⟩, lift 12 _ s hs.1 (by rw [finsuppEqMul]; omega) ((singleEqDiagonal _).1 hs.2) hι, fun hNeInProof => ?_⟩
  obtain ⟨tan, cross⟩ := hCr k F X hg Q Δ hΔ
  obtain ⟨y, hy⟩ := cross P hP hNeInProof
  obtain ⟨d, a, ha⟩ := hS y
  obtain ⟨a', A, hA⟩ := Q.aevalEqPolynomial d a ha.1
  have iter : ∀ n : ℕ, n ≤ P.valuationIdentity (Q.ι s) → ∃ t ∈ box (pImpl k (.single o (m + n) + .single y (2 * n)))
      (pImpl k (.single o (m + n) + .single y (2 * n))),
        Δ.oneLeFinrank i (Q.ι t) ∧ Q.ι t ≠ 0 ∧ P.valuationIdentity (Q.ι t) = P.valuationIdentity (Q.ι s) - n := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨s, by simpa using hs.1, (singleEqDiagonal _).1 hs.2, hι, by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨t, ht, h1, h2, h3⟩ := ih (by omega)
      obtain ⟨t', ht', e⟩ := depInProof_133 k F X hg Q o y d a a' A ha hA _ _ t ht
      obtain ⟨h4, h5⟩ := hy d a a' A ha hA (Q.ι t) (by omega)
      refine ⟨t', ?_, e ▸ tan a a' A hA _ _ h1, e ▸ h4, by rw [e]; omega⟩
      simpa only [Nat.cast_succ, mul_add, mul_one, add_assoc] using ht'
  obtain ⟨t, ht, h1, h2, h3⟩ := iter (P.valuationIdentity (Q.ι s)).toNat (by omega)
  obtain ⟨s', h4, h5, h6Impl⟩ := lift 12 _ t ht (by rw [mLeAdd, finsuppEqMul, finsuppEqMul]; omega) h1 h2
  exact ⟨s', h4, h5, by omega⟩

end Arithmetic.FunctionFieldCurves.SlopeInequality
