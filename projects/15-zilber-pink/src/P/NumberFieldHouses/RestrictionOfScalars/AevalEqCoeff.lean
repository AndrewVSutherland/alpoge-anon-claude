import P.NumberFieldHouses.RestrictionOfScalars.NumberFieldBasisCondition2

noncomputable section
namespace Arithmetic.AllDegreesForm
open ArithmeticProofFramework NumberField Module Polynomial

theorem aevalEqCoeff_5 (P : Nat.Primes) (f : ℤ[X]) (hf : f.Monic) (y : AlgebraicClosureZMod P)
    (hy : (f.map (Int.castRingHom (AlgebraicClosureZMod P))).IsRoot y)
    (hy' : (f.map (Int.castRingHom (AlgebraicClosureZMod P))).derivative.eval y ≠ 0) :
    ∃ b : WittVectorSubfieldCarrier P, aeval b f = 0 ∧ b.coeff 0 = y := by
  have hcc : ∀ (h : ℤ[X]) (b : WittVectorSubfieldCarrier P), ((h.map (Int.castRingHom (WittVectorSubfieldCarrier P))).eval b).coeff 0 =
      (h.map (Int.castRingHom (AlgebraicClosureZMod P))).eval (b.coeff 0) := by
    intro h b
    have key := Polynomial.hom_eval₂ h (Int.castRingHom (WittVectorSubfieldCarrier P)) (WittVector.constantCoeff) b
    rw [RingHom.ext_int (WittVector.constantCoeff.comp (Int.castRingHom (WittVectorSubfieldCarrier P)))
      (Int.castRingHom (AlgebraicClosureZMod P))] at key
    rw [eval_map, eval_map]
    exact key
  set g : (WittVectorSubfieldCarrier P)[X] := f.map (Int.castRingHom (WittVectorSubfieldCarrier P)) with hg
  obtain ⟨a₀, ha₀⟩ := WittVector.constantCoeff_surjective (p := (P : ℕ)) (R := AlgebraicClosureZMod P) y
  have ha₀' : a₀.coeff 0 = y := ha₀
  have h₁ : g.eval a₀ ∈ Ideal.span {((P : ℕ) : WittVectorSubfieldCarrier P)} := by
    rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero, hg, hcc, ha₀']
    exact hy
  have h₂ : IsUnit (Ideal.Quotient.mk (Ideal.span {((P : ℕ) : WittVectorSubfieldCarrier P)}) (g.derivative.eval a₀)) := by
    refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero _ ?_)
    rw [hg, derivative_map, hcc, ha₀', ← derivative_map]
    exact hy'
  obtain ⟨a, ha, haI⟩ := HenselianRing.is_henselian g (hf.map _) a₀ h₁ h₂
  refine ⟨a, ?_, ?_⟩
  · rw [aeval_def, ← eval_map]
    exact ha
  · rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero] at haI
    have hsub : WittVector.constantCoeff (a - a₀) = 0 := haI
    rw [map_sub, sub_eq_zero] at hsub
    rw [← ha₀']
    exact hsub

end Arithmetic.AllDegreesForm
