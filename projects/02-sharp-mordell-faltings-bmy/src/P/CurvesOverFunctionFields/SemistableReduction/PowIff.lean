import P.CurvesOverFunctionFields.SemistableReduction.Subring
import P.CurvesOverFunctionFields.SemistableReduction.AlgebraMapIff
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

theorem succPowSucc_2 (hC : CardInjectiveSupportMonomialPrimes) (x : PlaceImpl k F) {u : F} (h : x.oneLeFinrank 1 u) (n : ℕ) : x.oneLeFinrank n (u ^ n) := by
  induction n with
  | zero => simpa using x.algebraMapInProof_4 hC.ratFunc 1
  | succ n ih => simpa [pow_succ] using x.algebraMapInProof_3 hC.unfoldVAdd ih h

theorem notInvNeZeroOrderIdentity (hC : CardInjectiveSupportMonomialPrimes) (x : PlaceImpl k F) {u : F} (hu : u ≠ 0) : ¬x.oneLeFinrank 0 u⁻¹ ↔ x.oneLeFinrank 1 u := by
  rw [x.valuationIdentityIff (inv_ne_zero hu), x.valuationIdentityIff hu, x.orderIdentity hC.unfoldVAdd hu]
  omega

theorem existsPlace_2 (hC : CardInjectiveSupportMonomialPrimes) {u a : F} (hu : u ≠ 0) (ha : ∀ x : PlaceImpl k F, x.oneLeFinrank 0 u⁻¹ → x.oneLeFinrank 0 a) :
    ∃ n : ℕ, ∀ x : PlaceImpl k F, x.oneLeFinrank 0 u → x.oneLeFinrank 0 (a * u ^ n) := by
  by_cases a0 : a = 0
  · exact ⟨0, fun x _ => Or.inl (by simp [a0])⟩
  refine ⟨(hC.ratFunc_4 k F a a0).toFinset.sup fun x => (-x.valuationIdentity a).toNat, fun x hx => ?_⟩
  by_cases h : x.oneLeFinrank 0 a
  · simpa using x.algebraMapInProof_3 hC.unfoldVAdd h (x.powMem hC hx _)
  · have h1 := Finset.le_sup (f := fun x : PlaceImpl k F => (-x.valuationIdentity a).toNat)
      ((hC.ratFunc_4 k F a a0).mem_toFinset.2 fun h0 => h (Or.inr h0.ge))
    refine x.leTransInProof ?_ (x.algebraMapInProof_3 hC.unfoldVAdd (Or.inr le_rfl)
      (succPowSucc_2 hC x ((notInvNeZeroOrderIdentity hC x hu).1 fun hh => h (ha x hh)) _))
    omega

theorem algebraMapIff_3 (hC : CardInjectiveSupportMonomialPrimes) (x : PlaceImpl k F) (f : F) (l : k) :
    x.oneLeFinrank 1 (f - algebraMap k F l) ↔ x.oneLeFinrank 0 f ∧ x.val f = l := by
  refine ⟨fun h1 => ?_, fun h => h.2 ▸ x.algebraMapInProof_11 hC h.1⟩
  have h2 : x.oneLeFinrank 0 f := by
    simpa using hC.addValuationWithTop _ _ x 0 _ _ (x.leTransInProof (by norm_num) h1) (x.algebraMapInProof_4 hC.ratFunc l)
  have h3 := (x.iffAlgebraMap hC (x.leTransInProof (by norm_num) h1)).2 h1
  rw [x.valuationBound_11 hC h2 (x.algebraMapInProof_4 hC.ratFunc l), x.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2] at h3
  exact ⟨h2, sub_eq_zero.1 h3⟩

theorem algebraMapIff_20 (hC : CardInjectiveSupportMonomialPrimes) (x : PlaceImpl k F) (f : F) (l : k) : x.oneLeFinrank 0 (f - algebraMap k F l) ↔ x.oneLeFinrank 0 f :=
  ⟨fun h => by simpa using hC.addValuationWithTop _ _ x 0 _ _ h (x.algebraMapInProof_4 hC.ratFunc l),
    fun h => x.subEqAddNeg hC.unfoldVAdd hC.addValuationWithTop h (x.algebraMapInProof_4 hC.ratFunc l)⟩

theorem powIff_27 (hC : CardInjectiveSupportMonomialPrimes) (x : PlaceImpl k F) {f g : F} (hf : f ≠ 0) (n : ℕ) (h1 : x.oneLeFinrank 0 f → x.oneLeFinrank 0 g)
    (h2 : x.oneLeFinrank 0 f⁻¹ → x.oneLeFinrank 0 (g * f⁻¹ ^ n)) : x.oneLeFinrank 0 (f ^ (n + 1) + g) ↔ x.oneLeFinrank 0 f := by
  refine ⟨fun h => by_contra fun hn => hn ?_, fun h => hC.addValuationWithTop _ _ x 0 _ _ (x.powMem hC h _) (h1 h)⟩
  have h3 : x.oneLeFinrank 0 f⁻¹ := x.leTransInProof (by norm_num) ((notInvNeZeroOrderIdentity hC x (inv_ne_zero hf)).1 (by rwa [inv_inv]))
  have := x.subEqAddNeg hC.unfoldVAdd hC.addValuationWithTop (x.algebraMapInProof_3 hC.unfoldVAdd h (x.powMem hC h3 n)) (h2 h3)
  rw [add_zero] at this
  convert this using 1
  rw [inv_pow]
  field_simp
  ring

end Arithmetic.FunctionFieldCurves.NodalReduction
