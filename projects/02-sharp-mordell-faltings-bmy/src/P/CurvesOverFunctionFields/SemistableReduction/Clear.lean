import P.CurvesOverFunctionFields.SemistableReduction.Subring
import P.CurvesOverFunctionFields.SemistableReduction.AlgebraMapIff
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

private theorem clear {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F]
    {b : Valuation Ω ℝ≥0} (hC : CardInjectiveSupportMonomialPrimes) (mulIdentity_5 : ValuationCoeffGenIdentityOffDiagData L b) (f a : F) :
    ∃ p : Polynomial Ω, genIdentity b p = 1 ∧ (∀ x : PlaceImpl Ω F, x.oneLeFinrank 0 f → x.oneLeFinrank 0 (aeval f p * a)) ∧
      ∀ c, p.IsRoot c → ∃ x : PlaceImpl Ω F, x.oneLeFinrank 0 f ∧ x.val f = c ∧ ¬x.oneLeFinrank 0 a := by
  have fin : {x : PlaceImpl Ω F | x.oneLeFinrank 0 f ∧ ¬x.oneLeFinrank 0 a}.Finite := by
    by_cases ha : a = 0
    · simp [ha, PlaceImpl.oneLeFinrank]
    · exact (hC.ratFunc_4 Ω F a ha).subset fun x h h0 => h.2 (Or.inr h0.ge)
  let q : Polynomial Ω := ∏ x ∈ fin.toFinset, (X - C (x.val f)) ^ (-x.valuationIdentity a).toNat
  have q0 : q ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => pow_ne_zero _ (X_sub_C_ne_zero _)
  obtain ⟨k, hk⟩ := mulIdentity_5.hitImpl q
  have g0Impl : genIdentity b q ≠ 0 := fun h => q0 ((mulIdentity_5.zero q).1 h)
  refine ⟨C (q.coeff k)⁻¹ * q, by rw [mulIdentity_5.mul, mulIdentity_5.const, map_inv₀, ← hk, inv_mul_cancel₀ g0Impl], fun x hx => ?_,
    fun c hc => ?_⟩
  · have reg : ∀ p : Polynomial Ω, x.oneLeFinrank 0 (aeval f p) := fun p => by
      rw [aeval_eq_sum_range]
      exact x.sumMembership hC.addValuationWithTop _ _ _ fun n _ => by
        simpa [Algebra.smul_def] using x.algebraMapInProof_3 hC.unfoldVAdd (x.algebraMapInProof_4 hC.ratFunc _) (x.powMem hC hx n)
    by_cases h : x.oneLeFinrank 0 a
    · simpa using x.algebraMapInProof_3 hC.unfoldVAdd (reg (C (q.coeff k)⁻¹ * q)) h
    · obtain ⟨r, hr⟩ : (X - C (x.val f)) ^ (-x.valuationIdentity a).toNat ∣ C (q.coeff k)⁻¹ * q :=
        (Finset.dvd_prod_of_mem _ (fin.mem_toFinset.2 ⟨hx, h⟩)).mul_left _
      have h1 : ∀ n : ℕ, x.oneLeFinrank n ((f - algebraMap Ω F (x.val f)) ^ n) := fun n => by
        induction n with
        | zero => simpa using x.algebraMapInProof_4 hC.ratFunc 1
        | succ n ih => simpa [pow_succ] using x.algebraMapInProof_3 hC.unfoldVAdd ih (x.algebraMapInProof_11 hC hx)
      rw [hr, map_mul, map_pow, map_sub, aeval_X, aeval_C]
      exact x.leTransInProof (by omega) (x.algebraMapInProof_3 hC.unfoldVAdd (x.algebraMapInProof_3 hC.unfoldVAdd (h1 _) (reg r)) (Or.inr le_rfl))
  · have mvPolynomialInProof : q.coeff k ≠ 0 := fun h => g0Impl (by simp [hk, h])
    simp only [IsRoot.def, eval_mul, eval_C, mul_eq_zero, inv_eq_zero, mvPolynomialInProof, false_or] at hc
    simp only [q, eval_prod, Finset.prod_eq_zero_iff, eval_pow, eval_sub, eval_X, eval_C] at hc
    obtain ⟨x, hx, h⟩ := hc
    exact ⟨x, (fin.mem_toFinset.1 hx).1, (sub_eq_zero.1 (pow_eq_zero_iff'.1 h).1).symm, (fin.mem_toFinset.1 hx).2⟩

theorem selfFib : ArithmeticAbelianHeightsCondition_45 := by
  intro hC hP hG hK hI L Ω F _ _ _ _ _ _ b S V hb hV f hf
  have k := hK L Ω F b S V hb hV
  have valuationEqOne_8 := hI L Ω F b S V hb hV f hf
  have g : ∀ i, ContinuousOnPtsCondition b (V.v i) f := fun i => (hf _).2 ⟨i, rfl⟩
  have self : f ∈ V.A Ω f := ⟨fun _ h => h, fun i => ((k.algebraicIndependentIdentity i f).1 (g i)).1⟩
  have fib : ∀ l : L, {β : S.endInProof | V.CoeffEvalCondition f β ∧ V.ev β f = l}.Finite := fun l => by
    refine (Set.finite_iUnion fun i => (hC.ratFunc_4 L (S.K i) _
      (sub_ne_zero.2 (((k.algebraicIndependentIdentity i f).1 (g i)).2 l))).image (Sigma.mk i)).subset ?_
    rintro ⟨i, P⟩ ⟨h1, rfl⟩
    have := (P.valuationIdentityIff (sub_ne_zero.2 (((k.algebraicIndependentIdentity i f).1 (g i)).2 _))).1 (P.algebraMapInProof_11 hC h1)
    exact Set.mem_iUnion.2 ⟨i, P, fun h => absurd (this.trans h.le) (by norm_num), rfl⟩
  refine ⟨g, ((hG L Ω F b hb _ f).2 (g S.pos.some)).2.2.1, ⟨{
      carrier := V.A Ω f
      mul_mem' ha hb := ⟨fun x hx => by simpa using x.algebraMapInProof_3 hC.unfoldVAdd (ha.1 x hx) (hb.1 x hx),
        fun i => hV.mulLeOne (ha.2 i) (hb.2 i)⟩
      one_mem' := ⟨fun x _ => by simpa using x.algebraMapInProof_4 hC.ratFunc 1, by simp⟩
      add_mem' ha hb := ⟨fun x hx => hC.addValuationWithTop _ _ x 0 _ _ (ha.1 x hx) (hb.1 x hx),
        fun i => hV.addLeOne (ha.2 i) (hb.2 i)⟩
      zero_mem' := ⟨fun _ _ => Or.inl rfl, by simp⟩
      neg_mem' ha := ⟨fun x hx => x.unfoldMapNeg hC.unfoldVAdd (ha.1 x hx), by simpa using ha.2⟩ }, rfl⟩, self,
    fun c hc => ⟨fun x _ => x.algebraMapInProof_4 hC.ratFunc c, fun i => by rwa [hV.ext]⟩, fun a ha => (valuationEqOne_8 a ha).1,
    fun a ha => (valuationEqOne_8 a ha).2.1, fun a ha => (valuationEqOne_8 a ha).2.2, fun β hβ a ha a' ha' => ?_, fun β hβ a ha a' ha' => ?_,
    fun β c l h => ?_, fun l => ⟨fib l, fun i => ?_⟩, fun β => (fib (V.ev β f)).subset fun β' h => ⟨h.2.1,
      (h.2.2 f self).symm⟩, fun β β' x h => ⟨fun h' => ⟨h.1, h'.1, fun a ha => hb.xEqY_2 (h.2.2 a ha)
      (h'.2.2 a ha)⟩, fun h' => ⟨h'.2.1, h.2.1, fun a ha => h'.2.2 a ha ▸ h.2.2 a ha⟩⟩, clear hC (hP L Ω b hb) f⟩
  · unfold ValuationRedRedData.ev
    rw [hV.polynomialIdentityIdentity_2 _ _ _ (ha.2 _) (ha'.2 _)]
    exact β.2.addNePadicValRat hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 ((valuationEqOne_8 a ha).1 β hβ) ((valuationEqOne_8 a' ha').1 β hβ)
  · unfold ValuationRedRedData.ev
    rw [hV.polynomialIdentityIdentity _ _ _ (ha.2 _) (ha'.2 _)]
    exact β.2.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 ((valuationEqOne_8 a ha).1 β hβ) ((valuationEqOne_8 a' ha').1 β hβ)
  · unfold ValuationRedRedData.ev
    rw [k.const _ c l h, β.2.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2]
  · have n := ((k.algebraicIndependentIdentity i f).1 (g i)).2
    obtain ⟨P, hP⟩ := existsFinsuppSingle (k := L) hC (a := (V.red i f - algebraMap L _ l)⁻¹) fun c hc =>
      n (c⁻¹ + l) (by rw [map_add, map_inv₀, ← hc, inv_inv, sub_add_cancel])
    have h1 : P.oneLeFinrank 1 (V.red i f - algebraMap L _ l) := Or.inr (by
      have := P.orderIdentity hC.unfoldVAdd (sub_ne_zero.2 (n l))
      have : ¬0 ≤ P.valuationIdentity (V.red i f - algebraMap L _ l)⁻¹ := fun h => hP (Or.inr h)
      omega)
    have h2 : P.oneLeFinrank 0 (V.red i f) := by
      simpa using hC.addValuationWithTop _ _ P 0 _ _ (P.leTransInProof (by norm_num) h1) (P.algebraMapInProof_4 hC.ratFunc l)
    have h3 := (P.iffAlgebraMap hC (P.leTransInProof (by norm_num) h1)).2 h1
    rw [P.valuationBound_11 hC h2 (P.algebraMapInProof_4 hC.ratFunc l), P.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2] at h3
    exact ⟨P, h2, sub_eq_zero.1 h3⟩

end Arithmetic.FunctionFieldCurves.NodalReduction
