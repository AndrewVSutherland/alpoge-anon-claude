import P.ArithmeticMiyaokaYau.WronskianConditions.ParSpan

noncomputable section

namespace Arithmetic.Parshin.Loc

open Module FunctionFieldCurves Val
open scoped NNReal Classical

theorem hGGHspan : FactorialConditionMonicCondition := by
  intro T hb hI h1 h2 h3 L Ω F _ _ _ _ _ _ t₀ hB hg X b S M hM E μ hE f hf hJImpl
  obtain ⟨s, hs, t, ht, hP⟩ := h1 L Ω F t₀ hB hg X b S M hM hE.primInProof E hE.mulMemOfReal.1
  have topIdentity_2 := h2 L Ω F t₀ hB X b S M hM.pre E μ 15 s t hE hP
  have nd : ∀ β ∈ E, β ∈ S.rangeBound := fun β h => (Finset.mem_filter.mp (hE.mulMemOfReal.1 h)).1
  obtain ⟨u, hu, v, hvImpl, e⟩ := h3 L Ω F t₀ hB X b S M hM.pre hE.primInProof 15 17 le_rfl s hP.mem.1 t hP.mem.2.1 hP.mem.2.2 μ
    hE.small.2.le (fun γ h => by
      rw [Algebra.algebraMap_eq_smul_one]
      exact topIdentity_2 γ 1 (M.ring T.evalEqPow.aevalEqAlgebraMap γ).one_mem fun h' =>
        (h (h'.elim (nd γ) fun h' => S.topMemRangeBound.mp (nd _ h'))).elim) (μ • f) fun γ => by
      rw [smul_mul_assoc]
      refine topIdentity_2 γ _ (((hb L Ω F t₀ hB X b S M hM.pre 32).1 f).mp hf γ) fun h => h.elim (hJImpl γ) fun h => ?_
      have := hJImpl _ h
      rwa [(hI L Ω F t₀ hB X b S M hM.pre γ).1, (T.loc.parInProof L Ω F t₀ hB X b S M hM.pre γ
        (S.topMemRangeBound.mp (nd _ h))).1, Even.neg_pow (by decide)] at this
  rw [sq, mul_smul, e]
  exact addIdentity_7 (affinePoint (.mulRight Ω u) (fun a h => aMembership_8 (by exact ⟨a, h, u, hu, rfl⟩)) hs)
    (affinePoint (.mulRight Ω v) (fun a h => aMembership_8 (by exact ⟨a, h, v, hvImpl, rfl⟩)) ht)

end Arithmetic.Parshin.Loc
