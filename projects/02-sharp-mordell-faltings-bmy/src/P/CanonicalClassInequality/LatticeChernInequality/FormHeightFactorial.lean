import P.CanonicalClassInequality.LatticeChernInequality.Count
import P.CanonicalClassInequality.LatticeChernInequality.StatementEqProofType

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem closedKey : ArithmeticCondition_240 := by
  intro stepsInProof L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch hclImpl ρ e M H hAb hM hH A
  have := hx.closed
  have key : ∀ n : ℕ, B H (c A) ≤ B H (c (A ⊔ Submodule.span K (e '' {j | j.1 < n}))) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      by_cases hn : n < ρ
      swap
      · have : {j : Fin ρ | j.1 < n + 1} = {j | j.1 < n} := by
          ext j; have := j.2; simp only [Set.mem_setOf_eq]; omega
        rwa [this]
      have e1 : {j : Fin ρ | j.1 < n + 1} = insert ⟨n, hn⟩ {j | j.1 < n} := by
        ext j; simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Fin.ext_iff]; omega
      rw [e1, Set.image_insert_eq, Submodule.span_insert, sup_comm (K ∙ _), ← sup_assoc]
      by_cases hw : e ⟨n, hn⟩ ∈ A ⊔ Submodule.span K (e '' {j | j.1 < n})
      · rwa [sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hw)]
      obtain ⟨N, hN⟩ := (stepsInProof L Ω K t x ht hx W G _ _).1 hclImpl.span hw
      have h1 := (hclImpl.step _ _ _ hN).1.right hB H
      have h2 := hH (N - M ⟨n, hn⟩) (valuationBound_29.mpr ⟨1, one_ne_zero, fun V hV => by
        obtain ⟨u, hu⟩ := appIdentity_2 (M ⟨n, hn⟩) V
        obtain ⟨w, w1Impl, w2Impl, submoduleExpSym⟩ := hAb V hV _ u hu
        rw [map_one, subIdentity_14, one_le_div₀ (valuePos_32 _ V), ← gEqZero.mp hu]
        refine (hN.2 V hV u).mp ⟨w - u • e ⟨n, hn⟩, Submodule.mem_sup_right (e.mem_span_image.mpr fun j hj => ?_), by
          rw [add_sub_cancel]; exact iffHBoundToAddSubgroup.mp w1Impl⟩
        have hj := Finsupp.mem_support_iff.mp hj
        rcases lt_trichotomy j ⟨n, hn⟩ with h | rfl | h
        · exact h
        · simp [submoduleExpSym] at hj
        · simp [w2Impl j h, h.ne'] at hj⟩)
      have h3 := hM ⟨n, hn⟩
      simp only [map_sub] at h1 h2 h3
      linarith
  have := key ρ
  rwa [show {j : Fin ρ | j.1 < ρ} = Set.univ by simp, Set.image_univ, e.span_eq, sup_top_eq] at this

theorem formHeightFactorial : ArithmeticCondition_271 := by
  intro hquotInProof_2 formHeightImpl hFormHeightIdentity_2 hOrdNonneg stepsInProof impInProof_28 hClosureMembership hclosedInProof_4 hclosedInProof argumentInProof_2 formHeightFactorial_2 factorialInProof_9 isWeightedHomogeneous_33 hPos L Ω K _ _ _ _ _ t x ht hx B hB W _ _ ρ
    G e e' M M' D H hS hAb hM hH hp hT
  have := hx.closed
  have := Module.Finite.of_basis e
  obtain ⟨f1, f2, -, f4, f5⟩ := formHeightImpl L Ω K t x ht hx B hB
  obtain ⟨⟨o, ho⟩, -⟩ := hOrdNonneg ρ
  obtain ⟨i1Impl, i2Impl⟩ := impInProof_28 L Ω K t x ht hx W ρ G e o M ho
  obtain ⟨c, ch, hclImpl⟩ := hClosureMembership L Ω K t x ht hx B hB W G D (i2Impl (i1Impl.mp hS))
  obtain ⟨s1, s2⟩ := hclosedInProof L Ω K t x ht hx B hB W G D c ch hclImpl ρ o e M ho (i1Impl.mp hS)
  rw [← s2, ← s1.right hB]
  refine hquotInProof_2 K W (IsPrimeTrdegCondition K) ⟨B, ringHomBound K t, H, EffectiveFormImpl L Ω, c, ch⟩ ⟨inferInstance, hB.symm, f1, f2,
    hFormHeightIdentity_2 L Ω K t x ht hx B hB, effectiveForm_19, fun _ _ => effectiveForm_10, fun _ _ h => effectiveForm_7 h, fun E h => ⟨f5 E h, hH E h⟩,
    ⟨hp, (hH _ f4).trans_eq (hB.symm _ _)⟩, hclImpl.bot, fun A A' h hr => ?_,
    (argumentInProof_2 L Ω K t x ht hx B hB W G D c ch hclImpl).1, fun A A' h hs => ?_, fun Q X hQ h1 h2 => ?_,
    isWeightedHomogeneous_33 L Ω K t x ht hx B hB W G D c ch hclImpl hT, hPos L Ω K t x ht hx B hB W G D c ch hclImpl ρ e' M' H hAb hM hH⟩
  · have r : finrank K A' = finrank K A + 1 := by
      have : (finrank K A' : ℝ) = finrank K A + 1 := by unfold finrankLeMinpoly at hr; linarith
      exact_mod_cast this
    obtain ⟨w, w1Impl, w2Impl⟩ := SetLike.exists_of_lt (h.lt_of_ne fun e0 => by rw [e0] at r; omega)
    have lt : A < A ⊔ K ∙ w := left_lt_sup.mpr fun h => w2Impl ((Submodule.span_singleton_le_iff_mem _ _).mp h)
    have eA : A ⊔ K ∙ w = A' := Submodule.eq_of_le_of_finrank_le
      (sup_le h ((Submodule.span_singleton_le_iff_mem _ _).mpr w1Impl)) (r ▸ Submodule.finrank_lt_finrank_of_lt lt)
    obtain ⟨N, hN⟩ := (stepsInProof L Ω K t x ht hx W G A w).1 hclImpl.span w2Impl
    obtain ⟨a1, a2⟩ := hclImpl.step _ _ _ hN
    rw [eA] at a1 a2
    exact a2.trans (a1.both hB a1).symm
  · obtain ⟨r, G', D', j, a1, a2, a3⟩ := hclosedInProof_4 L Ω K t x ht hx B hB W G D c ch hclImpl A A' h
    have r1 : ∀ C, finrankLeMinpoly A (j C) = finrank K C := fun C => by rw [finrankLeMinpoly, (a3 C).2.2]; push_cast; ring
    have r2 : finrankLeMinpoly A A' = finrank K (Fin r → K) := by rw [← a2, r1, finrank_top]
    have := formHeightFactorial_2 L Ω K t x ht hx B hB _ G' D' _ _ a1 fun C => by
      have := hs (j C) (a3 C).1 (a3 C).2.1
      rw [r1, r2] at this
      simpa only [a2] using this
    rw [r2]
    simpa only [a2] using this
  · obtain ⟨r, G', D', j, a1, a2, a3⟩ := hclosedInProof_4 L Ω K t x ht hx B hB W G D c ch hclImpl ⊥ Q bot_le
    simp only [hclImpl.bot.1, hclImpl.bot.2, sub_zero, finrank_bot, zero_add] at a1 a3
    obtain ⟨m, m0, l, b1Impl, b2Impl⟩ := factorialInProof_9 L Ω K t x ht hx B hB _ G' D' _ _ a1 X
      (by rw [← finrank_top, ← (a3 ⊤).2.2, a2, hQ]) h1 (by simpa only [a2] using h2)
    exact ⟨m, m0, fun i => j (l i), fun i => ⟨(a3 _).2.1, (a3 _).2.2.trans (b1Impl i)⟩, by simpa only [a2] using b2Impl⟩

end Arithmetic.Parshin.LatticeChernInequality
