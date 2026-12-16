import P.ArithmeticMiyaokaYau.SearchProcedure.ArithmeticEffectiveFormCondition

noncomputable section

namespace Arithmetic.EffectiveFormImpl.UniformCondition

open MvPolynomial V.SchemeSetting SearchHeights Encodable

@[reducible] def subringInProof_7 (x : ℕ → ℂ) (t : ℂ) : Prop := Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t

theorem algebraMapInProof_2 (C : SearchProcedureMvPolynomialCondition) (p q : SearchProcedure) (u : ℕ → ℂ) : (p.mul q).val u = p.val u * q.val u := by
  have h1 := (C (p.mul q) q).2.2.2.2.2.1 ℂ u
  have h2 := (C p q).2.2.1
  have h3 := (C p q).2.2.2.2.2.1 ℂ u
  have h4 := (C q p).2.2.2.2.2.1 ℂ u
  rw [h1, h2, map_mul, ← h3, ← h4]

def searchProcedure (l : List SearchProcedure) : SearchProcedure := l.foldr SearchProcedure.mul [(false, [])]

theorem prodIdentity_4 (C : SearchProcedureMvPolynomialCondition) (l : List SearchProcedure) (u : ℕ → ℂ) :
    (searchProcedure l).val u = (l.map fun p => p.val u).prod := by
  induction l with
  | nil => simp [searchProcedure, SearchProcedure.val]
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    exact algebraMapInProof_2 C p _ u

theorem iffArithmeticEffectiveForm_2 (C : SearchProcedureMvPolynomialCondition) {u u' : ℕ → ℂ} (h : ReadCondition u u') (p : SearchProcedure) : p.val u = 0 ↔ p.val u' = 0 := by
  rw [(C p p).2.2.2.2.2.1 ℂ u, (C p p).2.2.2.2.2.1 ℂ u']
  exact h _

theorem valueNeZero_593 (leRflLtPowSelf : TopCondition_2) {p : SearchProcedure} {x : ℕ → ℂ} {t : ℂ} (ht : subringInProof_7 x t)
    (hp : ∃ t', p.val (logGtRec t' x) ≠ 0) : p.val (logGtRec t x) ≠ 0 :=
  fun h => ht ((leRflLtPowSelf.relation x t).2 ⟨p, h, hp⟩)

theorem transfer (leRflLtPowSelf : TopCondition_2) (C : SearchProcedureMvPolynomialCondition) {x x' : ℕ → ℂ} (hs : ReadCondition x x') {p : SearchProcedure}
    (hp : ∃ t, p.val (logGtRec t x) ≠ 0) : ∃ t, p.val (logGtRec t x') ≠ 0 := by
  obtain ⟨t, -, ht⟩ := leRflLtPowSelf.avoid ℕ x ∅ Set.countable_empty
  obtain ⟨t', -, ht'⟩ := leRflLtPowSelf.avoid ℕ x' ∅ Set.countable_empty
  exact ⟨t', fun h => valueNeZero_593 leRflLtPowSelf ht hp ((iffArithmeticEffectiveForm_2 C (leRflLtPowSelf.free x x' t t' hs ht ht') p).2 h)⟩

theorem sMemEval (T : BallEtaleSizedIteratesData) (leRflLtPowSelf : TopCondition_2) (hK : SearchProcedureCondition) (G : List SearchProcedure) (x : ℕ → ℂ) (t₁ : ℂ)
    (ht₁ : subringInProof_7 x t₁) (hG : ¬ArithmeticSearchHeightsCondition G (logGtRec t₁ x)) :
    ∃ p : SearchProcedure, (∃ t, p.val (logGtRec t x) ≠ 0) ∧ ∀ t, ArithmeticSearchHeightsCondition G (logGtRec t x) → p.val (logGtRec t x) = 0 := by
  classical
  by_contra hno
  push Not at hno
  have C := T.code
  obtain ⟨ZcImpl, -, hZImpl⟩ := (aevalIff T (addGt_51 T (c := fun q : SearchProcedure => q) Computable.id)).1
  obtain ⟨hAevalIffAddGt, -, hNZ⟩ := (aevalIff T (addGt_51 T (c := fun q : SearchProcedure => q) Computable.id)).2
  obtain ⟨IsPrimeMvPolynomialCondition, -, wittVector_115⟩ := (aevalIff T (termVarGt T (c := fun q : SearchProcedure => q) Computable.id)).2
  let nz : SearchProcedure → Prop := fun p => ∃ t, p.val (logGtRec t x) ≠ 0
  let F : SearchProcedure ⊕ SearchProcedure ⊕ Unit → List SearchProcedure := Sum.elim (fun q => if q.val x = 0 then ZcImpl q else hAevalIffAddGt q)
    (Sum.elim (fun p => if nz p then IsPrimeMvPolynomialCondition p else []) fun _ => G)
  let E' : ℕ → List SearchProcedure := fun i => (decode (α := SearchProcedure ⊕ SearchProcedure ⊕ Unit) i).elim [] F
  have hEImpl : ∀ s, E' (encode s) = F s := fun s => by
    show Option.elim (decode (α := SearchProcedure ⊕ SearchProcedure ⊕ Unit) (encode s)) [] F = F s
    rw [encodek]
    rfl
  have triv : ∀ u, ArithmeticSearchHeightsCondition [] u := fun u => ⟨u, by simp⟩
  have hfsImpl : ∀ N, ∃ u, ∀ i ≤ N, ArithmeticSearchHeightsCondition (E' i) u := by
    intro N
    let Ps : List SearchProcedure := ((List.range (N + 1)).filterMap fun i =>
      (decode (α := SearchProcedure ⊕ SearchProcedure ⊕ Unit) i).bind fun s => s.elim (fun _ => none) (Sum.elim some fun _ => none)).filter
        fun p => decide (nz p)
    have hPs : ∀ p ∈ Ps, nz p := fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2
    obtain ⟨t₀, -, ht₀⟩ := leRflLtPowSelf.avoid ℕ x ∅ Set.countable_empty
    have hnz : nz (searchProcedure Ps) := ⟨t₀, by
      rw [prodIdentity_4 C]
      refine List.prod_ne_zero fun h0 => ?_
      obtain ⟨p, hp, hp0⟩ := List.mem_map.1 h0
      exact valueNeZero_593 leRflLtPowSelf ht₀ (hPs p hp) hp0⟩
    obtain ⟨t, evalRingHomInProof_6, hEvalGtElim⟩ := hno _ hnz
    rw [prodIdentity_4 C] at hEvalGtElim
    refine ⟨logGtRec t x, fun i hi => ?_⟩
    cases hd : decode (α := SearchProcedure ⊕ SearchProcedure ⊕ Unit) i with
    | none =>
      have e : E' i = [] := by
        show Option.elim (decode (α := SearchProcedure ⊕ SearchProcedure ⊕ Unit) i) [] F = _
        rw [hd]
        rfl
      rw [e]
      exact triv _
    | some s =>
      have e : E' i = F s := by
        show Option.elim (decode (α := SearchProcedure ⊕ SearchProcedure ⊕ Unit) i) [] F = _
        rw [hd]
        rfl
      rw [e]
      rcases s with q | p | _
      · by_cases hq : q.val x = 0
        · show ArithmeticSearchHeightsCondition (if q.val x = 0 then ZcImpl q else hAevalIffAddGt q) _
          rw [ite_eq_left hq]
          exact (hZImpl q _).1 hq
        · show ArithmeticSearchHeightsCondition (if q.val x = 0 then ZcImpl q else hAevalIffAddGt q) _
          rw [ite_eq_right hq]
          exact (hNZ q _).1 hq
      · by_cases hp : nz p
        · show ArithmeticSearchHeightsCondition (if nz p then IsPrimeMvPolynomialCondition p else []) _
          rw [ite_eq_left hp]
          refine (wittVector_115 p _).1 fun h0 => hEvalGtElim (List.prod_eq_zero (List.mem_map.2 ⟨p, ?_, h0⟩))
          exact List.mem_filter.2 ⟨List.mem_filterMap.2 ⟨i, List.mem_range.2 (Nat.lt_succ_of_le hi),
            by rw [hd]; rfl⟩, decide_eq_true hp⟩
        · show ArithmeticSearchHeightsCondition (if nz p then IsPrimeMvPolynomialCondition p else []) _
          rw [ite_eq_right hp]
          exact triv _
      · exact evalRingHomInProof_6
  obtain ⟨u, hu⟩ := hK E' hfsImpl
  have hValuationIff : ReadCondition x fun i => u (i + 1) := by
    intro P
    obtain ⟨r, hr, -⟩ := (C [] []).2.2.2.2.2.2 P
    have e1 : aeval x P = r.val x := by rw [← hr, (C r r).2.2.2.2.2.1 ℂ x]
    have e2 : aeval (fun i => u (i + 1)) P = r.val fun i => u (i + 1) := by
      rw [← hr, (C r r).2.2.2.2.2.1 ℂ (fun i => u (i + 1))]
    rw [e1, e2]
    have hF := hu (encode (Sum.inl r : SearchProcedure ⊕ SearchProcedure ⊕ Unit))
    rw [hEImpl] at hF
    change ArithmeticSearchHeightsCondition (if r.val x = 0 then ZcImpl r else hAevalIffAddGt r) u at hF
    by_cases hr0 : r.val x = 0
    · rw [ite_eq_left hr0] at hF
      exact ⟨fun _ => (hZImpl r u).2 hF, fun _ => hr0⟩
    · rw [ite_eq_right hr0] at hF
      exact ⟨fun h => absurd h hr0, fun h => absurd h ((hNZ r u).2 hF)⟩
  have ht' : subringInProof_7 (fun i => u (i + 1)) (u 0) := by
    intro halg
    obtain ⟨p, hp0, hp⟩ := (leRflLtPowSelf.relation _ _).1 halg
    have hTransferIdentity_3 : nz p := transfer leRflLtPowSelf C (fun P => (hValuationIff P).symm) hp
    have hF := hu (encode (Sum.inr (Sum.inl p) : SearchProcedure ⊕ SearchProcedure ⊕ Unit))
    rw [hEImpl] at hF
    change ArithmeticSearchHeightsCondition (if nz p then IsPrimeMvPolynomialCondition p else []) u at hF
    rw [ite_eq_left hTransferIdentity_3] at hF
    rw [addEqZ] at hp0
    exact (wittVector_115 p u).2 hF hp0
  have hsh : ArithmeticSearchHeightsCondition G (logGtRec (u 0) fun i => u (i + 1)) := by
    rw [addEqZ]
    have hF := hu (encode (Sum.inr (Sum.inr ()) : SearchProcedure ⊕ SearchProcedure ⊕ Unit))
    rwa [hEImpl] at hF
  exact hG (leRflLtPowSelf.shadow G _ _ (leRflLtPowSelf.free _ x _ _ (fun P => (hValuationIff P).symm) ht' ht₁) hsh)

end Arithmetic.EffectiveFormImpl.UniformCondition
