import P.CurvesOverFunctionFields.SemistableReduction.Subring

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem aevalEqSum {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {K : IntermediateField Ω F}
    (a : Derivation ℤ F F) (e : F) (q : Polynomial K) :
    a (aeval e q) = aeval e (derivative q) * a e + q.sum (fun k c => e ^ k * a (c : F)) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, derivative_add, map_add, hp, hq, Polynomial.sum_add_index]
    · ring
    · intro i; simp
    · intro i c c'; simp [mul_add]
  | monomial n c =>
    rw [aeval_monomial, derivative_monomial, aeval_monomial,
      Polynomial.sum_monomial_index _ _ (by simp), Derivation.leibniz, Derivation.leibniz_pow]
    have hn : ((n : K) : F) = (n : F) := map_natCast (algebraMap K F) n
    simp only [IntermediateField.algebraMap_apply, smul_eq_mul, nsmul_eq_mul, IntermediateField.coe_mul, hn]
    ring

theorem finiteDimensionalTranscendental : GenConditionCondition := by
  intro errInProof_16 liftInProof_38 hLamMembership logMax_19 setInProof_4 hSE hRMembership L Ω F _ _ _ _ _ b hb w z a hw hfin hc hz
  have : FiniteDimensional Ω⟮z⟯ F := hfin
  have logHeightLeNum : ∀ r : Ω⟮z⟯, w (a r) ≤ w r := hRMembership L Ω F b hb w z a hw hc hz
  have htrImpl : Transcendental Ω z := ((errInProof_16 L Ω F b hb) w z hw).2.1
  obtain ⟨n, v, hviImpl, hvl⟩ := logMax_19 L Ω F b hb z htrImpl hfin
  obtain ⟨i0, hi0Impl⟩ := (hvl w).1 hw
  obtain ⟨r, e, hspanImpl, appendInProof_8⟩ := setInProof_4 L Ω F b hb z (Fin (n + 1)) v i0 hfin hvl
  have hSumEqUniv : ∀ c : Fin r → Ω⟮z⟯, univSup_5 v (∑ i, c i • e i) = Finset.univ.sup fun i => w (c i : F) := by
    intro c
    rw [appendInProof_8 c]
    simp only [Valuation.comap_apply, IntermediateField.algebraMap_apply, hi0Impl]
  have he1 : ∀ k, univSup_5 v (e k) = 1 := by
    intro k
    have h := hSumEqUniv (Pi.single k 1)
    have hs : ∑ i, (Pi.single k (1 : Ω⟮z⟯) : Fin r → Ω⟮z⟯) i • e i = e k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [hik]
      · simp
    rw [hs] at h
    rw [h]
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik]
    · have := Finset.le_sup (f := fun i => w ((Pi.single k (1 : Ω⟮z⟯) : Fin r → Ω⟮z⟯) i : F))
        (Finset.mem_univ k)
      simpa using this
  have hValuationEqBy_2 : ∀ f, w f ≤ univSup_5 v f := fun f => hi0Impl ▸ leRflLe_2 v f i0
  have hbound : ∀ C : ℝ≥0, 1 ≤ C → (∀ j, w (a (e j)) ≤ C) → ∀ f, w (a f) ≤ C * univSup_5 v f := by
    intro C hcomapImpl hSubsetAdjoinIdentity f
    have hf : f ∈ Submodule.span Ω⟮z⟯ (Set.range e) := by rw [hspanImpl]; exact Submodule.mem_top
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω⟮z⟯).1 hf
    rw [hSumEqUniv, map_sum]
    apply Valuation.map_sum_le
    intro k _
    have hTotalDegreeLePow : w (c k : F) ≤ Finset.univ.sup fun i => w (c i : F) :=
      Finset.le_sup (f := fun i => w (c i : F)) (Finset.mem_univ k)
    have mvPolynomialOptionEquivPolynomial : w (e k) ≤ 1 := (hValuationEqBy_2 (e k)).trans (he1 k).le
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    apply Valuation.map_add_le
    · rw [map_mul, mul_comm C]
      exact mul_le_mul' hTotalDegreeLePow (hSubsetAdjoinIdentity k)
    · rw [map_mul]
      calc w (e k) * w (a (c k : F)) ≤ 1 * w (c k : F) := mul_le_mul' mvPolynomialOptionEquivPolynomial (logHeightLeNum (c k))
        _ ≤ C * Finset.univ.sup fun i => w (c i : F) := by
          rw [one_mul]; exact hTotalDegreeLePow.trans (le_mul_of_one_le_left (by positivity) hcomapImpl)
  have hallImpl : ∀ j, w (a (e j)) ≤ 1 := by
    by_contra hcon
    simp only [not_forall, not_le] at hcon
    obtain ⟨j1Impl, hj1⟩ := hcon
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => w (a (e j))) ⟨j1Impl, Finset.mem_univ _⟩
    have hjC : 1 < w (a (e j)) := lt_of_lt_of_le hj1 (hj j1Impl (Finset.mem_univ _))
    have hBijOnGt := hbound (w (a (e j))) hjC.le (fun k => hj k (Finset.mem_univ _))
    have hej : ∀ i, v i (e j) ≤ 1 := fun i => (leRflLe_2 v (e j) i).trans (he1 j).le
    obtain ⟨q, hq⟩ := hSE L Ω F b hb z (Fin (n + 1)) v hfin hvl (e j) hej
    obtain ⟨hqc, -, hNatDegreeStrictBound⟩ := hq i0
    rw [hi0Impl] at hqc hNatDegreeStrictBound
    have hsum : w (q.sum fun k c => e j ^ k * a (c : F)) ≤ 1 := by
      rw [Polynomial.sum_def]
      apply Valuation.map_sum_le
      intro k _
      rw [map_mul, map_pow]
      have hMulLeMul : w (e j) ≤ 1 := hi0Impl ▸ hej i0
      calc w (e j) ^ k * w (a (q.coeff k : F)) ≤ 1 * 1 :=
            mul_le_mul' (pow_le_one₀ (by positivity) hMulLeMul) ((logHeightLeNum _).trans (hqc k))
        _ = 1 := one_mul 1
    have hmainImpl : w (aeval (e j) (derivative q) * a (e j)) = w (a (e j)) := by
      rw [map_mul, hNatDegreeStrictBound, one_mul]
    have heq : w (a (aeval (e j) q)) = w (a (e j)) := by
      rw [aevalEqSum, w.map_add_eq_of_lt_left (by rw [hmainImpl]; exact lt_of_le_of_lt hsum hjC), hmainImpl]
    have hAevalEqOnePos : univSup_5 v (aeval (e j) q) < 1 := (iffSupLtIff one_pos).2 fun i => (hq i).2.1
    have h := hBijOnGt (aeval (e j) q)
    rw [heq] at h
    exact absurd h (not_le.2 (mul_lt_of_lt_one_right (lt_trans one_pos hjC) hAevalEqOnePos))
  have hsup : ∀ f, w (a f) ≤ univSup_5 v f := fun f => by
    simpa using hbound 1 le_rfl hallImpl f
  intro f
  by_cases hf : f = 0
  · simp [hf]
  have hwf : 0 < w f := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hf)
  have hM0Impl : 0 < univSup_5 v f := lt_of_lt_of_le hwf (hValuationEqBy_2 f)
  have hs0 : 0 < w f / univSup_5 v f := div_pos hwf hM0Impl
  have hs1 : w f / univSup_5 v f ≤ 1 := div_le_one_of_le₀ (hValuationEqBy_2 f) (by positivity)
  have fIdentity : ∀ i, StrictDerivationCondition b (v i) := fun i =>
    (liftInProof_38 L Ω F b hb (v i) z ((hvl (v i)).2 ⟨i, rfl⟩)).2.2 inferInstance
  obtain ⟨u, hu⟩ := hLamMembership L Ω F b hb (Fin (n + 1)) v hviImpl fIdentity (fun i => if i = i0 then 1 else 0)
    (w f / univSup_5 v f) hs0
  have hu0 : w (u - 1) < 1 := by
    have := hu i0
    simp only [hi0Impl, ↓reduceIte] at this
    exact lt_of_lt_of_le this hs1
  have hwu : w u = 1 := by
    have := Valuation.map_eq_of_sub_lt w (x := 1) (y := u) (by rw [map_one]; exact hu0)
    rwa [map_one] at this
  have hotherImpl : ∀ i, i ≠ i0 → v i u < w f / univSup_5 v f := by
    intro i hi
    have := hu i
    simpa [hi] using this
  have hsuImpl : univSup_5 v u ≤ 1 := univSupIff.2 fun i => by
    by_cases hi : i = i0
    · rw [hi, hi0Impl, hwu]
    · exact (hotherImpl i hi).le.trans hs1
  have hsuf : univSup_5 v (u * f) ≤ w f := univSupIff.2 fun i => by
    by_cases hi : i = i0
    · rw [hi, hi0Impl, map_mul, hwu, one_mul]
    · rw [map_mul]
      calc v i u * v i f ≤ (w f / univSup_5 v f) * univSup_5 v f := mul_le_mul' (hotherImpl i hi).le (leRflLe_2 v f i)
        _ = w f := div_mul_cancel₀ _ (ne_of_gt hM0Impl)
  have hkeyImpl : u * a f = a (u * f) - f * a u := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  have h1 : w (a (u * f)) ≤ w f := (hsup _).trans hsuf
  have h2 : w (f * a u) ≤ w f := by
    rw [map_mul]; exact mul_le_of_le_one_right (by positivity) ((hsup u).trans hsuImpl)
  calc w (a f) = w (u * a f) := by rw [map_mul, hwu, one_mul]
    _ = w (a (u * f) - f * a u) := by rw [hkeyImpl]
    _ ≤ max (w (a (u * f))) (w (f * a u)) := Valuation.map_sub _ _ _
    _ ≤ w f := max_le h1 h2

end Arithmetic.FunctionFieldCurves.NodalReduction
