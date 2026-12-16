module
public import P.SmallPlaneModels.ChartEquations.DegreeEqNatDegree
public import P.SmallPlaneModels.ChartEquations.LinSingleLeftInj
public import P.SmallPlaneModels.ChartEquations.AdjoinEqTop
public import P.SmallPlaneModels.ChartEquations.AlgebraMapValuationSubring
public import P.SmallPlaneModels.DifferentialsAndResidues.CanonicalHeightsIdentity

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [submoduleInProof_4 k L]

theorem addMembership_24 {io : Type} [Fintype io] {A : Dv k L} {n n₀ c : ℕ} (hA : A.degree = n)
    (hg : 2 * genusImpl k L + 1 ≤ n) (hc : ArithmeticCondition_17 k c) (hcnImpl : n₀ * n + n ≤ c) {e : io → L}
    (he : Submodule.span k (Set.range e) = pImpl A) (T : Finset (valuationSubringInProof k L)) (hT : T.Nonempty)
    (hcard : T.card ≤ n₀) {s₀ : L} (hs₀ : s₀ ∈ pImpl A) (hex : ∀ P ∈ T, WithZeroExpCondition A s₀ P) :
    ∃ (la₁ la₂ : io → Fin (c + 1)) (G : k[X][Y]),
      CoeffConditionNatDegreeMvData A ![s₀, arithmeticInProof_28 e la₁, arithmeticInProof_28 e la₂] G ∧
        ∀ P ∈ T, MvPolynomialSubtypeCondition (arithmeticInProof_28 e la₁ / s₀) (arithmeticInProof_28 e la₂ / s₀) G P := by
  classical
  have hFactorialBound : 2 * (genusImpl k L : ℤ) + 1 ≤ A.degree := by rw [hA]; exact_mod_cast hg
  obtain ⟨P₀, hP₀⟩ := hT
  have hs0 : s₀ ≠ 0 := (hex P₀ hP₀).lamNeZero
  have hmem : ∀ la : io → Fin (c + 1), arithmeticInProof_28 e la ∈ pImpl A := fun la => he ▸ submoduleMembership_41 e la
  have hlt : ∀ {P : valuationSubringInProof k L} {f : L}, WithZeroExpCondition A s₀ P → P.1 f < 1 →
      P.1 (f * s₀) < WithZero.exp (A P) := fun h hf => by
    rw [map_mul, h]
    exact mul_lt_of_lt_one_left (zero_lt_iff.2 WithZero.exp_ne_zero) hf
  have hle : ∀ {P : valuationSubringInProof k L} {t : L}, WithZeroExpCondition A s₀ P → t ∈ pImpl A → P.1 (t / s₀) ≤ 1 := by
    intro P t h ht
    have := withZeroIff.1 ht P
    rw [← h, ← div_mul_cancel₀ t hs0, map_mul] at this
    exact (mul_le_iff_le_one_left (zero_lt_iff.2 (by rw [h]; exact WithZero.exp_ne_zero))).1 this
  have hsub : ∀ {D : Dv k L} {P : valuationSubringInProof k L} {f : L}, f ∈ pImpl D → P.1 f < WithZero.exp (D P) →
      f ∈ pImpl (D - mvPolynomialEqAeval P) := fun hf h => by
    by_contra h'
    exact h.ne ((subIff_34 hf).2 h')
  have hdivImpl : ∀ (t : L) (b : k), t - b • s₀ = (t / s₀ - algebraMap k L b) * s₀ := fun t b => by
    rw [Algebra.smul_def, sub_mul, div_mul_cancel₀ t hs0]
  have hsmulImpl : ∀ b : k, b • s₀ ∈ (k ∙ s₀) := fun b =>
    Submodule.smul_mem _ b (Submodule.mem_span_singleton_self s₀)
  have hsup : ∀ P Q : valuationSubringInProof k L, ¬pImpl A ≤ (k ∙ s₀) ⊔ pImpl (A - mvPolynomialEqAeval P - mvPolynomialEqAeval Q) := fun P Q h => by
    have h1 := Submodule.finrank_mono h
    have h2 := Submodule.finrank_add_le_finrank_add_finrank (k ∙ s₀) (pImpl (A - mvPolynomialEqAeval P - mvPolynomialEqAeval Q))
    have h3 := canonicalHeightsIdentity_4 hFactorialBound P Q
    rw [finrank_span_singleton hs0] at h2
    unfold canonicalHeights_2 at h3
    omega
  have hptImpl : ∀ Q : valuationSubringInProof k L, ¬pImpl A ≤ pImpl (A - mvPolynomialEqAeval Q) := fun Q h => by
    have h1 := Submodule.finrank_mono h
    have hQ : (mvPolynomialEqAeval Q : Dv k L).degree = 1 := Finsupp.degree_single Q 1
    have h2 := canonicalHeightsEqDegree (D := A) (by omega)
    have h3 := canonicalHeightsEqDegree (D := A - mvPolynomialEqAeval Q) (by rw [map_sub]; omega)
    rw [map_sub] at h3
    unfold canonicalHeights_2 at h2 h3
    omega
  obtain ⟨Z₀, hCardIff, dependsOnInProof_13⟩ := cardIff_3 hs₀ hs0
  have hn₀ : n₀ ≤ n₀ * n := Nat.le_mul_of_pos_right n₀ (by omega)
  obtain ⟨la₁, hAddMembershipDisjSum⟩ := addMembership_14 hc e (Z₀.disjSum T)
    (by rw [Finset.card_disjSum]; omega)
    (Sum.elim (fun Q => pImpl (A - mvPolynomialEqAeval Q)) fun P => (k ∙ s₀) ⊔ pImpl (A - mvPolynomialEqAeval P - mvPolynomialEqAeval P))
    (by rintro (Q | P) - <;> rw [he]; exacts [hptImpl Q, hsup P P])
  set s₁ := arithmeticInProof_28 e la₁
  have hEncardEqLtOfLeOfLt : ∀ P ∈ T, s₁ ∉ (k ∙ s₀) ⊔ pImpl (A - mvPolynomialEqAeval P - mvPolynomialEqAeval P) := fun P hP =>
    hAddMembershipDisjSum (.inr P) (Finset.inr_mem_disjSum.2 hP)
  have transcendentalAlgebraMap_9 : ∀ P, WithZeroExpCondition A s₀ P ∨ WithZeroExpCondition A s₁ P := fun P => by
    by_cases h : WithZeroExpCondition A s₀ P
    · exact .inl h
    · exact .inr ((subIff_34 (hmem la₁)).2
        (hAddMembershipDisjSum (.inl P) (Finset.inl_mem_disjSum.2 ((dependsOnInProof_13 P).2 h))))
  set a : valuationSubringInProof k L → k := fun P => P.ev (s₁ / s₀)
  have hd : ∀ P, s₁ - a P • s₀ ∈ pImpl A := fun P => sub_mem (hmem la₁) (Submodule.smul_mem _ _ hs₀)
  have hd0Impl : ∀ P ∈ T, s₁ - a P • s₀ ≠ 0 := fun P hP h => hEncardEqLtOfLeOfLt P hP <| by
    rw [sub_eq_zero.1 h]
    exact Submodule.mem_sup_left (hsmulImpl _)
  have hx1 : ∀ P ∈ T, P.valuationIdentity (s₁ / s₀ - algebraMap k L (a P)) = 1 := fun P hP => by
    have depthInProof_18 : P.1 (s₁ - a P • s₀) < WithZero.exp (A P) := by
      rw [hdivImpl]
      exact hlt (hex P hP) (P.specMapIdentity (hle (hex P hP) (hmem la₁)))
    have hnot : s₁ - a P • s₀ ∉ pImpl (A - mvPolynomialEqAeval P - mvPolynomialEqAeval P) := fun h => hEncardEqLtOfLeOfLt P hP <|
      Submodule.mem_sup.2 ⟨_, hsmulImpl (a P), _, h, add_sub_cancel _ _⟩
    have h := (valuationIdentityIff_6 (hd0Impl P hP)).1 (withZeroIdentity_2 (hsub (hd P) depthInProof_18) hnot)
    have hNeInProof : s₁ / s₀ - algebraMap k L (a P) ≠ 0 := fun h' => hd0Impl P hP (by rw [hdivImpl, h', zero_mul])
    rw [hdivImpl, P.orderIdentity_2 hNeInProof hs0, (valuationIdentityIff_6 hs0).1 (hex P hP)] at h
    simp at h
    omega
  have : ∀ P, ∃ Z : Finset (valuationSubringInProof k L), P ∈ T →
      (Z.card : ℤ) ≤ A.degree ∧ ∀ Q, Q ∈ Z ↔ ¬WithZeroExpCondition A (s₁ - a P • s₀) Q := fun P =>
    if hP : P ∈ T then (cardIff_3 (hd P) (hd0Impl P hP)).imp fun _ hZImpl _ => hZImpl
    else ⟨∅, fun h => (hP h).elim⟩
  choose Z hZImpl using this
  obtain ⟨la₂, hAddMembershipSigma⟩ := addMembership_14 hc e (T.sigma Z)
    (by
      have h := Finset.sum_le_card_nsmul T (fun P => (Z P).card) n fun P hP => by
        have := (hZImpl P hP).1; omega
      rw [Finset.card_sigma]
      have := Nat.mul_le_mul_right n hcard
      rw [smul_eq_mul] at h
      omega)
    (fun j => (k ∙ s₀) ⊔ pImpl (A - mvPolynomialEqAeval j.1 - mvPolynomialEqAeval j.2)) fun j _ => by rw [he]; exact hsup _ _
  set s₂ := arithmeticInProof_28 e la₂
  set b : valuationSubringInProof k L → k := fun P => P.ev (s₂ / s₀)
  have hy1 : ∀ P ∈ T, P.1 (s₂ / s₀ - algebraMap k L (b P)) < 1 := fun P hP =>
    P.specMapIdentity (hle (hex P hP) (hmem la₂))
  have hsep : ∀ P ∈ T, ∀ Q : valuationSubringInProof k L, Q.1 (s₁ / s₀ - algebraMap k L (a P)) < 1 →
      Q.1 (s₂ / s₀ - algebraMap k L (b P)) < 1 → Q = P := by
    intro P hP Q hx hy
    by_contra hQP
    have hAevalGtElim : WithZeroExpCondition A s₀ Q := by
      rcases transcendentalAlgebraMap_9 Q with h | h
      · exact h
      have hle₁ : Q.1 (s₁ / s₀) ≤ 1 := by
        rw [← sub_add_cancel (s₁ / s₀) (algebraMap k L (a P))]
        exact Q.1.map_add_le hx.le ((Q.vAddIffValuation _).1 (Q.algebraMapEqZero _).ge)
      have : Q.1 s₁ ≤ Q.1 s₀ := by
        rw [← div_mul_cancel₀ s₁ hs0, map_mul]
        exact mul_le_of_le_one_left' hle₁
      exact le_antisymm (withZeroIff.1 hs₀ Q) (h.symm.trans_le this)
    have hAevalNePoint : Q ∈ Z P := ((hZImpl P hP).2 Q).2 fun h => (hlt hAevalGtElim hx).ne (by rw [← hdivImpl]; exact h)
    refine hAddMembershipSigma ⟨P, Q⟩ (Finset.mem_sigma.2 ⟨hP, hAevalNePoint⟩) <|
      Submodule.mem_sup.2 ⟨_, hsmulImpl (b P), _, ?_, add_sub_cancel _ _⟩
    have hP' := hsub (sub_mem (hmem la₂) (Submodule.smul_mem _ (b P) hs₀))
      (by rw [hdivImpl]; exact hlt (hex P hP) (hy1 P hP))
    refine hsub hP' ?_
    rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hQP, sub_zero, hdivImpl]
    exact hlt hAevalGtElim hy
  have hX : arithmeticInProof_6 ![s₀, s₁, s₂] = s₁ / s₀ := rfl
  have hchart : CommGroupTopologicalSpaceOpenData A ![s₀, s₁, s₂] :=
    { mem := fun i => by fin_cases i <;> simp [hs₀] <;> exact hmem _
      free := transcendentalAlgebraMap_9
      transcendental := transcendentalIffRange.2 fun ⟨c', hc'⟩ => by
        have h := hx1 P₀ hP₀
        rw [← hX, ← hc', ← map_sub, valuationSubringInProof.algebraMapEqZero] at h
        exact zero_ne_one h
      intermediateFieldEqTop := adjoinEqTop_22  P₀ (hx1 P₀ hP₀) (hy1 P₀ hP₀) (hsep P₀ hP₀) }
  obtain ⟨G, hG⟩ := hchart.existsTranscendentalCastNatCast (by
    rw [hA, Int.cast_natCast]
    exact hc n (by omega) (by omega))
  exact ⟨la₁, la₂, G, hG, fun P hP =>
    hG.finsuppEqAdd.algebraMapValuationSubring P (hx1 P hP) (hy1 P hP) (hsep P hP)⟩

end Arithmetic.CurveReduction
