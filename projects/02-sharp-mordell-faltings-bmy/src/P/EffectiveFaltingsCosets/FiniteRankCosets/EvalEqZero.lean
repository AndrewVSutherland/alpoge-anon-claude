module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.IntegralAt
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.Specialises

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial LogForms

namespace MvPolynomialHomogeneousCondition
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ}

def evalEqZero_4 (G : ω.GroupLaw) (o o' : Fin (r + 1)) : Set (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :=
  Set.range (fun i => rename Sum.inl (ρ i)) ∪ Set.range (fun i => rename Sum.inr (ρ i)) ∪
    {X (Sum.inl o) - 1, X (Sum.inr o') - 1} ∪ {q | ∃ j finiteIndexInProof_20, ω.Λ finiteIndexInProof_20 = ∅ ∧ q = G.law j finiteIndexInProof_20}

theorem aevalEqInr (G : ω.GroupLaw) {o o' : Fin (r + 1)} {L : Type} [Field L] [Algebra k L]
    {x y : Fin (r + 1) → L} (hx : ω.AevalCondition o x) (hy : ω.AevalCondition o' y) {q} (hq : q ∈ evalEqZero_4 G o o') :
    aeval (Sum.elim x y) q = 0 ∨ ∃ j finiteIndexInProof_20, ω.Λ finiteIndexInProof_20 = ∅ ∧ q = G.law j finiteIndexInProof_20 := by
  rcases hq with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | hq) | hq
  · left
    rw [aeval_rename, Sum.elim_comp_inl]
    exact hx.2.2 i
  · left
    rw [aeval_rename, Sum.elim_comp_inr]
    exact hy.2.2 i
  · left
    rcases hq with rfl | rfl
    · simp [hx.2.1]
    · simp [hy.2.1]
  · exact Or.inr hq

theorem idealEqTop_4 (hρ : Homogeneous ρ) (G : ω.GroupLaw) {o o' : Fin (r + 1)} (ho : ω.Λ o = ∅)
    (ho' : ω.Λ o' = ∅) : Ideal.span (evalEqZero_4 G o o') = ⊤ := by
  by_contra hNeInProof
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hNeInProof
  letI := Ideal.Quotient.field M
  set e := (Ideal.Quotient.mkₐ k M) ∘ X
  have hzeroImpl : ∀ q ∈ evalEqZero_4 G o o', aeval e q = 0 := fun q hq => by
    rw [← DFunLike.congr_fun (aeval_unique (Ideal.Quotient.mkₐ k M)) q, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    exact hle (Ideal.subset_span hq)
  have hchart : ∀ (b : Fin (r + 1)) (s : Fin (r + 1) → Fin (r + 1) ⊕ Fin (r + 1)), ω.Λ b = ∅ →
      (∀ i, rename s (ρ i) ∈ evalEqZero_4 G o o') → X (s b) - 1 ∈ evalEqZero_4 G o o' → ω.AevalCondition b (e ∘ s) := by
    intro b s hb hLogEqS hs
    refine ⟨hb, ?_, fun i => ?_⟩
    · have h := hzeroImpl _ hs
      rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
    · rw [← aeval_rename]
      exact hzeroImpl _ (hLogEqS i)
  have hx := hchart o Sum.inl ho (fun i => Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))) (Or.inl (Or.inr (Or.inl rfl)))
  have hy := hchart o' Sum.inr ho' (fun i => Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))
    (Or.inl (Or.inr (Or.inr rfl)))
  obtain ⟨P, hP⟩ := Point.existsPoint hρ hx.2.2 ⟨o, ho, by rw [hx.2.1]; exact one_ne_zero⟩
  obtain ⟨Q, hQ⟩ := Point.existsPoint hρ hy.2.2 ⟨o', ho', by rw [hy.2.1]; exact one_ne_zero⟩
  obtain ⟨j, l, hjl⟩ := G.complete _ P Q _ _ hP hQ
  obtain ⟨finiteIndexInProof_20, hPowEqHo, hz⟩ := (G.sound _ P Q _ _ hP hQ j l hjl).interiorInProof
  apply hz
  rw [Sum.elim_comp_inl_inr]
  exact hzeroImpl _ (Or.inr ⟨j, finiteIndexInProof_20, hPowEqHo, rfl⟩)

theorem aevalMemAdjoin {σ L : Type} [Field L] [Algebra k L] (O : ValuationSubring L) (p : MvPolynomial σ k)
    (hp : ∀ t ∈ p.coeffs, algebraMap k L t ∈ O) {x : σ → L} (hx : ∀ i, x i ∈ O) : aeval x p ∈ O := by
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun m hm => mul_mem (hp _ (coeff_mem_coeffs m (mem_support_iff.mp hm)))
    (prod_mem fun i _ => pow_mem (hx i) _)

theorem integralAt_3 {L : Type} [Field L] [Algebra k L] {O : ValuationSubring L} {P : ω.Point L} {x y}
    (hx : P.SrcCompatAevalIffTgtData x) (hy : P.SrcCompatAevalIffTgtData y) (h : IntegralAtImpl ω.Λ O x) : IntegralAtImpl ω.Λ O y := by
  obtain ⟨u, hu, rfl⟩ := hx.existsAlgebraMapRange hy
  obtain ⟨o, ho, hxo, hO⟩ := h
  refine ⟨o, ho, by simp [hu, hxo], fun l => ?_⟩
  simpa [mul_div_mul_left _ _ hu] using hO l

theorem oMembership_44 (hρ : Homogeneous ρ) {L : Type} [Field L] [Algebra k L]
    {O : ValuationSubring L} {P : ω.Point L} {x} (hP : P.SrcCompatAevalIffTgtData x) (hx : IntegralAtImpl ω.Λ O x) :
    ∃ o x', ω.AevalCondition o x' ∧ P.SrcCompatAevalIffTgtData x' ∧ ∀ l, x' l ∈ O := by
  obtain ⟨o, ho, hxo, hO⟩ := hx
  have h := hP.smul (inv_ne_zero hxo)
  refine ⟨o, _, ⟨ho, ?_, Point.SrcCompatAevalIffTgtData.aevalIffEval hρ h⟩, h, fun l => ?_⟩
  · simp [hxo]
  · simpa [div_eq_inv_mul] using hO l

theorem existsIntegralAt (G : ω.GroupLaw) {o o' : Fin (r + 1)} {n : ℕ}
    {f g : Fin n → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} (hg : ∀ i, g i ∈ evalEqZero_4 G o o')
    (hfg : ∑ i, f i * g i = 1) {L : Type} [Field L] [Algebra k L] (O : ValuationSubring L)
    (hf : ∀ i, ∀ t ∈ (f i).coeffs, algebraMap k L t ∈ O)
    (hPowEqMatrix : ∀ j l, ∀ t ∈ (G.law j l).coeffs, algebraMap k L t ∈ O) {P Q : G.Point L} {x y}
    (hx : ω.AevalCondition o x) (hy : ω.AevalCondition o' y) (hPx : P.SrcCompatAevalIffTgtData x) (complexInProof_11 : Q.SrcCompatAevalIffTgtData y) (hxO : ∀ l, x l ∈ O)
    (hyO : ∀ l, y l ∈ O) : ∃ z, (P - Q).SrcCompatAevalIffTgtData z ∧ IntegralAtImpl ω.Λ O z := by
  have hOMembership_5 : ∀ s, Sum.elim x y s ∈ O := fun s => by cases s <;> simp [hxO, hyO]
  obtain ⟨j, finiteIndexInProof_20, hPowEqHo, hv1⟩ : ∃ j finiteIndexInProof_20, ω.Λ finiteIndexInProof_20 = ∅ ∧ 1 ≤ O.valuation (aeval (Sum.elim x y) (G.law j finiteIndexInProof_20)) := by
    by_contra hno
    push_neg at hno
    have hsum : O.valuation (∑ i, aeval (Sum.elim x y) (f i) * aeval (Sum.elim x y) (g i)) < 1 := by
      refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
      rcases aevalEqInr G hx hy (hg i) with h0 | ⟨j, finiteIndexInProof_20, hPowEqHo, hgi⟩
      · rw [h0, mul_zero, map_zero]
        exact zero_lt_one
      · rw [map_mul, hgi]
        exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (aevalMemAdjoin O _ (hf i) hOMembership_5))).trans_lt
          (hno j finiteIndexInProof_20 hPowEqHo)
    have h1 := congrArg (aeval (Sum.elim x y)) hfg
    simp only [map_sum, map_mul, map_one] at h1
    rw [h1, map_one] at hsum
    exact lt_irrefl _ hsum
  have hle : O.valuation (aeval (Sum.elim x y) (G.law j finiteIndexInProof_20)) ≤ 1 :=
    (O.valuation_le_one_iff _).2 (aevalMemAdjoin O _ (hPowEqMatrix j finiteIndexInProof_20) hOMembership_5)
  have h1 := le_antisymm hle hv1
  have hz : aeval (Sum.elim x y) (G.law j finiteIndexInProof_20) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  have hinv : (aeval (Sum.elim x y) (G.law j finiteIndexInProof_20))⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, h1, inv_one]
  refine ⟨_, G.sound L P Q x y hPx complexInProof_11 j finiteIndexInProof_20 hz, finiteIndexInProof_20, hPowEqHo, hz, fun l => ?_⟩
  rw [div_eq_mul_inv]
  exact mul_mem (aevalMemAdjoin O _ (hPowEqMatrix j l) hOMembership_5) hinv

end MvPolynomialHomogeneousCondition

open MvPolynomialHomogeneousCondition in
theorem mvPolynomialInProof_306 : MvPolynomialHomogeneousCondition := by
  intro k _ r ι ρ hρ ω G
  classical
  have hc : ∀ o o' : Fin (r + 1), ∃ (n : ℕ) (f g : Fin n → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k),
      ω.Λ o = ∅ → ω.Λ o' = ∅ → (∀ i, g i ∈ evalEqZero_4 G o o') ∧ ∑ i, f i * g i = 1 := by
    intro o o'
    by_cases h : ω.Λ o = ∅ ∧ ω.Λ o' = ∅
    · have h1 : (1 : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) ∈ Ideal.span (evalEqZero_4 G o o') := by
        rw [idealEqTop_4 hρ G h.1 h.2]
        exact Submodule.mem_top
      obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp h1
      exact ⟨n, f, fun i => g i, fun _ _ => ⟨fun i => (g i).2, hfg⟩⟩
    · exact ⟨0, Fin.elim0, Fin.elim0, fun ho ho' => (h ⟨ho, ho'⟩).elim⟩
  choose n f g hfg using hc
  obtain ⟨finiteIndexInProof_14, hONonneg_3, hz₀⟩ := (0 : G.Point k).2.2
  set z₀ := (0 : G.Point k).1.rep
  refine ⟨(Finset.univ.biUnion fun p : Fin (r + 1) × Fin (r + 1) =>
      Finset.univ.biUnion fun i => (f p.1 p.2 i).coeffs) ∪
    (Finset.univ.biUnion fun p : Fin G.n × Fin (r + 1) => (G.law p.1 p.2).coeffs) ∪
    Finset.univ.image (fun l => z₀ l / z₀ finiteIndexInProof_14), fun L _ _ O hT => ?_⟩
  have hf : ∀ o o' i, ∀ t ∈ (f o o' i).coeffs, algebraMap k L t ∈ O := fun o o' i t ht =>
    hT t (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨(o, o'), Finset.mem_univ _, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ht⟩⟩)))
  have hPowEqMatrix : ∀ j l, ∀ t ∈ (G.law j l).coeffs, algebraMap k L t ∈ O := fun j l t ht =>
    hT t (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨(j, l), Finset.mem_univ _, ht⟩)))
  have hsub : ∀ P Q : G.Point L, (∃ x, P.SrcCompatAevalIffTgtData x ∧ IntegralAtImpl ω.Λ O x) → (∃ x, Q.SrcCompatAevalIffTgtData x ∧ IntegralAtImpl ω.Λ O x) →
      ∃ z, (P - Q).SrcCompatAevalIffTgtData z ∧ IntegralAtImpl ω.Λ O z := by
    rintro P Q ⟨x, hPx, hx⟩ ⟨y, complexInProof_11, hy⟩
    obtain ⟨o, x', hx', hPx', hxO⟩ := oMembership_44 hρ hPx hx
    obtain ⟨o', y', hy', hHyOMembership, hyO⟩ := oMembership_44 hρ complexInProof_11 hy
    obtain ⟨hg, hfg'⟩ := hfg o o' hx'.1 hy'.1
    exact existsIntegralAt G hg hfg' O (hf o o') hPowEqMatrix hx' hy' hPx' hHyOMembership hxO hyO
  have hzeroImpl : ∃ x, (0 : G.Point L).SrcCompatAevalIffTgtData x ∧ IntegralAtImpl ω.Λ O x := by
    have h := G.pointGtHIdentityGt hρ (Algebra.ofId k L) (Point.repInProof (0 : G.Point k))
    rw [map_zero] at h
    refine ⟨_, h, finiteIndexInProof_14, hONonneg_3, (map_ne_zero _).2 hz₀, fun l => ?_⟩
    rw [← map_div₀]
    exact hT _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨l, Finset.mem_univ _, rfl⟩))
  refine ⟨AddSubgroup.ofSub {P | ∃ x, P.SrcCompatAevalIffTgtData x ∧ IntegralAtImpl ω.Λ O x} ⟨0, hzeroImpl⟩ fun P hP Q hQ => ?_,
    fun P x hP => ⟨fun ⟨y, hy, hI⟩ => integralAt_3 hy hP hI, fun hI => ⟨x, hP, hI⟩⟩⟩
  obtain ⟨z, hz, hI⟩ := hsub P Q hP hQ
  exact ⟨z, by rwa [← sub_eq_add_neg], hI⟩

end Corollaries.LogCotangent
