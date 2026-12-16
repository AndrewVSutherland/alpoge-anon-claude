module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.Specialises
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.IntegralAt
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace CharZeroMvPolynomialCondition_12
open MvPolynomial LogForms
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ}

private theorem aevalEqAlgebraMap_2 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

private theorem aevalIdentity_21 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem mvPolynomialEqAeval_5 {E T : Type} [Field E] [Algebra k E] [CommRing T] [Algebra k T] [Algebra E T]
    [IsScalarTower k E T] (t : Fin (r + 1) → T) (c : Fin (r + 1) → E)
    (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    aeval t (aeval (Sum.elim X fun m => C (c m)) p : MvPolynomial (Fin (r + 1)) E) =
      aeval (Sum.elim t fun m => IsScalarTower.toAlgHom k E T (c m)) p := by
  have := aevalIdentity_21 ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
    (Sum.elim X fun m => C (c m)) p
  have hfunImpl : (fun l => ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
      (Sum.elim X (fun m => C (c m)) l)) = Sum.elim t fun m => IsScalarTower.toAlgHom k E T (c m) := by
    funext s
    cases s <;> simp
  rw [hfunImpl, AlgHom.restrictScalars_apply] at this
  exact this.symm

private theorem aevalMemAdjoin {R K σ : Type} [CommSemiring R] [Field K] [Algebra R K] (O : ValuationSubring K)
    (hR : ∀ a, algebraMap R K a ∈ O) {z : σ → K} (hz : ∀ l, z l ∈ O) (p : MvPolynomial σ R) :
    aeval z p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hR a
  | add p q hp hq => simpa using O.add_mem _ _ hp hq
  | mul_X p i hp => simpa using O.mul_mem _ _ hp (hz i)

def mvPolynomialInProof_923 (G : ω.GroupLaw) {E : Type} [Field E] [Algebra k E] (Q : MvPolynomial (Fin (r + 1)) E)
    (c : Fin (r + 1) → E) (j : Fin G.n) : MvPolynomial (Fin (r + 1)) E :=
  bind₁ (fun l => (aeval (Sum.elim X fun m => C (c m)) (G.law j l) : MvPolynomial (Fin (r + 1)) E)) Q

private theorem aevalIdentity_759 (G : ω.GroupLaw) {E T : Type} [Field E] [Algebra k E] [CommRing T]
    [Algebra k T] [Algebra E T] [IsScalarTower k E T] (Q : MvPolynomial (Fin (r + 1)) E) (c : Fin (r + 1) → E)
    (j : Fin G.n) (t : Fin (r + 1) → T) :
    aeval t (mvPolynomialInProof_923 G Q c j) =
      aeval (fun l => aeval (Sum.elim t fun m => IsScalarTower.toAlgHom k E T (c m)) (G.law j l)) Q := by
  rw [mvPolynomialInProof_923, aeval_bind₁]
  simp only [mvPolynomialEqAeval_5]

private theorem aevalEqOne (G : ω.GroupLaw) (hρ : Homogeneous ρ) {E K : Type} [Field E] [IsAlgClosed E]
    [Field K] [Algebra k E] [Algebra k K] [Algebra E K] [IsScalarTower k E K] {P : G.Point K}
    {ξ : Fin (r + 1) → K} (hP : P.SrcCompatAevalIffTgtData ξ) {o : Fin (r + 1)} (ho : ω.Λ o = ∅) (applyNonneg_2 : ξ o = 1)
    (S : G.Point E → Prop) (Q : MvPolynomial (Fin (r + 1)) E)
    (h : ∀ (p : G.Point E) (x : Fin (r + 1) → E), P.Specialises E p → p.SrcCompatAevalIffTgtData x →
      ∃ (s : G.Point E) (c : Fin (r + 1) → E) (j : Fin G.n), S s ∧ s.SrcCompatAevalIffTgtData c ∧
        aeval (fun l => aeval (Sum.elim x c) (G.law j l)) Q ≠ 0) :
    ∃ (n : ℕ) (b : Fin n → MvPolynomial (Fin (r + 1)) E) (s : Fin n → G.Point E) (c : Fin n → Fin (r + 1) → E)
      (j : Fin n → Fin G.n), (∀ i, S (s i) ∧ (s i).SrcCompatAevalIffTgtData (c i)) ∧
      ∑ i, aeval ξ (b i) * aeval (fun l => aeval (Sum.elim ξ fun m => IsScalarTower.toAlgHom k E K (c i m))
        (G.law (j i) l)) Q = 1 := by
  classical
  let F : {t : G.Point E × (Fin (r + 1) → E) × Fin G.n // S t.1 ∧ t.1.SrcCompatAevalIffTgtData t.2.1} →
      MvPolynomial (Fin (r + 1)) E := fun t => mvPolynomialInProof_923 G Q t.1.2.1 t.1.2.2
  have htop : RingHom.ker (aeval ξ : MvPolynomial (Fin (r + 1)) E →ₐ[E] K) ⊔ Ideal.span (Set.range F) = ⊤ := by
    by_contra hNeInProof
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hNeInProof
    obtain ⟨x, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 hM
    have hx : ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q = 0 → aeval x q = 0 := fun q hq =>
      (mem_vanishingIdeal_singleton_iff x q).1 (hle (Ideal.mem_sup_left (RingHom.mem_ker.2 hq)))
    have hxo : x o = 1 := by
      have := hx (X o - 1) (by simp [applyNonneg_2])
      simpa [sub_eq_zero] using this
    have aevalInProof_91 : ∀ i, aeval x (ρ i) = 0 := fun i => by
      have := hx (map (algebraMap k E) (ρ i))
        (by rw [aeval_map_algebraMap]; exact Point.SrcCompatAevalIffTgtData.aevalIffEval hρ hP i)
      rwa [aeval_map_algebraMap] at this
    obtain ⟨p, hp⟩ := Point.existsPoint (ω := ω) hρ aevalInProof_91 ⟨o, ho, by rw [hxo]; exact one_ne_zero⟩
    obtain ⟨s, c, j, hs, hc, hQ⟩ := h p x ((Point.aevalEqZero_5 hP hp applyNonneg_2 hxo).2 hx) hp
    apply hQ
    have hmem : F ⟨(s, c, j), hs, hc⟩ ∈ vanishingIdeal E {x} :=
      hle (Ideal.mem_sup_right (Ideal.subset_span ⟨_, rfl⟩))
    rw [mem_vanishingIdeal_singleton_iff, aevalIdentity_759] at hmem
    simpa using hmem
  have h1 : (1 : MvPolynomial (Fin (r + 1)) E) ∈
      RingHom.ker (aeval ξ : MvPolynomial (Fin (r + 1)) E →ₐ[E] K) ⊔ Ideal.span (Set.range F) := by
    rw [htop]
    exact Submodule.mem_top
  obtain ⟨a, ha, z, hz, hHouseEqBy⟩ := Submodule.mem_sup.1 h1
  obtain ⟨n, f, g, rfl⟩ := Submodule.mem_span_set'.1 hz
  choose t ht using fun i => (g i).2
  refine ⟨n, f, fun i => (t i).1.1, fun i => (t i).1.2.1, fun i => (t i).1.2.2, fun i => (t i).2, ?_⟩
  have := congrArg (aeval ξ) hHouseEqBy
  rw [map_add, RingHom.mem_ker.1 ha, zero_add, map_sum, map_one] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, map_mul, ← ht i, aevalIdentity_759]

private theorem aevalMembership_36 (G : ω.GroupLaw) (hρ : Homogeneous ρ) {E K : Type} [Field E] [IsAlgClosed E]
    [Field K] [Algebra k E] [Algebra k K] [Algebra E K] [IsScalarTower k E K] {P : G.Point K}
    {ξ : Fin (r + 1) → K} (hP : P.SrcCompatAevalIffTgtData ξ) {o : Fin (r + 1)} (ho : ω.Λ o = ∅) (applyNonneg_2 : ξ o ≠ 0)
    (S : G.Point E → Prop) (Q : MvPolynomial (Fin (r + 1)) E) {e : ℕ} (hQ : Q.IsHomogeneous e) (he : 0 < e)
    (h : ∀ (p : G.Point E) (x : Fin (r + 1) → E), P.Specialises E p → p.SrcCompatAevalIffTgtData x →
      ∃ (s : G.Point E) (c : Fin (r + 1) → E) (j : Fin G.n), S s ∧ s.SrcCompatAevalIffTgtData c ∧
        aeval (fun l => aeval (Sum.elim x c) (G.law j l)) Q ≠ 0) :
    ∃ Ls : List (G.Point E × (Fin (r + 1) → K)),
      (∀ t ∈ Ls, S t.1 ∧ (P - G.map hρ (IsScalarTower.toAlgHom k E K) t.1).SrcCompatAevalIffTgtData t.2 ∧ aeval t.2 Q ≠ 0) ∧
      ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → (∀ l, ξ l / ξ o ∈ O) →
        ∃ t ∈ Ls, (∀ l, t.2 l ∈ O) ∧ (aeval t.2 Q)⁻¹ ∈ O := by
  classical
  obtain ⟨finiteIndexInProof, hP', hFiniteIndexIdentity, hFiniteIndexHP⟩ : ∃ finiteIndexInProof : Fin (r + 1) → K, P.SrcCompatAevalIffTgtData finiteIndexInProof ∧ finiteIndexInProof o = 1 ∧ ∀ l, finiteIndexInProof l = ξ l / ξ o :=
    ⟨(ξ o)⁻¹ • ξ, hP.smul (inv_ne_zero applyNonneg_2), by simp [applyNonneg_2], fun l => by simp [div_eq_inv_mul]⟩
  obtain ⟨n, b, s, c, j, hscImpl, hsum⟩ := aevalEqOne G hρ hP' ho hFiniteIndexIdentity S Q h
  obtain ⟨y, hy⟩ : ∃ y : Fin n → Fin (r + 1) → K, ∀ i, y i =
      fun l => aeval (Sum.elim finiteIndexInProof fun m => IsScalarTower.toAlgHom k E K (c i m)) (G.law (j i) l) :=
    ⟨_, fun _ => rfl⟩
  simp only [← hy] at hsum
  have hmem : ∀ i, aeval (y i) Q ≠ 0 → (s i, y i) ∈
      (List.ofFn fun i => (s i, y i)).filter fun t => aeval t.2 Q ≠ 0 := fun i h0 =>
    List.mem_filter.2 ⟨List.mem_ofFn.2 ⟨i, rfl⟩, by simpa using h0⟩
  refine ⟨(List.ofFn fun i => (s i, y i)).filter fun t => aeval t.2 Q ≠ 0, ?_, ?_⟩
  · intro t ht
    obtain ⟨hti, elimInProof_170⟩ := List.mem_filter.1 ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hti
    have hQi : aeval (y i) Q ≠ 0 := by simpa using elimInProof_170
    refine ⟨(hscImpl i).1, ?_, hQi⟩
    obtain ⟨l, hl⟩ : ∃ l, y i l ≠ 0 := by
      by_contra hallImpl
      push_neg at hallImpl
      apply hQi
      have hy0 : y i = (0 : K) • y i := by
        funext l
        simp [hallImpl l]
      rw [hy0, aevalEqAlgebraMap_2 hQ, zero_pow he.ne', zero_mul]
    have hmapImpl := GroupLaw.pointGtHIdentityGt G hρ (IsScalarTower.toAlgHom k E K) (hscImpl i).2
    rw [hy i] at hl ⊢
    exact G.sound K P _ finiteIndexInProof _ hP' hmapImpl (j i) l hl
  · intro O hO hValuationIdentity_10
    have hValuationIdentity_9 : ∀ a : k, algebraMap k K a ∈ O := fun a => by
      rw [IsScalarTower.algebraMap_apply k E K]
      exact hO _
    have hyO : ∀ i l, y i l ∈ O := fun i l => by
      rw [hy i]
      refine aevalMemAdjoin O hValuationIdentity_9 (fun m => ?_) _
      cases m with
      | inl m => simpa [hFiniteIndexHP] using hValuationIdentity_10 m
      | inr m => simpa using hO (c i m)
    have hbO : ∀ i, aeval finiteIndexInProof (b i) ∈ O := fun i =>
      aevalMemAdjoin O hO (fun l => by simpa [hFiniteIndexHP] using hValuationIdentity_10 l) _
    have hValuationIff_3 : ∀ i, aeval (y i) Q ∈ O := fun i => aevalMemAdjoin O hO (hyO i) _
    by_contra hno
    push_neg at hno
    have hlt : ∀ i, O.valuation (aeval (y i) Q) < 1 := by
      intro i
      by_cases h0 : aeval (y i) Q = 0
      · rw [h0, map_zero]
        exact zero_lt_one
      · have hnot := hno (s i, y i) (hmem i h0) (hyO i)
        refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (hValuationIff_3 i)) fun h1 => hnot ?_
        rw [← O.valuation_le_one_iff, map_inv₀, h1, inv_one]
    have hvImpl := congrArg O.valuation hsum
    rw [map_one] at hvImpl
    refine (ne_of_lt ?_) hvImpl
    refine O.valuation.map_sum_lt one_ne_zero fun i _ => ?_
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hbO i))) (hlt i)

theorem spaceNeZero (G : ω.GroupLaw) (hρ : Homogeneous ρ) {E K : Type} [Field E] [IsAlgClosed E] [Field K]
    [Algebra k E] [Algebra k K] [Algebra E K] [IsScalarTower k E K] {P : G.Point K} {ξ : Fin (r + 1) → K}
    (hP : P.SrcCompatAevalIffTgtData ξ) (S : G.Point E → Prop) (Q : MvPolynomial (Fin (r + 1)) E) {e : ℕ} (hQ : Q.IsHomogeneous e)
    (he : 0 < e)
    (h : ∀ (p : G.Point E) (x : Fin (r + 1) → E), P.Specialises E p → p.SrcCompatAevalIffTgtData x →
      ∃ (s : G.Point E) (c : Fin (r + 1) → E) (j : Fin G.n), S s ∧ s.SrcCompatAevalIffTgtData c ∧
        aeval (fun l => aeval (Sum.elim x c) (G.law j l)) Q ≠ 0) :
    ∃ Ls : List (G.Point E × (Fin (r + 1) → K)),
      (∀ t ∈ Ls, S t.1 ∧ (P - G.map hρ (IsScalarTower.toAlgHom k E K) t.1).SrcCompatAevalIffTgtData t.2 ∧ aeval t.2 Q ≠ 0) ∧
      ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → IntegralAtImpl ω.Λ O ξ →
        ∃ t ∈ Ls, (∀ l, t.2 l ∈ O) ∧ (aeval t.2 Q)⁻¹ ∈ O := by
  classical
  have key : ∀ o : Fin (r + 1), ∃ Ls : List (G.Point E × (Fin (r + 1) → K)),
      (∀ t ∈ Ls, S t.1 ∧ (P - G.map hρ (IsScalarTower.toAlgHom k E K) t.1).SrcCompatAevalIffTgtData t.2 ∧ aeval t.2 Q ≠ 0) ∧
      (ω.Λ o = ∅ → ξ o ≠ 0 → ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → (∀ l, ξ l / ξ o ∈ O) →
        ∃ t ∈ Ls, (∀ l, t.2 l ∈ O) ∧ (aeval t.2 Q)⁻¹ ∈ O) := by
    intro o
    by_cases ho : ω.Λ o = ∅ ∧ ξ o ≠ 0
    · obtain ⟨Ls, h1, h2⟩ := aevalMembership_36 G hρ hP ho.1 ho.2 S Q hQ he h
      exact ⟨Ls, h1, fun _ _ => h2⟩
    · exact ⟨[], by simp, fun h1 h2 => (ho ⟨h1, h2⟩).elim⟩
  choose Ls hBaseChangeIdentity_2 using key
  refine ⟨(List.finRange (r + 1)).flatMap Ls, fun t ht => ?_, fun O hO hI => ?_⟩
  · obtain ⟨o, -, hto⟩ := List.mem_flatMap.1 ht
    exact (hBaseChangeIdentity_2 o).1 t hto
  · obtain ⟨o, ho, applyNonneg_2, hl⟩ := hI
    obtain ⟨t, ht, hOMembership_3⟩ := (hBaseChangeIdentity_2 o).2 ho applyNonneg_2 O hO hl
    exact ⟨t, List.mem_flatMap.2 ⟨o, List.mem_finRange o, ht⟩, hOMembership_3⟩

end CharZeroMvPolynomialCondition_12
end Corollaries.LogCotangent
