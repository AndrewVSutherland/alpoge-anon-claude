module
public import P.EffectiveVojtaInequality.UltrafilterFrames.Dominates

@[expose] public section

noncomputable section
namespace Arithmetic.V.CharZeroCondition
open NumberField Height Module AbcStatement MvPolynomial

private theorem isAlgebraicInProof_122 {A B L : Type} [CommRing A] [CommRing B] [CommRing L] [Algebra A L]
    [Algebra B L] (f : A →+* B) (hf : Function.Injective f) (hc : ∀ a, algebraMap B L (f a) = algebraMap A L a)
    {x : L} (hx : IsAlgebraic A x) : IsAlgebraic B x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf).mpr hp, ?_⟩
  have hcomp : (algebraMap B L).comp f = algebraMap A L := RingHom.ext hc
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.aeval_def, hpx]

private theorem isAlgebraicInProof_10 {L κ : Type} [Field L] [CharZero L] [Field κ] [Algebra κ L] {E₁ : IntermediateField ℚ L}
    {E₂ : IntermediateField κ L} (h : ∀ x ∈ E₁, x ∈ E₂) {y : L} (hy : IsAlgebraic E₁ y) : IsAlgebraic E₂ y :=
  isAlgebraicInProof_122
    { toFun := fun a => ⟨a, h a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (fun _ _ hab => Subtype.ext (by have := congrArg Subtype.val hab; exact this)) (fun _ => rfl) hy

private theorem isAlgebraicInProof_98 {L κ : Type} [Field L] [CharZero L] [Field κ] [Algebra κ L] {S : Subalgebra κ L}
    {E : IntermediateField ℚ L} (h : ∀ x ∈ S, x ∈ E) {y : L} (hy : IsAlgebraic S y) : IsAlgebraic E y :=
  isAlgebraicInProof_122
    { toFun := fun a => ⟨a, h a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    (fun _ _ hab => Subtype.ext (by have := congrArg Subtype.val hab; exact this)) (fun _ => rfl) hy

private theorem isAlgebraicIntermediateField_25 {L κ : Type} [Field L] [CharZero L] [Field κ] [Algebra κ L] {S U : Set L}
    (hS : ∀ x ∈ S, x ∈ Set.range (algebraMap κ L) ∨ x ∈ U) {y : L}
    (hy : IsAlgebraic (IntermediateField.adjoin ℚ S) y) : IsAlgebraic (IntermediateField.adjoin κ U) y := by
  have hsub : ∀ x ∈ IntermediateField.adjoin ℚ S, x ∈ IntermediateField.adjoin κ U := by
    intro x hx
    have hx' : x ∈ (IntermediateField.adjoin ℚ S).toSubfield := hx
    rw [IntermediateField.adjoin_toSubfield] at hx'
    refine (Subfield.closure_le (t := (IntermediateField.adjoin κ U).toSubfield)).mpr ?_ hx'
    rintro _ (⟨q, rfl⟩ | hxS)
    · show algebraMap ℚ L q ∈ IntermediateField.adjoin κ U
      rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ q
    · rcases hS _ hxS with ⟨a, rfl⟩ | hU
      · exact IntermediateField.algebraMap_mem _ a
      · exact IntermediateField.subset_adjoin _ _ hU
  exact isAlgebraicInProof_10 hsub hy

private theorem intermediateFieldEqTop_24 {P : Pair} (𝒰 : FramesImpl P) : IntermediateField.adjoin ℚ (Set.range 𝒰.gen) = ⊤ := by
  refine top_le_iff.mp ?_
  rw [← P.hIntermediateFieldEqTop, IntermediateField.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  exact IntermediateField.subset_adjoin _ _ ⟨Sum.inl i, rfl⟩

private theorem logPos_24 (F : Type) [Field F] [NumberField F] : 0 < 1 + Real.log |(discr F : ℝ)| := by
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  have := Real.log_nonneg h1
  linarith

private theorem evalIffPos {P : Pair} {𝒰 : FramesImpl P} {ε ρ : ℝ} (hρ : 0 < ρ) {F : Type} [Field F]
    [NumberField F] {z : PointImpl P.K F} (hvImpl : 𝒰.LogDiscrCondition ε ρ z) : 0 < evalIff P z :=
  pos_of_mul_pos_right ((logPos_24 F).trans_le hvImpl.1) hρ.le

private theorem mulLeMulOfNonnegRight {P : Pair} {𝒰 : FramesImpl P} {ε ρ ρ' : ℝ} (hρ : 0 < ρ) (hle : ρ ≤ ρ') {F : Type}
    [Field F] [NumberField F] {z : PointImpl P.K F} (hvImpl : 𝒰.LogDiscrCondition ε ρ z) : 𝒰.LogDiscrCondition ε ρ' z :=
  ⟨hvImpl.1.trans (mul_le_mul_of_nonneg_right hle (evalIffPos hρ hvImpl).le), hvImpl.2⟩

private def eeInProof {r e : ℕ} (α : Fin r → Fin (e + 1)) : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (α j : ℕ)

@[simp] private theorem arithmeticEq_2 {r e : ℕ} (α : Fin r → Fin (e + 1)) (j : Fin r) : eeInProof α j = α j := rfl

private theorem injectiveInProof_21 {r e : ℕ} : Function.Injective (eeInProof : (Fin r → Fin (e + 1)) → Fin r →₀ ℕ) := by
  intro α β h
  funext j
  exact Fin.ext (by simpa using DFunLike.congr_fun h j)

private def polynomialFractionRing {γ σ : Type} {r : ℕ} (e : ℕ) (T : Fin r → σ) :
    MvPolynomial ((γ ⊕ (Fin r → Fin (e + 1))) ⊕ σ) ℤ :=
  ∑ α : Fin r → Fin (e + 1), X (Sum.inl (Sum.inr α)) * ∏ j, X (Sum.inr (T j)) ^ (α j : ℕ)

private theorem mvPolynomialEqSum_11 {γ σ L : Type} [CommRing L] {r : ℕ} (e : ℕ) (T : Fin r → σ)
    (c : γ ⊕ (Fin r → Fin (e + 1)) → L) (v : σ → L) :
    aeval (Sum.elim c v) (polynomialFractionRing (γ := γ) e T) = ∑ α : Fin r → Fin (e + 1), c (Sum.inr α) * ∏ j, v (T j) ^ (α j : ℕ) := by
  simp [polynomialFractionRing, map_sum, map_mul, map_prod, map_pow, aeval_X]

private theorem elimIdentity_43 {γ γ' σ L : Type} (c : γ ⊕ γ' → L) (w : σ → L) :
    Sum.elim c w ∘ Sum.map Sum.inl id = Sum.elim (c ∘ Sum.inl) w := by
  funext x
  rcases x with j | i <;> rfl

private def mvPolynomialIdentity_6 {L : Type} [Zero L] {r s : ℕ} (u : Fin r → L) : Fin s → L :=
  fun i => if hi : (i : ℕ) < r then u ⟨i, hi⟩ else 0

private theorem castLEEqU {L : Type} [Zero L] {r s : ℕ} (hrs : r ≤ s) (u : Fin r → L) :
    mvPolynomialIdentity_6 u ∘ Fin.castLE hrs = u := by
  funext j
  simp [mvPolynomialIdentity_6, Fin.castLE]

private theorem notAlgebraicIndependent_8 {κ L : Type} [Field κ] [Field L] [Algebra κ L] {r s e : ℕ}
    (hrs : r ≤ s) (u : Fin r → L) (a : (Fin r → Fin (e + 1)) → κ) (α₀ : Fin r → Fin (e + 1)) (hα : a α₀ ≠ 0)
    (hrel : ∑ α : Fin r → Fin (e + 1), algebraMap κ L (a α) * ∏ j, u j ^ (α j : ℕ) = 0) :
    ¬ AlgebraicIndependent κ (mvPolynomialIdentity_6 (s := s) u) := by
  intro hind
  have hQ : rename (Fin.castLE hrs) (∑ α, monomial (eeInProof α) (a α)) = 0 := by
    apply hind.eq_zero_of_aeval_eq_zero
    rw [aeval_rename, castLEEqU]
    simpa [map_sum, aeval_monomial, Finsupp.prod_fintype] using hrel
  have hAevalGtElim := rename_injective _ (Fin.castLE_injective hrs) (hQ.trans (map_zero _).symm)
  have hcoeff := congrArg (fun p : MvPolynomial (Fin r) κ => p.coeff (eeInProof α₀)) hAevalGtElim
  simp [MvPolynomial.coeff_monomial, injectiveInProof_21.eq_iff] at hcoeff
  exact hα hcoeff

private theorem renameInl_8 (exchange : AlgebraicIndependentIsAlgebraic) {γ σ : Type} {I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)}
    {h₂ : MvPolynomial (γ ⊕ σ) ℤ} {r s e : ℕ} (hrs : r ≤ s) (T : Fin r → σ)
    (halg : ∀ (L : Type) [Field L] [CharZero L] (v' : γ ⊕ σ → L), (∀ f ∈ I, aeval v' f = 0) → aeval v' h₂ ≠ 0 →
      ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (v' ∘ Sum.map id T))) (v' i))
    (α₀ : Fin r → Fin (e + 1)) :
    CharZeroAlgebraicIndependent_2 (I.map (rename (Sum.map Sum.inl id)) ⊔ Ideal.span {polynomialFractionRing (γ := γ) e T})
      (rename (Sum.map Sum.inl id) h₂ * X (Sum.inl (Sum.inr α₀))) s := by
  intro L _ _ c w hon T'
  obtain ⟨hI', hNeInProof⟩ := hon
  have hsub : ∀ f ∈ I, aeval (Sum.elim (c ∘ Sum.inl) w) f = 0 := by
    intro f hf
    have := hI' _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf))
    rwa [aeval_rename, elimIdentity_43] at this
  rw [map_mul, aeval_rename, elimIdentity_43, aeval_X] at hNeInProof
  have hRootNeValuation := left_ne_zero_of_mul hNeInProof
  have hα : c (Sum.inr α₀) ≠ 0 := right_ne_zero_of_mul hNeInProof
  have hrel := hI' _ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
  rw [mvPolynomialEqSum_11] at hrel
  have algebraMapSubscheme := halg L (Sum.elim (c ∘ Sum.inl) w) hsub hRootNeValuation
  have ht : ¬ AlgebraicIndependent (IntermediateField.adjoin ℚ (Set.range c)) (mvPolynomialIdentity_6 (s := s) (w ∘ T)) :=
    notAlgebraicIndependent_8 hrs (w ∘ T)
      (fun α => ⟨c (Sum.inr α), IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩⟩) α₀
      (fun h0 => hα (by have := congrArg Subtype.val h0; exact this)) hrel
  refine exchange (IntermediateField.adjoin ℚ (Set.range c)) L s (mvPolynomialIdentity_6 (w ∘ T)) (w ∘ T') ht fun i => ?_
  have hy : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Sum.elim (c ∘ Sum.inl) w ∘ Sum.map id T)))
      (w (T' i)) := algebraMapSubscheme (Sum.inr (T' i))
  refine isAlgebraicIntermediateField_25 ?_ hy
  rintro _ ⟨j | j, rfl⟩
  · exact Or.inl ⟨⟨c (Sum.inl j), IntermediateField.subset_adjoin _ _ ⟨Sum.inl j, rfl⟩⟩, rfl⟩
  · exact Or.inr ⟨Fin.castLE hrs j, congrFun (castLEEqU hrs (w ∘ T)) j⟩

theorem pointExchange : FramesCondition_5 := by
  intro point isAlgebraicAdjoin exchange specIdentity 𝒟 relation P 𝒰 ε hε s below γ _ I h hprime hdom hh hSLeUniv
  classical
  obtain ⟨Φ, c, ι, T, hκ, hT, htop, hI⟩ := specIdentity P.K γ 𝒰.CardCarrier 𝒰.gen (intermediateFieldEqTop_24 𝒰) I hprime hdom
  have hs : Φ.s ≤ s := by
    by_contra hlt
    have hle : s + 1 ≤ Φ.s := by omega
    have hon : AevalElimCondition_2 I h c (ι ∘ 𝒰.gen) := ⟨fun f hf => (hI f).mpr hf, fun h0 => hh ((hI h).mp h0)⟩
    have hb := Φ.basis.1.comp (Fin.castLE hle) (Fin.castLE_injective hle)
    rw [hκ, hT] at hb
    exact hSLeUniv Φ.K c (ι ∘ 𝒰.gen) hon (T ∘ Fin.castLE hle) hb
  obtain ⟨G₀, G, e, hrel⟩ := relation P 𝒰 ε hε γ Φ c ι (𝒰.gen ∘ T) hκ hT htop
  obtain ⟨h₁, hh₁, hspec⟩ := point Φ.K (γ ⊕ 𝒰.CardCarrier) (Sum.elim c (ι ∘ 𝒰.gen)) htop G
  have halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ 𝒰.gen) ∘ Sum.map id T)))
      (Sum.elim c (ι ∘ 𝒰.gen) i) := by
    intro i
    have hMulLeJ : IntermediateField.adjoin ℚ (Set.range c) ≤
        IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ 𝒰.gen) ∘ Sum.map id T)) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨Sum.inl j, rfl⟩
    have hle : (Algebra.adjoin Φ.κ (Set.range Φ.T)).toSubring ≤
        (IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ 𝒰.gen) ∘ Sum.map id T))).toSubalgebra.toSubring := by
      rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
      rintro _ (⟨a, rfl⟩ | ⟨j, rfl⟩)
      · have ha : (a : Φ.K) ∈ IntermediateField.adjoin ℚ (Set.range c) := by
          rw [← hκ]
          exact a.2
        exact hMulLeJ ha
      · rw [hT]
        exact IntermediateField.subset_adjoin _ _ ⟨Sum.inr j, rfl⟩
    exact isAlgebraicInProof_98 (fun x hx => hle hx) (Φ.basis.isAlgebraic.isAlgebraic _)
  obtain ⟨h₂, hh₂, hSubmoduleSubmoduleIdentity_3⟩ :=
    isAlgebraicAdjoin Φ.K (γ ⊕ 𝒰.CardCarrier) (γ ⊕ Fin Φ.s) (Sum.elim c (ι ∘ 𝒰.gen)) (Sum.map id T) halg
  have hfam : ∀ α₀ : Fin Φ.s → Fin (e + 1), 𝒰.NumberFieldFinrankCondition_151 𝒟 ε
      (I.map (rename (Sum.map Sum.inl id)) ⊔ Ideal.span {polynomialFractionRing (γ := γ) e T})
      (rename (Sum.map Sum.inl id) h₂ * X (Sum.inl (Sum.inr α₀))) := fun α₀ =>
    below (γ ⊕ (Fin Φ.s → Fin (e + 1))) _ _ (renameInl_8 exchange hs T
      (fun L _ _ v' hI' hNeInProof => hSubmoduleSubmoduleIdentity_3 L v' (fun f hf => hI' f ((hI f).mp hf)) hNeInProof) α₀)
  choose exchangeInProof_3 exchangeInProof using hfam
  refine ⟨h₁ * h₂, fun hmem => ?_, ?_⟩
  · have := (hI _).mpr hmem
    rw [map_mul] at this
    exact mul_ne_zero hh₁ hh₂ this
  refine ⟨G₀ ∪ Finset.univ.biUnion exchangeInProof_3, fun d hd => ?_⟩
  choose exchangeInProof_2 exchangeInProof_4 differentiableAtInProof_33 using fun α₀ => exchangeInProof α₀ d hd
  have hNeInProof : (Finset.univ : Finset (Fin Φ.s → Fin (e + 1))).Nonempty := Finset.univ_nonempty
  have hη : 0 < Finset.univ.inf' hNeInProof exchangeInProof_2 := (Finset.lt_inf'_iff hNeInProof).mpr fun α₀ _ => exchangeInProof_4 α₀
  obtain ⟨ρ₁, hSizeLePow, hEvalIdentity_2⟩ := hrel d hd _ hη
  have hρ : 0 < min ρ₁ (Finset.univ.inf' hNeInProof exchangeInProof_2) := lt_min hSizeLePow hη
  refine ⟨_, hρ, fun F _ _ hF z₀ c' hG hc hon hContradiction => ?_⟩
  have evalEqNatDegree := evalIffPos hρ hContradiction
  obtain ⟨hExchange_2, hExchange⟩ := hon
  rw [map_mul] at hExchange
  have hValueNeZero_31 := left_ne_zero_of_mul hExchange
  have hCenterNeTop := right_ne_zero_of_mul hExchange
  obtain ⟨z, hzG, hz⟩ :=
    hspec F (Sum.elim c' fun i => z₀.val (𝒰.gen i)) (fun f hf => hExchange_2 f ((hI f).mp hf)) hValueNeZero_31
  have hzcImpl : ∀ j, ht (z.val (c j)) ≤ ρ₁ * evalIff P z₀ := by
    intro j
    have hzjImpl : z.val (c j) = c' j := hz (Sum.inl j)
    rw [hzjImpl]
    exact (hc j).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) evalEqNatDegree.le)
  obtain ⟨H, hH, hdegImpl, hcoeff, cardFinset⟩ := hEvalIdentity_2 F hF z₀ z (fun g hg => hG g (Finset.mem_union_left _ hg)) hzG
    (fun i => hz (Sum.inr i)) hzcImpl (mulLeMulOfNonnegRight hρ (min_le_left _ _) hContradiction)
  have hbound : ∀ m ∈ H.support, ∀ j, m j < e + 1 := fun m hm j =>
    Nat.lt_succ_of_le ((monomial_le_degreeOf j hm).trans ((degreeOf_le_totalDegree H j).trans hdegImpl))
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hH
  let α₀ : Fin Φ.s → Fin (e + 1) := fun j => ⟨m j, hbound m (mem_support_iff.mpr hm) j⟩
  have hα₀ : eeInProof α₀ = m := by
    ext j
    simp [α₀]
  have hUnivEqInf'Le : Finset.univ.inf' hNeInProof exchangeInProof_2 ≤ exchangeInProof_2 α₀ := Finset.inf'_le _ (Finset.mem_univ α₀)
  let c'' : γ ⊕ (Fin Φ.s → Fin (e + 1)) → F := Sum.elim c' fun α => H.coeff (eeInProof α)
  refine differentiableAtInProof_33 α₀ F hF z₀ c''
    (fun g hg => hG g (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨α₀, Finset.mem_univ _, hg⟩))) ?_ ⟨?_, ?_⟩
    (mulLeMulOfNonnegRight hρ ((min_le_right _ _).trans hUnivEqInf'Le) hContradiction)
  · rintro (j | α)
    · exact (hc j).trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans hUnivEqInf'Le) evalEqNatDegree.le)
    · exact (hcoeff _).trans (mul_le_mul_of_nonneg_right hUnivEqInf'Le evalEqNatDegree.le)
  ·
    have hzT : (fun i => z.val (Φ.T i)) = fun j => z₀.val (𝒰.gen (T j)) := by
      funext j
      rw [hT]
      exact hz (Sum.inr (T j))
    rw [hzT, eval_eq'] at cardFinset
    have hsupp : H.support ⊆ Finset.univ.image (eeInProof : (Fin Φ.s → Fin (e + 1)) → Fin Φ.s →₀ ℕ) := by
      intro m hm
      refine Finset.mem_image.mpr ⟨fun j => ⟨m j, hbound m hm j⟩, Finset.mem_univ _, ?_⟩
      ext j
      simp
    rw [Finset.sum_subset hsupp (fun m _ hm => by rw [notMem_support_iff.mp hm, zero_mul]),
      Finset.sum_image (fun a _ b _ hab => injectiveInProof_21 hab)] at cardFinset
    have hkerImpl : I.map (rename (Sum.map Sum.inl id)) ⊔ Ideal.span {polynomialFractionRing (γ := γ) e T} ≤
        RingHom.ker (aeval (Sum.elim c'' fun i => z₀.val (𝒰.gen i))) := by
      refine sup_le (Ideal.map_le_iff_le_comap.mpr fun f hf => ?_) (Ideal.span_le.mpr ?_)
      · rw [Ideal.mem_comap, RingHom.mem_ker, aeval_rename, elimIdentity_43]
        exact hExchange_2 f hf
      · rintro _ rfl
        rw [SetLike.mem_coe, RingHom.mem_ker, mvPolynomialEqSum_11]
        simpa [c''] using cardFinset
    exact fun f hf => hkerImpl hf
  · rw [map_mul, aeval_rename, elimIdentity_43, aeval_X]
    refine mul_ne_zero hCenterNeTop ?_
    show H.coeff (eeInProof α₀) ≠ 0
    rw [hα₀]
    exact hm

end Arithmetic.V.CharZeroCondition
