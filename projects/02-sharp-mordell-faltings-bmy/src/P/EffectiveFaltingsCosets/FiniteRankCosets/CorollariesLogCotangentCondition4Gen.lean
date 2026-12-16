module
public import P.EffectiveFaltingsCosets.FiniteRankCosets.LawHeven
public import P.EffectiveFaltingsCosets.FiniteRankCosets.CardinalTrdeg

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CorollariesLogCotangentCondition_4
open MvPolynomial

theorem cardLeRank_4 {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    (F : IntermediateField k K) (S : Finset (K →ₐ[k] L)) (h : ∀ σ ∈ S, ∀ τ ∈ S, ∀ x ∈ F, σ x = τ x) :
    (S.card : Cardinal) ≤ Module.rank F K := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨σ₀, hValuationGt⟩
  · simp
  letI : Algebra F L := (σ₀.toRingHom.comp (algebraMap F K)).toAlgebra
  let e : S → (K →ₐ[F] L) := fun σ =>
    { (σ.1 : K →ₐ[k] L).toRingHom with
      commutes' := fun x => by
        change σ.1 (algebraMap F K x) = σ₀ (algebraMap F K x)
        exact h σ.1 σ.2 σ₀ hValuationGt _ (by rw [IntermediateField.algebraMap_apply]; exact x.2) }
  have he : Function.Injective e := fun σ τ hστ =>
    Subtype.ext (AlgHom.ext fun x => DFunLike.congr_fun hστ x)
  by_cases hfin : Module.Finite F K
  · calc (S.card : Cardinal) = Cardinal.mk S := (Cardinal.mk_coe_finset).symm
      _ ≤ Cardinal.mk (K →ₐ[F] L) := Cardinal.mk_le_of_injective he
      _ ≤ Cardinal.lift (Module.rank F K) := cardinalMk_algHom_le_rank F K L
      _ = Module.rank F K := Cardinal.lift_id _
  · have : Cardinal.aleph0 ≤ Module.rank F K := not_lt.1 fun h' => hfin (Module.rank_lt_aleph0_iff.1 h')
    exact Cardinal.natCast_lt_aleph0.le.trans this

section Embedding

variable {κ : Type} [Field κ] {σ : Type} (P : Ideal (MvPolynomial σ κ)) [P.IsPrime]

private def gen (l : σ) : FractionRing (MvPolynomial σ κ ⧸ P) :=
  algebraMap (MvPolynomial σ κ ⧸ P) _ (Ideal.Quotient.mk P (X l))

private theorem aevalEqAlgebraMap_19 (Q : MvPolynomial σ κ) :
    aeval (gen P) Q =
      algebraMap (MvPolynomial σ κ ⧸ P) (FractionRing (MvPolynomial σ κ ⧸ P)) (Ideal.Quotient.mk P Q) := by
  have : (aeval (gen P) : MvPolynomial σ κ →ₐ[κ] _) =
      (IsScalarTower.toAlgHom κ (MvPolynomial σ κ ⧸ P) (FractionRing (MvPolynomial σ κ ⧸ P))).comp
        (Ideal.Quotient.mkₐ κ P) :=
    MvPolynomial.algHom_ext fun l => by simp [gen]
  exact DFunLike.congr_fun this Q

private theorem intermediateFieldEqTop_24 : IntermediateField.adjoin κ (Set.range (gen P)) = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  have hmem : ∀ w : MvPolynomial σ κ ⧸ P,
      algebraMap _ (FractionRing (MvPolynomial σ κ ⧸ P)) w ∈ IntermediateField.adjoin κ (Set.range (gen P)) := by
    intro w
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective w
    rw [← aevalEqAlgebraMap_19]
    induction Q using MvPolynomial.induction_on with
    | C a => simpa using IntermediateField.algebraMap_mem _ a
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p l hp => simpa using mul_mem hp (IntermediateField.subset_adjoin κ _ ⟨l, rfl⟩)
  obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial σ κ ⧸ P) z
  exact div_mem (hmem x) (hmem y)

private theorem trdegIdentity_22 :
    Algebra.trdeg κ (FractionRing (MvPolynomial σ κ ⧸ P)) = Algebra.trdeg κ (MvPolynomial σ κ ⧸ P) := by
  haveI : FaithfulSMul κ (MvPolynomial σ κ ⧸ P) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap κ _).injective
  haveI : FaithfulSMul (MvPolynomial σ κ ⧸ P) (FractionRing (MvPolynomial σ κ ⧸ P)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (IsFractionRing.injective _ _)
  haveI : Algebra.IsAlgebraic (MvPolynomial σ κ ⧸ P) (FractionRing (MvPolynomial σ κ ⧸ P)) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  rw [← trdeg_add_eq κ (MvPolynomial σ κ ⧸ P) (A := FractionRing (MvPolynomial σ κ ⧸ P)),
    trdeg_eq_zero_iff.2 this, add_zero]

private theorem mvPolynomialEqAeval_6 {L : Type} [Field L] [Algebra κ L] (ξ : σ → L)
    (hkerImpl : RingHom.ker (aeval ξ) = P) :
    ∃ e : FractionRing (MvPolynomial σ κ ⧸ P) →ₐ[κ] L, ∀ Q : MvPolynomial σ κ, e (aeval (gen P) Q) = aeval ξ Q := by
  have hle : ∀ a ∈ P, aeval ξ a = 0 := fun a ha => by rw [← RingHom.mem_ker, hkerImpl]; exact ha
  let g := Ideal.Quotient.liftₐ P (aeval ξ) hle
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective w
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hkerImpl, RingHom.mem_ker]
    exact hw
  refine ⟨IsFractionRing.liftAlgHom hg, fun Q => ?_⟩
  rw [aevalEqAlgebraMap_19, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  rfl

private theorem algebraicIndependentGtAeval_2 {L : Type} [Field L] [Algebra κ L] {d : ℕ}
    (e : FractionRing (MvPolynomial σ κ ⧸ P) →ₐ[κ] L) (ξ : σ → L) (he : ∀ Q : MvPolynomial σ κ, e (aeval (gen P) Q) = aeval ξ Q)
    (f : Option (Fin d) → MvPolynomial σ κ) (η : Fin d → L) (hη : AlgebraicIndependent κ η)
    (hsome : ∀ k, aeval ξ (f (some k)) / aeval ξ (f none) = η k) :
    AlgebraicIndependent κ fun k => aeval (gen P) (f (some k)) / aeval (gen P) (f none) :=
  by
  refine AlgebraicIndependent.of_comp e ?_
  convert hη using 1
  funext k
  simp [map_div₀, he, hsome]

private theorem cardinalLeTrdeg_2 {L : Type} [Field L] [Algebra κ L] {d : ℕ} (ξ : σ → L)
    (hkerImpl : RingHom.ker (aeval ξ) = P) (f : Option (Fin d) → MvPolynomial σ κ) (η : Fin d → L)
    (hη : AlgebraicIndependent κ η) (hsome : ∀ k, aeval ξ (f (some k)) / aeval ξ (f none) = η k) :
    (d : Cardinal) ≤ Algebra.trdeg κ (MvPolynomial σ κ ⧸ P) := by
  obtain ⟨e, he⟩ := mvPolynomialEqAeval_6 P ξ hkerImpl
  have := (algebraicIndependentGtAeval_2 P e ξ he f η hη hsome).cardinalMk_le_trdeg
  rwa [Cardinal.mk_fin, trdegIdentity_22] at this

end Embedding

private def MvPolynomialTotalDegreeCondition_19 {κ σ : Type} [Field κ] (d : ℕ) (P : Ideal (MvPolynomial σ κ)) (affineHeightIdeal : ℕ) : Prop :=
  ∀ (D : ℕ) (f : Option (Fin d) → MvPolynomial σ κ), 0 < D → (∀ i, (f i).totalDegree ≤ D) →
    ∀ (L : Type) [Field L] [Algebra κ L] (η : Fin d → L), AlgebraicIndependent κ η →
    ∀ {ι : Type} (T : Finset ι) (ξ : ι → σ → L), Set.InjOn ξ T → (∀ t ∈ T, RingHom.ker (aeval (ξ t)) = P) →
      (∀ t ∈ T, aeval (ξ t) (f none) ≠ 0) →
      (∀ t ∈ T, ∀ k, aeval (ξ t) (f (some k)) / aeval (ξ t) (f none) = η k) → T.card ≤ affineHeightIdeal * D ^ d

private theorem existsFractionRingMvPolynomial (hdegImpl : IntermediateFieldAdjoinCondition_9) {κ σ : Type} [Field κ] [Finite σ] {d : ℕ}
    (P : Ideal (MvPolynomial σ κ)) [P.IsPrime] (h : Algebra.trdeg κ (MvPolynomial σ κ ⧸ P) = d) :
    ∃ affineHeightIdeal, MvPolynomialTotalDegreeCondition_19 d P affineHeightIdeal := by
  obtain ⟨affineHeightIdeal, hAddIdentity_11⟩ := hdegImpl κ (FractionRing (MvPolynomial σ κ ⧸ P)) σ (gen P) (intermediateFieldEqTop_24 P) d
    (by rw [trdegIdentity_22, h])
  refine ⟨affineHeightIdeal, fun D f hD hf L _ _ η hη ι T ξ hinj hkerImpl hnone hsome => ?_⟩
  classical
  rcases T.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · simp
  have he : ∀ t ∈ T, ∃ e : FractionRing (MvPolynomial σ κ ⧸ P) →ₐ[κ] L,
      ∀ Q : MvPolynomial σ κ, e (aeval (gen P) Q) = aeval (ξ t) Q := fun t ht => mvPolynomialEqAeval_6 P (ξ t) (hkerImpl t ht)
  haveI : Nonempty (FractionRing (MvPolynomial σ κ ⧸ P) →ₐ[κ] L) := ⟨(he t₀ ht₀).choose⟩
  choose! e he using he
  have hrank := hAddIdentity_11 D f hD hf (algebraicIndependentGtAeval_2 P (e t₀) (ξ t₀) (he t₀ ht₀) f η hη (hsome t₀ ht₀))
  have hinjImpl : Set.InjOn e T := fun t ht t' ht' htt' => hinj ht ht' (funext fun l => by
    have h1 := he t ht (X l)
    have h2 := he t' ht' (X l)
    simp only [aeval_X] at h1 h2
    rw [← h1, ← h2, htt'])
  have hcard := cardLeRank_4
    (IntermediateField.adjoin κ (Set.range fun i => aeval (gen P) (f (some i)) / aeval (gen P) (f none)))
    (T.image e) ?_
  · rw [Finset.card_image_of_injOn hinjImpl] at hcard
    exact_mod_cast hcard.trans hrank
  · simp only [Finset.mem_image]
    rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩ x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      simp [map_div₀, he t ht, he t' ht', hsome t ht, hsome t' ht']
    | algebraMap x => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | inv x _ hx => simp [hx]
    | mul x y _ _ hx hy => simp [hx, hy]

private noncomputable instance germAlgebra {κ W : Type} [Field κ] (U : Ultrafilter W) :
    Algebra κ ((U : Filter W).Germ κ) :=
  ((Filter.Germ.coeRingHom (U : Filter W)).comp (Pi.constRingHom W κ)).toAlgebra

private theorem mvPolynomialEqFilter {κ W σ : Type} [Field κ] (U : Ultrafilter W) (z : W → σ → κ) (Q : MvPolynomial σ κ) :
    aeval (fun l => ((fun a => z a l : W → κ) : (U : Filter W).Germ κ)) Q =
      ((fun a => eval (z a) Q : W → κ) : (U : Filter W).Germ κ) := by
  induction Q using MvPolynomial.induction_on with
  | C x => simp only [aeval_C, eval_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq]; rfl
  | mul_X p l hp => simp only [map_mul, aeval_X, hp, eval_X]; rfl

private theorem filterIff_9 {κ W : Type} [Field κ] {U : Ultrafilter W} {f : W → κ} :
    ((f : (U : Filter W).Germ κ) ≠ 0) ↔ ∀ᶠ a in (U : Filter W), f a ≠ 0 := by
  rw [Ne, ← Filter.Germ.coe_zero, Filter.Germ.coe_eq, Ultrafilter.eventually_not]
  rfl

variable {κ : Type} [Field κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ} {V : Type} [AddCommGroup V]
  (c : LawMvPolynomialExistsPointFixingData law V)

theorem cardLePow_11 (hdegImpl : IntermediateFieldAdjoinCondition_9) (A : Set V) :
    ∃ C : ℕ, ∀ (D : ℕ) (α : V →+ V), 0 < D → MvPolynomialTotalDegreeCondition_24 c α D → dim c A ≤ dim c (α '' A) →
      ∀ Θ : Finset V, (∀ t ∈ Θ, t ∈ A ∧ α t = 0) → (∀ a ∈ A, ∀ t ∈ Θ, a + t ∈ A) →
        Θ.card ≤ C * D ^ dim c A := by
  classical
  set d := dim c A
  set IsCMCondition : Set (Fin (r + 1) × Ideal (MvPolynomial (Fin (r + 1)) κ)) :=
    {p | p.2.IsPrime ∧ idealMvPolynomial_12 c A p.1 ≤ p.2 ∧
      (d : Cardinal) ≤ Algebra.trdeg κ (MvPolynomial (Fin (r + 1)) κ ⧸ p.2)}
  have hfin : IsCMCondition.Finite := by
    refine (Set.finite_iUnion fun o => (idealLeDim c A o).image fun P => (o, P)).subset ?_
    rintro ⟨o, P⟩ hp
    exact Set.mem_iUnion.2 ⟨o, P, hp, rfl⟩
  have hbound : ∀ P : Ideal (MvPolynomial (Fin (r + 1)) κ), ∃ affineHeightIdeal : ℕ,
      P.IsPrime → Algebra.trdeg κ (MvPolynomial (Fin (r + 1)) κ ⧸ P) = d → MvPolynomialTotalDegreeCondition_19 d P affineHeightIdeal := by
    intro P
    by_cases hP : P.IsPrime
    · by_cases h : Algebra.trdeg κ (MvPolynomial (Fin (r + 1)) κ ⧸ P) = d
      · obtain ⟨affineHeightIdeal, hAddIdentity_11⟩ := existsFractionRingMvPolynomial hdegImpl P h
        exact ⟨affineHeightIdeal, fun _ _ => hAddIdentity_11⟩
      · exact ⟨0, fun _ h' => absurd h' h⟩
    · exact ⟨0, fun h => absurd h hP⟩
  choose CP scaleInProof_5 using hbound
  refine ⟨∑ p ∈ hfin.toFinset, CP p.2, fun D α hD hα hdim Θ hΘ hA => ?_⟩
  rcases Θ.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · simp
  obtain ⟨N, g, hNatDegreeMapOfLeadingCoeffNeZero, hgex, hGerm_6⟩ := hα
  obtain ⟨o, i₀, hi₀⟩ := existsDim_5 (c := c) (A := α '' A) ⟨α t₀, t₀, (hΘ t₀ ht₀).1, rfl⟩
  set i : Fin d → Fin (r + 1) := i₀ ∘ Fin.castLE hdim
  have hi : MvPolynomialEvalCondition_29 c (α '' A) o i := by
    intro Q hQ
    apply rename_injective _ (Fin.castLE_injective hdim)
    rw [map_zero]
    apply hi₀
    intro v hvImpl x hx hxo
    rw [eval_rename]
    exact hQ v hvImpl x hx hxo
  have huniq : ∀ {v : V} {y y' : Fin (r + 1) → κ}, c.Has v y → c.Has v y' → y o = 1 → y' o = 1 → y' = y := by
    intro v y y' hy hy' h h'
    obtain ⟨u, -, rfl⟩ := (c.etaleCoordinatesIff hy).1 hy'
    simp only [Pi.smul_apply, smul_eq_mul, h, mul_one] at h'
    rw [h', one_smul]
  let B : MvPolynomial (Fin d) κ → Set V := fun Q =>
    {a | a ∈ A ∧ ∃ y, c.Has (α a) y ∧ y o = 1 ∧ eval (y ∘ i) Q ≠ 0}
  have hBDistinct : ∀ Q, Q ≠ 0 → (B Q).Nonempty := by
    intro Q hQ
    by_contra hNeInProof
    refine hQ (hi Q ?_)
    rintro _ ⟨a, ha, rfl⟩ x hx hxo
    by_contra hQx
    exact hNeInProof ⟨a, ha, x, hx, hxo, hQx⟩
  have hAddEqSubmodule_2 : ∀ Q Q', B (Q * Q') ⊆ B Q ∩ B Q' := by
    rintro Q Q' a ⟨ha, y, hy, hyo, hQ⟩
    rw [map_mul] at hQ
    exact ⟨⟨ha, y, hy, hyo, left_ne_zero_of_mul hQ⟩, ⟨ha, y, hy, hyo, right_ne_zero_of_mul hQ⟩⟩
  let F : Filter V := ⨅ Q : {Q : MvPolynomial (Fin d) κ // Q ≠ 0}, Filter.principal (B Q)
  have hF : F.NeBot := by
    haveI : Nonempty {Q : MvPolynomial (Fin d) κ // Q ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
    refine Filter.iInf_neBot_of_directed' ?_ fun Q => Filter.principal_neBot_iff.2 (hBDistinct Q.1 Q.2)
    intro Q Q'
    refine ⟨⟨Q.1 * Q'.1, mul_ne_zero Q.2 Q'.2⟩, ?_, ?_⟩ <;> simp only [ge_iff_le, Filter.principal_mono]
    · exact fun a ha => (hAddEqSubmodule_2 _ _ ha).1
    · exact fun a ha => (hAddEqSubmodule_2 _ _ ha).2
  let U : Ultrafilter V := Ultrafilter.of F
  have hU : ∀ Q, Q ≠ 0 → B Q ∈ (U : Filter V) := fun Q hQ =>
    Ultrafilter.of_le F (Filter.mem_iInf_of_mem ⟨Q, hQ⟩ (Filter.mem_principal_self _))
  obtain ⟨y, hy⟩ : ∃ y : V → Fin (r + 1) → κ,
      ∀ᶠ a in (U : Filter V), a ∈ A ∧ c.Has (α a) (y a) ∧ y a o = 1 :=
    ⟨fun a => Classical.epsilon fun y => c.Has (α a) y ∧ y o = 1,
      Filter.mem_of_superset (hU 1 one_ne_zero) fun a ⟨ha, y, hy, hyo, _⟩ =>
        ⟨ha, Classical.epsilon_spec (p := fun y => c.Has (α a) y ∧ y o = 1) ⟨y, hy, hyo⟩⟩⟩
  let η : Fin d → (U : Filter V).Germ κ := fun k => ((fun a => y a (i k) : V → κ) : (U : Filter V).Germ κ)
  have hη : AlgebraicIndependent κ η := by
    rw [algebraicIndependent_iff]
    intro Q hQ
    by_contra hAevalGtElim
    have h1 := mvPolynomialEqFilter U (fun a => y a ∘ i) Q
    change aeval (fun k => ((fun a => (y a ∘ i) k : V → κ) : (U : Filter V).Germ κ)) Q = 0 at hQ
    rw [h1, ← Filter.Germ.coe_zero, Filter.Germ.coe_eq] at hQ
    obtain ⟨a, ⟨-, y', hy', hHomogeneous_4, hQa⟩, ⟨-, hya, hHyHQ⟩, hQ'⟩ := (Filter.Eventually.and (hU Q hAevalGtElim : ∀ᶠ a in (U : Filter V), a ∈ B Q) (hy.and hQ)).exists
    rw [huniq hya hy' hHyHQ hHomogeneous_4] at hQa
    exact hQa hQ'
  have hch : ∀ t : V, ∃ (o' : Fin (r + 1)) (z : V → Fin (r + 1) → κ),
      ∀ᶠ a in (U : Filter V), c.Has (a + t) (z a) ∧ z a o' = 1 := by
    intro t
    have : ∀ᶠ a in (U : Filter V), ∃ o' : Fin (r + 1), ∃ z : Fin (r + 1) → κ, c.Has (a + t) z ∧ z o' = 1 := by
      refine Filter.Eventually.of_forall fun a => ?_
      obtain ⟨x, hx⟩ := c.existsPoint (a + t)
      obtain ⟨l, hl⟩ := Function.ne_iff.1 (c.ne_zero hx)
      have hl' : x l ≠ 0 := hl
      refine ⟨l, (x l)⁻¹ • x, (c.etaleCoordinatesIff hx).2 ⟨(x l)⁻¹, inv_ne_zero hl', rfl⟩, ?_⟩
      simp [hl']
    obtain ⟨o', ho'⟩ := Ultrafilter.eventually_exists_iff.1 this
    exact ⟨o', fun a => Classical.epsilon fun z => c.Has (a + t) z ∧ z o' = 1,
      ho'.mono fun a h => Classical.epsilon_spec (p := fun z => c.Has (a + t) z ∧ z o' = 1) h⟩
  choose addBoundMinpolyIdentity mvPolynomialInProof_7 hzt using hch
  let ξ : V → Fin (r + 1) → (U : Filter V).Germ κ := fun t l =>
    ((fun a => mvPolynomialInProof_7 t a l : V → κ) : (U : Filter V).Germ κ)
  have hξ : ∀ t (Q : MvPolynomial (Fin (r + 1)) κ),
      aeval (ξ t) Q = ((fun a => eval (mvPolynomialInProof_7 t a) Q : V → κ) : (U : Filter V).Germ κ) :=
    fun t Q => mvPolynomialEqFilter U (mvPolynomialInProof_7 t) Q
  have hA' : ∀ᶠ a in (U : Filter V), a ∈ A := hy.mono fun a h => h.1
  have hchart : ∀ t ∈ Θ, idealMvPolynomial_12 c A (addBoundMinpolyIdentity t) ≤ RingHom.ker (aeval (R := κ) (ξ t)) := by
    intro t ht Q hQ
    rw [RingHom.mem_ker, hξ, ← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
    filter_upwards [hA', hzt t] with a ha hza
    exact evalEqZero_53.1 hQ (a + t) (hA a ha t ht) (mvPolynomialInProof_7 t a) hza.1 hza.2
  have hprop : ∀ t ∈ Θ, ∀ j, (∀ᶠ a in (U : Filter V), (fun l => eval (mvPolynomialInProof_7 t a) (g j l)) ≠ 0) →
      ∀ᶠ a in (U : Filter V), ∃ u : κ, u ≠ 0 ∧ (fun l => eval (mvPolynomialInProof_7 t a) (g j l)) = u • y a := by
    intro t ht j hj
    filter_upwards [hj, hy, hzt t] with a hjaImpl hya hza
    have h := hGerm_6 hza.1 j hjaImpl
    rw [map_add, (hΘ t ht).2, add_zero] at h
    exact (c.etaleCoordinatesIff hya.2.1).1 h
  have hex : ∀ t ∈ Θ, ∃ j, aeval (ξ t) (g j o) ≠ 0 := by
    intro t ht
    have : ∀ᶠ a in (U : Filter V), ∃ j, (fun l => eval (mvPolynomialInProof_7 t a) (g j l)) ≠ 0 :=
      (hzt t).mono fun a h => hgex h.1
    obtain ⟨j, hj⟩ := Ultrafilter.eventually_exists_iff.1 this
    refine ⟨j, ?_⟩
    rw [hξ, filterIff_9]
    filter_upwards [hprop t ht j hj, hy] with a ⟨u, hu, he⟩ hya
    have h1 := congr_fun he o
    simp only [Pi.smul_apply, smul_eq_mul, hya.2.2, mul_one] at h1
    rwa [h1]
  have infinitePlaceInProof_41 : ∀ t ∈ Θ, ∀ j, aeval (ξ t) (g j o) ≠ 0 →
      ∀ k, aeval (ξ t) (g j (i k)) / aeval (ξ t) (g j o) = η k := by
    intro t ht j hj k
    rw [hξ, filterIff_9] at hj
    have hj' : ∀ᶠ a in (U : Filter V), (fun l => eval (mvPolynomialInProof_7 t a) (g j l)) ≠ 0 :=
      hj.mono fun a h he => h (congr_fun he o)
    rw [hξ, hξ, ← Filter.Germ.coe_div, Filter.Germ.coe_eq]
    filter_upwards [hprop t ht j hj', hy] with a ⟨u, hu, he⟩ hya
    have h1 := congr_fun he o
    have h2 := congr_fun he (i k)
    simp only [Pi.smul_apply, smul_eq_mul, hya.2.2, mul_one] at h1 h2
    simp only [Pi.div_apply, h1, h2]
    field_simp
  have hinj : Set.InjOn ξ Θ := by
    intro t _ t' _ httImpl
    have hl : ∀ l, ∀ᶠ a in (U : Filter V), mvPolynomialInProof_7 t a l = mvPolynomialInProof_7 t' a l :=
      fun l => Filter.Germ.coe_eq.1 (congr_fun httImpl l)
    obtain ⟨a, hallImpl, hza, hWittVectorIdentity_18⟩ := ((Filter.eventually_all.2 hl).and ((hzt t).and (hzt t'))).exists
    have hz : mvPolynomialInProof_7 t a = mvPolynomialInProof_7 t' a := funext hallImpl
    rw [hz] at hza
    exact add_left_cancel (c.ext hza.1 hWittVectorIdentity_18.1)
  let pair : V → Fin (r + 1) × Ideal (MvPolynomial (Fin (r + 1)) κ) := fun t => (addBoundMinpolyIdentity t, RingHom.ker (aeval (R := κ) (ξ t)))
  let fj : Fin N → Option (Fin d) → MvPolynomial (Fin (r + 1)) κ := fun j k => k.elim (g j o) fun k => g j (i k)
  have hmem : ∀ t ∈ Θ, pair t ∈ IsCMCondition ∧
      Algebra.trdeg κ (MvPolynomial (Fin (r + 1)) κ ⧸ (pair t).2) = d := by
    intro t ht
    obtain ⟨j, hj⟩ := hex t ht
    haveI : (RingHom.ker (aeval (R := κ) (ξ t))).IsPrime := RingHom.ker_isPrime _
    have hle : (d : Cardinal) ≤ Algebra.trdeg κ (MvPolynomial (Fin (r + 1)) κ ⧸ RingHom.ker (aeval (R := κ) (ξ t))) :=
      cardinalLeTrdeg_2 (RingHom.ker (aeval (R := κ) (ξ t))) (ξ t) rfl (fj j) η hη (infinitePlaceInProof_41 t ht j hj)
    exact ⟨⟨RingHom.ker_isPrime _, hchart t ht, hle⟩, le_antisymm (trdegLeDim _ (hchart t ht)) hle⟩
  have hmaps : ∀ t ∈ Θ, pair t ∈ hfin.toFinset := fun t ht => hfin.mem_toFinset.2 (hmem t ht).1
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  rcases (Θ.filter fun t => pair t = p).eq_empty_or_nonempty with hT | ⟨t₁, ht₁⟩
  · rw [hT]
    simp
  have hkerImpl : ∀ t ∈ Θ.filter (fun t => pair t = p), RingHom.ker (aeval (R := κ) (ξ t)) = p.2 :=
    fun t ht => by rw [← (Finset.mem_filter.1 ht).2]
  have hMemFilterIdentity_26 := (Finset.mem_filter.1 ht₁).1
  obtain ⟨j, hj⟩ := hex t₁ hMemFilterIdentity_26
  have ihxInProof : p.2.IsPrime := by rw [← hkerImpl t₁ ht₁]; exact RingHom.ker_isPrime _
  have htrImpl : Algebra.trdeg κ (MvPolynomial (Fin (r + 1)) κ ⧸ p.2) = d := by
    rw [← hkerImpl t₁ ht₁]; exact (hmem t₁ hMemFilterIdentity_26).2
  have hnz : ∀ t ∈ Θ.filter (fun t => pair t = p), aeval (ξ t) (g j o) ≠ 0 := by
    intro t ht hz
    apply hj
    have h' : g j o ∈ RingHom.ker (aeval (R := κ) (ξ t)) := hz
    rw [hkerImpl t ht, ← hkerImpl t₁ ht₁] at h'
    exact h'
  refine scaleInProof_5 p.2 ihxInProof htrImpl D (fj j) hD (fun k => ?_) _ η hη _ ξ
    (hinj.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))) hkerImpl hnz
    fun t ht => infinitePlaceInProof_41 t (Finset.mem_filter.1 ht).1 j (hnz t ht)
  cases k <;> exact hNatDegreeMapOfLeadingCoeffNeZero _ _

end Corollaries.LogCotangent.CorollariesLogCotangentCondition_4
