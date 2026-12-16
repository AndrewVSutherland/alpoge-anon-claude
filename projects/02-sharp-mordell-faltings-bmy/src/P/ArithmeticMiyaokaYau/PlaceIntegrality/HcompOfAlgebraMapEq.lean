import P.ArithmeticMiyaokaYau.PlaceIntegrality.SchemeFrame

noncomputable section

namespace Arithmetic.Parshin.ConeFintypeDecEqLabelData

open Module FunctionFieldCurves IntermediateField NumberField DynamicalSetting PluricanonicalDegree Polynomial
open SmoothCurve (embeddingInProof IsPullbackSpecCondition CoeffConditionCondition supportLogHeight)
open scoped Classical

namespace hcompOfAlgebraMapEq

section

variable {F K L : Type} [Field F] [Algebra F AlgebraicClosureCarrier] [Field K] [Algebra AlgebraicClosureCarrier K] [Field L]
  [Algebra F L] (ρ : (AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier) →* (K ≃+* K)) (j : L →+* K)

theorem pEqZero (algebraMapInProof_175 : ∀ γ c, ρ γ (algebraMap AlgebraicClosureCarrier K c) = algebraMap AlgebraicClosureCarrier K (γ c))
    (hfix : ∀ γ f, ρ γ (j f) = j f)
    (hj : ∀ a : F, j (algebraMap F L a) = algebraMap AlgebraicClosureCarrier K (algebraMap F AlgebraicClosureCarrier a))
    (hAIdentity_2 : ∀ a : AlgebraicClosureCarrier, (∀ γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier, γ a = a) → ∃ c : F, algebraMap F AlgebraicClosureCarrier c = a)
    (n : ℕ) : ∀ (s : Finset L), s.card = n → LinearIndepOn F id (s : Set L) →
      ∀ a : L → AlgebraicClosureCarrier, ∑ f ∈ s, algebraMap AlgebraicClosureCarrier K (a f) * j f = 0 → ∀ f ∈ s, a f = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs hli a ha pairIdentity rEqZero
  by_contra h0
  have hb0Impl : ∑ f ∈ s, algebraMap AlgebraicClosureCarrier K (a f / a pairIdentity) * j f = 0 := by
    have e1 : ∑ f ∈ s, algebraMap AlgebraicClosureCarrier K (a f / a pairIdentity) * j f
        = algebraMap AlgebraicClosureCarrier K (a pairIdentity)⁻¹ * ∑ f ∈ s, algebraMap AlgebraicClosureCarrier K (a f) * j f := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [div_eq_mul_inv, map_mul]; ring
    rw [e1, ha, mul_zero]
  have hPairIdentityIdentity_6 : ∀ γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier, ∀ f ∈ s, γ (a f / a pairIdentity) = a f / a pairIdentity := by
    intro γ
    have h1 : ∑ f ∈ s, algebraMap AlgebraicClosureCarrier K (γ (a f / a pairIdentity) - a f / a pairIdentity) * j f = 0 := by
      have h2 : ρ γ (∑ f ∈ s, algebraMap AlgebraicClosureCarrier K (a f / a pairIdentity) * j f)
          = ∑ f ∈ s, algebraMap AlgebraicClosureCarrier K (γ (a f / a pairIdentity)) * j f := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [map_mul, algebraMapInProof_175, hfix]
      rw [hb0Impl, map_zero] at h2
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← h2, hb0Impl, sub_zero]
    have h3 : γ (a pairIdentity / a pairIdentity) - a pairIdentity / a pairIdentity = 0 := by rw [div_self h0, map_one, sub_self]
    rw [← Finset.sum_erase_add _ _ rEqZero, h3, map_zero, zero_mul, add_zero] at h1
    have hcard : (s.erase pairIdentity).card < n := by
      rw [Finset.card_erase_of_mem rEqZero, ← hs]
      exact Nat.sub_lt (Finset.card_pos.2 ⟨pairIdentity, rEqZero⟩) one_pos
    have h4 := ih _ hcard (s.erase pairIdentity) rfl
      (hli.mono (by rw [Finset.coe_erase]; exact Set.sdiff_subset)) _ h1
    intro f hf
    by_cases hff : f = pairIdentity
    · subst hff; rw [div_self h0, map_one]
    · exact sub_eq_zero.1 (h4 f (Finset.mem_erase.2 ⟨hff, hf⟩))
  have hex : ∀ f ∈ s, ∃ c : F, algebraMap F AlgebraicClosureCarrier c = a f / a pairIdentity :=
    fun f hf => hAIdentity_2 _ fun γ => hPairIdentityIdentity_6 γ f hf
  choose! e he using hex
  have hsum : ∑ f ∈ s, e f • (id f : L) = 0 := by
    apply j.injective
    rw [map_sum, map_zero, ← hb0Impl]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [id, Algebra.smul_def, map_mul, hj, he f hf]
  have h5 := linearIndepOn_finset_iff.1 hli e hsum pairIdentity rEqZero
  have h6Impl := he pairIdentity rEqZero
  rw [h5, map_zero, div_self h0] at h6Impl
  exact zero_ne_one h6Impl

theorem sizeBound (E : Type) [Field E] [Algebra E AlgebraicClosureCarrier] (R : Set K)
    (algebraMapInProof_175 : ∀ γ c, ρ γ (algebraMap AlgebraicClosureCarrier K c) = algebraMap AlgebraicClosureCarrier K (γ c))
    (hfix : ∀ γ f, ρ γ (j f) = j f)
    (hj : ∀ a : F, j (algebraMap F L a) = algebraMap AlgebraicClosureCarrier K (algebraMap F AlgebraicClosureCarrier a))
    (hAIdentity_2 : ∀ a : AlgebraicClosureCarrier, (∀ γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier, γ a = a) → ∃ c : F, algebraMap F AlgebraicClosureCarrier c = a)
    (hAlgebraMapEquiv : ∀ a : AlgebraicClosureCarrier, (∀ γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier, (∀ x : E, γ (algebraMap E AlgebraicClosureCarrier x) =
      algebraMap E AlgebraicClosureCarrier x) → γ a = a) → ∃ c : E, algebraMap E AlgebraicClosureCarrier c = a)
    (hR : ∀ (s : Finset L) (e : L → E),
      ∑ f ∈ s, algebraMap AlgebraicClosureCarrier K (algebraMap E AlgebraicClosureCarrier (e f)) * j f ∈ R)
    (n : ℕ) : ∀ (s : Finset L), s.card = n → ∀ (a : L → AlgebraicClosureCarrier) (y : K),
      y = ∑ f ∈ s, algebraMap AlgebraicClosureCarrier K (a f) * j f →
      (∀ γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier, (∀ x : E, γ (algebraMap E AlgebraicClosureCarrier x) = algebraMap E AlgebraicClosureCarrier x) →
        ρ γ y = y) → y ∈ R := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs a y hy hfy
  by_cases hli : LinearIndepOn F id (s : Set L)
  · have hfaImpl : ∀ f ∈ s, ∀ γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier, (∀ x : E, γ (algebraMap E AlgebraicClosureCarrier x) =
        algebraMap E AlgebraicClosureCarrier x) → γ (a f) = a f := by
      intro f hf γ hγ
      have h1 : ∑ f ∈ s, algebraMap AlgebraicClosureCarrier K (γ (a f) - a f) * j f = 0 := by
        have h2 : ρ γ y = ∑ f ∈ s, algebraMap AlgebraicClosureCarrier K (γ (a f)) * j f := by
          rw [hy, map_sum]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [map_mul, algebraMapInProof_175, hfix]
        rw [hfy γ hγ] at h2
        simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← h2, ← hy, sub_self]
      exact sub_eq_zero.1 (pEqZero ρ j algebraMapInProof_175 hfix hj hAIdentity_2 _ s rfl hli _ h1 f hf)
    have hex : ∀ f ∈ s, ∃ c : E, algebraMap E AlgebraicClosureCarrier c = a f :=
      fun f hf => hAlgebraMapEquiv _ (hfaImpl f hf)
    choose! e he using hex
    have h3 : y = ∑ f ∈ s, algebraMap AlgebraicClosureCarrier K (algebraMap E AlgebraicClosureCarrier (e f)) * j f := by
      rw [hy]; exact Finset.sum_congr rfl fun f hf => by rw [he f hf]
    rw [h3]; exact hR s e
  · obtain ⟨g, hg, pairIdentity, rEqZero, hg0⟩ := not_linearIndepOn_finset_iff.1 hli
    have hg' : ∑ f ∈ s, algebraMap AlgebraicClosureCarrier K (algebraMap F AlgebraicClosureCarrier (g f)) * j f = 0 := by
      rw [← map_zero j, ← hg, map_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [id, Algebra.smul_def, map_mul, hj]
    have hu : algebraMap F AlgebraicClosureCarrier (g pairIdentity) ≠ 0 := (_root_.map_ne_zero _).2 hg0
    have hy' : y = ∑ f ∈ s.erase pairIdentity, algebraMap AlgebraicClosureCarrier K
        (a f - a pairIdentity / algebraMap F AlgebraicClosureCarrier (g pairIdentity) * algebraMap F AlgebraicClosureCarrier (g f)) * j f := by
      have h1 : ∑ f ∈ s, algebraMap AlgebraicClosureCarrier K
          (a f - a pairIdentity / algebraMap F AlgebraicClosureCarrier (g pairIdentity) * algebraMap F AlgebraicClosureCarrier (g f)) * j f = y := by
        have h4 : ∑ f ∈ s, algebraMap AlgebraicClosureCarrier K (a pairIdentity / algebraMap F AlgebraicClosureCarrier (g pairIdentity)) *
            algebraMap AlgebraicClosureCarrier K (algebraMap F AlgebraicClosureCarrier (g f)) * j f = 0 := by
          simp only [mul_assoc, ← Finset.mul_sum, hg', mul_zero]
        simp only [map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, ← hy, h4, sub_zero]
      have h2 : a pairIdentity - a pairIdentity / algebraMap F AlgebraicClosureCarrier (g pairIdentity) * algebraMap F AlgebraicClosureCarrier (g pairIdentity) = 0 := by
        rw [div_mul_cancel₀ _ hu, sub_self]
      rw [← h1, ← Finset.sum_erase_add _ _ rEqZero, h2, map_zero, zero_mul, add_zero]
    have hcard : (s.erase pairIdentity).card < n := by
      rw [Finset.card_erase_of_mem rEqZero, ← hs]
      exact Nat.sub_lt (Finset.card_pos.2 ⟨pairIdentity, rEqZero⟩) one_pos
    exact ih _ hcard (s.erase pairIdentity) rfl _ y hy' hfy

theorem isUnitGtElim (hj : ∀ a : F, j (algebraMap F L a) = algebraMap AlgebraicClosureCarrier K (algebraMap F AlgebraicClosureCarrier a))
    (hint : ∀ c : AlgebraicClosureCarrier, IsIntegral F c)
    (hadj : IntermediateField.adjoin AlgebraicClosureCarrier (Set.range j) = ⊤) (y : K) :
    ∃ (s : Finset L) (a : L → AlgebraicClosureCarrier), y = ∑ f ∈ s, algebraMap AlgebraicClosureCarrier K (a f) * j f := by
  let : Algebra L K := j.toAlgebra
  have hintA : ∀ x ∈ Algebra.adjoin AlgebraicClosureCarrier (Set.range j), IsIntegral L x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      exact isIntegral_algebraMap (R := L) (A := K) (x := f)
    | algebraMap c =>
      obtain ⟨q, hq, hq0Impl⟩ := hint c
      refine ⟨q.map (algebraMap F L), hq.map _, ?_⟩
      rw [Polynomial.eval₂_map]
      have e1 : (algebraMap L K).comp (algebraMap F L)
          = (algebraMap AlgebraicClosureCarrier K).comp (algebraMap F AlgebraicClosureCarrier) := RingHom.ext fun a => hj a
      rw [e1, ← Polynomial.hom_eval₂, hq0Impl, map_zero]
    | add x y _ _ hx hy => exact hx.add hy
    | mul x y _ _ hx hy => exact hx.mul hy
  have hinv : ∀ x ∈ Algebra.adjoin AlgebraicClosureCarrier (Set.range j),
      x⁻¹ ∈ Algebra.adjoin AlgebraicClosureCarrier (Set.range j) := by
    intro x hx
    let SubmoduleCompletionIterateCondition : Subalgebra L K :=
      { (Algebra.adjoin AlgebraicClosureCarrier (Set.range j)).toSubsemiring with
        algebraMap_mem' := fun f => Algebra.subset_adjoin ⟨f, rfl⟩ }
    have e2 : Algebra.adjoin L {x} ≤ SubmoduleCompletionIterateCondition := Algebra.adjoin_le (Set.singleton_subset_iff.2 hx)
    exact e2 (hintA x hx).inv_mem_adjoin
  have hallImpl : ∀ x, x ∈ Algebra.adjoin AlgebraicClosureCarrier (Set.range j) := by
    intro x
    have h1 : IntermediateField.adjoin AlgebraicClosureCarrier (Set.range j) ≤
        (Algebra.adjoin AlgebraicClosureCarrier (Set.range j)).toIntermediateField hinv :=
      IntermediateField.adjoin_le_iff.2 fun z hz => Algebra.subset_adjoin hz
    have h2 : x ∈ IntermediateField.adjoin AlgebraicClosureCarrier (Set.range j) := by
      rw [hadj]; exact IntermediateField.mem_top
    exact h1 h2
  have hy : y ∈ Submodule.span AlgebraicClosureCarrier (Set.range j) := by
    have h1 : y ∈ Subalgebra.toSubmodule (Algebra.adjoin AlgebraicClosureCarrier (Set.range j)) := hallImpl y
    rw [Algebra.adjoin_eq_span] at h1
    refine Submodule.span_mono ?_ h1
    intro z hz
    have h3 : Submonoid.closure (Set.range j) ≤ MonoidHom.mrange j :=
      Submonoid.closure_le.2 (by rintro _ ⟨f, rfl⟩; exact ⟨f, rfl⟩)
    obtain ⟨f, hf⟩ := h3 hz
    exact ⟨f, hf⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
  refine ⟨c.support, c, ?_⟩
  rw [← hc, Finsupp.sum]
  exact Finset.sum_congr rfl fun f _ => Algebra.smul_def _ _

end

end hcompOfAlgebraMapEq

theorem hcompOfAlgebraMapEq : SchemeSmoothCurveCondition := by
  intro hS hPL F K _ _ _ _ _ _ C j hL n P hP E _ _ _ _ C' p hcomp hbc
  have : IsScalarTower ℚ F E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  obtain ⟨i, hi1, hi2Impl, -⟩ := hS.fieldInProof_2 F E C C' p hbc
  let : Algebra C.field C'.field := i.toAlgebra
  let : Algebra F C'.field := ((algebraMap E C'.field).comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F C.field C'.field := IsScalarTower.of_algebraMap_eq fun a => (hi1 a).symm
  have : IsScalarTower F E C'.field := IsScalarTower.of_algebraMap_eq fun a => rfl
  have fIdentity := hS.fieldInProof F C.field E C'.field (hS.uniformMordellCountSharpEqRoot F C).1 inferInstance hi2Impl
  have := fIdentity.1
  let : Algebra F K := ((algebraMap AlgebraicClosureCarrier K).comp (algebraMap F AlgebraicClosureCarrier)).toAlgebra
  let f : C.field →ₐ[F] K := { j with commutes' := fun a => hL.1 a }
  let g : E →ₐ[F] K :=
    { (algebraMap AlgebraicClosureCarrier K).comp (algebraMap E AlgebraicClosureCarrier) with
      commutes' := fun a => congrArg (algebraMap AlgebraicClosureCarrier K) (hcomp a) }
  let J := Algebra.pushoutDesc C'.field f g fun x y => mul_comm _ _
  have hJi : ∀ x, J (i x) = j x := fun x => Algebra.pushoutDesc_left C'.field f g _ x
  have formalMultilinearSeries_3 : ∀ e, J (algebraMap E C'.field e) = algebraMap AlgebraicClosureCarrier K (up e) :=
    fun e => Algebra.pushoutDesc_right C'.field f g _ e
  have hIntermediateFieldIdentity_7 : ∀ (γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier) x, P.ρ γ (j x) = j x :=
    fun γ x => (hP (j x)).2 ⟨x, rfl⟩ γ fun a => γ.commutes a
  refine ⟨J.toRingHom, ⟨fun e => formalMultilinearSeries_3 e, ?_⟩, fun y => ⟨fun hy => ?_, ?_⟩⟩
  · rw [eq_top_iff, ← hL.2]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨x, rfl⟩
    exact ⟨i x, hJi x⟩
  · have : IsScalarTower F E AlgebraicClosureCarrier := IsScalarTower.of_algebraMap_eq fun a => (hcomp a).symm
    have : IsScalarTower ℚ F AlgebraicClosureCarrier := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
    have hField_3 : ∀ a : AlgebraicClosureCarrier, (∀ γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier, γ a = a) → ∃ c : F, up c = a :=
      fun a h => (hPL.plain F).2.2.1 a h
    have hAlgebraMapEquiv : ∀ a : AlgebraicClosureCarrier, (∀ γ : AlgebraicClosureCarrier ≃ₐ[F] AlgebraicClosureCarrier, (∀ x : E, γ (up x) = up x) → γ a = a) →
        ∃ c : E, up c = a :=
      fun a h => (hPL.plain E).2.2.1 a fun γ => h (γ.restrictScalars F) fun x => γ.commutes x
    have hint : ∀ c : AlgebraicClosureCarrier, IsIntegral F c :=
      fun c => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).isIntegral.tower_top
    obtain ⟨s, a, hsa⟩ := hcompOfAlgebraMapEq.isUnitGtElim j hL.1 hint hL.2 y
    refine hcompOfAlgebraMapEq.sizeBound P.ρ j E _ P.heightConjectureIffRoot hIntermediateFieldIdentity_7 hL.1 hField_3 hAlgebraMapEquiv ?_ _ s rfl a y hsa hy
    intro s e
    refine ⟨∑ x ∈ s, algebraMap E C'.field (e x) * i x, ?_⟩
    show J _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [map_mul, formalMultilinearSeries_3, hJi]
  · rintro ⟨c, rfl⟩
    let T : Subfield K :=
      { carrier := {y | P.RationalPointInProof E y}
        mul_mem' := fun {a b} ha hb γ hγ => by rw [map_mul, ha γ hγ, hb γ hγ]
        one_mem' := fun γ _ => map_one _
        add_mem' := fun {a b} ha hb γ hγ => by rw [map_add, ha γ hγ, hb γ hγ]
        zero_mem' := fun γ _ => map_zero _
        neg_mem' := fun {a} ha γ hγ => by rw [map_neg, ha γ hγ]
        inv_mem' := fun a ha γ hγ => by rw [map_inv₀, ha γ hγ] }
    let T' : IntermediateField E C'.field :=
      (T.comap J.toRingHom).toIntermediateField fun e γ hγ => by
        show P.ρ γ (J (algebraMap E C'.field e)) = J (algebraMap E C'.field e)
        rw [formalMultilinearSeries_3, P.heightConjectureIffRoot, hγ]
    have h1 : IntermediateField.adjoin E (Set.range i) ≤ T' := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨x, rfl⟩ γ _
      show P.ρ γ (J (i x)) = J (i x)
      rw [hJi, hIntermediateFieldIdentity_7]
    rw [hi2Impl] at h1
    exact h1 IntermediateField.mem_top

end Arithmetic.Parshin.ConeFintypeDecEqLabelData
