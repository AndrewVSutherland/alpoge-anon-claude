import P.FaltingsHeightBounds.SemiabelianReduction.Spec

noncomputable section

namespace Arithmetic.AbelianHeights.Semiabelian

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron

namespace PrimeCharPCondition_185

open FiniteField

variable {k : Type} [Field k]

theorem specMapIdentity_2 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra k R]
    [Algebra k S] [Algebra k T] (σ : S →ₐ[k] T) (τ : R →ₐ[k] S) :
    specMapImpl σ ≫ specMapImpl τ = specMapImpl (σ.comp τ) := by
  apply Over.OverMorphism.ext
  simp only [specMapImpl, Over.comp_left, Over.homMk_left, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    AlgHom.comp_toRingHom]

theorem specMapIdentity_5 {R : Type} [CommRing R] [Algebra k R] : specMapImpl (AlgHom.id k R) = 𝟙 _ := by
  apply Over.OverMorphism.ext
  simp only [specMapImpl, Over.homMk_left, Over.id_left]
  exact Spec.map_id _

theorem aEqB_21 {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    {σ τ : R →ₐ[k] S} (h : (specMapImpl σ).left = (specMapImpl τ).left) : σ = τ := by
  simp only [specMapImpl, Over.homMk_left] at h
  have h' := Spec.map_injective h
  exact AlgHom.ext fun x => congrArg (fun g : CommRingCat.of R ⟶ CommRingCat.of S => g.hom x) h'

theorem xIdentity_199 {s : Set (ValuationSubringIdealCondition_2 k)} (σ : subgroupInProof_28 s) {x : ValuationSubringIdealCondition_2 k}
    (hx : x ∈ insert (existsArithmeticAbelianHeights k) s ∪ {x | IsAlgebraic k x}) : σ.1 x = x :=
  (mem_fixingSubgroup_iff _).1 σ.2 x hx

theorem xMemAbcAndLogarithmicRadicalBound_2 {x : ValuationSubringIdealCondition_2 k} (hx : IsAlgebraic k x) : x ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k) := by
  show x ∈ integralClosure _ _
  rw [mem_integralClosure_iff]
  exact hx.isIntegral.tower_top

theorem dEqZero_25 {O : ValuationSubring (ValuationSubringIdealCondition_2 k)} (hO : ∀ y, IsAlgebraic k y → y ∈ O)
    {d : ValuationSubringIdealCondition_2 k} (hd : IsAlgebraic k d) (hn : d ∈ O.nonunits) : d = 0 := by
  have hinv : d⁻¹ ∈ O :=
    hO _ (mem_algebraicClosure_iff.1 (inv_mem (mem_algebraicClosure_iff.2 hd)))
  rcases (ValuationSubring.mem_nonunits_iff_or _).1 hn with h | h
  · exact h
  · exact (h hinv).elim

theorem powIdentity_674 {O : ValuationSubring (ValuationSubringIdealCondition_2 k)} (hO : ∀ y, IsAlgebraic k y → y ∈ O)
    (φ : ValuationSubringIdealCondition_2 k ≃ₐ[k] ValuationSubringIdealCondition_2 k) (n : ℕ) (hφ : ArithmeticActionToGrpCondition O φ (· ^ n)) {x : ValuationSubringIdealCondition_2 k}
    (hx : IsAlgebraic k x) : φ x = x ^ n := by
  have h1 : φ x - x ^ n ∈ O.nonunits := (hφ x (hO x hx)).2.2
  have a1 : φ x ∈ algebraicClosure k (ValuationSubringIdealCondition_2 k) :=
    mem_algebraicClosure_iff.2 (hx.algHom (φ : ValuationSubringIdealCondition_2 k →ₐ[k] ValuationSubringIdealCondition_2 k))
  have a2 : x ∈ algebraicClosure k (ValuationSubringIdealCondition_2 k) := mem_algebraicClosure_iff.2 hx
  exact sub_eq_zero.1 (dEqZero_25 hO (mem_algebraicClosure_iff.1 (sub_mem a1 (pow_mem a2 n))) h1)

variable [Fintype k]

theorem finiteFieldEqCard {Ω : Type} [Field Ω] [Algebra k Ω] (m : ℕ) (x : Ω) :
    (frobeniusAlgHom k Ω ^ m) x = x ^ (Fintype.card k ^ m) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', AlgHom.mul_apply, ih, coe_frobeniusAlgHom]
    show (x ^ _) ^ Fintype.card k = _
    rw [← pow_mul, ← pow_succ]

theorem valuationBoundEqSpecMap_2 {Ω : Type} [Field Ω] [Algebra k Ω] {X : Over (Spec (.of k))} (m : ℕ)
    (ψ : Ω →ₐ[k] Ω) (c : spec k Ω ⟶ X) :
    valuationBound_3 k Ω m ≫ specMapImpl ψ ≫ c = specMapImpl ψ ≫ valuationBound_3 k Ω m ≫ c := by
  have e : (frobeniusAlgHom k Ω ^ m).comp ψ = ψ.comp (frobeniusAlgHom k Ω ^ m) :=
    AlgHom.ext fun x => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, finiteFieldEqCard, finiteFieldEqCard, map_pow]
  simp only [valuationBound_3, ← Category.assoc, specMapIdentity_2, e]

theorem specMapEqC (sIdentity_11 : EtaleCoordinates_2) {Ω : Type} [Field Ω] [Algebra k Ω]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] {m : ℕ} (hm : 0 < m)
    (c : spec k Ω ⟶ X) (hc : valuationBound_3 k Ω m ≫ c = c) (ψ : Ω →ₐ[k] Ω)
    (hψ : ∀ x, IsAlgebraic k x → ψ x = x) : specMapImpl ψ ≫ c = c := by
  obtain ⟨s, -, hs⟩ := sIdentity_11 k Ω X c inferInstance
  have h1 := (hs (frobeniusAlgHom k Ω ^ m) (AlgHom.id k Ω)).1
    (by rw [specMapIdentity_5, Category.id_comp]; exact hc)
  have h2 := (hs ψ (AlgHom.id k Ω)).2 fun x hx => by
    apply hψ
    have hx' : x ^ (Fintype.card k ^ m) = x := by simpa [finiteFieldEqCard] using h1 x hx
    refine ⟨Polynomial.X ^ (Fintype.card k ^ m) - Polynomial.X,
      FiniteField.X_pow_card_sub_X_ne_zero k (Nat.one_lt_pow hm.ne' Fintype.one_lt_card), ?_⟩
    simp [hx']
  rwa [specMapIdentity_5, Category.id_comp] at h2

open MonObj in
theorem hrangeAlgHom (mvPolynomialLeFinrank : PrimeCharPCondition_135) (traceEqSum : ValuationSubringInjectiveCondition_2) (sIdentity_11 : EtaleCoordinates_2) (lan : LangImpl)
    (red : NumberFieldFinrankCondition) {p : ℕ} [Fact p.Prime] [CharP k p] (B : AbelianVariety k) {R : Type}
    [CommRing R] [Algebra k R] (j : spec k R ⟶ B.toOver) (f : R →ₐ[k] ValuationSubringIdealCondition_2 k)
    (hj : IsImmersion j.left) (hjpImpl : j ^ p = 1) (hf : FiniteTypeRangeCondition f) : False := by
  obtain ⟨hfin, hrange, hint⟩ := hf
  obtain ⟨y₀, hy₀⟩ := (AlgHom.mem_range f).1 hrange
  obtain ⟨t, ht⟩ := hfin.out
  set s : Set (ValuationSubringIdealCondition_2 k) := f '' (t : Set R) with hs_defImpl
  have hs : s.Finite := t.finite_toSet.image f
  have hfix : ∀ ψ : ValuationSubringIdealCondition_2 k →ₐ[k] ValuationSubringIdealCondition_2 k, (∀ x ∈ s, ψ x = x) → ψ.comp f = f :=
    fun ψ hψ => AlgHom.ext_of_adjoin_eq_top ht fun x hx => by
      simp only [AlgHom.comp_apply]
      exact hψ _ ⟨x, hx, rfl⟩
  set P : spec k (ValuationSubringIdealCondition_2 k) ⟶ B.toOver := specMapImpl f ≫ j with lmulCharpoly_5
  have hSubmoduleMatrixEqFam : ∀ ψ : ValuationSubringIdealCondition_2 k →ₐ[k] ValuationSubringIdealCondition_2 k, (∀ x ∈ s, ψ x = x) → specMapImpl ψ ≫ P = P :=
    fun ψ hψ => by rw [lmulCharpoly_5, ← Category.assoc, specMapIdentity_2, hfix ψ hψ]
  have hPp : P ^ p = 1 := by rw [lmulCharpoly_5, ← MonObj.comp_pow, hjpImpl, MonObj.comp_one]
  obtain ⟨r, hr⟩ := mvPolynomialLeFinrank k p s hs
  obtain ⟨m, a, O, φ, hm, ha, hφ⟩ := traceEqSum k s (r + 1) hs
  obtain ⟨Q, hQ⟩ := lan k (ValuationSubringIdealCondition_2 k) B m P hm
  have hCoeffIdentity_45 : ∀ c : spec k (ValuationSubringIdealCondition_2 k) ⟶ B.toOver, valuationBound_3 k _ m ≫ c = c →
      ∀ σ : subgroupInProof_28 s, specMapImpl (σ.1 : ValuationSubringIdealCondition_2 k →ₐ[k] ValuationSubringIdealCondition_2 k) ≫ c = c := fun c hc σ =>
    specMapEqC sIdentity_11 hm c hc _ fun x hx => xIdentity_199 σ (Or.inr hx)
  have hFrobeniusAlgHom : ∀ ψ : ValuationSubringIdealCondition_2 k →ₐ[k] ValuationSubringIdealCondition_2 k, (∀ x ∈ s, ψ x = x) →
      valuationBound_3 k _ m ≫ ((specMapImpl ψ ≫ Q) / Q) = (specMapImpl ψ ≫ Q) / Q := fun ψ hψ => by
    rw [GrpObj.comp_div, valuationBoundEqSpecMap_2, hQ, MonObj.comp_mul, hSubmoduleMatrixEqFam ψ hψ, mul_div_mul_left_eq_div]
  have hQp : valuationBound_3 k _ m ≫ Q ^ p = Q ^ p := by
    rw [MonObj.comp_pow, hQ, _root_.mul_pow, hPp, _root_.one_mul]
  have hgs : ∀ σ : subgroupInProof_28 s, ∀ x ∈ s, (σ.1 : ValuationSubringIdealCondition_2 k →ₐ[k] ValuationSubringIdealCondition_2 k) x = x :=
    fun σ x hx => xIdentity_199 σ (Or.inl (Set.mem_insert_of_mem _ hx))
  let χ : subgroupInProof_28 s →* (spec k (ValuationSubringIdealCondition_2 k) ⟶ B.toOver) :=
    { toFun := fun σ => (specMapImpl (σ.1 : ValuationSubringIdealCondition_2 k →ₐ[k] ValuationSubringIdealCondition_2 k) ≫ Q) / Q
      map_one' := by
        have e : ((1 : subgroupInProof_28 s).1 : ValuationSubringIdealCondition_2 k →ₐ[k] ValuationSubringIdealCondition_2 k) = AlgHom.id k _ :=
          AlgHom.ext fun _ => rfl
        simp only [e, specMapIdentity_5, Category.id_comp, div_self']
      map_mul' := fun σ τ => by
        have e : ((σ * τ).1 : ValuationSubringIdealCondition_2 k →ₐ[k] ValuationSubringIdealCondition_2 k) =
            (σ.1 : ValuationSubringIdealCondition_2 k →ₐ[k] ValuationSubringIdealCondition_2 k).comp (τ.1 : ValuationSubringIdealCondition_2 k →ₐ[k] ValuationSubringIdealCondition_2 k) :=
          AlgHom.ext fun _ => rfl
        have hτ := hCoeffIdentity_45 _ (hFrobeniusAlgHom _ (hgs τ)) σ
        rw [e, ← specMapIdentity_2, Category.assoc]
        conv_lhs => rw [← div_mul_cancel (specMapImpl (τ.1 : ValuationSubringIdealCondition_2 k →ₐ[k] ValuationSubringIdealCondition_2 k) ≫ Q) Q]
        rw [MonObj.comp_mul, hτ, _root_.mul_div_assoc, _root_.mul_comm] }
  have hχ : ∀ σ, χ σ = (specMapImpl (σ.1 : ValuationSubringIdealCondition_2 k →ₐ[k] ValuationSubringIdealCondition_2 k) ≫ Q) / Q := fun _ => rfl
  have hPowIdentity_146 : ∀ σ, χ σ ^ p = 1 := fun σ => by
    rw [hχ, div_pow, ← MonObj.comp_pow, hCoeffIdentity_45 _ hQp σ, div_self']
  have hunImpl : CoeffEvalCondition_2 χ := by
    refine ⟨?_, ?_⟩
    · obtain ⟨s', hs', hQs⟩ := sIdentity_11 k (ValuationSubringIdealCondition_2 k) B.toOver Q inferInstance
      refine ⟨s', hs', fun σ hσ => ?_⟩
      rw [hχ, (hQs _ (AlgHom.id k _)).2 (fun x hx => hσ x hx), specMapIdentity_5, Category.id_comp,
        div_self']
    · intro σ O' hO' hc
      obtain ⟨N, hN1, hN2⟩ := red k (ValuationSubringIdealCondition_2 k) B O' hO'
      have hmem : χ σ ∈ N := by
        have := hN1 (σ.1 : ValuationSubringIdealCondition_2 k →ₐ[k] ValuationSubringIdealCondition_2 k) (AlgHom.id k _) Q hc
        rwa [specMapIdentity_5, Category.id_comp] at this
      exact (hN2 m (χ σ) hm (hFrobeniusAlgHom _ (hgs σ))).1 hmem
  have hFrobeniusAlgHom_2 := hr _ χ hPowIdentity_146 hunImpl
  have hAlgebraMapIdentity_112 : ∀ i, ∀ y, IsAlgebraic k y → y ∈ O i := fun i y hy =>
    (hφ i).2.1 y (xMemAbcAndLogarithmicRadicalBound_2 hy)
  have hφc : ∀ i, ∀ x, IsAlgebraic k x → φ i x = x ^ (Fintype.card k ^ m) := fun i x hx =>
    powIdentity_674 (hAlgebraMapIdentity_112 i) (φ i) _ (hφ i).2.2.2.2 hx
  have hSubgroupIdentity_9 : ∀ i, (φ 0)⁻¹ * φ i ∈ subgroupInProof_28 s := fun i => by
    rw [subgroupInProof_28, mem_fixingSubgroup_iff]
    intro y hy
    rw [AlgEquiv.smul_def, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
    rcases hy with hy | hy
    · rw [(hφ i).2.2.2.1 y hy, (hφ 0).2.2.2.1 y hy]
    · rw [hφc i y hy, hφc 0 y hy]
  have hg : ∀ i, ∃ g : R →ₐ[k] ValuationSubringIdealCondition_2 k,
      specMapImpl g ≫ j = (specMapImpl (φ i : ValuationSubringIdealCondition_2 k →ₐ[k] ValuationSubringIdealCondition_2 k) ≫ Q) / Q ∧
        ∀ y, IsAlgebraic k (g y) ∧ f y - g y ∈ (O i).nonunits := fun i => by
    obtain ⟨N, hN1, hN2⟩ := red k (ValuationSubringIdealCondition_2 k) B (O i) fun c => hAlgebraMapIdentity_112 i _ (isAlgebraic_algebraMap c)
    have hFrobeniusAlgHom_3 : ∀ x ∈ s, (φ i : ValuationSubringIdealCondition_2 k →ₐ[k] ValuationSubringIdealCondition_2 k) x = x := fun x hx =>
      (hφ i).2.2.2.1 x (Set.mem_insert_of_mem _ hx)
    have e : ⇑(frobeniusAlgHom k (ValuationSubringIdealCondition_2 k) ^ m) = (· ^ (Fintype.card k ^ m)) :=
      funext (finiteFieldEqCard m)
    have hcong : ArithmeticActionToGrpCondition (O i) (φ i : ValuationSubringIdealCondition_2 k →ₐ[k] ValuationSubringIdealCondition_2 k)
        ((frobeniusAlgHom k (ValuationSubringIdealCondition_2 k) ^ m : ValuationSubringIdealCondition_2 k →ₐ[k] ValuationSubringIdealCondition_2 k)) := by
      rw [AlgEquiv.coe_toAlgHom, e]
      exact (hφ i).2.2.2.2
    have h1 := hN1 _ _ Q hcong
    change (specMapImpl _ ≫ Q) / (valuationBound_3 k _ m ≫ Q) ∈ N at h1
    rw [hQ] at h1
    have h2 : (specMapImpl f ≫ j) / ((specMapImpl (φ i : ValuationSubringIdealCondition_2 k →ₐ[k] ValuationSubringIdealCondition_2 k) ≫ Q) / Q) ∈ N := by
      have e2 : ∀ x : spec k (ValuationSubringIdealCondition_2 k) ⟶ B.toOver, P / (x / Q) = (x / (P * Q))⁻¹ := fun x => by
        rw [_root_.inv_div, _root_.div_div_eq_mul_div]
      rw [← lmulCharpoly_5, e2]
      exact inv_mem h1
    exact (hN2 m _ hm (hFrobeniusAlgHom _ hFrobeniusAlgHom_3)).2 R j f hj (fun y => (hφ i).2.1 _ (hint y)) h2
  choose g hgjImpl hgvImpl using hg
  have hga : ∀ i, g i y₀ = a i := fun i => by
    have h1 := (hgvImpl i y₀).2
    rw [hy₀] at h1
    have h3 : g i y₀ - a i ∈ (O i).nonunits := by
      have := sub_mem (hφ i).2.2.1 h1
      rwa [sub_sub_sub_cancel_left] at this
    have halg : IsAlgebraic k (g i y₀ - a i) := mem_algebraicClosure_iff.1
      (sub_mem (mem_algebraicClosure_iff.2 (hgvImpl i y₀).1) (mem_algebraicClosure_iff.2 (hφ i).1))
    exact sub_eq_zero.1 (dEqZero_25 (hAlgebraMapIdentity_112 i) halg h3)
  let τ : Fin (r + 1) → subgroupInProof_28 s := fun i => ⟨_, hSubgroupIdentity_9 i⟩
  have hnot : ¬ Function.Injective (χ ∘ τ) := fun hinj => by
    have h1 := hinj.encard_range
    have h2 : (Set.range (χ ∘ τ)).encard ≤ (Set.range χ).encard :=
      Set.encard_le_encard (Set.range_comp_subset_range τ χ)
    rw [h1, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h2
    have h3 := h2.trans hFrobeniusAlgHom_2
    norm_cast at h3
    omega
  simp only [Function.Injective, not_forall] at hnot
  obtain ⟨i, i', hii, hNeInProof⟩ := hnot
  have hc : ∀ l, specMapImpl (φ l : ValuationSubringIdealCondition_2 k →ₐ[k] ValuationSubringIdealCondition_2 k) ≫ Q =
      specMapImpl (φ 0 : ValuationSubringIdealCondition_2 k →ₐ[k] ValuationSubringIdealCondition_2 k) ≫ (χ (τ l) * Q) := fun l => by
    have e : (φ l : ValuationSubringIdealCondition_2 k →ₐ[k] ValuationSubringIdealCondition_2 k) =
        (φ 0 : ValuationSubringIdealCondition_2 k →ₐ[k] ValuationSubringIdealCondition_2 k).comp ((τ l).1 : ValuationSubringIdealCondition_2 k →ₐ[k] ValuationSubringIdealCondition_2 k) :=
      AlgHom.ext fun x => by simp [τ, AlgEquiv.mul_apply, AlgEquiv.aut_inv]
    rw [hχ, _root_.div_mul_cancel, e, ← specMapIdentity_2, Category.assoc]
  have hcc : specMapImpl (g i) ≫ j = specMapImpl (g i') ≫ j := by
    rw [hgjImpl, hgjImpl, hc i, hc i']
    simp only [Function.comp_apply] at hii
    rw [hii]
  have := hj
  have hl := congrArg (fun h => h.left) hcc
  simp only [Over.comp_left] at hl
  have hgg := aEqB_21 ((cancel_mono j.left).1 hl)
  exact hNeInProof (ha (by rw [← hga i, ← hga i', hgg]))

end PrimeCharPCondition_185

theorem lanRed : EtaleCoordinatesLangCondition := by
  intro mvPolynomialLeFinrank traceEqSum toOverInProof_4 sIdentity_11 lan red k _ _ p _ _ B
  rcases toOverInProof_4 k (.mk B.toOver) p ⟨inferInstance, inferInstance⟩ with
    h | ⟨R, _, _, j, f, hj, hjpImpl, hf⟩
  · exact h
  · exact (PrimeCharPCondition_185.hrangeAlgHom mvPolynomialLeFinrank traceEqSum sIdentity_11 lan red B j f hj hjpImpl hf).elim

end Arithmetic.AbelianHeights.Semiabelian
