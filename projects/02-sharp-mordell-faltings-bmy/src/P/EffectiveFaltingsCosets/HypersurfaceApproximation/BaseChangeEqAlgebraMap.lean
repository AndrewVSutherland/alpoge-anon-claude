module
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.IntermediateFieldAdjoin
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.AlgOfSizeGt
public import P.EffectiveFaltingsCosets.HypersurfaceApproximation.IntermediateFieldEqTop
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.OptionElimBounded

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic.V.EffectiveForm baseChangeEqAlgebraMap

theorem baseChangeEqAlgebraMap {G : ℕ → ℕ} (hG : ValuationCondition G) (hT : BallEtaleSizedIteratesData G) (hFPImpl : NumberFieldMvPolynomialCondition_54) (S : UltrafilterTendstoTendstoCharZero)
    (hΛ : ∀ b, S.ω.Λ b = ∅) {g : ℕ} {θ : S.k} (hS : S.GenCardCondition g θ) (K : Type) [Field K] [Algebra S.k K]
    (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K) (hgen : S.ω.IntermediateFieldAdjoinCondition_4 o₁ ζ) {Ω : Type} [Field Ω]
    [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.Point Ω}
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {C : IntermediateField S.E Ω} (Γ : S.CharZeroPointLamGData g θ P o ξ C) :
    ∃ (γ : Type) (_ : Fintype γ) (k' K' : Type) (_ : Field k') (_ : CharZero k') (_ : Field K') (_ : CharZero K')
      (_ : Algebra k' K') (f : S.k →+* k') (c : γ → k') (j₀ : γ) (finiteIndexInProof : Fin (S.r + 1) → K') (φ : K' →+* Ω)
      (Φ : (S.ω.baseChangeImpl f).DerivDerivationVolumeMinorData o finiteIndexInProof) (U : Finset γ) (T : Finset (Fin (S.r + 1))),
      Φ.GenCardCondition (G^[3] g) c U T ∧ c j₀ = f θ ∧ (∀ l, φ (finiteIndexInProof l) = ξ l) ∧
      (∀ a, φ (algebraMap k' K' (f a)) = algebraMap S.k Ω a) ∧
      (∀ j, AlgOfSize (G^[3] g) (depInProof_14 c U finiteIndexInProof T) (algebraMap k' K' (c j))) ∧
      gen (Sum.elim (fun j => algebraMap k' K' (c j)) finiteIndexInProof) = ⊤ ∧
      ∀ j, φ (algebraMap k' K' (c j)) = algebraMap S.k Ω θ ∨
        (∃ i, φ (algebraMap k' K' (c j)) = algebraMap C Ω (Γ.u i)) ∨
          ∃ i b, φ (algebraMap k' K' (c j)) = algebraMap S.E Ω (Γ.lam i b) := by
  classical
  have hS' := hS
  obtain ⟨_, hD, -⟩ := hS
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨n, D, e, σ, hδ, hProdMkRight, hElimGtIdentity, hValuationEqOne, hHu_4⟩ := derivationIdentity S Γ
  let elimAlgebraMap_11 : Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g) → Ω := fun j => j.elim (algebraMap S.k Ω θ)
    (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun x => algebraMap S.E Ω (Γ.lam x.1 x.2))
  let k' : IntermediateField ℚ Ω := IntermediateField.adjoin ℚ (Set.range elimAlgebraMap_11)
  have hTotalDegreeLePow : ∀ j, elimAlgebraMap_11 j ∈ k' := fun j => IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  have hAlgebraMapEqBy_15 : ∀ a : S.k, algebraMap S.k Ω a ∈ k' := by
    intro a
    let φ₀ := IsScalarTower.toAlgHom ℚ S.k Ω
    have h : φ₀ a ∈ (IntermediateField.adjoin ℚ {θ}).map φ₀ :=
      (IntermediateField.mem_map _).2 ⟨a, hD.1 ▸ IntermediateField.mem_top, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h
    exact IntermediateField.adjoin_le_iff.2 (Set.singleton_subset_iff.2 (hTotalDegreeLePow none)) h
  let f : S.k →+* k' := (algebraMap S.k Ω).codRestrict k' hAlgebraMapEqBy_15
  have hf : ∀ a, (f a : Ω) = algebraMap S.k Ω a := fun a => rfl
  have hValueEqZero_19 : ∀ i, ∀ x ∈ k', D i x = 0 := by
    intro i x hx
    refine FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 ((D i).restrictScalars ℚ) (S := Set.range elimAlgebraMap_11) ?_
      (isAlgebraic_algebraMap (⟨x, hx⟩ : k'))
    rintro _ ⟨j | j | j, rfl⟩
    · change D i (algebraMap S.k Ω θ) = 0
      rw [IsScalarTower.algebraMap_apply S.k S.E Ω, Derivation.map_algebraMap]
    · exact hValuationEqOne i j
    · exact (D i).map_algebraMap _
  have he : ∀ i a, algebraMap S.E Ω (e i a) ∈ k' := fun i a =>
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨x, rfl⟩; exact hTotalDegreeLePow (some (Sum.inr x))) (hProdMkRight i a)
  have hspanImpl : ∀ D' : Derivation S.E Ω Ω, (∀ x ∈ k', D' x = 0) → D' = ∑ s, S.homogeneousRestrictScalars D' P (σ s) • D s :=
    fun D' h => hHu_4 D' fun j => h _ (hTotalDegreeLePow (some (Sum.inl j)))
  obtain ⟨Φ, a', ha', mvPowerSeriesPderiv_3⟩ := existsBaseChange_2 S k' ξ hFPImpl hΛ K o₁ ζ hgen Γ.mvPolynomialInProof_35 Γ.hasImpl f hf D e σ hδ
    he hElimGtIdentity hValueEqZero_19 hspanImpl
  let K' := IntermediateField.adjoin k' (Set.range ξ)
  let finiteIndexInProof := intermediateFieldAdjoin_26 S k' ξ
  let c : Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g) → k' := fun j => ⟨elimAlgebraMap_11 j, hTotalDegreeLePow j⟩
  let U : Finset (Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g)) :=
    Finset.univ.map ⟨fun i => some (Sum.inl i), fun i j h => by simpa using h⟩
  have hU : ∀ i, some (Sum.inl i) ∈ U := fun i => Finset.mem_map_of_mem _ (Finset.mem_univ i)
  let toFunFinsupp : Fin Γ.a ≃ U := Equiv.ofBijective (fun i => ⟨_, hU i⟩) ⟨fun i j h => by simpa using h, fun j => by
    obtain ⟨i, -, hi⟩ := Finset.mem_map.1 j.2
    exact ⟨i, Subtype.ext hi⟩⟩
  let E : U ⊕ Γ.T ≃ Fin Γ.a ⊕ Γ.T := Equiv.sumCongr toFunFinsupp.symm (Equiv.refl _)
  let y : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t
  have transcendentalAlgebraMap_9 : ∀ x, K'.val (depInProof_14 c U finiteIndexInProof Γ.T x) = y (E x) := by
    rintro (j | t)
    · change elimAlgebraMap_11 j.1 = algebraMap C Ω (Γ.u (toFunFinsupp.symm j))
      have hj : j.1 = some (Sum.inl (toFunFinsupp.symm j)) := congrArg Subtype.val (toFunFinsupp.apply_symm_apply j).symm
      rw [hj]
      rfl
    · rfl
  have heightLeFinrank : ∀ {z : K'} {m : ℕ}, AlgOfSize m y (K'.val z) → AlgOfSize m (depInProof_14 c U finiteIndexInProof Γ.T) z := by
    intro z m h
    have h3 := algOfSizeIff E h
    have h4 : (y ∘ E) = fun t => K'.val.toRingHom (depInProof_14 c U finiteIndexInProof Γ.T t) := funext fun t => (transcendentalAlgebraMap_9 t).symm
    rw [h4] at h3
    exact algOfSize_12 K'.val.toRingHom.injective h3
  have hLe_48 : ∀ b, b ≤ G b := fun b =>
    le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))
  have hG3 : ∀ b, G b ≤ G^[3] b := fun b => by
    rw [Function.iterate_succ_apply]
    exact Function.id_le_iterate_of_id_le hLe_48 2 _
  have hg3 : g ≤ G^[3] g := (hLe_48 g).trans (hG3 g)
  have h23 : 2 ≤ G^[3] g := by
    refine le_trans ?_ (hG3 g)
    exact le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (g + 2)) (hG.2 g))
  have hcyImpl : ∀ j, AlgOfSize (G^[3] g) y (elimAlgebraMap_11 j) := by
    rintro (_ | i | x)
    · exact (algOfSizeEmptyElim (algebraMap S.k Ω) hD.2.1 y).mono hg3
    · exact (algOfSize_3 y (Sum.inl i)).mono h23
    · exact (algOfSizeEmptyElim (algebraMap S.E Ω) (Γ.hExceptionalGtLam x.1 x.2).1 y).mono hg3
  have hAevalIdentity_70 : ∀ i j, S.homogeneousRestrictScalars (D i) P (σ j) = if i = j then 1 else 0 := fun i j => by
    rw [hElimGtIdentity i]
    change algebraMap S.E Ω (e i (σ j)) = _
    rw [hδ i j]
    split_ifs <;> simp
  refine ⟨Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g), inferInstance, k', K', inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, f, c, none, finiteIndexInProof, K'.val.toRingHom, Φ, U, Γ.T,
    ⟨?_, ?_, ?_, ⟨a', ha'⟩, ?_, ?_, fun l => ⟨?_, fun i => ?_⟩⟩, rfl, fun l => rfl, fun a => rfl,
    fun j => heightLeFinrank (hcyImpl j), ?_, ?_⟩
  ·
    exact intermediateFieldEqTop_6 k'.val c fun z => z.2
  ·
    have hcard : Fintype.card (Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g)) = Γ.a + Γ.p * S.ω.g + 1 := by
      simp [Fintype.card_option, Fintype.card_sum, Fintype.card_prod]
    change Fintype.card _ + S.r + S.ω.g + 1 ≤ G^[3] g
    rw [hcard]
    have hc := Γ.card
    have hLe_66 := hD.2.2.2.2.2.1
    have hpg : Γ.p * S.ω.g ≤ g * g := Nat.mul_le_mul (by omega) hLe_66
    have hsq : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hSqrtEqSqrtNonneg : (g + 2) ^ 2 = g * g + 4 * g + 4 := by ring
    have hG2Impl := hG.2 g
    have hToRatAlgHom := hG3 g
    linarith
  ·
    intro a b l
    obtain ⟨q, hq, hqp⟩ := hD.2.2.2.2.2.2.2 a b l
    let ρ' : Option (Fin (S.r + 1)) → Option (Fin Γ.a ⊕ Fin Γ.p × Fin S.ω.g) ⊕ Fin (S.r + 1) :=
      fun x => x.elim (Sum.inl none) Sum.inr
    have hq' : Bounded g (rename ρ' q) := hq.rename ρ'
    refine ⟨rename ρ' q, hq'.mono hg3, ?_⟩
    change _ = map f (S.ω.c a b l)
    rw [← hqp, aeval_rename]
    unfold GeneratedCotangent.specialise
    refine Eq.trans ?_ (aevalIdentity_43 (MvPolynomial.map f : MvPolynomial (Fin (S.r + 1)) S.k →+* MvPolynomial (Fin (S.r + 1)) k')
      (fun x : Option (Fin (S.r + 1)) => x.elim (MvPolynomial.C θ) X) q)
    refine congrArg (fun v => aeval v q) (funext fun x => ?_)
    rcases x with _ | i
    · change MvPolynomial.C (c none) = map f (MvPolynomial.C θ)
      rw [map_C]
      rfl
    · change X i = map f (X i)
      rw [map_X]
  ·
    refine AlgebraicIndependent.of_comp (K'.val : K' →+* Ω).toRatAlgHom ?_
    have h1 := Γ.basis.1.comp E E.injective
    convert h1 using 1
    funext x
    exact transcendentalAlgebraMap_9 x
  ·
    intro j
    refine algOfSize_12 (φ := k'.val.toRingHom) k'.val.toRingHom.injective ?_
    rcases j with _ | i | x
    · exact (algOfSizeEmptyElim (algebraMap S.k Ω) hD.2.1 _).mono hg3
    · have h := (algOfSize_3 (fun j : U => k'.val.toRingHom (c j)) (toFunFinsupp i)).mono h23
      exact h
    · exact (algOfSizeEmptyElim (algebraMap S.E Ω) (Γ.hExceptionalGtLam x.1 x.2).1 _).mono hg3
  · exact heightLeFinrank ((Γ.size l).mono hg3)
  · obtain ⟨j, hj⟩ := mvPowerSeriesPderiv_3 i l
    refine heightLeFinrank ?_
    rw [show K'.val (Φ.D i (finiteIndexInProof l)) = D j (ξ l) from hj]
    exact algOfSizeGt hG hT S hS' Γ D σ hAevalIdentity_70 hValuationEqOne hHu_4 j l
  ·
    refine intermediateFieldEqTop_6 (K'.val : K' →+* Ω).toRatAlgHom _ fun z => ?_
    have hr : (Set.range fun i => (K'.val : K' →+* Ω).toRatAlgHom
        (Sum.elim (fun j => algebraMap k' K' (c j)) finiteIndexInProof i)) = Set.range elimAlgebraMap_11 ∪ Set.range ξ := by
      rw [← Set.Sum.elim_range]
      congr 1
      funext i
      rcases i with i | i <;> rfl
    rw [hr, ← IntermediateField.adjoin_adjoin_left]
    exact z.2
  · rintro (_ | i | x)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inr (Or.inr ⟨x.1, x.2, rfl⟩)

end Corollaries.LogCotangent
