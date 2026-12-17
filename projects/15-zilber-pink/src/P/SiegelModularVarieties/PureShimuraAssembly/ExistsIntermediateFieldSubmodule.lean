import P.SiegelThetaBounds.ThetaMapImages.NatDegreeScaleRootsEqLocusField

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.U
open Matrix Complex SiegelModularVarieties.IntegralClosureBounds SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition
open MvPolynomial (aeval eval monomial)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open SiegelModularVarieties.GaloisOrbitLemmas (SubringValuationCondition IsAlgebraicValuationCondition natDegreeNeEval_2)
open scoped IntermediateField
open SiegelModularVarieties.InrInlCondition (oneIdentity_33)

theorem minpolySeparable_3 (uniformPoints_3 : SubringSpanBoundCondition) (aut : SiegelModularVarieties.F.SubfieldCountableCondition) (fr : RangeGenCondition) : SubringCharZeroCondition_6 := fun D C ζ z m n _ => ⟨0, by
  intro L _ _ _ I T ξ x S X Z ev N Y J g R 𝒮 Γ m₀ l Y' Λ G dt comapIffValuation hMap_6 ok O oneMemPow powBoundInProof oneBound ι ι' ne
  obtain ⟨c, fr⟩ := fr D C ζ z m₀
  obtain ⟨N₁, inlInr_2, -, fr⟩ := fr l Y' Λ hMap_6
  have al : Algebra.IsAlgebraic (submoduleMatrix_5 T) L := dt.mod.basis.isAlgebraic_field
  have : IsAlgClosure (submoduleMatrix_5 T) L := ⟨inferInstance, al⟩
  have ext : ∀ ι : G.K T ξ →ₐ[submoduleMatrix_5 T] L, ∃ σ : L ≃ₐ[submoduleMatrix_5 T] L, ∀ b : G.K T ξ, σ b = ι b := fun ι =>
    ⟨.ofBijective (ι.liftNormal L) (Algebra.IsAlgebraic.algHom_bijective _), ι.liftNormal_commutes L⟩
  obtain ⟨σ₁, h1⟩ := ext ι
  obtain ⟨σ₂, h2⟩ := ext ι'
  have mvPolynomialInProof_5 : ∀ σ : L ≃ₐ[submoduleMatrix_5 T] L, ∀ a ∈ subringInProof_12 T, σ a ∈ subringInProof_12 T := fun σ a => valuationSubringMemComapMem (σ : L →+* L) (commutesSubgroupEquivEq σ)
  obtain ⟨v, hvImpl⟩ : ∃ v : Valuation L O.ValueGroup, ∀ a, v a = O.valuation (σ₂ a) := ⟨O.valuation.comap (σ₂ : L →+* L), fun _ => rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : L ≃ₐ[submoduleMatrix_5 T] L, ∀ a, σ₂ (σ a) = σ₁ a := ⟨σ₁.trans σ₂.symm, fun a => σ₂.apply_symm_apply _⟩
  have le : ∀ a ∈ subringInProof_12 T, v a ≤ 1 := fun a h => (hvImpl a).trans_le ((O.valuation_le_one_iff _).2 (aMemO_2.1 (mvPolynomialInProof_5 σ₂ a h) O oneMemPow powBoundInProof))
  have valuationLeOne : v N₁ = 1 := oneIdentity_33 v (le _ (natCast_mem _ _)) (le _ (subringMembership_4 T (N₁ : ℚ)⁻¹)) (by
    rw [Rat.cast_inv, Rat.cast_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.2 inlInr_2.ne'), map_one])
  have hIsAlgebraicEqIsAlgebraicField := comapIffValuation.bas.2
  have w : v (T 0 * mvPolynomialInProof_8 T J) = 1 :=
    (hvImpl _).trans ((congrArg _ (σ₂.commutes ⟨_, mul_mem (intermediateFieldSubsetAdjoinMem T 0) (aevalMemAdjoin (submoduleMatrix_5 T) (intermediateFieldSubsetAdjoinMem T) J)⟩)).trans oneBound)
  by_contra! H
  have lt : ∀ a ∈ Set.range ξ ∪ Set.range (G.U false) ∪ Set.range (G.U true), a ∈ subringInProof_12 T → v (σ a - a) < 1 := fun a h b =>
    (le _ (sub_mem (mvPolynomialInProof_5 σ a b) b)).lt_of_ne fun e => H ⟨a, IntermediateField.subset_adjoin _ _ h⟩ b (by
      rw [← h1, ← h2, ← hσ, ← map_sub, ← hvImpl]; exact e)
  have hSubmoduleMatrixEqPos : ∀ i, σ (ξ i) = ξ i := fun i => by_contra fun e => by
    obtain ⟨b, b1Impl, k, b2Impl⟩ := comapIffValuation.sep σ i e
    have x := lt _ (.inl (.inl ⟨i, rfl⟩)) (hIsAlgebraicEqIsAlgebraicField i)
    exact x.ne (oneIdentity_33 v x.le (le b b1Impl) (by rw [b2Impl, map_pow, w, one_pow]))
  have algebraMapInProof := logLeFinrank dt.mod.basis
  obtain ⟨s, hs⟩ := SiegelModularVarieties.OfAssociativeAlgebraOfAssociativeTheory.existsAutFieldRange aut G.j (G.j.comp (σ : L →+* L))
  obtain ⟨W, hW⟩ := SiegelModularVarieties.hPowIdentity_8.comapEqW G.j (O.comap (σ₂ : L →+* L))
  have w1Impl : ∀ a, W.valuation (G.j a) < 1 ↔ v a < 1 := fun a => by rw [← comapIffValuation_6, hW, comapIffValuation_6, hvImpl]; rfl
  have w2Impl : ∀ a ∈ subringInProof_12 T, G.j a ∈ W := fun a h => by
    rw [← ValuationSubring.mem_comap, hW]; exact aMemO_2.1 (mvPolynomialInProof_5 σ₂ a h) O oneMemPow powBoundInProof
  have submoduleExpSym : ∀ a ∈ subringInProof_12 T, v a = 1 → W.valuation (G.j a) = 1 := fun a h e =>
    le_antisymm ((W.valuation_le_one_iff _).2 (w2Impl a h)) (not_lt.1 fun c => ((w1Impl a).1 c).ne e)
  obtain ⟨P, -, hP⟩ := dt.div
  have evalIff_4 : v (ξ I.z) = 1 := oneIdentity_33 v (le _ (hIsAlgebraicEqIsAlgebraicField _)) (le _ (aevalMemAdjoin (subringInProof_12 T) hIsAlgebraicEqIsAlgebraicField P))
    (hP ▸ oneIdentity_33 v (le _ (aMembershipSubringMembershipMem T 0)) (le _ (aevalMemAdjoin (subringInProof_12 T) (aMembershipSubringMembershipMem T) J)) w)
  obtain ⟨Q, q, A, -, -, hQ⟩ := dt.ty.1
  have fU : ∀ j a, σ (G.U j a) = G.U j a := fun j a => by
    obtain ⟨x1, x2Impl, powBoundInProof_2⟩ := ok.1.2 j
    obtain ⟨g, hg⟩ := existsUniformPointsOverSpec uniformPoints_3 z ok (s := s) (fun i => (hs _).trans (congrArg G.j (hSubmoduleMatrixEqPos i))) j
    replace hg : ∀ a, σ (G.U j a) = G.U j (a.1, g.1 a.2) := fun a => G.j.injective ((hs _).symm.trans (hg a))
    have pm : ∏ c ∈ Q, ξ (I.u j c) ∈ subringInProof_12 T := prod_mem fun c _ => hIsAlgebraicEqIsAlgebraicField _
    rw [hg, fr _ x1 _ W x2Impl (by simpa using submoduleExpSym _ (natCast_mem _ N₁) valuationLeOne) (fun c => by rw [← powBoundInProof_2 c]; exact w2Impl _ (hIsAlgebraicEqIsAlgebraicField _)) ⟨Q, q, by
      simpa only [map_prod G.j, ← powBoundInProof_2] using submoduleExpSym _ pm (oneIdentity_33 v (le _ pm) (le _ (hIsAlgebraicEqIsAlgebraicField (I.χ j))) (by
        rw [mul_comm, hQ, map_pow, evalIff_4, one_pow]))⟩ (g.1 a.2) a.2 fun b => by
      rw [← ok.2 j, ← ok.2 j, ← map_sub, w1Impl, ← hg (b, a.2)]
      exact lt _ (by cases j; exacts [.inl (.inr ⟨_, rfl⟩), .inr ⟨_, rfl⟩]) (subringBound_11 hIsAlgebraicEqIsAlgebraicField (fMembershipMem ok j _))]
  refine ne (IntermediateField.adjoin_algHom_ext _ fun a h => (h1 _).symm.trans (((hσ a).symm.trans (congrArg σ₂ ?_)).trans (h2 _)))
  rcases h with (⟨i, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩
  exacts [hSubmoduleMatrixEqPos i, fU _ a, fU _ a]⟩

variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {ζ : ℂ} {m n m₀ l Y P X Z N : ℕ} {I : CardZModCondition C m} {Λ : Ls C ζ m₀ l Y} {L : Type} [Field L]
  [CharZero L] [IsAlgClosed L] {G : subgroupInProof_3 Λ L} {ξ : Fin m → L} {T : Fin (n + 1) → L} {ev : subringInProof_12 T →+* ℂ} {S : Fin m → ℂ}
theorem existsIntermediateFieldSubmodule (cjImpl : CharZeroIsAlgClosedCondition_17) {x v v'} {w : ValuationSubring ℂ} (finsuppAntidiagIffDegree : ModelInProof S X Z T ξ ev N) (ok : G.SubringLamCondition I ξ) (hto : G.MatrixGeneralPositionCondition I (val ev) x)
    [fd : FiniteDimensional (submoduleMatrix_5 T) (G.K T ξ)] (nIdentity_3 : w.valuation (N : ℂ) = 1)
    (rel : ∀ f : MvPolynomial (Fin m) ℤ, submoduleInProof_10 f P (2 ^ P) → aeval S f = 0 → aeval ξ f = 0) (t : Bool) (hM : subalgebraInProof_6 I Λ v v' P x S w t) :
    ∃ E : IntermediateField (submoduleMatrix_5 T) L, FiniteDimensional (submoduleMatrix_5 T) E ∧ G.K T ξ ≤ E ∧ ∀ O : ValuationSubring L, (∀ i, T i ∈ O) →
      SubringValuationCondition T E ev w O → (t → ∃ g, ValuationSubmonoidCondition Λ G.U O g) → ConjugateOrCentralizeCase Λ v v' ξ G.U O t := by
  have le := subringBound_11 (SiegelModularVarieties.GaloisOrbitLemmas.I.mulMemAMembershipMem finsuppAntidiagIffDegree)
  have hN := fun i => (finsuppAntidiagIffDegree.hs i).1
  have finrankBound_3 : ∀ E O (k : ℕ), SubringValuationCondition T E ev w O → ∀ a ∈ subringInProof_15 ξ, a ∈ E → N ^ k * a ∈ subringInProof_15 T → O.valuation (N ^ k * a) < 1 →
      w.valuation (val ev a) < 1 := fun E O k polynomialMvPolynomial a h1 h2 h3 h4 => by
    have := polynomialMvPolynomial _ h3 (mul_mem (pow_mem (natCast_mem E N) k) h2) h4
    rwa [algebraMapInProof_2 ev (pow_mem (natCast_mem _ N) k) (le h1), valuationEqUnder ev (natCast_mem _ N), padicValNatIdentity, map_mul, map_pow, nIdentity_3,
      one_pow, one_mul] at this
  cases t
  swap
  · refine ⟨_, fd, le_rfl, fun O _ polynomialMvPolynomial h => (h rfl).imp fun g r => ⟨r, hM g fun a => ?_⟩⟩
    have b := fMembershipMem ok false a
    have b' := fMembershipMem ok true (a.1, g.1 a.2)
    obtain ⟨k, hk⟩ := powMemSubring_6 hN (sub_mem b b')
    have := finrankBound_3 _ O k polynomialMvPolynomial _ (sub_mem b b') (sub_mem (IntermediateField.subset_adjoin _ _ (.inl (.inr ⟨_, rfl⟩)))
      (IntermediateField.subset_adjoin _ _ (.inr ⟨_, rfl⟩))) hk (by
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (pow_mem (natCast_mem O N) k))) (r a))
    rwa [valuationBound_11 ev (le b) (le b'), hto, hto] at this
  have al : Algebra.IsAlgebraic (submoduleMatrix_5 T) L := finsuppAntidiagIffDegree.basis.isAlgebraic_field
  have v0 : ∀ a ∈ subringInProof_15 ξ, val (ev.comp (Subring.inclusion le)) a = val ev a := fun a h => (valInProof _ h).trans (valInProof ev (le h)).symm
  obtain ⟨s, hs⟩ := hM L ξ G (ev.comp (Subring.inclusion le)) ok (fun j a => (v0 _ (fMembershipMem ok j a)).trans (hto j a))
    (fun i => (v0 _ (subringMembership_6 ξ i)).trans (finsuppAntidiagIffDegree.optionEquivLeftEqAeval i)) rel
  have submoduleZMod_10 := (s.finite_toSet.biUnion fun a _ => (minpoly (submoduleMatrix_5 T) (a : L)).rootSet_finite L).to_subtype
  have submoduleZMod := IntermediateField.finiteDimensional_adjoin (K := submoduleMatrix_5 T)
    (S := ⋃ a ∈ (s : Set (IC (Set.range ξ))), (minpoly (submoduleMatrix_5 T) (a : L)).rootSet L) fun a _ => (al.isAlgebraic a).isIntegral
  have matrixInProof_60 : ∀ τ : L ≃ₐ[submoduleMatrix_5 T] L, ∀ a ∈ s, τ a ∈ IntermediateField.adjoin (submoduleMatrix_5 T)
      (⋃ a ∈ (s : Set (IC (Set.range ξ))), (minpoly (submoduleMatrix_5 T) (a : L)).rootSet L) := fun τ a h =>
    IntermediateField.subset_adjoin _ _ (Set.mem_biUnion h ((Polynomial.mem_rootSet_of_ne
      (minpoly.ne_zero (al.isAlgebraic _).isIntegral)).2 (by rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero])))
  generalize IntermediateField.adjoin (submoduleMatrix_5 T) (⋃ a ∈ (s : Set (IC (Set.range ξ))), (minpoly (submoduleMatrix_5 T) (a : L)).rootSet L) = E at submoduleZMod matrixInProof_60
  refine ⟨G.K T ξ ⊔ E, inferInstance, le_sup_left, fun O hO polynomialMvPolynomial _ g matrixFull => ?_⟩
  obtain ⟨τ, E₀, h1, h2⟩ := mvPolynomialEqAeval_25 finsuppAntidiagIffDegree.basis (x := Sum.elim ξ (G.U false)) (x' := Sum.elim ξ (Λ.mapDomainEqDegree g (G.U false)))
    (fun i => let ⟨P, _, e⟩ := finsuppAntidiagIffDegree.poly i
      ⟨MvPolynomial.rename Sum.inl P, by rw [MvPolynomial.aeval_rename]; exact e, by rw [MvPolynomial.aeval_rename]; exact e⟩)
    fun P => (matrixFull P 1).1
  let ψ := (IsLocalRing.residue O).comp ((subringInProof_15 T).subtype.codRestrict O fun a => aMemO.1 a.2 O hO)
  have eqv : ∀ a b : subringInProof_15 T, ψ a = ψ b ↔ O.valuation ((a : L) - b) < 1 := fun a b => by
    rw [← sub_eq_zero, ← map_sub]; exact (IsLocalRing.residue_eq_zero_iff _).trans (O.valuation_lt_one_iff _)
  obtain ⟨ρ, r1, r2⟩ := cjImpl _ L _ T E₀ (ψ.comp ((τ : L →+* L).restrict (subringInProof_15 T) (subringInProof_15 T) fun a h => subringMembership_9 _ (commutesSubgroupEquivEq τ) h)) ψ finsuppAntidiagIffDegree.basis
    fun a ha => (eqv _ _).2 (by
      obtain ⟨P, Q, e⟩ := h2 a ha
      have := (matrixFull P Q).2 (e ▸ aMemO.1 a.2 O hO)
      rwa [← (h1 P).1, ← (h1 Q).1, ← map_div₀, ← e] at this)
  have fx : ∀ i, ρ.trans τ (Sum.elim ξ (G.U false) i) = Sum.elim ξ (Λ.mapDomainEqDegree g (G.U false)) i := fun i => by
    have := h1 (MvPolynomial.X i)
    simp only [MvPolynomial.aeval_X] at this
    rw [AlgEquiv.trans_apply, r1 _ this.2, this.1]
  refine hs (ρ.trans τ).toRingEquiv g (fun i => fx (.inl i)) (fun a ha => ?_) fun a => fx (.inr a)
  obtain ⟨k, hk⟩ := powMemSubring_6 hN a.2
  have b : ρ.trans τ a - a ∈ subringInProof_15 ξ := sub_mem (subringMembership_9 (ρ.trans τ : L →+* L) (fun i => fx (.inl i)) a.2) a.2
  have e : (N : L) ^ k * (ρ.trans τ a - a) = ρ.trans τ (N ^ k * a) - N ^ k * a := by rw [map_mul, map_pow, map_natCast, mul_sub]
  refine (congrArg w.valuation (v0 _ b)).trans_lt (finrankBound_3 _ O k polynomialMvPolynomial _ b (le_sup_right (a := G.K T ξ) (sub_mem (matrixInProof_60 _ a ha) (matrixInProof_60 1 a ha)))
    (e ▸ sub_mem (subringMembership_9 (ρ.trans τ : L →+* L) (commutesSubgroupEquivEq _) hk) hk) ?_)
  rw [e]
  have r := r2 _ hk
  rw [valInProof _ (show ρ (N ^ k * a) ∈ subringInProof_15 T from subringMembership_9 (ρ : L →+* L) (commutesSubgroupEquivEq ρ) hk), valInProof _ hk] at r
  exact (eqv _ _).1 r

end PureShimura.H.U
