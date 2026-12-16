import Mathlib
import P.SiegelModularVarieties.NoetherianClosedSets.BinaryPolynomial
import P.PureShimuraVarieties.ProjectiveEmbeddings.AMemAlgebraicClosure

set_option autoImplicit false

namespace SiegelModularVarieties.F

open MvPolynomial SiegelModularVarieties.AlgebraicIndependentEquivCardinalTheory

private theorem hKKSubset {A κ : Type} (θ : A → κ → ℂ) {K K' : Set ℂ} (h : K ⊆ K') :
    mvPolynomialIsHomogeneous_3 θ K ⊆ mvPolynomialIsHomogeneous_3 θ K' := by
  rintro f ⟨k, P, hP, hc, rfl⟩
  exact ⟨k, P, hP, fun m => h (hc m), rfl⟩

private theorem closedInProof {A : Type} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)} (h : 𝓕 ⊆ 𝓕') {W : Set A}
    (hW : ClosedImpl X 𝓕 W) : ClosedImpl X 𝓕' W := by
  obtain ⟨T, hT, rfl⟩ := hW
  exact ⟨T, hT.trans h, rfl⟩

private theorem wSubsetX_4 {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {W : Set A}
    (h : ClosedImpl X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun τ hτ => hτ.1

private theorem closedEqMul {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (E : Subfield ℂ) {V : Set A}
    (hV : ClosedImpl X (mvPolynomialIsHomogeneous_3 θ E) V) (c₀ : κ) {w : ℕ} (j : Fin w → κ) (t : Fin w → ℂ)
    (ht : ∀ i, t i ∈ E) : ClosedImpl X (mvPolynomialIsHomogeneous_3 θ E) {τ ∈ V | ∀ i, θ τ (j i) = t i * θ τ c₀} := by
  classical
  obtain ⟨T, hT, rfl⟩ := hV
  refine ⟨T ∪ Set.range (fun i τ => eval (θ τ) (MvPolynomial.X (j i) - C (t i) * MvPolynomial.X c₀)), ?_, ?_⟩
  · rintro f (hf | ⟨i, rfl⟩)
    · exact hT hf
    · refine ⟨1, MvPolynomial.X (j i) - C (t i) * MvPolynomial.X c₀, (isHomogeneous_X ℂ _).sub (isHomogeneous_C_mul_X _ _),
        fun m => ?_, rfl⟩
      rw [coeff_sub, coeff_C_mul, coeff_X, coeff_X]
      refine E.sub_mem ?_ (E.mul_mem (ht i) ?_) <;> split_ifs
      all_goals first | exact E.one_mem | exact E.zero_mem
  · ext τ
    constructor
    · rintro ⟨⟨hX, hf⟩, hj⟩
      refine ⟨hX, ?_⟩
      rintro f (hAlgebraMapEqAeval_2 | ⟨i, rfl⟩)
      · exact hf f hAlgebraMapEqAeval_2
      · simp [hj i]
    · rintro ⟨hX, hf⟩
      refine ⟨⟨hX, fun f hAlgebraMapEqAeval_2 => hf f (Or.inl hAlgebraMapEqAeval_2)⟩, fun i => ?_⟩
      have h := hf _ (Or.inr ⟨i, rfl⟩)
      simpa [sub_eq_zero] using h

end SiegelModularVarieties.F

open SiegelModularVarieties.F SiegelModularVarieties.AlgebraicIndependentEquivCardinalTheory in
theorem SiegelModularVarieties.F.submoduleMatrixSubgroup : SiegelModularVarieties.F.SubfieldCountableCondition → SiegelModularVarieties.F.SubfieldCountableCondition_2 → SiegelModularVarieties.F.submoduleMatrix → SiegelModularVarieties.F.submoduleMatrix_9 → SiegelModularVarieties.F.ModelClosedConditionCondition_2 → SiegelModularVarieties.F.ModelClosedConditionCondition → SiegelModularVarieties.F.subgroupInProof_7 → SiegelModularVarieties.F.BinaryPolynomialImpl → SiegelModularVarieties.F.subIff → SiegelModularVarieties.F.ModelSpecCondition → SiegelModularVarieties.F.ModelSpecCondition_2 → SiegelModularVarieties.F.AlgebraicNumbersSubgroupCondition → SiegelModularVarieties.F.ModelSpecCondition_4 := by
  intro aevalEquivInProof hConj hN1 _ _ hMulDistinct_2 subgroupInProof_124 hP2 hdimLe modularGroup ncardInProof_6 xleInProof_2 A κ _ X θ 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ hM hSp hValueNonneg_34 hCoeffInProof_12 V hV
  classical
  have hN := hN1 A X (isHomogeneousIdentity θ) (hMulDistinct_2 A κ X θ 𝒯 hM).1
  have hAlgebraicNumbersEqTop_2 : MvPolynomialIsHomogeneousCondition_9 θ AlgebraicNumbersImpl X := (hSp.sub X hSp.top).2
  obtain ⟨s, hValuationEqOne_4⟩ := ((subgroupInProof_124 A κ X θ).1 V hV.1).1
  set E₀ : Subfield ℂ := Subfield.closure ((insert ζ s : Finset ℂ) : Set ℂ) with distInProof_12
  have : Countable E₀ := countableSubfield _
  set K : Subfield ℂ := (algebraicClosure E₀ ℂ).toSubfield with hLogIdentity_4
  have hKc : Countable K := countableAlgebraicClosure E₀
  have hIsAlgClosedIdentity : IsAlgClosed K := isAlgClosedAlgebraicClosure E₀
  have hIsAlgebraicEqBy_11 : ∀ k ∈ K, IsAlgebraic E₀ k := fun k hk => mem_algebraicClosure_iff.1 hk
  have hDim_7 : (E₀ : Set ℂ) ⊆ K := fun x hx =>
    mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : E₀))
  have hSubfieldIdentity_25 : (Subfield.closure (s : Set ℂ) : Set ℂ) ⊆ E₀ :=
    Subfield.closure_mono (Finset.coe_subset.2 (Finset.subset_insert _ _))
  have hSubfieldIdentity : ζ ∈ K := hDim_7 (Subfield.subset_closure (by simp))
  have hDim : ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ K, σ y = y) → σ ζ = ζ := fun σ h => h ζ hSubfieldIdentity
  have hVK : ClosedImpl X (mvPolynomialIsHomogeneous_3 θ K) V := closedInProof (hKKSubset θ (hSubfieldIdentity_25.trans hDim_7)) hValuationEqOne_4
  have hCountableEqCountableCoeIff_2 : (K : Set ℂ).Countable := Set.countable_coe_iff.mp hKc
  have hHdimLeIdentity := fun p hp => (hdimLe A κ X θ 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ hM hSp).2.1 K hIsAlgClosedIdentity p hp
  have hDim_14 := (hP2 A κ X θ 𝒯 hM).2 hAlgebraicNumbersEqTop_2 K hIsAlgClosedIdentity
  have hDetLogIdentity_4 : ∀ p ∈ X, p ∈ detLog X θ K p := fun p hp => ⟨hp, fun _ _ h => h⟩
  have hLocEqInr : ∀ p ∈ V, detLog X θ K p ⊆ V := by
    intro p hp τ hτ
    obtain ⟨T, hT, hNormLeT_2⟩ := hVK
    rw [hNormLeT_2] at hp ⊢
    exact ⟨hτ.1, fun f hf => hτ.2 f (hT hf) (hp.2 f hf)⟩
  have hloc : ∀ W, Optimal X (isHomogeneousIdentity θ) subMembershipSubalgebra V W → ∃ p ∈ W, detLog X θ K p = W := by
    intro W hW
    obtain ⟨p, hpW, hLocIdentity⟩ := (hP2 A κ X θ 𝒯 hM).1 W K hW.1 hCountableEqCountableCoeIff_2
    have hpX : p ∈ X := wSubsetX_4 hW.1.1 hpW
    refine ⟨p, hpW, ?_⟩
    by_contra hNeInProof
    have hlt : W ⊂ detLog X θ K p := lt_of_le_of_ne hLocIdentity (Ne.symm hNeInProof)
    have h1 := hW.2.2 _ (hDim_14 p hpX).1 hlt (hLocEqInr p (hW.2.1 hpW))
    have h2 := (hHdimLeIdentity p hpX).2 W hpW hLocIdentity
    have h3 := (hHdimLeIdentity p hpX).2 _ (hDetLogIdentity_4 p hpX) subset_rfl
    have h4 := (hN.2.2.2.2 W hW.1).2 _ (hDim_14 p hpX).1 hlt
    rw [h2, h3] at h1
    omega
  choose tt httImpl using (aevalEquivInProof K hKc).2
  let EsImpl : ℕ → Subfield ℂ := fun w =>
    Subfield.closure ((insert ζ s ∪ Finset.univ.image (tt w) : Finset ℂ) : Set ℂ)
  have hDim_15 : ∀ w, E₀ ≤ EsImpl w := fun w =>
    Subfield.closure_mono (Finset.coe_subset.2 Finset.subset_union_left)
  have hSubfieldIdentity_29 : ∀ w i, tt w i ∈ EsImpl w := fun w i => Subfield.subset_closure (by simp)
  let FinrankCondition : (w : ℕ) → κ → (Fin w → κ) → Set A := fun w c₀ j =>
    {τ ∈ V | ∀ i, θ τ (j i) = tt w i * θ τ c₀}
  let Fs : (w : ℕ) → κ → (Fin w → κ) → Set (Set A) := fun w c₀ j =>
    {S | ∃ p ∈ FinrankCondition w c₀ j, (∀ c₀ c, IsAlgebraic (EsImpl w) (totalDegreeEqAeval θ c₀ p c)) ∧
      ¬ ClosedConditionDimCondition X θ sp (FinrankCondition w c₀ j) p ∧ S = sp p}
  let 𝒬 : Set (Set A) := ⋃ w ∈ Set.Iic (dim X (isHomogeneousIdentity θ) X), ⋃ c₀ : κ, ⋃ j : Fin w → κ,
    ⋃ S ∈ Fs w c₀ j, {Y | Maximal (fun Y => Subvariety X (isHomogeneousIdentity θ) Y ∧ Y ⊆ V ∩ S) Y}
  have hfin : 𝒬.Finite := by
    refine (Set.finite_Iic _).biUnion fun w _ => ?_
    refine Set.finite_iUnion fun c₀ => Set.finite_iUnion fun j => ?_
    refine Set.Finite.biUnion ?_ fun S hS => ?_
    · exact ncardInProof_6 A κ X θ 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ hM hSp hCoeffInProof_12 (EsImpl w) (countableSubfield _)
        (Subfield.subset_closure (by simp)) (modularGroup A κ X θ 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ hM hSp hValueNonneg_34 _) (FinrankCondition w c₀ j)
        (closedEqMul X θ (EsImpl w) (closedInProof (hKKSubset θ (hSubfieldIdentity_25.trans (hDim_15 w))) hValuationEqOne_4) c₀ j
          (tt w) (hSubfieldIdentity_29 w))
    · obtain ⟨p, hp, -, -, rfl⟩ := hS
      have hpX : p ∈ X := wSubsetX_4 hV.1 hp.1
      exact (hN.2.1 _ (hN.1 _ _ hV.1 (hSp.sub _ (hSp.least p hpX).1.1).1.1)).1
  refine hfin.subset fun W hW => ?_
  obtain ⟨p, hpW, hIsLocalizationEqBy⟩ := hloc W hW
  have hpX : p ∈ X := wSubsetX_4 hW.1.1 hpW
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, θ p c₀ ≠ 0 := by
    by_contra h
    exact hM.ne p hpX (funext fun c => not_not.1 fun hc => h ⟨c, hc⟩)
  obtain ⟨j, hj⟩ := ((hDim_14 p hpX).2 c₀ hc₀).2 (dim X (isHomogeneousIdentity θ) W) |>.1 (by rw [hIsLocalizationEqBy])
  obtain ⟨σ, hRingHomIdentity_4, onePoint_32⟩ := (hConj K hKc).1 _ (totalDegreeEqAeval θ c₀ p ∘ j) (tt _) hj (httImpl _)
  obtain ⟨p', hconj, -⟩ := hSp.overSpec σ (hDim σ hRingHomIdentity_4) p hpX
  have hHconjIdentity : p' ∈ X := hconj.2.1
  obtain ⟨a, ha, hparImpl⟩ := hconj.2.2
  have hθ : ∀ c, θ p' c = a * σ (θ p c) := fun c => by simpa using congrFun hparImpl c
  have hMulNeZeroDistinct_2 : θ p' c₀ ≠ 0 := by rw [hθ]; exact mul_ne_zero ha ((map_ne_zero σ).2 hc₀)
  have logHeightLeNum : ∀ c, totalDegreeEqAeval θ c₀ p' c = σ (totalDegreeEqAeval θ c₀ p c) := fun c => by
    simp only [totalDegreeEqAeval, hθ, map_div₀]
    exact mul_div_mul_left _ _ ha
  have hti : ∀ i, totalDegreeEqAeval θ c₀ p' (j i) = tt (dim X (isHomogeneousIdentity θ) W) i := fun i => by
    rw [logHeightLeNum]; exact onePoint_32 i
  have hDetLogIdentity : detLog X θ K p' = W := by
    rw [((hdimLe A κ X θ 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ hM hSp).2.2 σ (hDim σ hRingHomIdentity_4)).2 p p' hconj |>.2 K hRingHomIdentity_4 |>.1, hIsLocalizationEqBy]
  have hDim_3 : p' ∈ W := hDetLogIdentity ▸ hDetLogIdentity_4 p' hHconjIdentity
  have lamTop : ∀ W' : Set A, detLog X θ K p' = W' → Optimal X (isHomogeneousIdentity θ) subMembershipSubalgebra V W' →
      ∀ j' : Fin (dim X (isHomogeneousIdentity θ) W') → κ, AlgebraicIndependent K (totalDegreeEqAeval θ c₀ p' ∘ j') →
      ¬ ClosedConditionDimCondition X θ sp {τ ∈ V | ∀ i, θ τ (j' i) = totalDegreeEqAeval θ c₀ p' (j' i) * θ τ c₀} p' := by
    rintro W' rfl hopt j' hj'
    exact xleInProof_2 A κ X θ 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ hM hSp K hKc hIsAlgClosedIdentity V hVK p' hHconjIdentity hopt c₀ j' hMulNeZeroDistinct_2 hj'
  have hind : AlgebraicIndependent K (totalDegreeEqAeval θ c₀ p' ∘ j) := by
    have : totalDegreeEqAeval θ c₀ p' ∘ j = tt _ := funext hti
    rw [this]; exact httImpl _
  have hnj := lamTop W hDetLogIdentity hW j hind
  simp only [hti] at hnj
  have hAlgebraicClosureEqBy : ∀ c, totalDegreeEqAeval θ c₀ p' c ∈ algebraicClosure (EsImpl (dim X (isHomogeneousIdentity θ) W)) ℂ := by
    intro c
    refine aMemAlgebraicClosure_2 (tt _)
      (fun k hk => isAlgebraicAdjoin_7 (hDim_15 _) (hIsAlgebraicEqBy_11 k hk)) (hSubfieldIdentity_29 _) (httImpl _) _ fun hi => ?_
    have hle := ((hDim_14 p' hHconjIdentity).2 c₀ hMulNeZeroDistinct_2).2 (dim X (isHomogeneousIdentity θ) W + 1) |>.2
      ⟨Fin.cons c j, by rw [Fin.comp_cons, show totalDegreeEqAeval θ c₀ p' ∘ j = tt _ from funext hti]; exact hi⟩
    rw [hDetLogIdentity] at hle
    omega
  have halg : ∀ c₁ c, IsAlgebraic (EsImpl (dim X (isHomogeneousIdentity θ) W)) (totalDegreeEqAeval θ c₁ p' c) := by
    intro c₁ c
    have : totalDegreeEqAeval θ c₁ p' c = totalDegreeEqAeval θ c₀ p' c / totalDegreeEqAeval θ c₀ p' c₁ :=
      (div_div_div_cancel_right₀ hMulNeZeroDistinct_2 _ _).symm
    rw [this]
    exact mem_algebraicClosure_iff.1 (div_mem (hAlgebraicClosureEqBy c) (hAlgebraicClosureEqBy c₁))
  have hFinrankConditionEqBy : p' ∈ FinrankCondition (dim X (isHomogeneousIdentity θ) W) c₀ j := by
    refine ⟨hW.2.1 hDim_3, fun i => ?_⟩
    rw [← hti i]
    exact (div_mul_cancel₀ _ hMulNeZeroDistinct_2).symm
  have hSmem : sp p' ∈ Fs (dim X (isHomogeneousIdentity θ) W) c₀ j := ⟨p', hFinrankConditionEqBy, halg, hnj, rfl⟩
  have hBallMembership_2 : W ⊆ sp p' := by rw [← hDetLogIdentity]; exact (hHdimLeIdentity p' hHconjIdentity).1
  have hDim_11 := (hHdimLeIdentity p' hHconjIdentity).2 W hDim_3 (by rw [hDetLogIdentity])
  have hmax : Maximal (fun Y => Subvariety X (isHomogeneousIdentity θ) Y ∧ Y ⊆ V ∩ sp p') W := by
    refine ⟨⟨hW.1, Set.subset_inter hW.2.1 hBallMembership_2⟩, fun Y hY hWY => ?_⟩
    by_contra hYW
    have hlt : W ⊂ Y := lt_of_le_of_ne hWY (fun h => hYW (h ▸ le_rfl))
    have h1 := hW.2.2 Y hY.1 hlt (hY.2.trans Set.inter_subset_left)
    have h2 : sInf {n | ∃ S, subMembershipSubalgebra S ∧ Y ⊆ S ∧ dim X (isHomogeneousIdentity θ) S = n} ≤ dim X (isHomogeneousIdentity θ) (sp p') :=
      Nat.sInf_le ⟨sp p', (hSp.least p' hHconjIdentity).1.1, hY.2.trans Set.inter_subset_right, rfl⟩
    have h4 := (hN.2.2.2.2 W hW.1).2 Y hY.1 hlt
    rw [hDim_11] at h1
    unfold defect at h1
    omega
  have hDimEqLeTrans : dim X (isHomogeneousIdentity θ) W ≤ dim X (isHomogeneousIdentity θ) X := hN.2.2.2.1 W X (wSubsetX_4 hW.1.1)
  exact Set.mem_biUnion (x := dim X (isHomogeneousIdentity θ) W) hDimEqLeTrans
    (Set.mem_iUnion.2 ⟨c₀, Set.mem_iUnion.2 ⟨j, Set.mem_biUnion hSmem hmax⟩⟩)
