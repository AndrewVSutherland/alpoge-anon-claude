module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.MvPolynomialIsHomogeneousCondition6Mono
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.FinsetSumDerivationApply
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.AevalIdentity
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.OptionElimBounded

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GPointConditionCondition_3
open MvPolynomial Arithmetic.V.EffectiveForm

private theorem algOfSize_9 {τ K : Type} [CommRing K] (y : τ → K) (c : ℤ) (hc : c.natAbs ≤ 2) :
    AlgOfSize 2 y (c : K) := by
  refine ⟨X none - C c, fun h => ?_, (boundedDegreeMvPolynomial _).intermediateFieldGt (boundedDegreeMvPolynomial_4 c (by simpa using hc)), by simp⟩
  have := congrArg (eval fun _ => c + 1) h
  simp at this

private theorem aevalMemAdjoin {σ K : Type} [Field K] [CharZero K] (F : IntermediateField ℚ K) (w : σ → K)
    (hw : ∀ i, w i ∈ F) (P : MvPolynomial σ ℤ) : aeval w P ∈ F := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (hw i)

private theorem submoduleEqLinearMap {G : ℕ → ℕ} (hG : SizeCalculus.InrInlCarrier G) (hG' : ValuationCondition G) {κ τ Ω₁ : Type} [Fintype κ]
    [Fintype τ] [Field Ω₁] [CharZero Ω₁] (u : κ → Ω₁) {y : τ → Ω₁} (hy : AlgebraicIndependent ℚ y) {m : ℕ}
    (hcard : Fintype.card κ + Fintype.card τ ≤ m) (hsize : ∀ j, AlgOfSize m y (u j)) :
    ∃ T₀ : Finset κ, AlgebraicIndependent ℚ (fun t : T₀ => u t) ∧
      (∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => u t)) (u j)) ∧
      ∀ j, AlgOfSize (G m) (fun t : T₀ => u t) (u j) := by
  classical
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun T : Finset κ => AlgebraicIndepOn ℚ u (T : Set κ))
    Finset.card ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      rw [Finset.coe_empty]; exact algebraicIndependent_empty_type⟩⟩
  have hTi : AlgebraicIndepOn ℚ u (T : Set κ) := (Finset.mem_filter.1 hT).2
  have halg : ∀ j ∉ T, IsAlgebraic (Algebra.adjoin ℚ (Set.range fun t : T => u t)) (u j) := by
    intro j hj
    by_contra htrImpl
    have hinsImpl : AlgebraicIndepOn ℚ u (insert j (T : Set κ)) := hTi.insert (by rwa [Set.image_eq_range])
    have := hmax (insert j T) (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hinsImpl⟩)
    rw [Finset.card_insert_of_notMem hj] at this
    omega
  refine ⟨T, hTi, fun j => ?_, fun j => ?_⟩
  · by_cases hj : j ∈ T
    · exact isAlgebraic_algebraMap
        (⟨u j, IntermediateField.subset_adjoin ℚ _ ⟨⟨j, hj⟩, rfl⟩⟩ :
          IntermediateField.adjoin ℚ (Set.range fun t : T => u t))
    · exact (halg j hj).tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ _)
  · by_cases hj : j ∈ T
    · refine ⟨X none - X (some ⟨j, hj⟩), sub_ne_zero.2 fun h => by simpa using X_injective h, ?_, by simp⟩
      exact ((boundedDegreeMvPolynomial _).intermediateFieldGt (boundedDegreeMvPolynomial _)).mono (hG'.addBound_4 m |>.trans' (by omega))
    · refine hG { K := Ω₁, τ := τ, y := y, indep := hy } m (Option T) _
        ⟨show Fintype.card τ ≤ m by omega, ?_, fun o => ?_⟩ fun hind => ?_
      · have h2 : T ⊂ Finset.univ :=
          Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ T, fun h => hj (h ▸ Finset.mem_univ j)⟩
        have := Finset.card_lt_card h2
        rw [Finset.card_univ] at this
        simp only [Fintype.card_option, Fintype.card_coe]
        omega
      · rcases o with _ | t
        · exact hsize j
        · exact hsize t
      · exact (AlgebraicIndependent.option_iff.1 hind).2 (halg j hj)

private theorem isIntegralDistinct_2 (S : UltrafilterTendstoTendstoCharZero) {κ Ω₁ : Type} [DecidableEq κ] [Field Ω₁] [CharZero Ω₁] [Algebra S.E Ω₁] (u : κ → Ω₁)
    {T₀ : Finset κ} (hind : AlgebraicIndependent ℚ (fun t : T₀ => u t)) (t : T₀) :
    ∃ D : Derivation S.E Ω₁ Ω₁, (∀ t' : T₀, D (u t') = if t = t' then 1 else 0) ∧ ∀ x ∈ gen u, D x ∈ gen u := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have hF : ∀ j, u j ∈ gen u := fun j => IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  have hAlgebraicIndependentIdentity_2 : AlgebraicIndependent ℚ (fun t : T₀ => (⟨u t, hF t⟩ : gen u)) :=
    AlgebraicIndependent.of_comp (gen u).val hind
  obtain ⟨D₀, hFactorialIdentity⟩ := FiniteOfAlgebraicIndependentOreTheory.existsDerivation_2 (K := gen u) hAlgebraicIndependentIdentity_2
    fun t' => if t = t' then (1 : gen u) else 0
  obtain ⟨D, hD⟩ := FiniteOfAlgebraicIndependentOreTheory.algebraMapIdentity_16 (K := Ω₁) D₀
  have hE : ∀ e : S.E, D (algebraMap S.E Ω₁ e) = 0 := fun e =>
    FiniteOfAlgebraicIndependentOreTheory.valueEqZero_50 D (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
  obtain ⟨v, hvImpl⟩ := FiniteOfAlgebraicIndependentOreTheory.existsHeightOneSpectrumAsIdeal D hE
  refine ⟨v, fun t' => ?_, fun x hx => ?_⟩
  · rw [hvImpl]
    have h := hD ⟨u t', hF t'⟩
    rw [hFactorialIdentity] at h
    simp only [IntermediateField.algebraMap_apply] at h
    rw [h]
    split_ifs <;> simp
  · rw [hvImpl]
    have h := hD ⟨x, hx⟩
    simp only [IntermediateField.algebraMap_apply] at h
    rw [h]
    exact (D₀ _).2

private theorem sumIdentity_9 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι : Type} (s : Finset ι)
    (c : ι → A) (D : ι → Derivation R A A) (x : A) : (∑ t ∈ s, c t • D t) x = ∑ t ∈ s, c t * D t x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih, Derivation.smul_apply, smul_eq_mul]

private theorem rangeIdentity_23 (S : UltrafilterTendstoTendstoCharZero) {κ Ω₁ : Type} [DecidableEq κ] [Field Ω₁] [CharZero Ω₁] [Algebra S.E Ω₁] (u : κ → Ω₁)
    {T₀ : Finset κ} (halg : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => u t)) (u j))
    (Dt : T₀ → Derivation S.E Ω₁ Ω₁) (hDt : ∀ t t' : T₀, Dt t (u t') = if t = t' then 1 else 0)
    (D : Derivation S.E Ω₁ Ω₁) (j : κ) : D (u j) = ∑ t : T₀, D (u t) * Dt t (u j) := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have h := FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 ((D - ∑ t : T₀, D (u t) • Dt t).restrictScalars ℚ)
    (S := Set.range fun t : T₀ => u t) ?_ (halg j)
  · rw [Derivation.coe_restrictScalars, Derivation.sub_apply, sumIdentity_9, sub_eq_zero] at h
    exact h
  · rintro _ ⟨t', rfl⟩
    rw [Derivation.coe_restrictScalars, Derivation.sub_apply, sumIdentity_9, sub_eq_zero]
    simp [hDt]

private theorem aevalIdentity_641 (S : UltrafilterTendstoTendstoCharZero) {g : ℕ} {θ : S.k} (hc : ∀ a b l, Sized g θ (S.ω.c a b l))
    (hr : S.r + 1 ≤ g) (hLe_66 : S.ω.g ≤ g) {κ Ω₁ : Type} [Field Ω₁] [Algebra S.k Ω₁] (u : κ → Ω₁) (vecInProof : κ)
    (hAlgebraMapIdentity_62 : u vecInProof = algebraMap S.k Ω₁ θ) {p : ℕ} (finiteIndexInProof_61 : Fin p → Fin S.ω.g → κ) (o : Fin (S.r + 1))
    (sl : Fin (S.r + 1) → κ) (b : Fin p) :
    ∃ P : MvPolynomial (κ ⊕ κ) ℤ, Bounded (3 * g + 3) P ∧ ∀ d : κ → Ω₁,
      ∑ a, u (finiteIndexInProof_61 b a) * ∑ l, aeval (fun l => u (sl l)) (S.ω.c a o l) * d (sl l) = aeval (Sum.elim u d) P := by
  classical
  choose q hq hqe using hc
  let f : Option (Fin (S.r + 1)) → κ ⊕ κ := fun o' => o'.elim (Sum.inl vecInProof) fun l => Sum.inl (sl l)
  refine ⟨∑ a, X (Sum.inl (finiteIndexInProof_61 b a)) * ∑ l, rename f (q a o l) * X (Sum.inr (sl l)), ?_, fun d => ?_⟩
  · have h1 : ∀ a, Bounded (1 + (g + 1 + (S.r + 1)))
        (X (Sum.inl (finiteIndexInProof_61 b a)) * ∑ l, rename f (q a o l) * X (Sum.inr (sl l)) : MvPolynomial (κ ⊕ κ) ℤ) := by
      intro a
      have := Bounded.mprInProof Finset.univ (fun l => rename f (q a o l) * X (Sum.inr (sl l)))
        fun l _ => ((hq a o l).rename f).mul (boundedDegreeMvPolynomial _)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact (boundedDegreeMvPolynomial _).mul this
    have := Bounded.mprInProof Finset.univ _ fun a _ => h1 a
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact this.mono (by omega)
  · simp only [map_sum, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, aeval_rename]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    rw [← hqe a o l, GeneratedCotangent.aevalIdentity_48 θ (q a o l) (Sum.elim u d ∘ f) (by simp [f, hAlgebraMapIdentity_62])]
    rfl

theorem submoduleNeAeva {G : ℕ → ℕ} (hG : ValuationCondition G) (hT : BallEtaleSizedIteratesData G) (S : UltrafilterTendstoTendstoCharZero) {g : ℕ} {θ : S.k}
    (hS : S.GenCardCondition g θ) {Ω₁ : Type} [Field Ω₁] [CharZero Ω₁] [Algebra S.k Ω₁] [Algebra S.E Ω₁]
    [IsScalarTower S.k S.E Ω₁] {κ τ : Type} [Fintype κ] [Fintype τ] (u : κ → Ω₁) (y : τ → Ω₁)
    (hy : AlgebraicIndependent ℚ y) (m : ℕ) (hgm : g ≤ m) (hcard : Fintype.card κ + Fintype.card τ ≤ m)
    (hsize : ∀ j, AlgOfSize m y (u j)) (vecInProof : κ) (hAlgebraMapIdentity_62 : u vecInProof = algebraMap S.k Ω₁ θ) {n p : ℕ}
    (lam : Fin p → Fin S.ω.g → S.E) (finiteIndexInProof_61 : Fin p → Fin S.ω.g → κ)
    (vecInProof_2 : ∀ b a, u (finiteIndexInProof_61 b a) = algebraMap S.E Ω₁ (lam b a)) (o : Fin (S.r + 1))
    (Pt : Fin n → S.G.Point Ω₁) (evalEqUniv : Fin n → Fin (S.r + 1) → κ)
    (hEvalGtElim : ∀ i, (Pt i).SrcCompatAevalIffTgtData fun l => u (evalEqUniv i l)) (ho : ∀ i, S.ω.AevalCondition o fun l => u (evalEqUniv i l)) :
    ∃ (q : ℕ) (e : Fin q → Fin n × Fin p → Ω₁) (finiteIndexInProof_25 : Fin q → Fin n × Fin p),
      (∀ t, e t ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin n × Fin p) =>
        ∑ a, lam ib.2 a • S.homogeneousRestrictScalars D (Pt ib.1) a)) ∧
      (∀ t t', e t (finiteIndexInProof_25 t') = if t = t' then 1 else 0) ∧
      (∀ v ∈ Submodule.span Ω₁ (Set.range fun (D : Derivation S.E Ω₁ Ω₁) (ib : Fin n × Fin p) =>
        ∑ a, lam ib.2 a • S.homogeneousRestrictScalars D (Pt ib.1) a), v = ∑ t, v (finiteIndexInProof_25 t) • e t) ∧
      ∀ t ib, ∃ A B : MvPolynomial κ ℤ, Bounded (G^[20] m) A ∧ Bounded (G^[20] m) B ∧ aeval u B ≠ 0 ∧
        aeval u B * e t ib = aeval u A := by
  classical
  obtain ⟨-, toSInProof, integralNormalizationInProof, -, quotInProof_4, -, -, ofSymmApply, -⟩ := hT.1
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨_, hD, -⟩ := hS
  obtain ⟨T₀, hind, halg, heightLeFinrank⟩ := submoduleEqLinearMap integralNormalizationInProof hG u hy hcard hsize
  choose Dt hDt vecInProof_3 using isIntegralDistinct_2 S u hind
  have hT₀ : Fintype.card T₀ ≤ m := by
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ T₀).trans (by omega)
  let B : FieldCharZeroCharZeroQuotData := { K := Ω₁, τ := T₀, y := fun t : T₀ => u t, indep := hind }
  set vec : Derivation S.E Ω₁ Ω₁ → Fin n × Fin p → Ω₁ :=
    fun D ib => ∑ a, lam ib.2 a • S.homogeneousRestrictScalars D (Pt ib.1) a
  have hNormLeX : ∀ D ib, vec D ib = ∑ a, u (finiteIndexInProof_61 ib.2 a) *
      ∑ l, aeval (fun l => u (evalEqUniv ib.1 l)) (S.ω.c a o l) * D (u (evalEqUniv ib.1 l)) := by
    intro D ib
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [GCondition_5.CastLEProdNonnegTheory.valueIdentity_15 S (hEvalGtElim ib.1) (ho ib.1) D a, Algebra.smul_def, vecInProof_2]
    rfl
  have hCombIdentity : ∀ D, vec D = ∑ t : T₀, D (u t) • vec (Dt t) := by
    intro D
    funext ib
    rw [Finset.sum_apply, hNormLeX]
    simp only [Pi.smul_apply, smul_eq_mul, hNormLeX]
    calc ∑ a, u (finiteIndexInProof_61 ib.2 a) * ∑ l, aeval (fun l => u (evalEqUniv ib.1 l)) (S.ω.c a o l) * D (u (evalEqUniv ib.1 l))
        = ∑ a, u (finiteIndexInProof_61 ib.2 a) * ∑ l, aeval (fun l => u (evalEqUniv ib.1 l)) (S.ω.c a o l) *
            ∑ t : T₀, D (u t) * Dt t (u (evalEqUniv ib.1 l)) := by
          refine Finset.sum_congr rfl fun a _ => congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
          rw [rangeIdentity_23 S u halg Dt hDt D]
      _ = _ := by
          simp only [Finset.mul_sum]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hspanImpl : Submodule.span Ω₁ (Set.range vec) = Submodule.span Ω₁ (Set.range fun t : T₀ => vec (Dt t)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono (Set.range_subset_iff.2 fun t => ⟨Dt t, rfl⟩))
    rintro _ ⟨D, rfl⟩
    rw [hCombIdentity D]
    exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  have hOneLeSz : ∀ j, AlgOfSize (G (G m)) B.y (u j) := fun j => (heightLeFinrank j).mono (hG.valuationStrictBound_2 _).le
  have hAlgOfSizeEqBy_43 : ∀ (t : T₀) j, AlgOfSize (G (G m)) B.y (Dt t (u j)) := by
    intro t j
    refine ofSymmApply B (G m) ((Dt t).restrictScalars ℚ) (u j) ⟨hT₀.trans (hG.bLePow 1 m), hT₀.trans (hG.bLePow 1 m),
      fun s => ?_⟩ (heightLeFinrank j)
    have h2 : 2 ≤ G m := (hG.addBound_4 m).trans' (by omega)
    change AlgOfSize (G m) B.y (Dt t (u s))
    rw [hDt]
    split_ifs
    · exact (by simpa using algOfSize_9 B.y 1 (by norm_num) : AlgOfSize 2 B.y (1 : Ω₁)).mono h2
    · exact (by simpa using algOfSize_9 B.y 0 (by norm_num) : AlgOfSize 2 B.y (0 : Ω₁)).mono h2
  have hW : ∀ (t : T₀) ib, vec (Dt t) ib ∈ gen u ∧ AlgOfSize (G^[3] m) B.y (vec (Dt t) ib) := by
    intro t ib
    obtain ⟨P, hP, hPe⟩ := aevalIdentity_641 S hD.2.2.2.2.2.2.2 hD.2.2.2.1 hD.2.2.2.2.2.1 u vecInProof hAlgebraMapIdentity_62 finiteIndexInProof_61 o
      (evalEqUniv ib.1) ib.2
    have hx : vec (Dt t) ib = aeval (Sum.elim u fun j => Dt t (u j)) P := (hNormLeX (Dt t) ib).trans (hPe fun j => Dt t (u j))
    have hmem : ∀ j, u j ∈ gen u := fun j => IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
    refine ⟨hx ▸ aevalMemAdjoin _ _ (fun i => ?_) P, ?_⟩
    · rcases i with j | j
      · exact hmem j
      · exact vecInProof_3 t _ (hmem j)
    · have hPb : Bounded (G (G m)) P := hP.mono (by
        have h1 := hG.2 m
        have h2 : (m + 2) ^ 2 ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        have h3 : G m ≤ G (G m) := (hG.valuationStrictBound_2 _).le
        nlinarith)
      rw [hx, Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
      refine (toSInProof B (G (G m)) (κ ⊕ κ)).1 (Sum.elim u fun j => Dt t (u j)) _ (fun i => ?_) ⟨P, 1, hPb, boundedDegreeMvPolynomial_2 _, by simp, by simp⟩
      rcases i with j | j
      · exact hOneLeSz j
      · exact hAlgOfSizeEqBy_43 t j
  let e' : Fin (Fintype.card (Fin n × Fin p)) ≃ Fin n × Fin p := (Fintype.equivFin _).symm
  let W : T₀ → Fin (Fintype.card (Fin n × Fin p)) → Ω₁ := fun t k => vec (Dt t) (e' k)
  obtain ⟨q, e, σ, he, hδ, hspImpl⟩ := FiniteOfAlgebraicIndependentOreTheory.coeffConditionMemSubmodule (Submodule.span Ω₁ (Set.range W))
  obtain ⟨-, uniformPoints⟩ := GCondition_5.algOfSizeIdentity hT.1 hG hind (m := G^[3] m) (gen u) W
    (hT₀.trans (hG.bLePow 3 m)) (fun t k => hW t (e' k)) e σ he hδ hspImpl
  let MatrixPderivGtNotAndCases : (Fin (Fintype.card (Fin n × Fin p)) → Ω₁) →ₗ[Ω₁] (Fin n × Fin p → Ω₁) := LinearMap.funLeft Ω₁ Ω₁ e'.symm
  let AddSubgroupEncardCondition : (Fin n × Fin p → Ω₁) →ₗ[Ω₁] (Fin (Fintype.card (Fin n × Fin p)) → Ω₁) := LinearMap.funLeft Ω₁ Ω₁ e'
  have hSubmoduleIdentity_102 : (Submodule.span Ω₁ (Set.range W)).map MatrixPderivGtNotAndCases = Submodule.span Ω₁ (Set.range vec) := by
    rw [hspanImpl, Submodule.map_span, ← Set.range_comp]
    congr 2
    funext t ib
    simp [MatrixPderivGtNotAndCases, W, LinearMap.funLeft_apply]
  have hSubmoduleIdentity_149 : (Submodule.span Ω₁ (Set.range vec)).map AddSubgroupEncardCondition = Submodule.span Ω₁ (Set.range W) := by
    rw [hspanImpl, Submodule.map_span, ← Set.range_comp]
    rfl
  refine ⟨q, fun s => MatrixPderivGtNotAndCases (e s), fun s => e' (σ s), fun s => ?_, fun s s' => ?_, fun v hvImpl => ?_, fun s ib => ?_⟩
  · rw [← hSubmoduleIdentity_102]
    exact Submodule.mem_map_of_mem (he s)
  · simpa [MatrixPderivGtNotAndCases, LinearMap.funLeft_apply] using hδ s s'
  · have hv' : AddSubgroupEncardCondition v ∈ Submodule.span Ω₁ (Set.range W) := hSubmoduleIdentity_149 ▸ Submodule.mem_map_of_mem hvImpl
    funext ib
    have := congrFun (hspImpl _ hv') (e'.symm ib)
    simpa [AddSubgroupEncardCondition, MatrixPderivGtNotAndCases, LinearMap.funLeft_apply, Finset.sum_apply] using this
  · obtain ⟨hmem, hs⟩ := uniformPoints s (e'.symm ib)
    rw [← Function.iterate_add_apply] at hs
    obtain ⟨A, B', hA, hB, hB0, hAB⟩ := quotInProof_4 B (G^[3 + 3] m) κ u _
      ⟨hT₀.trans (hG.bLePow _ m), (Nat.le_of_add_right_le hcard).trans (hG.bLePow _ m),
        fun j => (heightLeFinrank j).mono (hG.powLeSize (i := 1) (by norm_num) le_rfl)⟩ hs hmem
    have hb : G (G^[3 + 3] m) ≤ G^[20] m := by
      rw [← Function.iterate_succ_apply' G]
      exact hG.powLeSize (by norm_num) le_rfl
    exact ⟨A, B', hA.mono hb, hB.mono hb, hB0, hAB⟩

end Corollaries.LogCotangent.GPointConditionCondition_3
