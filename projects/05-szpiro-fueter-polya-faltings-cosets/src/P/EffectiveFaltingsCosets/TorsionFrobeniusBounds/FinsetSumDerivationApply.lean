module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.AlgOfSizeMembership
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.ValueMemAlgOfSize
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.AlgOfSizeIdentity
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.Restrict
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.InlInr
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.SubmoduleDerivation
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.AlgebraicIndependentIff
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.OptionElimBounded

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic.V.EffectiveForm

namespace GCondition_5

section Linear
variable {E : Type} [Field E] {g m : ℕ}

def hpresInProof (e : Fin m → Fin g → E) (σ : Fin m → Fin g) (i a : Fin g) : E :=
  (if a = i then 1 else 0) - ∑ s, e s i * if a = σ s then 1 else 0

theorem sumIffSubmodule_3 (e : Fin m → Fin g → E) (σ : Fin m → Fin g)
    (hδ : ∀ s s', e s (σ s') = if s = s' then 1 else 0) (M : Type) [Field M] [Algebra E M] (v : Fin g → M) :
    (∀ i, ∑ a, hpresInProof e σ i a • v a = 0) ↔
      v ∈ Submodule.span M (Set.range fun j a => algebraMap E M (e j a)) := by
  classical
  have hlam : ∀ i, ∑ a, hpresInProof e σ i a • v a = v i - ∑ s, e s i • v (σ s) := by
    intro i
    simp only [hpresInProof, sub_smul, Finset.sum_sub_distrib, Finset.sum_smul, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [hlam, sub_eq_zero]
  constructor
  · intro h
    have hvImpl : v = ∑ s, v (σ s) • fun a => algebraMap E M (e s a) := by
      funext a
      rw [h a]
      simp [Finset.sum_apply, Algebra.smul_def, mul_comm]
    rw [hvImpl]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  · intro hvImpl
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun M).1 hvImpl
    have hc : ∀ s', (∑ s, c s • fun a => algebraMap E M (e s a)) (σ s') = c s' := by
      intro s'
      simp [Finset.sum_apply, hδ]
    intro a
    simp only [hc]
    simp [Finset.sum_apply, Algebra.smul_def, mul_comm]

end Linear

theorem finset_sum_derivation_apply {R A M ι : Type} [CommSemiring R] [CommSemiring A] [Algebra R A] [AddCommMonoid M]
    [Module A M] [Module R M] (t : Finset ι) (f : ι → Derivation R A M) (x : A) :
    (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons i t hi ih => rw [Finset.sum_cons, Finset.sum_cons, Derivation.add_apply, ih]

theorem xMemIntermediateField_2 (S : UltrafilterTendstoTendstoCharZero) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] (θ : S.k) (ξ : Fin (S.r + 1) → Ω) {x : Ω}
    (hx : x ∈ gen fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) :
    x ∈ IntermediateField.adjoin S.E (Set.range ξ) := by
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hle : gen (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) ≤
      (IntermediateField.adjoin S.E (Set.range ξ)).restrictScalars ℚ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    rcases j with _ | l
    · change algebraMap S.k Ω θ ∈ IntermediateField.adjoin S.E (Set.range ξ)
      rw [IsScalarTower.algebraMap_apply S.k S.E Ω]
      exact IntermediateField.algebraMap_mem _ _
    · change ξ l ∈ IntermediateField.adjoin S.E (Set.range ξ)
      exact IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
  exact hle hx

theorem yEqRange_2 {E K : Type} [Field E] [Field K] [Algebra E K] {g m q : ℕ} (f : Fin m → Fin g → E)
    (e' : Fin q → Fin g → E) (σ' : Fin q → Fin g) (hf : ∀ j, f j = ∑ s, f j (σ' s) • e' s) {v : Fin g → K}
    (hvImpl : v ∈ Submodule.span K (Set.range fun j a => algebraMap E K (f j a))) :
    v = ∑ s, v (σ' s) • fun a => algebraMap E K (e' s a) := by
  induction hvImpl using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    funext a
    have ha := congrArg (algebraMap E K) (congrFun (hf j) a)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] at ha ⊢
    exact ha
  | zero => simp
  | add x y _ _ hx hy =>
    calc x + y = (∑ s, x (σ' s) • fun a => algebraMap E K (e' s a)) +
          ∑ s, y (σ' s) • fun a => algebraMap E K (e' s a) := congrArg₂ (· + ·) hx hy
      _ = _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  | smul c x _ hx =>
    calc c • x = c • ∑ s, x (σ' s) • fun a => algebraMap E K (e' s a) := congrArg _ hx
      _ = _ := by simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

theorem dEqSum {F K : Type} [Field F] [Field K] [CharZero F] [Algebra F K] {σ : Type} [Fintype σ] [DecidableEq σ]
    {y : σ → K} (hy : IsTranscendenceBasis F y) (b : σ → Derivation F K K)
    (hb : ∀ i j, b i (y j) = if i = j then 1 else 0) (D : Derivation F K K) : D = ∑ i, D (y i) • b i := by
  classical
  ext f
  have h := FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 (D - ∑ i, D (y i) • b i) (S := Set.range y) (by
    rintro _ ⟨j, rfl⟩
    simp [Finset.sum_apply, hb]) (hy.isAlgebraic_field.isAlgebraic f)
  rw [Derivation.sub_apply, sub_eq_zero] at h
  exact h

theorem algOfSize_30 {K : Type} [Field K] [CharZero K] {τ : Type} (y : τ → K) {n : ℕ} (hn : 3 ≤ n)
    {c : K} (hc : c * c = c) : AlgOfSize n y c := by
  refine ⟨X none * X none - X none, fun h => ?_, ?_, by simp [hc]⟩
  · have := congrArg (eval fun _ => (2 : ℤ)) h
    simp at this
  · exact (((boundedDegreeMvPolynomial _).mul (boundedDegreeMvPolynomial _)).intermediateFieldGt ((boundedDegreeMvPolynomial _).mono (by norm_num))).mono (by omega)

variable (S : UltrafilterTendstoTendstoCharZero) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
  {P : S.G.Point Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}

theorem evalIdentityHomogeneousEq (hP : P.SrcCompatAevalIffTgtData ξ) (ho : S.ω.AevalCondition o ξ) (D : Derivation S.E Ω Ω) :
    S.homogeneousRestrictScalars D P = CorollariesLogCotangentCondition_3.derivationInProof_13 (E := S.E) S.ω o ξ D := by
  funext a
  rw [UltrafilterTendstoTendstoCharZero.homogeneousRestrictScalars, LogForms.GroupLaw.evalIdentity_11 S.G S.homogeneous a _ hP ho]
  rfl

theorem hspanLinearMap_2 (hP : P.SrcCompatAevalIffTgtData ξ) (ho : S.ω.AevalCondition o ξ) {q : ℕ} (e : Fin q → Fin S.ω.g → Ω)
    (σ : Fin q → Fin S.ω.g) (he : ∀ s, e s ∈ LinearMap.range (CorollariesLogCotangentCondition_3.derivationInProof_13 (E := S.E) S.ω o ξ))
    (hδ : ∀ s s', e s (σ s') = if s = s' then 1 else 0)
    (hspanImpl : ∀ v ∈ LinearMap.range (CorollariesLogCotangentCondition_3.derivationInProof_13 (E := S.E) S.ω o ξ), v = ∑ s, v (σ s) • e s)
    (D : Derivation S.E Ω Ω) :
    DerivationIntegralIdentityCondition (fun D : Derivation S.E Ω Ω => S.homogeneousRestrictScalars D P) D ↔ ∀ s a, D (e s a) = 0 := by
  have hw : (fun D : Derivation S.E Ω Ω => S.homogeneousRestrictScalars D P) = ⇑(CorollariesLogCotangentCondition_3.derivationInProof_13 (E := S.E) S.ω o ξ) :=
    funext fun D => evalIdentityHomogeneousEq S hP ho D
  rw [hw]
  constructor
  · intro hD s a
    refine CorollariesLogCotangentCondition_3.valueEqZero_343 he hδ hspanImpl D (fun x hx => ?_) s a
    obtain ⟨U, rfl⟩ := hx
    obtain ⟨s', hs'⟩ := hD U
    exact ⟨s', hs'.symm⟩
  · intro hD U
    obtain ⟨s', hs'⟩ := CorollariesLogCotangentCondition_3.vMembership_13 he hspanImpl D hD (LinearMap.mem_range_self _ U)
    exact ⟨s', hs'.symm⟩

theorem derivationGt_3 (hP : P.SrcCompatAevalIffTgtData ξ) (ho : S.ω.AevalCondition o ξ) (D : Derivation S.E Ω Ω)
    (v : Fin S.ω.g → S.E) (hvImpl : S.homogeneousRestrictScalars D P = fun a => algebraMap S.E Ω (v a)) :
    DerivationIntegralIdentityCondition (fun D : Derivation S.E Ω Ω => S.homogeneousRestrictScalars D P) D := by
  have hw : (fun D : Derivation S.E Ω Ω => S.homogeneousRestrictScalars D P) = ⇑(CorollariesLogCotangentCondition_3.derivationInProof_13 (E := S.E) S.ω o ξ) :=
    funext fun D => evalIdentityHomogeneousEq S hP ho D
  rw [hw, CorollariesLogCotangentCondition_3.derivationIff_2 S.closed ho]
  intro t
  refine ⟨0, funext fun a => ?_⟩
  rw [← evalIdentityHomogeneousEq S hP ho, hvImpl, map_zero]
  simp

theorem intermediateFieldMembership_21 (D : Derivation S.E Ω Ω)
    (h : ∀ l, D (ξ l) ∈ IntermediateField.adjoin S.E (Set.range ξ)) {x : Ω}
    (hx : x ∈ IntermediateField.adjoin S.E (Set.range ξ)) : D x ∈ IntermediateField.adjoin S.E (Set.range ξ) := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact h l
  | algebraMap x => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x hx' hx =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

end GCondition_5

open GCondition_5 in
theorem valuationConditionLift : GCondition_5 := by
  classical
  intro hCK G G' hJImpl arithmeticSubmoduleMatrix_88 S g θ hS Ω _ _ _ _ _ _ P o ξ T hP hT
  obtain ⟨_, dataLam, -⟩ := id hS
  have hr : S.r + 1 ≤ g := dataLam.2.2.2.1
  have hLe_66 : S.ω.g ≤ g := dataLam.2.2.2.2.2.1
  have hL : SizeCalculus.ModelCondition G := arithmeticSubmoduleMatrix_88.1
  have hG : ValuationCondition G := hJImpl.1
  have liftInProof_39 : Lift G G' := hJImpl.lift
  have hfin : ∀ {x : ℕ} (k : ℕ), x = G^[k] g → k ≤ 99 → x ≤ G' g := fun k hx hk => liftInProof_39.le hx.le hk
  have hupImpl : ∀ {x : ℕ} (k : ℕ), 1 ≤ k → x ≤ g + 1 → x ≤ G^[k] g := fun k hk hx =>
    hx.trans ((hG.addLeMax 1 g).trans (hG.powLeSize hk le_rfl))
  have hgk : ∀ k : ℕ, g ≤ G^[k] g := fun k => hG.bLePow k g
  obtain ⟨hch, hOneNeZeroIdentity, -, heightLeFinrank⟩ := hP
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have hLogLePow_16 : IsTranscendenceBasis ℚ (fun t : T => ξ t) := isTranscendenceBasisInProof_9 hT
  have hy₁ : AlgebraicIndependent ℚ (fun t : T => ξ t) := hLogLePow_16.1
  have hTcard : Fintype.card T ≤ S.r + 1 := by
    rw [Fintype.card_coe]
    simpa using T.card_le_univ
  let W : Option (Fin (S.r + 1)) → Ω := fun j => j.elim (algebraMap S.k Ω θ) ξ
  let K0 : IntermediateField ℚ Ω := gen W
  have hAlgebraMapEqIntermediateField_3 : algebraMap S.k Ω θ ∈ K0 := IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have hIntermediateFieldIdentity_15 : ∀ l, ξ l ∈ K0 := fun l => IntermediateField.subset_adjoin _ _ ⟨some l, rfl⟩
  have hg3 : 3 ≤ G g := by have := hG.addBound_4 g; omega
  obtain ⟨b, hb⟩ := FiniteOfAlgebraicIndependentOreTheory.matrixIdentity_42 (K := Ω) hT
  have hd : ∀ t l, b t (ξ l) ∈ K0 ∧ AlgOfSize (G (G g)) (fun t : T => ξ t) (b t (ξ l)) := by
    intro t l
    refine algOfSizeMembership_2 hL hy₁ (g := G g) (hupImpl 1 le_rfl (by omega)) K0 (fun s => hIntermediateFieldIdentity_15 s)
      ((b t).restrictScalars ℚ) (fun s => ?_) (hIntermediateFieldIdentity_15 l) ((heightLeFinrank l).mono (hG.valuationStrictBound_2 g).le)
    show b t (ξ s) ∈ K0 ∧ AlgOfSize (G g) (fun t : T => ξ t) (b t (ξ s))
    rw [hb t s]
    split_ifs
    · exact ⟨one_mem _, algOfSize_30 _ hg3 (mul_one 1)⟩
    · exact ⟨zero_mem _, algOfSize_30 _ hg3 (mul_zero 0)⟩
  let morGt := CorollariesLogCotangentCondition_3.derivationInProof_13 (E := S.E) S.ω o ξ
  have hElimGtIdentity : ∀ D, S.homogeneousRestrictScalars D P = morGt D := evalIdentityHomogeneousEq S hOneNeZeroIdentity hch
  have hV₁ : ∀ (t : T) a, S.homogeneousRestrictScalars (b t) P a ∈ K0 ∧
      AlgOfSize (G^[2] (G (G g))) (fun t : T => ξ t) (S.homogeneousRestrictScalars (b t) P a) := by
    intro t a
    have h := valueMemAlgOfSize hL hG S hS hy₁ (m := G (G g)) (hgk 2) K0 hAlgebraMapEqIntermediateField_3 o ξ
      (fun l => ⟨hIntermediateFieldIdentity_15 l, (heightLeFinrank l).mono (hgk 2)⟩) (b t) (hd t) a
    rw [hElimGtIdentity]
    exact h
  have hDEqSum_2 : ∀ D : Derivation S.E Ω Ω, D = ∑ t : T, D (ξ t) • b t := fun D => dEqSum hT (fun t => b t) hb D
  have hrange : LinearMap.range morGt = Submodule.span Ω (Set.range fun (t : T) a => S.homogeneousRestrictScalars (b t) P a) := by
    apply le_antisymm
    · rintro _ ⟨D, rfl⟩
      rw [hDEqSum_2 D, map_sum]
      refine Submodule.sum_mem _ fun t _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, by funext a; simp only [hElimGtIdentity]⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact ⟨b t, by funext a; simp only [hElimGtIdentity]⟩
  obtain ⟨q, e, σ, he, hδ, hspImpl⟩ := FiniteOfAlgebraicIndependentOreTheory.coeffConditionMemSubmodule (LinearMap.range morGt)
  obtain ⟨hc, hY⟩ := algOfSizeIdentity hL hG hy₁ (m := G^[2] (G (G g))) K0
    (fun (t : T) a => S.homogeneousRestrictScalars (b t) P a) (hupImpl 4 (by norm_num) (by omega)) hV₁ e σ
    (fun s => by rw [← hrange]; exact he s) hδ (fun v hvImpl => hspImpl v (by rw [hrange]; exact hvImpl))
  obtain ⟨A, T', hHTIdentity, hcard, hB, halg⟩ :=
    cardIdentity_66 (fun p : Fin q × Fin S.ω.g => e p.1 p.2) ξ T hLogLePow_16
  let a := A.card
  let equivFinInProof_6 : Fin a → Ω := fun i => e (A.equivFin.symm i).1.1 (A.equivFin.symm i).1.2
  have hgen : gen equivFinInProof_6 = gen (fun j : A => e j.1.1 j.1.2) := by
    show IntermediateField.adjoin ℚ (Set.range equivFinInProof_6) = IntermediateField.adjoin ℚ (Set.range fun j : A => e j.1.1 j.1.2)
    congr 1
    exact A.equivFin.symm.surjective.range_comp (fun j : A => e j.1.1 j.1.2)
  have algebraMapSubscheme : ∀ s a', IsAlgebraic (gen equivFinInProof_6) (e s a') := fun s a' => hgen ▸ halg (s, a')
  have hkill : ∀ D : Derivation S.E Ω Ω, (∀ i, D (equivFinInProof_6 i) = 0) → ∀ s a', D (e s a') = 0 := by
    intro D hD s a'
    exact FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 (D.restrictScalars ℚ) (S := Set.range equivFinInProof_6)
      (by rintro _ ⟨i, rfl⟩; exact hD i) (algebraMapSubscheme s a')
  have hstat : ∀ D : Derivation S.E Ω Ω,
      DerivationIntegralIdentityCondition (fun D : Derivation S.E Ω Ω => S.homogeneousRestrictScalars D P) D ↔ ∀ i, D (equivFinInProof_6 i) = 0 := by
    intro D
    rw [hspanLinearMap_2 S hOneNeZeroIdentity hch e σ he hδ hspImpl D]
    exact ⟨fun h i => h _ _, hkill D⟩
  have hAlgebraMapEqBy_18 : ∀ x : S.E, algebraMap S.E Ω x ∈ (algebraicClosure (gen equivFinInProof_6) Ω).toSubfield := by
    intro x
    show algebraMap S.E Ω x ∈ algebraicClosure (gen equivFinInProof_6) Ω
    rw [mem_algebraicClosure_iff]
    exact IsAlgebraic.tower_top (gen equivFinInProof_6) (IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ S.E Ω) (Algebra.IsAlgebraic.isAlgebraic x))
  let C : IntermediateField S.E Ω := (algebraicClosure (gen equivFinInProof_6) Ω).toSubfield.toIntermediateField hAlgebraMapEqBy_18
  have hmemC : ∀ x, x ∈ C ↔ IsAlgebraic (gen equivFinInProof_6) x := fun x => mem_algebraicClosure_iff
  let u : Fin a → C := fun i => ⟨equivFinInProof_6 i, (hmemC _).2 (isAlgebraic_algebraMap
    (⟨equivFinInProof_6 i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : gen equivFinInProof_6))⟩
  have hB' : IsTranscendenceBasis ℚ (Sum.elim equivFinInProof_6 fun t : T' => ξ t) := by
    have := hB.comp_equiv (Equiv.sumCongr A.equivFin.symm (Equiv.refl T'))
    convert this using 1
    funext x
    cases x <;> rfl
  let y₂ : Fin a ⊕ T' → Ω := Sum.elim equivFinInProof_6 fun t : T' => ξ t
  have hy₂ : AlgebraicIndependent ℚ y₂ := hB'.1
  have hCardIdentity_95 : a + Fintype.card T' = Fintype.card T := by simpa [Fintype.card_coe] using hcard
  have hCardEqCardSum_3 : Fintype.card (Fin a ⊕ T') ≤ S.r + 1 := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have hAlgOfSizeEqBy_12 : ∀ l, AlgOfSize (G (G^[7] g)) y₂ (ξ l) := by
    intro l
    refine (hL.2.2.1 : SizeCalculus.InrInlCarrier G) { K := Ω, τ := T, y := fun t : T => ξ t, indep := hy₁ } (G^[7] g)
      (Option (Fin a ⊕ T')) (fun o => o.elim (ξ l) y₂) ⟨hupImpl 7 (by norm_num) (show Fintype.card T ≤ g + 1 by omega), ?_, ?_⟩ ?_
    · rw [Fintype.card_option]
      exact hupImpl 7 (by norm_num) (by omega)
    · rintro (_ | i | t)
      · exact (heightLeFinrank l).mono (hgk 7)
      · exact (hY _ _).2
      · exact (heightLeFinrank t).mono (hgk 7)
    · intro h
      haveI := hB'.isAlgebraic
      exact ((hy₂.option_iff_transcendental (ξ l)).1 h) (Algebra.IsAlgebraic.isAlgebraic (ξ l))
  obtain ⟨β, hβ⟩ := FiniteOfAlgebraicIndependentOreTheory.matrixIdentity_42 (E := ℚ) (K := Ω) hB'
  have hNotMemEraseIdentity : ∀ j (c : S.E), β j (algebraMap S.E Ω c) = 0 := fun j c =>
    FiniteOfAlgebraicIndependentOreTheory.valueEqZero_50 (β j)
      (IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ S.E Ω) (Algebra.IsAlgebraic.isAlgebraic c))
  choose b₂ hb₂ using fun j => FiniteOfAlgebraicIndependentOreTheory.existsHeightOneSpectrumAsIdeal (E := ℚ) (C := S.E) (K := Ω) (β j) (hNotMemEraseIdentity j)
  have hDEqInr : ∀ D : Derivation S.E Ω Ω, (∀ i, D (equivFinInProof_6 i) = 0) → D = ∑ t : T', D (ξ t) • b₂ (Sum.inr t) := by
    intro D hD
    have h := dEqSum hB' (fun j => β j) hβ (D.restrictScalars ℚ)
    ext x
    have hx : D x = ∑ j, D (y₂ j) * β j x := by
      have := congrArg (fun D' : Derivation ℚ Ω Ω => D' x) h
      simpa only [finset_sum_derivation_apply, Derivation.smul_apply, smul_eq_mul, Derivation.coe_restrictScalars]
        using this
    rw [Fintype.sum_sum_type] at hx
    simp only [y₂, Sum.elim_inl, Sum.elim_inr, hD, zero_mul, Finset.sum_const_zero, zero_add] at hx
    rw [finset_sum_derivation_apply]
    simp only [Derivation.smul_apply, smul_eq_mul, hb₂]
    exact hx
  have hHpres_3 : ∀ j j', b₂ j (y₂ j') = if j = j' then 1 else 0 := fun j j' => (hb₂ j _).trans (hβ j j')
  have hByIdentity_534 : ∀ j, y₂ j ∈ K0 := by
    rintro (i | t)
    · exact (hY _ _).1
    · exact hIntermediateFieldIdentity_15 _
  let n₂ := G (G^[7] g)
  have hHpres : g ≤ n₂ := hgk 8
  have hLeRflIdentity_62 : 3 ≤ n₂ := hg3.trans (hG.powLeSize (i := 1) (j := 8) (by norm_num) le_rfl)
  have hd₂ : ∀ (t : T') l, b₂ (Sum.inr t) (ξ l) ∈ K0 ∧ AlgOfSize (G n₂) y₂ (b₂ (Sum.inr t) (ξ l)) := by
    intro t l
    rw [hb₂]
    refine algOfSizeMembership_2 hL hy₂ (g := n₂) (hCardEqCardSum_3.trans (by omega)) K0 hByIdentity_534 (β (Sum.inr t))
      (fun j => ?_) (hIntermediateFieldIdentity_15 l) (hAlgOfSizeEqBy_12 l)
    rw [hβ]
    split_ifs
    · exact ⟨one_mem _, algOfSize_30 _ hLeRflIdentity_62 (mul_one 1)⟩
    · exact ⟨zero_mem _, algOfSize_30 _ hLeRflIdentity_62 (mul_zero 0)⟩
  have hPowBound_136 : Fintype.card T' ≤ g := by
    simp only [Fintype.card_sum, Fintype.card_fin] at hCardEqCardSum_3
    omega
  have hV₂ : ∀ (t : T') a, S.homogeneousRestrictScalars (b₂ (Sum.inr t)) P a ∈ K0 ∧
      AlgOfSize (G^[2] (G n₂)) y₂ (S.homogeneousRestrictScalars (b₂ (Sum.inr t)) P a) := by
    intro t a
    have h := valueMemAlgOfSize hL hG S hS hy₂ (m := G n₂) (hHpres.trans (hG.valuationStrictBound_2 _).le) K0 hAlgebraMapEqIntermediateField_3 o ξ
      (fun l => ⟨hIntermediateFieldIdentity_15 l, (hAlgOfSizeEqBy_12 l).mono (hG.valuationStrictBound_2 _).le⟩) (b₂ (Sum.inr t)) (hd₂ t) a
    rw [hElimGtIdentity]
    exact h
  let K' := IntermediateField.adjoin S.E (Set.range ξ)
  have hHpres_2 : ∀ x ∈ K0, x ∈ K' := fun x hx => xMemIntermediateField_2 S θ ξ hx
  have hpres : ∀ D : Derivation S.E Ω Ω, (∀ l, D (ξ l) ∈ K0) → ∀ x ∈ K', D x ∈ K' :=
    fun D h x hx => intermediateFieldMembership_21 S D (fun l => hHpres_2 _ (h l)) hx
  obtain ⟨memSupportIffCoeffSum, f, hfv, hfspan⟩ := submoduleMembership_91 hCK S hch hOneNeZeroIdentity e σ (fun s => by
      obtain ⟨c, hcKImpl, hce⟩ := hc s
      refine ⟨∑ t, c t • b t, hpres _ (fun l => ?_), ?_⟩
      · rw [finset_sum_derivation_apply]
        simp only [Derivation.smul_apply, smul_eq_mul]
        exact sum_mem fun t _ => mul_mem (hcKImpl t) (hd t l).1
      · rw [hElimGtIdentity, map_sum, hce]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [map_smul]
        congr 1
        funext a'
        simp only [hElimGtIdentity])
    (fun D => by rw [hElimGtIdentity]; exact hspImpl _ (LinearMap.mem_range_self _ _))
  have hInrIdentity_52 : ∀ (t : T') i, b₂ (Sum.inr t) (equivFinInProof_6 i) = 0 := by
    intro t i
    have := hHpres_3 (Sum.inr t) (Sum.inl i)
    simpa [y₂] using this
  have hInrMembership_3 : ∀ t : T', S.homogeneousRestrictScalars (b₂ (Sum.inr t)) P ∈
      Submodule.span Ω (Set.range fun j a => algebraMap S.E Ω (f j a)) :=
    fun t => hfspan _ (hpres _ fun l => (hd₂ t l).1) (hkill _ (hInrIdentity_52 t))
  let MatrixMvPolynomialCondition : Submodule S.E (Fin S.ω.g → S.E) :=
    { carrier := {v | ∃ D : Derivation S.E Ω Ω, S.homogeneousRestrictScalars D P = fun a => algebraMap S.E Ω (v a)}
      add_mem' := by
        rintro v w ⟨D, hD⟩ ⟨D', hD'⟩
        refine ⟨D + D', ?_⟩
        rw [hElimGtIdentity, map_add, ← hElimGtIdentity, ← hElimGtIdentity, hD, hD']
        funext a
        simp
      zero_mem' := ⟨0, by rw [hElimGtIdentity, map_zero]; funext a; simp⟩
      smul_mem' := by
        rintro c v ⟨D, hD⟩
        refine ⟨algebraMap S.E Ω c • D, ?_⟩
        rw [hElimGtIdentity, map_smul, ← hElimGtIdentity, hD]
        funext a
        simp [Algebra.smul_def] }
  obtain ⟨q', e', σ', hHsp, hLe_2, hspImpl_2⟩ := FiniteOfAlgebraicIndependentOreTheory.coeffConditionMemSubmodule MatrixMvPolynomialCondition
  have hconst : ∀ (D : Derivation S.E Ω Ω) (v : Fin S.ω.g → S.E),
      S.homogeneousRestrictScalars D P = (fun a => algebraMap S.E Ω (v a)) → ∀ i, D (equivFinInProof_6 i) = 0 :=
    fun D v hvImpl => (hstat D).1 (derivationGt_3 S hOneNeZeroIdentity hch D v hvImpl)
  have hAlgebraMapMembership_3 : ∀ s, (fun a => algebraMap S.E Ω (e' s a)) ∈
      Submodule.span Ω (Set.range fun (t : T') a => S.homogeneousRestrictScalars (b₂ (Sum.inr t)) P a) := by
    intro s
    obtain ⟨D, hD⟩ := hHsp s
    rw [← hD, hDEqInr D (hconst D _ hD), hElimGtIdentity, map_sum]
    refine Submodule.sum_mem _ fun t _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, by funext a; simp only [hElimGtIdentity]⟩)
  have hAlgebraMapIdentity_49 : ∀ s s', (fun a => algebraMap S.E Ω (e' s a)) (σ' s') = if s = s' then 1 else 0 := by
    intro s s'
    simp only [hLe_2]
    split_ifs <;> simp
  have hkeyImpl : ∀ v ∈ Submodule.span Ω (Set.range fun j a => algebraMap S.E Ω (f j a)),
      v = ∑ s, v (σ' s) • fun a => algebraMap S.E Ω (e' s a) :=
    fun v hvImpl => yEqRange_2 f e' σ' (fun j => hspImpl_2 (f j) (hfv j)) hvImpl
  have hSubmoduleSpan_2 : ∀ v ∈ Submodule.span Ω (Set.range fun (t : T') a => S.homogeneousRestrictScalars (b₂ (Sum.inr t)) P a),
      v = ∑ s, v (σ' s) • fun a => algebraMap S.E Ω (e' s a) := fun v hvImpl =>
    hkeyImpl v (Submodule.span_le.2 (by rintro _ ⟨t, rfl⟩; exact hInrMembership_3 t) hvImpl)
  obtain ⟨-, hEImpl⟩ := algOfSizeIdentity hL hG hy₂ (m := G^[2] (G n₂)) K0
    (fun (t : T') a => S.homogeneousRestrictScalars (b₂ (Sum.inr t)) P a) (hPowBound_136.trans (hgk 11)) hV₂
    (fun s a => algebraMap S.E Ω (e' s a)) σ' hAlgebraMapMembership_3 hAlgebraMapIdentity_49 hSubmoduleSpan_2
  have hInjectiveIdentity_4 : Function.Injective σ' := by
    intro s s' h
    by_contra hNeInProof
    have := hLe_2 s s'
    rw [← h, hLe_2 s s, if_pos rfl, if_neg hNeInProof] at this
    exact one_ne_zero this
  have hq' : q' ≤ S.ω.g := by simpa using Fintype.card_le_of_injective σ' hInjectiveIdentity_4
  let m₃ := G^[3] (G^[2] (G n₂))
  have hAddIdentity_230 : g + 14 ≤ m₃ := hG.addLeMax 14 g
  let mvPolynomialInProof_1057 : Fin S.ω.g → Fin S.ω.g → MvPolynomial (Fin q' × Fin S.ω.g) ℤ := fun i c =>
    MvPolynomial.C (if c = i then 1 else 0) - ∑ s, if c = σ' s then X (s, i) else 0
  have hBoundedDegreeEqBy_4 : ∀ i c, Bounded m₃ (mvPolynomialInProof_1057 i c) := by
    intro i c
    have h1 := Bounded.mprInProof Finset.univ
      (fun s => if c = σ' s then (X (s, i) : MvPolynomial (Fin q' × Fin S.ω.g) ℤ) else 0) (g := 1)
      (fun s _ => by split_ifs; exacts [boundedDegreeMvPolynomial _, boundedDegreeMvPolynomial_3 1])
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h0 : Bounded (1 + q') (MvPolynomial.C (if c = i then (1 : ℤ) else 0) : MvPolynomial (Fin q' × Fin S.ω.g) ℤ) :=
      boundedDegreeMvPolynomial_4 _ (by split_ifs <;> simp [Nat.one_le_two_pow])
    exact (h0.intermediateFieldGt h1).mono (by omega)
  have hAlgebraMapIdentity_270 : ∀ i c, algebraMap S.E Ω (hpresInProof e' σ' i c) =
      aeval (fun p : Fin q' × Fin S.ω.g => algebraMap S.E Ω (e' p.1 p.2)) (mvPolynomialInProof_1057 i c) := by
    intro i c
    simp [mvPolynomialInProof_1057, hpresInProof, apply_ite, mul_ite]
  have hAlgebraMapEqBy_43 : ∀ i c, algebraMap S.E Ω (hpresInProof e' σ' i c) ∈ K0 := by
    intro i c
    rw [hAlgebraMapIdentity_270]
    exact aevalMemA_2 K0 (fun p : Fin q' × Fin S.ω.g => algebraMap S.E Ω (e' p.1 p.2))
      (fun p => (hEImpl p.1 p.2).1) (mvPolynomialInProof_1057 i c)
  have hAlgOfSizeEqBy_30 : ∀ i c, AlgOfSize (G m₃) y₂ (algebraMap S.E Ω (hpresInProof e' σ' i c)) := by
    intro i c
    refine ((hL.2.1 : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) { K := Ω, τ := Fin a ⊕ T', y := y₂, indep := hy₂ } m₃
      (Fin q' × Fin S.ω.g)).1 (fun p => algebraMap S.E Ω (e' p.1 p.2)) (algebraMap S.E Ω (hpresInProof e' σ' i c))
      (fun p => (hEImpl p.1 p.2).2)
      ⟨mvPolynomialInProof_1057 i c, 1, hBoundedDegreeEqBy_4 i c, boundedDegreeMvPolynomial_2 _, by simp, by rw [map_one, one_mul, hAlgebraMapIdentity_270]⟩
  have hW : ∀ {τ : Type} [Fintype τ] (y : τ → Ω) (m : ℕ), g ≤ m → (∀ l, AlgOfSize m y (ξ l)) → ∀ j, AlgOfSize m y (W j) := by
    intro τ _ y m hm hξ j
    rcases j with _ | l
    · exact (UltrafilterTendstoTendstoCharZero.algOfSizeAlgebraMap S hS y).mono hm
    · exact hξ l
  have hCardEqCardImageLe_3 : Fintype.card (Option (Fin (S.r + 1))) ≤ g + 1 := by simp; omega
  have hquot : ∀ i, QuotOfSize (G (G^[7] g)) W (equivFinInProof_6 i) := fun i =>
    (hL.2.2.2.2.1 : SizeCalculus.Quot G) { K := Ω, τ := T, y := fun t : T => ξ t, indep := hy₁ } (G^[7] g)
      (Option (Fin (S.r + 1))) W (equivFinInProof_6 i)
      ⟨hupImpl 7 (by norm_num) (show Fintype.card T ≤ g + 1 by omega), hupImpl 7 (by norm_num) hCardEqCardImageLe_3,
        hW _ _ (hgk 7) fun l => (heightLeFinrank l).mono (hgk 7)⟩ (hY _ _).2 (hY _ _).1
  have hCardEqBy_43 : Fintype.card (Fin a ⊕ T') ≤ G m₃ := by
    have : Fintype.card (Fin a ⊕ T') ≤ g := by omega
    exact this.trans (hgk 15)
  have hexc : ∀ i c, Exceptional (G (G m₃)) (fun _ : Unit => hpresInProof e' σ' i c) := by
    intro i c
    obtain ⟨H, hH, boundedDegree_138, cardFinset⟩ := (hL.2.2.1 : SizeCalculus.InrInlCarrier G)
      { K := Ω, τ := Fin a ⊕ T', y := y₂, indep := hy₂ } (G m₃) Unit
      (fun _ => algebraMap S.E Ω (hpresInProof e' σ' i c))
      ⟨hCardEqBy_43, by simp; exact (hgk 15).trans' (by omega), fun _ => hAlgOfSizeEqBy_30 i c⟩
      (fun h => (algebraicIndependent_unique_type_iff.1 h)
        (IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ S.E Ω)
          (Algebra.IsAlgebraic.isAlgebraic (hpresInProof e' σ' i c))))
    refine ⟨H, hH, boundedDegree_138, (algebraMap S.E Ω).injective ?_⟩
    rw [map_zero, ← cardFinset, ← MvPolynomial.aeval_algebraMap_apply]
    rfl
  have hQuotOfSizeIdentity_2 : ∀ i c, QuotOfSize (G (G m₃)) W (algebraMap S.E Ω (hpresInProof e' σ' i c)) := fun i c =>
    (hL.2.2.2.2.1 : SizeCalculus.Quot G) { K := Ω, τ := Fin a ⊕ T', y := y₂, indep := hy₂ } (G m₃)
      (Option (Fin (S.r + 1))) W _
      ⟨hCardEqBy_43, hCardEqCardImageLe_3.trans (((by omega : g + 1 ≤ g + 14).trans hAddIdentity_230).trans (hG.valuationStrictBound_2 _).le), hW _ _ (hgk 15)
        fun l => (hAlgOfSizeEqBy_12 l).mono (hG.powLeSize (i := 8) (j := 15) (by norm_num) le_rfl)⟩
      (hAlgOfSizeEqBy_30 i c) (hAlgebraMapEqBy_43 i c)
  have aclInProof : G (G^[7] g) ≤ G' g := hfin 8 rfl (by norm_num)
  have hLe_110 : G (G m₃) ≤ G' g := hfin 16 rfl (by norm_num)
  have hCardIdentity_11 : a + S.ω.g + S.r + 1 ≤ G' g := by
    have ha : a ≤ g := by omega
    have h1 : a + S.ω.g ≤ G^[1] g := hG.add_memInProof (i := 0) ha hLe_66
    have h2 : (a + S.ω.g) + (S.r + 1) ≤ G^[2] g := hG.add_memInProof (i := 1) h1 ((hr.trans (hgk 1)))
    have := hfin 2 rfl (by norm_num) |>.trans' h2
    omega
  refine ⟨C, ⟨UltrafilterTendstoTendstoCharZero.CharZeroPointLamGData.mk a u T' S.ω.g (hpresInProof e' σ') hch hOneNeZeroIdentity hCardIdentity_11 hB' ?_
    (fun l => (hAlgOfSizeEqBy_12 l).mono aclInProof) (fun i => (hquot i).mono aclInProof)
    (fun i b => ⟨(hexc i b).mono hLe_110, (hQuotOfSizeIdentity_2 i b).mono hLe_110⟩) hstat ?_ ?_⟩⟩
  · intro x
    constructor
    · rintro ⟨c, rfl⟩
      exact (hmemC _).1 c.2
    · intro hx
      exact ⟨⟨x, (hmemC x).2 hx⟩, rfl⟩
  · intro D
    constructor
    · intro hD i
      have h1 : S.homogeneousRestrictScalars D P ∈
          Submodule.span Ω (Set.range fun (t : T') a => S.homogeneousRestrictScalars (b₂ (Sum.inr t)) P a) := by
        rw [hDEqInr D hD, hElimGtIdentity, map_sum]
        refine Submodule.sum_mem _ fun t _ => ?_
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, by funext a; simp only [hElimGtIdentity]⟩)
      have h2 : S.homogeneousRestrictScalars D P ∈ Submodule.span Ω (Set.range fun j a => algebraMap S.E Ω (e' j a)) := by
        rw [hSubmoduleSpan_2 _ h1]
        exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
      exact (sumIffSubmodule_3 e' σ' hLe_2 Ω _).2 h2 i
    · intro h
      obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1
        ((sumIffSubmodule_3 e' σ' hLe_2 Ω (S.homogeneousRestrictScalars D P)).1 h)
      choose DsImpl hDs using fun s => (hHsp s : ∃ D : Derivation S.E Ω Ω, _)
      have h0 : morGt (D - ∑ s, c s • DsImpl s) = 0 := by
        have h1 : morGt D = ∑ s, c s • morGt (DsImpl s) := by
          rw [← hElimGtIdentity D, ← hc']
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← hElimGtIdentity (DsImpl s), hDs s]
        rw [map_sub, map_sum, h1]
        simp only [map_smul, sub_self]
      have h0Impl : S.homogeneousRestrictScalars (D - ∑ s, c s • DsImpl s) P = fun a => algebraMap S.E Ω ((0 : Fin S.ω.g → S.E) a) := by
        rw [hElimGtIdentity, h0]
        funext a
        simp
      intro i
      have hi := hconst _ _ h0Impl i
      rw [Derivation.sub_apply, finset_sum_derivation_apply] at hi
      simp only [Derivation.smul_apply, smul_eq_mul, fun s => hconst _ _ (hDs s) i, mul_zero,
        Finset.sum_const_zero, sub_zero] at hi
      exact hi
  · intro v
    have h1 := sumIffSubmodule_3 e' σ' hLe_2 S.E v
    simp only [smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply] at h1
    rw [h1]
    constructor
    · intro hvImpl
      exact (Submodule.span_le.2 (by rintro _ ⟨s, rfl⟩; exact hHsp s) : Submodule.span S.E (Set.range e') ≤ MatrixMvPolynomialCondition) hvImpl
    · intro hvImpl
      rw [hspImpl_2 v hvImpl]
      exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

end Corollaries.LogCotangent
