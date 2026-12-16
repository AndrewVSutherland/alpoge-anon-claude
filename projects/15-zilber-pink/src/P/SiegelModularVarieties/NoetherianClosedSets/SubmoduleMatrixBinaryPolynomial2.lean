import Mathlib
import P.SiegelModularVarieties.NoetherianClosedSets.BinaryPolynomial
set_option autoImplicit false

noncomputable section

namespace SiegelModularVarieties.F

open MvPolynomial

private theorem mvPolynomialIdentity_5 {κ : Type} [Fintype κ] {P : MvPolynomial κ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) : eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i, d i = k := by
    rw [← hP (mem_support_iff.mp hd), Finsupp.weight_apply, Finsupp.sum_fintype] <;> simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    hdegImpl]
  ring

private theorem invNeZeroSmulSmul {κ : Type} {x y : κ → ℂ} (h : IdealIndRenameBindData x y) : IdealIndRenameBindData y x := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨s⁻¹, inv_ne_zero hs, by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]⟩

private theorem mulNeZeroSmulSmul {κ : Type} {x y z : κ → ℂ} (h : IdealIndRenameBindData x y) (h' : IdealIndRenameBindData y z) : IdealIndRenameBindData x z := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := h'
  exact ⟨t * s, mul_ne_zero ht hs, by rw [smul_smul]⟩

private theorem iffEval {A κ : Type} [Fintype κ] {θ : A → κ → ℂ} {K : Set ℂ}
    {f : A → ℂ} (hf : f ∈ mvPolynomialIsHomogeneous_3 θ K) {a b : A} (h : IdealIndRenameBindData (θ a) (θ b)) : f a = 0 ↔ f b = 0 := by
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨s, hs, hab⟩ := h
  show eval (θ a) P = 0 ↔ eval (θ b) P = 0
  rw [hab, mvPolynomialIdentity_5 hP]
  simp [hs]

private theorem iffAndCongrIffOfTrue {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ}
    {K : Set ℂ} {V : Set A} (hV : ClosedImpl X (mvPolynomialIsHomogeneous_3 θ K) V) {a b : A} (ha : a ∈ X) (hb : b ∈ X)
    (h : IdealIndRenameBindData (θ a) (θ b)) : a ∈ V ↔ b ∈ V := by
  obtain ⟨T, hT, rfl⟩ := hV
  exact and_congr (iff_of_true ha hb) (forall₂_congr fun f hf => iffEval (hT hf) h)

private theorem evalIff_55 {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ}
    {σ : ℂ ≃+* ℂ} {p p' : A} (h : ClosedConditionDimCondition_2 X θ σ p p') {P : MvPolynomial κ ℂ} {k : ℕ}
    (hP : P.IsHomogeneous k) : eval (θ p') (map σ.toRingHom P) = 0 ↔ eval (θ p) P = 0 := by
  obtain ⟨-, -, s, hs, hθ⟩ := h
  have hσ : eval (fun i => σ (θ p i)) (map σ.toRingHom P) = σ (eval (θ p) P) :=
    (map_eval σ.toRingHom (θ p) P).symm
  rw [hθ, mvPolynomialIdentity_5 (hP.map _), hσ]
  simp [hs]

private theorem homogeneousEqP_2 (σ : ℂ ≃+* ℂ) {κ : Type} (P : MvPolynomial κ ℂ) :
    map σ.toRingHom (map σ.symm.toRingHom P) = P := by
  ext m
  simp [coeff_map]

private theorem mapNeZeroInvNeZero {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {σ : ℂ ≃+* ℂ}
    {a b : A} (h : ClosedConditionDimCondition_2 X θ σ.symm a b) : ClosedConditionDimCondition_2 X θ σ b a := by
  obtain ⟨ha, hb, s, hs, hθ⟩ := h
  have sizedInProof_31 : σ s ≠ 0 := (map_ne_zero σ).mpr hs
  refine ⟨hb, ha, (σ s)⁻¹, inv_ne_zero sizedInProof_31, ?_⟩
  funext i
  have hi := congrFun hθ i
  simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
  rw [hi, map_mul, RingEquiv.apply_symm_apply, inv_mul_cancel_left₀ sizedInProof_31]

private theorem iffToRingHomCoeffMap {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ}
    {σ : ℂ ≃+* ℂ} {K : Set ℂ} (hK : ∀ y ∈ K, σ y = y) {f : A → ℂ} (hf : f ∈ mvPolynomialIsHomogeneous_3 θ K)
    {p p' : A} (h : ClosedConditionDimCondition_2 X θ σ p p') : f p = 0 ↔ f p' = 0 := by
  obtain ⟨k, P, hP, hc, rfl⟩ := hf
  have hmapImpl : map σ.toRingHom P = P := by
    ext m
    simp [coeff_map, hK _ (hc m)]
  have key := evalIff_55 h hP
  rw [hmapImpl] at key
  exact key.symm

private theorem algebraicNumbersSubsetK (K : Subfield ℂ) (hK : IsAlgClosed K) :
    (AlgebraicNumbersImpl : Set ℂ) ⊆ K := by
  intro x hx
  have hxQ : IsIntegral ℚ x := mem_algebraicClosure_iff'.mp hx
  have hxK : IsIntegral K x := hxQ.tower_top
  obtain ⟨y, hy⟩ := minpoly.mem_range_of_degree_eq_one K x
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hxK))
  rw [← hy]
  exact y.2

private theorem algebraicNumbersCountable_4 : (AlgebraicNumbersImpl : Set ℂ).Countable :=
  (Algebraic.countable ℚ ℂ).mono fun _ hx => mem_algebraicClosure_iff.mp hx

private theorem wSubsetX_4 {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {W : Set A}
    (hW : ClosedImpl X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun _ h => h.1

private theorem submoduleSpanMono_7 {A κ : Type} {θ : A → κ → ℂ} {K K' : Set ℂ} (hKInclusion : K ⊆ K') {W : Set A}
    (hW : MvPolynomialIsHomogeneousCondition_9 θ K W) : MvPolynomialIsHomogeneousCondition_9 θ K' W := fun k P hP hPW =>
  Submodule.span_mono (fun Q hQ => show Q.IsHomogeneous k ∧ (∀ m, Q.coeff m ∈ K') ∧ ∀ τ ∈ W, eval (θ τ) Q = 0 from
    ⟨hQ.1, fun m => hKInclusion (hQ.2.1 m), hQ.2.2⟩) (hW k P hP hPW)

end SiegelModularVarieties.F

open MvPolynomial

theorem SiegelModularVarieties.F.submoduleMatrixBinaryPolynomial : SiegelModularVarieties.F.submoduleMatrix → SiegelModularVarieties.F.FlipClosedCondition → SiegelModularVarieties.F.ModelClosedConditionCondition → SiegelModularVarieties.F.subgroupInProof_7 → SiegelModularVarieties.F.BinaryPolynomialImpl → SiegelModularVarieties.F.subIff := by
  intro hN1 hTR hMulDistinct_2 subgroupInProof_124 hP2 A κ _ X θ 𝒯 subMembershipSubalgebra sp EncArrTopEncData ζ hM hS
  have dimBound_9 : ∀ W W', W ⊆ W' → dim X (isHomogeneousIdentity θ) W ≤ dim X (isHomogeneousIdentity θ) W' :=
    (hN1 A X (isHomogeneousIdentity θ) (hMulDistinct_2 A κ X θ 𝒯 hM).1).2.2.2.1
  have hByIdentity_363 : ∀ K : Set ℂ, (AlgebraicNumbersImpl : Set ℂ) ⊆ K → ∀ p ∈ X, detLog X θ K p ⊆ sp p := by
    intro K hK p hp τ hτ
    have hspImpl := (hS.least p hp).1
    obtain ⟨hsub, hdefImpl⟩ := hS.sub _ hspImpl.1
    obtain ⟨T, hT, hTeqImpl⟩ := ((subgroupInProof_124 A κ X θ).1 _ hsub.1).2.1 K (SiegelModularVarieties.F.submoduleSpanMono_7 hK hdefImpl)
    have hp' := hspImpl.2
    rw [hTeqImpl] at hp' ⊢
    exact ⟨hτ.1, fun f hf => hτ.2 f (hT hf) (hp'.2 f hf)⟩
  refine ⟨⟨fun S hS' => (hS.sub S hS').1, fun W hW => ?_⟩, fun K hK p hp => ?_, fun σ hσ => ?_⟩
  · obtain ⟨p, hpW, hWl⟩ := (hP2 A κ X θ 𝒯 hM).1 W AlgebraicNumbersImpl hW SiegelModularVarieties.F.algebraicNumbersCountable_4
    have hpX : p ∈ X := SiegelModularVarieties.F.wSubsetX_4 hW.1 hpW
    exact ⟨sp p, ⟨(hS.least p hpX).1.1, hWl.trans (hByIdentity_363 _ subset_rfl p hpX)⟩,
      fun S hS' => (hS.least p hpX).2 ⟨hS'.1, hS'.2 hpW⟩⟩
  · have hloc := hByIdentity_363 K (SiegelModularVarieties.F.algebraicNumbersSubsetK K hK) p hp
    refine ⟨hloc, fun W hpW hW => ?_⟩
    have hsub := hW.trans hloc
    have hinf : sInf {n | ∃ S, subMembershipSubalgebra S ∧ W ⊆ S ∧ dim X (isHomogeneousIdentity θ) S = n} = dim X (isHomogeneousIdentity θ) (sp p) := by
      refine le_antisymm (Nat.sInf_le ⟨sp p, (hS.least p hp).1.1, hsub, rfl⟩)
        (le_csInf ⟨_, sp p, (hS.least p hp).1.1, hsub, rfl⟩ ?_)
      rintro n ⟨S, hS', hBallMembership_2, rfl⟩
      exact dimBound_9 _ _ ((hS.least p hp).2 ⟨hS', hBallMembership_2 hpW⟩)
    simp only [defect, hinf]
  · have hσ' : σ.symm ζ = ζ := σ.symm_apply_eq.mpr hσ.symm
    have hByIdentity_660 : SubInfinitePlaceBasicTagCases X (isHomogeneousIdentity θ) (ClosedConditionDimCondition_2 X θ σ) := by
      refine ⟨fun τ τ' h => ⟨h.1, h.2.1⟩, fun τ hτ => ?_, fun τ' hτ' => ?_, ?_, ?_⟩
      · obtain ⟨τ', h, -⟩ := hS.overSpec σ hσ τ hτ
        exact ⟨τ', h⟩
      · obtain ⟨τ, h, -⟩ := hS.overSpec σ.symm hσ' τ' hτ'
        exact ⟨τ, SiegelModularVarieties.F.mapNeZeroInvNeZero h⟩
      · rintro f ⟨k, P, hP, -, rfl⟩
        exact ⟨fun τ => eval (θ τ) (map σ.toRingHom P), ⟨k, _, hP.map _, fun _ => Set.mem_univ _, rfl⟩,
          fun τ τ' h => (SiegelModularVarieties.F.evalIff_55 h hP).symm⟩
      · rintro f ⟨k, P, hP, -, rfl⟩
        refine ⟨fun τ => eval (θ τ) (map σ.symm.toRingHom P),
          ⟨k, _, hP.map _, fun _ => Set.mem_univ _, rfl⟩, fun τ τ' h => ?_⟩
        have key := SiegelModularVarieties.F.evalIff_55 h (hP.map σ.symm.toRingHom)
        rw [SiegelModularVarieties.F.homogeneousEqP_2] at key
        exact key.symm
    have hByIdentity_855 : ∀ a b, a ∈ X → b ∈ X → IdealIndRenameBindData (θ a) (θ b) → sp a ⊆ sp b := by
      intro a b ha hb h
      have hb' := (hS.least b hb).1
      have ha' : a ∈ sp b :=
        (SiegelModularVarieties.F.iffAndCongrIffOfTrue (hS.sub _ hb'.1).1.1 ha hb h).2 hb'.2
      exact (hS.least a ha).2 ⟨hb'.1, ha'⟩
    have hDimIdentity_15 : ∀ p p', ClosedConditionDimCondition_2 X θ σ p p' → dim X (isHomogeneousIdentity θ) (sp p') = dim X (isHomogeneousIdentity θ) (sp p) := by
      intro p p' h
      obtain ⟨p'', h'', hd⟩ := hS.overSpec σ hσ p h.1
      have hparImpl : IdealIndRenameBindData (θ p'') (θ p') := SiegelModularVarieties.F.mulNeZeroSmulSmul (SiegelModularVarieties.F.invNeZeroSmulSmul h''.2.2) h.2.2
      have heq : sp p'' = sp p' := (hByIdentity_855 _ _ h''.2.1 h.2.1 hparImpl).antisymm
        (hByIdentity_855 _ _ h.2.1 h''.2.1 (SiegelModularVarieties.F.invNeZeroSmulSmul hparImpl))
      rw [← heq, hd]
    refine ⟨hByIdentity_660, fun p p' h => ⟨hDimIdentity_15 p p' h, fun K hK => ?_⟩⟩
    have mem_iff : ∀ V, ClosedImpl X (mvPolynomialIsHomogeneous_3 θ K) V → ∀ a b, ClosedConditionDimCondition_2 X θ σ a b → (a ∈ V ↔ b ∈ V) := by
      rintro V ⟨T, hT, rfl⟩ a b hab
      exact and_congr (iff_of_true hab.1 hab.2.1)
        (forall₂_congr fun f hf => SiegelModularVarieties.F.iffToRingHomCoeffMap hK (hT hf) hab)
    refine ⟨Set.ext fun τ => and_congr_right fun _ => forall₂_congr fun f hf =>
      imp_congr_left (SiegelModularVarieties.F.iffToRingHomCoeffMap hK hf h).symm, fun V hV => ⟨mem_iff V hV p p' h, ?_⟩⟩
    rintro ⟨W, hW, hDim_3, hWV, hdim, hspImpl⟩
    have hLeast := (hTR A X (isHomogeneousIdentity θ) _ hByIdentity_660).1
    obtain ⟨-, hmem, -, hLeast_11, hLeast_5⟩ := (hTR A X (isHomogeneousIdentity θ) _ hLeast).2 W hW.1
    have hDimIdentity_4 : dim X (isHomogeneousIdentity θ) (evalDistinct (flip (ClosedConditionDimCondition_2 X θ σ)) W) = dim X (isHomogeneousIdentity θ) W := by
      simp only [dim, hLeast_5]
    refine ⟨evalDistinct (flip (ClosedConditionDimCondition_2 X θ σ)) W, hLeast_11 hW, (hmem p' p h).mp hDim_3, ?_, hDimIdentity_4.symm ▸ hdim, ?_⟩
    · rintro τ ⟨y, hy, hR⟩
      exact (mem_iff V hV τ y hR).mpr (hWV hy)
    · rintro τ ⟨y, hy, hR⟩
      rw [hDimIdentity_4, ← hDimIdentity_15 τ y hR, ← hDimIdentity_15 p p' h]
      exact hspImpl y hy
