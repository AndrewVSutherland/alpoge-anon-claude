import Mathlib
import P.EllipticTranscendence.NonstandardPointCounting.Slice

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.B.ComputableSizedCondition

noncomputable section

theorem toRingHomIdentity {V : Type} (J0Impl : Finset V) (j : V) (hj : j ∉ J0Impl) (G : MvPolynomial V ℂ)
    (hG : G ∈ MvPolynomial.supported ℂ (insert j (↑J0Impl : Set V))) (hG0Impl : G ≠ 0) :
    ∃ Q : Polynomial (MvPolynomial J0Impl ℂ), Q ≠ 0 ∧ Q.natDegree ≤ MvPolynomial.degreeOf j G ∧
      ∀ (B : Type) [CommRing B] (φ : MvPolynomial V ℂ →+* B),
        Polynomial.eval (φ (MvPolynomial.X j))
          (Q.map (φ.comp (MvPolynomial.rename (Subtype.val : J0Impl → V)).toRingHom)) = φ G := by
  classical
  let W := {v : V // v ≠ j}
  let e : Option W ≃ V := Equiv.optionSubtypeNe j
  let E : MvPolynomial V ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial W ℂ) :=
    (MvPolynomial.renameEquiv ℂ e.symm).trans (MvPolynomial.optionEquivLeft ℂ W)
  have hDenEqOne : E (MvPolynomial.X j) = Polynomial.X := by
    have h1 : e.symm j = none := e.symm_apply_eq.2 rfl
    simp only [E, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, h1,
      MvPolynomial.optionEquivLeft_X_none]
  let incl : J0Impl → W := fun i => ⟨i.1, fun h => hj (h ▸ i.2)⟩
  have hInjectiveEqBy_40 : Function.Injective incl := by
    intro a b h
    exact Subtype.ext (by simpa [incl] using congrArg Subtype.val h)
  have hEi : ∀ i : J0Impl, E (MvPolynomial.X i.1) = Polynomial.C (MvPolynomial.X (incl i)) := by
    intro i
    have hNeInProof : i.1 ≠ j := fun h => hj (h ▸ i.2)
    simp [E, e, Equiv.optionSubtypeNe_symm_of_ne hNeInProof, MvPolynomial.optionEquivLeft_X_some, incl]
  let ρ : MvPolynomial J0Impl ℂ →ₐ[ℂ] MvPolynomial W ℂ := MvPolynomial.rename incl
  let Φ : Polynomial (MvPolynomial J0Impl ℂ) →ₐ[ℂ] Polynomial (MvPolynomial W ℂ) :=
    Polynomial.mapAlgHom ρ
  have hmem : E G ∈ Φ.range := by
    have hle : MvPolynomial.supported ℂ (insert j (↑J0Impl : Set V)) ≤
        Φ.range.comap E.toAlgHom := by
      rw [MvPolynomial.supported_eq_adjoin_X, Algebra.adjoin_le_iff]
      rintro _ ⟨v, hvImpl, rfl⟩
      rcases hvImpl with rfl | hvImpl
      · exact ⟨Polynomial.X, by simp [Φ, hDenEqOne]⟩
      · refine ⟨Polynomial.C (MvPolynomial.X ⟨v, hvImpl⟩), ?_⟩
        have := hEi ⟨v, hvImpl⟩
        simp [Φ, ρ, this]
    exact hle hG
  obtain ⟨Q, hQ⟩ := hmem
  have hQmap : Q.map ρ.toRingHom = E G := by
    rw [← hQ]; simp [Φ]
  have hInjectiveEqMvPolynomial_2 : Function.Injective ρ.toRingHom := MvPolynomial.rename_injective incl hInjectiveEqBy_40
  refine ⟨Q, ?_, ?_, ?_⟩
  · rintro rfl
    apply hG0Impl
    have : E G = 0 := by rw [← hQmap]; simp
    simpa using this
  · rw [← Polynomial.natDegree_map_eq_of_injective hInjectiveEqMvPolynomial_2, hQmap]
    simp only [E, AlgEquiv.trans_apply, MvPolynomial.natDegree_optionEquivLeft]
    have h1 : (none : Option W) = e.symm j := (Equiv.optionSubtypeNe_symm_self j).symm
    rw [MvPolynomial.renameEquiv_apply, h1, MvPolynomial.degreeOf_rename_of_injective e.symm.injective]
  · intro B _ φ
    let ψ : Polynomial (MvPolynomial W ℂ) →+* B := φ.comp E.symm.toRingEquiv.toRingHom
    have hψ : ψ = Polynomial.eval₂RingHom (ψ.comp Polynomial.C) (φ (MvPolynomial.X j)) := by
      apply Polynomial.ringHom_ext
      · intro a; simp
      · simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
        simp [ψ, ← hDenEqOne]
    have hcomp : (ψ.comp Polynomial.C).comp ρ.toRingHom =
        φ.comp (MvPolynomial.rename (Subtype.val : J0Impl → V)).toRingHom := by
      have : (E.symm.toAlgHom.comp ((Polynomial.CAlgHom (R := ℂ)).comp ρ)) =
          MvPolynomial.rename (Subtype.val : J0Impl → V) := by
        apply MvPolynomial.algHom_ext
        intro i
        simp only [AlgHom.comp_apply, MvPolynomial.rename_X]
        change E.symm _ = _
        rw [AlgEquiv.symm_apply_eq, hEi i]
        simp [ρ]
      have hC : ∀ p : ℂ, E.symm (Polynomial.C (MvPolynomial.C p)) = MvPolynomial.C p := by
        intro p
        rw [AlgEquiv.symm_apply_eq]
        simp [E, MvPolynomial.optionEquivLeft_C]
      ext p
      · simp only [RingHom.comp_apply]
        simp [ψ, ρ, hC]
      · simp only [RingHom.comp_apply]
        rw [← this]; simp [ψ]
    have key : φ G = ψ (Q.map ρ.toRingHom) := by
      rw [hQmap]; simp [ψ]
    rw [key, hψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, hcomp, Polynomial.eval_map]

abbrev FractionRingMvPolynomialCarrier {V : Type} (J0Impl : Finset V) : Type := FractionRing (MvPolynomial J0Impl ℂ)

abbrev KInProof {V : Type} (J0Impl : Finset V) : Type := AlgebraicClosure (FractionRingMvPolynomialCarrier J0Impl)

theorem injectiveAlgebraMap_23 {V : Type} (J0Impl : Finset V) :
    Function.Injective (algebraMap (MvPolynomial J0Impl ℂ) (KInProof J0Impl)) := by
  rw [IsScalarTower.algebraMap_eq (MvPolynomial J0Impl ℂ) (FractionRingMvPolynomialCarrier J0Impl) (KInProof J0Impl)]
  exact (algebraMap (FractionRingMvPolynomialCarrier J0Impl) (KInProof J0Impl)).injective.comp (IsFractionRing.injective _ _)


theorem existsInjective_5 (R S M : Type) [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    [Algebra R S] [Field M] [IsAlgClosed M] [Algebra R M]
    (hS : Function.Injective (algebraMap R S)) (hM : Function.Injective (algebraMap R M))
    (halg : Algebra.IsAlgebraic R S) :
    ∃ ψ : S →ₐ[R] M, Function.Injective ψ := by
  haveI : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.2 hS
  haveI : Module.IsTorsionFree R M := Module.isTorsionFree_iff_algebraMap_injective.2 hM
  let isAlgClosedLift_4 : S →ₐ[R] M := IsAlgClosed.lift
  refine ⟨isAlgClosedLift_4, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  by_contra hNeInProof
  have hc := Ideal.comap_ne_bot_of_algebraic_mem (I := RingHom.ker isAlgClosedLift_4) hNeInProof
    (RingHom.mem_ker.2 hx) (halg.isAlgebraic x)
  apply hc
  rw [eq_bot_iff]
  intro y hy
  rw [Ideal.mem_comap, RingHom.mem_ker] at hy
  have e1 : algebraMap R M y = 0 := by
    rw [← isAlgClosedLift_4.commutes]; exact hy
  rw [Ideal.mem_bot]
  exact hM (by rw [e1, map_zero])

theorem isAlgebraicInProof_82 {V : Type} (R S : Type) [CommRing R] [IsDomain R] [CommRing S]
    [Algebra R S] (g : MvPolynomial V ℂ →+* S) (hg : Function.Surjective g)
    (hC : ∀ c : ℂ, ∃ r : R, algebraMap R S r = g (MvPolynomial.C c))
    (hX : ∀ v, IsAlgebraic R (g (MvPolynomial.X v))) : Algebra.IsAlgebraic R S := by
  constructor
  intro a
  obtain ⟨f, rfl⟩ := hg a
  have hf : g f ∈ Subalgebra.algebraicClosure R S := by
    induction f using MvPolynomial.induction_on with
    | C c =>
      obtain ⟨r, hr⟩ := hC c
      rw [← hr]; exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p v hp =>
      rw [map_mul]
      exact mul_mem hp ((Subalgebra.mem_algebraicClosure _ _).2 (hX v))
  exact (Subalgebra.mem_algebraicClosure _ _).1 hf

theorem toRingHomEqAlgebraMap {V : Type} (J0Impl : Finset V) (δ : ℕ) (G : V → MvPolynomial V ℂ)
    (hG : ∀ j, j ∉ J0Impl → G j ≠ 0 ∧ G j ∈ MvPolynomial.supported ℂ (insert j (↑J0Impl : Set V)) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ)
    (𝔭 : Ideal (MvPolynomial V ℂ)) (hWeightedHomogeneousComponent : 𝔭 ∈ idealMvPolynomial_23 J0Impl G) :
    ∃ ψ : MvPolynomial V ℂ →+* KInProof J0Impl, RingHom.ker ψ = 𝔭 ∧
      ψ.comp (MvPolynomial.rename (Subtype.val : J0Impl → V)).toRingHom =
        algebraMap (MvPolynomial J0Impl ℂ) (KInProof J0Impl) := by
  classical
  obtain ⟨hprime, hMvPolynomialIdentity_27, rangeInProof_117⟩ := hWeightedHomogeneousComponent
  haveI := hprime
  letI : Algebra (MvPolynomial J0Impl ℂ) (MvPolynomial V ℂ ⧸ 𝔭) :=
    ((Ideal.Quotient.mk 𝔭).comp (MvPolynomial.rename (Subtype.val : J0Impl → V)).toRingHom).toAlgebra
  have hmapImpl : ∀ p, algebraMap (MvPolynomial J0Impl ℂ) (MvPolynomial V ℂ ⧸ 𝔭) p =
      Ideal.Quotient.mk 𝔭 (MvPolynomial.rename (Subtype.val : J0Impl → V) p) := fun p => rfl
  have inj : Function.Injective (algebraMap (MvPolynomial J0Impl ℂ) (MvPolynomial V ℂ ⧸ 𝔭)) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    rw [hmapImpl, Ideal.Quotient.eq_zero_iff_mem] at hp
    have hs : MvPolynomial.rename (Subtype.val : J0Impl → V) p ∈
        MvPolynomial.supported ℂ (↑J0Impl : Set V) := by
      rw [MvPolynomial.supported_eq_range_rename]; exact ⟨p, rfl⟩
    have h0 := rangeInProof_117 _ hs hp
    exact MvPolynomial.rename_injective _ Subtype.val_injective (by rw [map_zero]; exact h0)
  have hX : ∀ v, IsAlgebraic (MvPolynomial J0Impl ℂ)
      (Ideal.Quotient.mk 𝔭 (MvPolynomial.X v : MvPolynomial V ℂ)) := by
    intro v
    by_cases hvImpl : v ∈ J0Impl
    · have e1 : Ideal.Quotient.mk 𝔭 (MvPolynomial.X v) =
          algebraMap (MvPolynomial J0Impl ℂ) (MvPolynomial V ℂ ⧸ 𝔭) (MvPolynomial.X ⟨v, hvImpl⟩) := by
        rw [hmapImpl]
        exact (congrArg (Ideal.Quotient.mk 𝔭) (MvPolynomial.rename_X Subtype.val ⟨v, hvImpl⟩)).symm
      rw [e1]; exact isAlgebraic_algebraMap _
    · obtain ⟨h0, hs, -⟩ := hG v hvImpl
      obtain ⟨Q, hAevalGtElim, -, logHeightLeFinrank⟩ := toRingHomIdentity J0Impl v hvImpl (G v) hs h0
      refine ⟨Q, hAevalGtElim, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      have e2 := logHeightLeFinrank (MvPolynomial V ℂ ⧸ 𝔭) (Ideal.Quotient.mk 𝔭)
      have e3Impl : algebraMap (MvPolynomial J0Impl ℂ) (MvPolynomial V ℂ ⧸ 𝔭) =
          (Ideal.Quotient.mk 𝔭).comp (MvPolynomial.rename (Subtype.val : J0Impl → V)).toRingHom := rfl
      rw [e3Impl, e2, Ideal.Quotient.eq_zero_iff_mem]
      exact hMvPolynomialIdentity_27 v hvImpl
  have halg : Algebra.IsAlgebraic (MvPolynomial J0Impl ℂ) (MvPolynomial V ℂ ⧸ 𝔭) := by
    refine isAlgebraicInProof_82 _ _ (Ideal.Quotient.mk 𝔭) Ideal.Quotient.mk_surjective ?_ hX
    intro c
    refine ⟨MvPolynomial.C c, ?_⟩
    rw [hmapImpl]
    exact congrArg (Ideal.Quotient.mk 𝔭) (MvPolynomial.rename_C Subtype.val c)
  obtain ⟨isAlgClosedLift_4, hExistsInjectiveMvPolynomial⟩ := existsInjective_5 (MvPolynomial J0Impl ℂ) (MvPolynomial V ℂ ⧸ 𝔭) (KInProof J0Impl)
    inj (injectiveAlgebraMap_23 J0Impl) halg
  refine ⟨isAlgClosedLift_4.toRingHom.comp (Ideal.Quotient.mk 𝔭), ?_, ?_⟩
  · ext f
    rw [RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      map_eq_zero_iff isAlgClosedLift_4 hExistsInjectiveMvPolynomial, Ideal.Quotient.eq_zero_iff_mem]
  · refine RingHom.ext fun p => ?_
    show isAlgClosedLift_4 (algebraMap (MvPolynomial J0Impl ℂ) (MvPolynomial V ℂ ⧸ 𝔭) p) = _
    exact isAlgClosedLift_4.commutes p

theorem mvPolynomialAlgebraMap_2 : UnlikelyIntersections.B.MvPolynomialSupportedCondition_2 := by
  intro V _ J0Impl δ G hG
  classical
  let P0 := MvPolynomial J0Impl ℂ
  let L := KInProof J0Impl
  let ι := algebraMap P0 L
  let θ : P0 →+* MvPolynomial V ℂ := (MvPolynomial.rename (Subtype.val : J0Impl → V)).toRingHom
  let N := {j : V // j ∉ J0Impl}
  have hQ : ∀ j : N, ∃ Q : Polynomial P0, Q ≠ 0 ∧ Q.natDegree ≤ δ ∧
      ∀ (B : Type) [CommRing B] (φ : MvPolynomial V ℂ →+* B),
        Polynomial.eval (φ (MvPolynomial.X j.1)) (Q.map (φ.comp θ)) = φ (G j.1) := by
    intro j
    obtain ⟨h0, hs, hd⟩ := hG j.1 j.2
    obtain ⟨Q, hAevalGtElim, hNatDegreeLeN_2, logHeightLeFinrank⟩ := toRingHomIdentity J0Impl j.1 j.2 (G j.1) hs h0
    exact ⟨Q, hAevalGtElim, hNatDegreeLeN_2.trans hd, logHeightLeFinrank⟩
  choose Q hAevalGtElim hNatDegreeLeN_2 hDiagonalFMembership using hQ
  have hψ : ∀ 𝔭 (_ : 𝔭 ∈ idealMvPolynomial_23 J0Impl G), ∃ ψ : MvPolynomial V ℂ →+* L, RingHom.ker ψ = 𝔭 ∧
      ψ.comp θ = ι := fun 𝔭 h => toRingHomEqAlgebraMap J0Impl δ G hG 𝔭 h
  have key : ∀ 𝔭 (h : 𝔭 ∈ idealMvPolynomial_23 J0Impl G) p, Classical.choose (hψ 𝔭 h) (θ p) = ι p := by
    intro 𝔭 h p
    rw [← RingHom.comp_apply, (Classical.choose_spec (hψ 𝔭 h)).2]
  let R : N → Finset L := fun j => ((Q j).map ι).roots.toFinset
  let T : Finset (N → L) := Fintype.piFinset R
  let F : Ideal (MvPolynomial V ℂ) → (N → L) := fun 𝔭 =>
    if h : 𝔭 ∈ idealMvPolynomial_23 J0Impl G then fun j => (Classical.choose (hψ 𝔭 h)) (MvPolynomial.X j.1)
    else 0
  have hF : ∀ 𝔭 ∈ idealMvPolynomial_23 J0Impl G, F 𝔭 ∈ (↑T : Set (N → L)) := by
    intro 𝔭 h
    have hkerImpl := (Classical.choose_spec (hψ 𝔭 h)).1
    have hcomp := (Classical.choose_spec (hψ 𝔭 h)).2
    simp only [F, dif_pos h]
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro j
    have hNeInProof : (Q j).map ι ≠ 0 := (Polynomial.map_ne_zero_iff (injectiveAlgebraMap_23 J0Impl)).2 (hAevalGtElim j)
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hNeInProof, Polynomial.IsRoot.def]
    have e1 := hDiagonalFMembership j L (Classical.choose (hψ 𝔭 h))
    rw [hcomp] at e1
    rw [e1, ← RingHom.mem_ker, hkerImpl]
    exact h.2.1 j.1 j.2
  have hinj : Set.InjOn F (idealMvPolynomial_23 J0Impl G) := by
    intro 𝔭 h 𝔮 h' heq
    simp only [F, dif_pos h, dif_pos h'] at heq
    have hEqImpl : Classical.choose (hψ 𝔭 h) = Classical.choose (hψ 𝔮 h') := by
      apply MvPolynomial.ringHom_ext
      · intro r
        have e1 : (MvPolynomial.C r : MvPolynomial V ℂ) = θ (MvPolynomial.C r) :=
          (MvPolynomial.rename_C Subtype.val r).symm
        rw [e1, key 𝔭 h, key 𝔮 h']
      · intro v
        by_cases hvImpl : v ∈ J0Impl
        · have e1 : (MvPolynomial.X v : MvPolynomial V ℂ) = θ (MvPolynomial.X ⟨v, hvImpl⟩) :=
            (MvPolynomial.rename_X Subtype.val ⟨v, hvImpl⟩).symm
          rw [e1, key 𝔭 h, key 𝔮 h']
        · exact congrFun heq ⟨v, hvImpl⟩
    rw [← (Classical.choose_spec (hψ 𝔭 h)).1, ← (Classical.choose_spec (hψ 𝔮 h')).1, hEqImpl]
  have hfin : (idealMvPolynomial_23 J0Impl G).Finite :=
    Set.Finite.of_finite_image
      ((T.finite_toSet).subset (by rintro _ ⟨𝔭, h, rfl⟩; exact hF 𝔭 h)) hinj
  have hR : ∀ j ∈ (Finset.univ : Finset N), (R j).card ≤ δ := fun j _ =>
    (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans (hNatDegreeLeN_2 j)))
  refine ⟨hfin, ?_⟩
  calc (idealMvPolynomial_23 J0Impl G).ncard ≤ (↑T : Set (N → L)).ncard :=
        Set.ncard_le_ncard_of_injOn F hF hinj T.finite_toSet
    _ = T.card := Set.ncard_coe_finset T
    _ = ∏ j, (R j).card := Fintype.card_piFinset R
    _ ≤ δ ^ (Finset.univ : Finset N).card := Finset.prod_le_pow_card _ _ _ hR
    _ = δ ^ (Fintype.card V - J0Impl.card) := by
        congr 1
        rw [Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_coe]

end

end UnlikelyIntersections.B.ComputableSizedCondition
