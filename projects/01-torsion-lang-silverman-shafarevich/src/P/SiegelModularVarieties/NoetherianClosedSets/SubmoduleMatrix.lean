import Mathlib
import P.SiegelModularVarieties.NoetherianClosedSets.BinaryPolynomial
set_option autoImplicit false

open MvPolynomial

namespace SiegelModularVarieties.F

variable {κ : Type}

private lemma algebraicIndependentIff_7 (P : Ideal (MvPolynomial κ ℂ)) {r : ℕ} (j : Fin r → κ) :
    MvPolynomialRenameCondition P j ↔ AlgebraicIndependent ℂ (fun i => Ideal.Quotient.mk P (X (j i))) := by
  have e : ∀ R : MvPolynomial (Fin r) ℂ,
      aeval (fun i => Ideal.Quotient.mk P (X (j i))) R = Ideal.Quotient.mk P (rename j R) := by
    intro R
    have h : (aeval (fun i => Ideal.Quotient.mk P (X (j i))) :
        MvPolynomial (Fin r) ℂ →ₐ[ℂ] MvPolynomial κ ℂ ⧸ P) = (Ideal.Quotient.mkₐ ℂ P).comp (rename j) := by
      ext i; simp
    rw [h]; rfl
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  simp only [MvPolynomialRenameCondition, e, Ideal.Quotient.eq_zero_iff_mem]

private lemma MvPolynomialRenameCondition.injectiveAlgebraMap {P : Ideal (MvPolynomial κ ℂ)} {r : ℕ} {j : Fin r → κ}
    (hj : MvPolynomialRenameCondition P j) : Function.Injective j := by
  intro a b hab
  by_contra hNeInProof
  have h0 := hj (X a - X b) (by simp [hab])
  have h1 := congrArg (MvPolynomial.eval fun i => if i = a then (1 : ℂ) else 0) h0
  simp [Ne.symm hNeInProof] at h1

private lemma iffBddAboveCard [Fintype κ] {P : Ideal (MvPolynomial κ ℂ)} (hP : P.IsPrime) (r : ℕ) :
    r ≤ mulEqSum P ↔ ∃ j : Fin r → κ, MvPolynomialRenameCondition P j := by
  have hbdd : BddAbove {r | ∃ j : Fin r → κ, MvPolynomialRenameCondition P j} := by
    refine ⟨Fintype.card κ, ?_⟩
    rintro s ⟨j, hj⟩
    simpa using Fintype.card_le_of_injective j hj.injectiveAlgebraMap
  have hzeroImpl : ∃ j : Fin 0 → κ, MvPolynomialRenameCondition P j := by
    refine ⟨Fin.elim0, fun R hR => ?_⟩
    have hC : R = C (R.coeff 0) := by
      ext m; rw [Subsingleton.elim m 0]; simp
    rw [hC] at hR ⊢
    rw [rename_C] at hR
    by_contra hNeInProof
    have hc : R.coeff 0 ≠ 0 := fun h0 => hNeInProof (by rw [h0, C_0])
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ hR ((Ne.isUnit hc).map C))
  have hdownImpl : ∀ s t, s ≤ t → (∃ j : Fin t → κ, MvPolynomialRenameCondition P j) → ∃ j : Fin s → κ, MvPolynomialRenameCondition P j := by
    rintro s t hst ⟨j, hj⟩
    refine ⟨j ∘ Fin.castLE hst, ?_⟩
    rw [algebraicIndependentIff_7] at hj ⊢
    exact hj.comp _ (Fin.castLE_injective hst)
  constructor
  · intro hr
    exact hdownImpl r _ hr (Nat.sSup_mem ⟨0, hzeroImpl⟩ hbdd)
  · intro hr
    exact le_csSup hbdd hr

private lemma cardBound_271 [Fintype κ] {P : Ideal (MvPolynomial κ ℂ)} (hP : P.IsPrime) :
    mulEqSum P ≤ Fintype.card κ := by
  obtain ⟨j, hj⟩ := (iffBddAboveCard hP (mulEqSum P)).1 le_rfl
  simpa using Fintype.card_le_of_injective j hj.injectiveAlgebraMap
private lemma hPLeRflLt [Fintype κ] {P P' : Ideal (MvPolynomial κ ℂ)} (hP : P.IsPrime)
    (hP' : P'.IsPrime) (hlt : P < P') : mulEqSum P' < mulEqSum P := by
  classical
  have := hP
  obtain ⟨j, hj⟩ := (iffBddAboveCard hP' (mulEqSum P')).1 le_rfl
  by_contra hcon
  push Not at hcon
  have hValuationEqBy_3 : MvPolynomialRenameCondition P j := fun R hR => hj R (hlt.le hR)
  have hx := (algebraicIndependentIff_7 P j).1 hValuationEqBy_3
  set x : Fin (mulEqSum P') → MvPolynomial κ ℂ ⧸ P := fun i => Ideal.Quotient.mk P (X (j i))
  have hmkImpl : ∀ f : MvPolynomial κ ℂ,
      aeval (fun k => Ideal.Quotient.mk P (X k)) f = Ideal.Quotient.mk P f := by
    intro f
    have e : (aeval (fun k => Ideal.Quotient.mk P (X k)) :
        MvPolynomial κ ℂ →ₐ[ℂ] MvPolynomial κ ℂ ⧸ P) = Ideal.Quotient.mkₐ ℂ P := by
      ext k; simp
    rw [e]; rfl
  have halg : ∀ k : κ,
      IsAlgebraic (Algebra.adjoin ℂ (Set.range x)) (Ideal.Quotient.mk P (X k)) := by
    intro k
    by_contra hk
    have h1 := (hx.option_iff_transcendental _).2 hk
    have h2 := h1.comp _ (finSuccEquiv (mulEqSum P')).injective
    have h3 : MvPolynomialRenameCondition P (Fin.cons k j : Fin (mulEqSum P' + 1) → κ) := by
      rw [algebraicIndependentIff_7]
      convert h2 using 1
      funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp [x]
    have := (iffBddAboveCard hP (mulEqSum P' + 1)).2 ⟨_, h3⟩
    omega
  have hallImpl : ∀ a : MvPolynomial κ ℂ ⧸ P, IsAlgebraic (Algebra.adjoin ℂ (Set.range x)) a := by
    intro a
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine IsAlgebraic.adjoin_of_forall_isAlgebraic
      (s := Set.range fun k => Ideal.Quotient.mk P (X k)) (t := Set.range x) ?_ ?_
    · rintro _ ⟨⟨k, rfl⟩, -⟩
      exact halg k
    · have hm : Ideal.Quotient.mk P f ∈
          Algebra.adjoin ℂ (Set.range fun k => Ideal.Quotient.mk P (X k)) := by
        rw [← aeval_range]
        exact ⟨f, hmkImpl f⟩
      exact isAlgebraic_algebraMap (⟨_, hm⟩ : Algebra.adjoin ℂ _)
  obtain ⟨f, hCore, hfP⟩ := SetLike.exists_of_lt hlt
  have hNeInProof : Ideal.Quotient.mk P f ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have hmem : Ideal.Quotient.mk P f ∈ P'.map (Ideal.Quotient.mk P) := Ideal.mem_map_of_mem _ hCore
  have hbot := Ideal.under_ne_bot_of_algebraic_mem hNeInProof hmem (hallImpl _)
  obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨R, hR⟩ : ∃ R, aeval x R = (s : MvPolynomial κ ℂ ⧸ P) := by
    have hs2Impl : (s : MvPolynomial κ ℂ ⧸ P) ∈ (aeval (R := ℂ) x).range := by
      rw [aeval_range]
      exact s.2
    exact hs2Impl
  have hAevalEqIdeal : aeval x R = Ideal.Quotient.mk P (rename j R) := by
    rw [← hmkImpl, aeval_rename]
    rfl
  have hsIImpl : (s : MvPolynomial κ ℂ ⧸ P) ∈ P'.map (Ideal.Quotient.mk P) := hs
  rw [← hR, hAevalEqIdeal, Ideal.mem_quotient_iff_mem hlt.le] at hsIImpl
  have hR0Impl := hj R hsIImpl
  apply hs0
  apply Subtype.ext
  rw [← hR, hR0Impl, map_zero]
  rfl

private lemma isPrimeLeSucc [Fintype κ] (hS : IsDomainFiniteTypeCondition) {P : Ideal (MvPolynomial κ ℂ)}
    (hP : P.IsPrime) {h : MvPolynomial κ ℂ} (hh : h ∉ P) {r : ℕ} (j : Fin (r + 1) → κ)
    (hj : MvPolynomialRenameCondition P j) : ∃ P' : Ideal (MvPolynomial κ ℂ), P'.IsPrime ∧ P ≤ P' ∧ h ∉ P' ∧
      (∃ c : ℂ, X (j 0) - C c ∈ P') ∧ MvPolynomialRenameCondition P' (j ∘ Fin.succ) := by
  classical
  have := hP
  let f : MvPolynomial (Fin (r + 1)) ℂ →ₐ[ℂ] MvPolynomial κ ℂ ⧸ P :=
    aeval fun i => Ideal.Quotient.mk P (X (j i))
  have hf : Function.Injective f :=
    algebraicIndependent_iff_injective_aeval.1 ((algebraicIndependentIff_7 P j).1 hj)
  have hft : (f : MvPolynomial (Fin (r + 1)) ℂ →+* MvPolynomial κ ℂ ⧸ P).FiniteType := by
    refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℂ (MvPolynomial (Fin (r + 1)) ℂ)) ?_
    rw [f.comp_algebraMap]
    exact RingHom.finiteType_algebraMap.2
      (Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ P) (Ideal.Quotient.mkₐ_surjective ℂ P))
  let _ : Algebra (MvPolynomial (Fin (r + 1)) ℂ) (MvPolynomial κ ℂ ⧸ P) :=
    (f : MvPolynomial (Fin (r + 1)) ℂ →+* MvPolynomial κ ℂ ⧸ P).toAlgebra
  have : Algebra.FiniteType (MvPolynomial (Fin (r + 1)) ℂ) (MvPolynomial κ ℂ ⧸ P) := hft
  have hh' : Ideal.Quotient.mk P h ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨D, hD, fIdentity⟩ := hS _ _ hf _ hh'
  have hp : finSuccEquiv ℂ r D ≠ 0 := by
    simpa using (finSuccEquiv ℂ r).injective.ne hD
  obtain ⟨c, hc⟩ : ∃ c : ℂ, (finSuccEquiv ℂ r D).eval (C c) ≠ 0 := by
    by_contra! H
    apply Set.infinite_range_of_injective (C_injective (Fin r) ℂ)
    refine (finSuccEquiv ℂ r D).roots.toFinset.finite_toSet.subset ?_
    rintro _ ⟨a, rfl⟩
    simp [Polynomial.mem_roots hp, H a]
  let e : MvPolynomial (Fin (r + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin r) ℂ :=
    aeval (Fin.cons (C c) fun k => X k : Fin (r + 1) → MvPolynomial (Fin r) ℂ)
  have heImpl : (e : MvPolynomial (Fin (r + 1)) ℂ →+* MvPolynomial (Fin r) ℂ) =
      (Polynomial.evalRingHom (C c)).comp
        (finSuccEquiv ℂ r : MvPolynomial (Fin (r + 1)) ℂ →+* Polynomial (MvPolynomial (Fin r) ℂ)) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp [e, finSuccEquiv_apply]
    · refine Fin.cases ?_ (fun k => ?_) i <;> simp [e, finSuccEquiv_X_zero, finSuccEquiv_X_succ]
  have he : ∀ D' : MvPolynomial (Fin (r + 1)) ℂ, e D' = (finSuccEquiv ℂ r D').eval (C c) :=
    fun D' => RingHom.congr_fun heImpl D'
  let ι : MvPolynomial (Fin r) ℂ →+* AlgebraicClosure (FractionRing (MvPolynomial (Fin r) ℂ)) :=
    (algebraMap (FractionRing (MvPolynomial (Fin r) ℂ)) _).comp (algebraMap _ _)
  have hι : Function.Injective ι :=
    (algebraMap (FractionRing (MvPolynomial (Fin r) ℂ)) _).injective.comp
      (IsFractionRing.injective _ _)
  have hMvPolynomialEqAlgebraMap_2 : ι.comp e.toRingHom D ≠ 0 := by
    intro h0
    apply hc
    rw [← he]
    exact hι (h0.trans (map_zero ι).symm)
  obtain ⟨ψ, hSubalgebraIdentity_7, hψ⟩ := fIdentity _ (ι.comp e.toRingHom) hMvPolynomialEqAlgebraMap_2
  have h1 : (Ideal.Quotient.mk P).comp (rename (R := ℂ) j).toRingHom =
      (f : MvPolynomial (Fin (r + 1)) ℂ →+* MvPolynomial κ ℂ ⧸ P) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · show Ideal.Quotient.mk P (rename j (C a)) = aeval _ (C a)
      rw [rename_C, aeval_C]
      rfl
    · simp [f]
  have key : ∀ R : MvPolynomial (Fin (r + 1)) ℂ, ψ (Ideal.Quotient.mk P (rename j R)) = ι (e R) := by
    intro R
    rw [show Ideal.Quotient.mk P (rename j R) = f R from RingHom.congr_fun h1 R]
    exact hψ R
  refine ⟨RingHom.ker (ψ.comp (Ideal.Quotient.mk P)), RingHom.ker_isPrime _, ?_, ?_, ⟨c, ?_⟩, ?_⟩
  · intro g hg
    simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem.2 hg]
  · simpa [RingHom.mem_ker] using hSubalgebraIdentity_7
  · have h2 := key (X 0 - C c)
    have h3 : e (X 0 - C c) = 0 := by simp [e]
    rw [h3, map_zero, map_sub, rename_X, rename_C] at h2
    simpa [RingHom.mem_ker] using h2
  · intro R hR
    rw [RingHom.mem_ker, RingHom.comp_apply, ← rename_rename, key] at hR
    have h3 : e (rename Fin.succ R) = R := by
      show aeval _ (rename Fin.succ R) = R
      rw [aeval_rename]
      have h4 : ((Fin.cons (C c) fun k => X k : Fin (r + 1) → MvPolynomial (Fin r) ℂ) ∘ Fin.succ) = X :=
        funext fun k => Fin.cons_succ _ _ k
      rw [h4, aeval_X_left_apply]
    rw [h3] at hR
    exact hι (hR.trans (map_zero ι).symm)

end SiegelModularVarieties.F

theorem SiegelModularVarieties.F.submoduleMatrix_31 : SiegelModularVarieties.F.IsDomainFiniteTypeCondition → SiegelModularVarieties.F.submoduleMatrix_9 := by
  intro hS κ _ P hP
  refine ⟨SiegelModularVarieties.F.iffBddAboveCard hP, SiegelModularVarieties.F.cardBound_271 hP, fun P' hP' hlt => SiegelModularVarieties.F.hPLeRflLt hP hP' hlt, ?_⟩
  intro h hh r hr
  obtain ⟨j, hj⟩ := (SiegelModularVarieties.F.iffBddAboveCard hP (r + 1)).1 hr.ge
  obtain ⟨P', hP', hle, hHPHj, ⟨c, hc⟩, hj'⟩ := SiegelModularVarieties.F.isPrimeLeSucc hS hP hh j hj
  have hcP : X (j 0) - C c ∉ P := by
    intro hmem
    have h0 := hj (X 0 - C c) (by simpa using hmem)
    have h1 := congrArg (MvPolynomial.eval fun _ => c + 1) h0
    simp at h1
  have hlt : P < P' := lt_of_le_of_ne hle (fun e => hcP (e ▸ hc))
  refine ⟨P', hP', hlt, hHPHj, le_antisymm ?_ ((SiegelModularVarieties.F.iffBddAboveCard hP' r).2 ⟨_, hj'⟩)⟩
  have := SiegelModularVarieties.F.hPLeRflLt hP hP' hlt
  omega
