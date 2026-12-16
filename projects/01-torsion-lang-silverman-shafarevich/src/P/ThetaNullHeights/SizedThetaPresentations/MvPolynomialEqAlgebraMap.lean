module
public import P.ThetaNullHeights.SizedThetaPresentations.ConeLift
public import P.ThetaNullHeights.SizedThetaPresentations.AddSubmonoidIsOpenIsOpenAnalyticOn
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.SizedThetaPresentations

open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Fintype
open scoped Nat

variable {g M : ℕ}

theorem ConeConeFrameData.aevalEqAlgebraMap_44 (T : ConeConeFrameData g M) (F : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    aeval (fun l => encodeBound T (Sum.inl l)) F = algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 F) := by
  rw [ConeConeFrameData.algebraMapIdentity_76]
  have h : (aeval (fun l => encodeBound T (Sum.inl l)) : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] SubalgebraOpensCarrier g).toRingHom =
      (fractionRingSubalgebraOpens g).comp T.ρ := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · have h1 := eq_intCast ((aeval (fun l => encodeBound T (Sum.inl l)) :
        MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ →ₐ[ℤ] SubalgebraOpensCarrier g).toRingHom.comp C) r
      have h2 := eq_intCast (((fractionRingSubalgebraOpens g).comp T.ρ).comp C) r
      simp only [RingHom.comp_apply] at h1 h2
      rw [h1, h2]
    · simp [encodeBound]
      rfl
  exact RingHom.congr_fun h F

theorem ConeConeFrameData.algebraMapEqExp (T : ConeConeFrameData g M) (c : CharZeroDerivationRankGermData g M) :
    algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (X (Sum.inl (T.hConeEquiv.symm c)))) =
      subalgebraOpens_7 g (expInProof_5 M c) := by
  rw [ConeConeFrameData.algebraMapIdentity_76, T.hInlEqAlgebraMap, Equiv.apply_symm_apply, algebraMapIdentity_116]

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (hab : a ≤ b)
    (h : AlgOfSize a y x) : AlgOfSize b y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, (boundedDegree_2 (Option τ) (Option τ) a b H H).1 hab hb, hz⟩

private theorem algOfSize_2 {τ K : Type} [CommRing K] (y : τ → K) {b : ℕ} (hb : 1 ≤ b) : AlgOfSize b y 0 :=
  ⟨X none, X_ne_zero _, (boundedDegree_2 (Option τ) (Option τ) 1 b (X none) (X none)).1 hb
    ((boundedDegree_2 (Option τ) (Option τ) 1 b (X none) (X none)).2.2.1 none), by simp⟩

open scoped Classical in
theorem mvPolynomialEqAlgebraMap_21 {G : ℕ → ℕ} (hG : ValuationCondition G) (hA : ArithmeticAbelianHeightsCondition_8 G) {s : ℕ} {T : ConeConeFrameData g M}
    (hs : LevelCardFrameConeData T s) (k : Fin T.r) (r : CharZeroDerivationRankGermData g M) :
    ∃ (N' : ℕ) (U : CharZeroDerivationRankGermData g M → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ), 0 < N' ∧ N' ≤ G^[2] s ∧
      (∀ c, Bounded (G^[2] s) (U c)) ∧
      (N' : SubalgebraOpensCarrier g) * algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (T.ch k)) =
        ∑ c, algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (U c)) *
          (if ArithmeticAbelianHeightsCondition_16 c r then subalgebraOpens_7 g (expInProof_5 M c) else 0) := by
  classical
  obtain ⟨τ, _, y, hy, hfam⟩ := hs.sized
  have hs1 : s ≤ G s := (ValuationCondition.valuationStrictBound_2 hG s).le
  have hG1Impl : 1 ≤ G s := by have := ValuationCondition.addBound_4 hG s; omega
  set w : (T.cone.θ ⊕ T.cone.η) → SubalgebraOpensCarrier g := fun l => encodeBound T (Sum.inl l) with algebraMapInProof_188
  have hcard1 : card (T.cone.θ ⊕ T.cone.η) ≤ s := by
    have h := hfam.2.1
    simp only [Fintype.card_sum] at h ⊢
    omega
  have hcard2 : card (CharZeroDerivationRankGermData g M) ≤ s := by
    have h := hfam.2.1
    have hc : card (CharZeroDerivationRankGermData g M) = card T.cone.θ := (Fintype.card_congr T.hConeEquiv).symm
    simp only [Fintype.card_sum] at h
    omega
  have hθ : ∀ c, subalgebraOpens_7 g (expInProof_5 M c) = w (Sum.inl (T.hConeEquiv.symm c)) := fun c => by
    rw [← ConeConeFrameData.algebraMapEqExp T c, ← ConeConeFrameData.aevalEqAlgebraMap_44, aeval_X]
  have hw : (FieldCharZeroCharZeroQuotData.mk (SubalgebraOpensCarrier g) τ y hy).FamImpl (G s) w :=
    ⟨hfam.1.trans hs1, hcard1.trans hs1, fun l => algOfSize hs1 (hfam.2.2 (Sum.inl l))⟩
  set v : CharZeroDerivationRankGermData g M × Unit → SubalgebraOpensCarrier g :=
    fun p => if ArithmeticAbelianHeightsCondition_16 p.1 r then subalgebraOpens_7 g (expInProof_5 M p.1) else 0 with gramSchmidtNormedInProof_2
  have hvImpl : (FieldCharZeroCharZeroQuotData.mk (SubalgebraOpensCarrier g) τ y hy).FamImpl (G s) v := by
    refine ⟨hfam.1.trans hs1, by rw [Fintype.card_prod, Fintype.card_unit, mul_one]; omega, fun p => ?_⟩
    rw [gramSchmidtNormedInProof_2]
    dsimp only
    split_ifs
    · rw [hθ]
      exact algOfSize hs1 (hfam.2.2 (Sum.inl _))
    · exact algOfSize_2 _ hG1Impl
  set x : Unit → SubalgebraOpensCarrier g := fun _ => algebraMap T.cone.subalgebraInProof_17 (SubalgebraOpensCarrier g) (T.cone.zMod_22 (T.ch k))
    with gramSchmidtNormedInProof
  have hx : (FieldCharZeroCharZeroQuotData.mk (SubalgebraOpensCarrier g) τ y hy).FamImpl (G s) x := by
    refine ⟨hfam.1.trans hs1, by simp only [Fintype.card_unit]; exact hG1Impl, fun _ => ?_⟩
    refine (hA.1.1.2.1 (FieldCharZeroCharZeroQuotData.mk (SubalgebraOpensCarrier g) τ y hy) s (T.cone.θ ⊕ T.cone.η)).1 w _
      (fun l => hfam.2.2 (Sum.inl l)) ⟨T.ch k, 1, hs.formsImpl.2.2.1 k, ?_, by simp, ?_⟩
    · exact (boundedDegree_2 (T.cone.θ ⊕ T.cone.η) (T.cone.θ ⊕ T.cone.η) s s 1 1).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
    · rw [map_one, one_mul, algebraMapInProof_188, ConeConeFrameData.aevalEqAlgebraMap_44]
  set t₀ : CharZeroDerivationRankGermData g 2 := (fun j => ⟨(r.1 j : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩,
    fun j => ⟨(r.2 j : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩) with ht₀
  have htrImpl : ∀ σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M, ArithmeticAbelianHeightsCondition_9 σ → ArithmeticAbelianHeightsCondition_16 (σ t₀) r :=
    fun σ hσ j => ⟨(hσ t₀ j).1, (hσ t₀ j).2⟩
  obtain ⟨hZDistinct, hCardIdentity_20, hρ⟩ := T.integerInProof_7 k
  set R : (CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M) → SubalgebraOpensCarrier g :=
    fun σ => ∏ t ∈ Finset.univ.erase t₀, subalgebraOpens_7 g (expInProof_5 M (σ t)) with maxInProof_118
  set hSubmoduleBound : CharZeroDerivationRankGermData g M → SubalgebraOpensCarrier g :=
    fun c => ∑ σ, if σ t₀ = c then (hZDistinct σ : SubalgebraOpensCarrier g) * R σ else 0 with coneInProof_59
  have hIntermediateFieldAdjoin_3 : ∀ c, subalgebraOpens_7 g (expInProof_5 M c) ∈ subalgebraInProof_16 w := fun c => by
    rw [hθ]
    exact Algebra.subset_adjoin (Set.mem_range_self _)
  have hmem : ∀ c, hSubmoduleBound c ∈ subalgebraInProof_16 w := fun c => by
    refine Subalgebra.sum_mem _ fun σ _ => ?_
    split_ifs
    · exact Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (Subalgebra.prod_mem _ fun t _ => hIntermediateFieldAdjoin_3 _)
    · exact Subalgebra.zero_mem _
  have hxsum : x () = ∑ c, hSubmoduleBound c * v (c, ()) := by
    have h1 : x () = ∑ σ, (hZDistinct σ : SubalgebraOpensCarrier g) * ∏ t, subalgebraOpens_7 g (expInProof_5 M (σ t)) := by
      rw [gramSchmidtNormedInProof]
      dsimp only
      rw [ConeConeFrameData.algebraMapIdentity_76]
      refine ((congrArg (fractionRingSubalgebraOpens g) hρ).trans
        (algebraMapEqSubalgebraOpens_2 hZDistinct fun σ => (expInProof_16 M σ).1)).trans ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [map_mul, map_intCast, expInProof_16]
      simp [map_prod]
    rw [h1, coneInProof_59]
    dsimp only
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    by_cases h0 : hZDistinct σ = 0
    · simp [h0]
    · rw [gramSchmidtNormedInProof_2]
      dsimp only
      simp only [htrImpl σ (hCardIdentity_20 σ h0), ↓reduceIte]
      rw [maxInProof_118]
      dsimp only
      rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ t₀)]
  obtain ⟨N', a, hpos, hle, hbdImpl, heq⟩ := hA.2.2.2.1 (FieldCharZeroCharZeroQuotData.mk (SubalgebraOpensCarrier g) τ y hy) (G s)
    (T.cone.θ ⊕ T.cone.η) (CharZeroDerivationRankGermData g M) Unit w v x hw hvImpl hx (by omega)
    ⟨fun c => ⟨hSubmoduleBound c, hmem c⟩, fun _ => hxsum⟩
  refine ⟨N', a, hpos, hle, hbdImpl, ?_⟩
  have h := heq ()
  rw [gramSchmidtNormedInProof] at h
  dsimp only at h
  rw [h]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [algebraMapInProof_188, ConeConeFrameData.aevalEqAlgebraMap_44]

end Arithmetic.AbelianHeights.SizedThetaPresentations
