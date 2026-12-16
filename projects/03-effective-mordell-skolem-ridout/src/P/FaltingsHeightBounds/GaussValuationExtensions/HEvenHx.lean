module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
open Filter

namespace AddSubgroupIntermediateField

variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}

theorem mulIdentity_452 (c : ℚ) (q : Fin g ⊕ Fin g → ℚ) : (c : ℂ) • mapsToIdentity τ q = mapsToIdentity τ fun j => c * q j := by
  simp only [mapsToIdentity, ← Matrix.mulVec_smul]
  congr 1
  funext j
  simp

theorem unfoldMulVecNegEq (q : Fin g ⊕ Fin g → ℚ) : mapsToIdentity τ (fun j => -q j) = -mapsToIdentity τ q := by
  simp only [mapsToIdentity, ← Matrix.mulVec_neg]
  congr 1
  funext j
  simp

theorem negApply {M : ℕ} {p : Fin g → ℂ} (h : BijectiveCondition τ M p) : BijectiveCondition τ M (-p) := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨-n, ?_⟩
  rw [← unfoldMulVecNegEq]
  congr 1
  funext j
  simp only [Pi.neg_apply]
  push_cast
  ring

theorem subIff_77 {M : ℕ} {p q : Fin g → ℂ} : BijectiveCondition τ M (p - q) ↔ BijectiveCondition τ M (q - p) :=
  ⟨fun h => neg_sub p q ▸ negApply h, fun h => neg_sub q p ▸ negApply h⟩

theorem iffKeyMulIdentity {c : ℕ} (hc : 0 < c) {p : Fin g → ℂ} : BijectiveCondition τ c ((c : ℂ) • p) ↔ BijectiveCondition τ 1 p := by
  have key : ∀ n : Fin g ⊕ Fin g → ℤ, (c : ℂ) • mapsToIdentity τ (fun j => ((1 : ℕ) : ℚ) * n j) = mapsToIdentity τ fun j => (c : ℚ) * n j :=
    fun n => by
      have := mulIdentity_452 (τ := τ) (c : ℚ) fun j => (n j : ℚ)
      simp only [Rat.cast_natCast] at this
      simpa only [Nat.cast_one, one_mul] using this
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, smul_right_injective (Fin g → ℂ) (Nat.cast_ne_zero.2 hc.ne' : (c : ℂ) ≠ 0) ?_⟩
    simp only
    rw [hn, key]
  · rintro ⟨n, rfl⟩
    exact ⟨n, key n⟩

end AddSubgroupIntermediateField

open AddSubgroupIntermediateField in
public theorem hEvenHx : FilterConditionCondition_6 := by
  intro schemeInProof_20 reflInProof_15 fieldRangeInProof_4 leMaxRight hVal memStabilizerIff
  intro _ g M hM τ hEven hAlg E _ _ x hx Θ J _ Λ G F g' R hR W T Ψ _ _ x' hT hG hEvenInProof_5 hEvenHx_4 hEvenHx_3 hx' hEvenHx_2
  obtain ⟨-, -, hHEven_4, -⟩ := reflInProof_15 g M hM τ hEven hAlg
  obtain ⟨hEcImpl, logSc⟩ := leMaxRight g M hM τ hEven hAlg E x hx
  obtain ⟨hCardEqBy_22, hHx_7⟩ := leMaxRight g' R hR W hEvenHx_4 hEvenHx_3 Ψ x' hx'
  haveI : Countable E := hEcImpl
  haveI : Countable Ψ := hCardEqBy_22
  have hR0Impl : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
  let T' : (J → Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ) := (R : ℂ) • T.toLinearMap
  have hT' : ∀ z, T' z = (R : ℂ) • T z := fun z => rfl
  have hAevalIdentity_61 : ∀ j p, BijectiveCondition τ M p → Λ j p := by
    rintro j p ⟨n, hn⟩
    have hM0Impl : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    refine (hG j p).2 ⟨fun k => M * M * n k, ?_, ?_⟩
    · rw [hn]
      congr 1
      funext k
      push_cast
      field_simp
    · have h0 : (fun k => (((M * M * n k : ℤ)) : ZMod (M ^ 2))) = 0 := by
        funext k
        have : ((M ^ 2 : ℕ) : ZMod (M ^ 2)) = 0 := ZMod.natCast_self _
        rw [Pi.zero_apply]
        push_cast at this ⊢
        rw [← sq, this, zero_mul]
      rw [h0]
      exact zero_mem _
  have hBijectiveConditionIdentity : ∀ z : J → Fin g → ℂ, (∀ j, BijectiveCondition τ M (z j)) → BijectiveCondition W R (T' z) := fun z hz => by
    rw [hT']
    exact (iffKeyMulIdentity hR).2 ((hEvenHx_2 z).2 fun j => hAevalIdentity_61 j _ (hz j))
  let e : (J → Fin g → ℂ) ≃ₜ (Unit → Fin g' → ℂ) :=
    (T.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.smulOfNeZero (R : ℂ) hR0Impl)).trans
      (Homeomorph.funUnique Unit (Fin g' → ℂ)).symm
  have he : ∀ z, e z () = T' z := fun z => rfl
  have hgen : ∀ᶠ z in residual (J → Fin g → ℂ), (∃ ev : J → E →ₐ[AlgebraicClosureCarrier] ℂ, (∀ j, ExpCondition_5 τ x (z j) (ev j)) ∧
      LinearIndependentAdjoinCondition (E := fun _ => E) ev) ∧ ∃ evalEqZero_5 : Ψ →ₐ[AlgebraicClosureCarrier] ℂ, ExpCondition_5 W x' (T' z) evalEqZero_5 := by
    refine (logSc J).and ?_
    have hW' := hHx_7 Unit
    rw [← e.residual_map_eq] at hW'
    exact (Filter.eventually_map.1 hW').mono fun z ⟨ev, hvImpl, _⟩ => ⟨ev (), he z ▸ hvImpl ()⟩
  obtain ⟨z, ⟨ev, hvImpl, hind⟩, evalEqZero_5, hv'⟩ := (dense_of_mem_residual hgen).nonempty
  have hinj : Function.Injective evalEqZero_5 := (evalEqZero_5 : Ψ →+* ℂ).injective
  have key : ∀ σ : ℂ ≃ₐ[AlgebraicClosureCarrier] ℂ, (∀ y, σ (evalEqZero_5 y) = evalEqZero_5 y) ↔ ∀ j (f : F j), σ (ev j f) = ev j f := by
    intro σ
    choose w hw using fun j => hHEven_4 σ (z j)
    have hHEvenIdentity : MatrixAlgCondition W R σ (T' z) (T' w) := fieldRangeInProof_4 g M hM τ hEven hAlg g' R W J T' hR hEvenHx_4 hEvenHx_3 hBijectiveConditionIdentity σ z w hw
    obtain ⟨-, algebraMapInProof_147, hvp, -⟩ := hVal g' R hR W hEvenHx_4 hEvenHx_3 Ψ x' hx' (T' z) evalEqZero_5 hv'
    have hq : ExpCondition_5 W x' (T' w) ((σ : ℂ →ₐ[AlgebraicClosureCarrier] ℂ).comp evalEqZero_5) := (algebraMapInProof_147 σ (T' w)).1 hHEvenIdentity
    have h1 : (∀ y, σ (evalEqZero_5 y) = evalEqZero_5 y) ↔ BijectiveCondition W R (T' w - T' z) := by
      constructor
      · intro h
        have hc : (σ : ℂ →ₐ[AlgebraicClosureCarrier] ℂ).comp evalEqZero_5 = evalEqZero_5 := AlgHom.ext h
        rw [hc] at hq
        exact subIff_77.1 ((hvp (T' w)).1 hq)
      · intro h y
        have hq' : ExpCondition_5 W x' (T' w) evalEqZero_5 := (hvp (T' w)).2 (subIff_77.1 h)
        obtain ⟨huniq, -⟩ := hVal g' R hR W hEvenHx_4 hEvenHx_3 Ψ x' hx' (T' w) evalEqZero_5 hq'
        exact AlgHom.congr_fun (huniq _ hq) y
    have h2 : BijectiveCondition W R (T' w - T' z) ↔ ∀ j, Λ j (w j - z j) := by
      rw [← map_sub, hT', iffKeyMulIdentity hR, hEvenHx_2]
      rfl
    refine h1.trans (h2.trans (forall_congr' fun j => ?_))
    refine (memStabilizerIff g M hM τ hEven hAlg E x hx Θ (Λ j) (G j) (z j) (ev j) σ (w j) hT (hG j) (hvImpl j) (hw j)).symm.trans ?_
    constructor
    · intro h f
      exact h f ((hEvenInProof_5 j f).1 ⟨f, rfl⟩)
    · intro h y hy
      obtain ⟨f, rfl⟩ := (hEvenInProof_5 j y).2 hy
      exact h f
  have hinImpl : ∀ j (f : F j), ev j f ∈ evalEqZero_5.range := fun j f =>
    (schemeInProof_20 Ψ evalEqZero_5).1 (ev j f) fun σ hσ => (key σ).1 hσ j f
  let i : ∀ j, F j →ₐ[AlgebraicClosureCarrier] Ψ := fun j =>
    (AlgEquiv.ofInjective evalEqZero_5 hinj).symm.toAlgHom.comp (((ev j).comp (F j).val).codRestrict evalEqZero_5.range (hinImpl j))
  have hi : ∀ j f, evalEqZero_5 (i j f) = ev j f := fun j f => by
    rw [← AlgEquiv.ofInjective_apply evalEqZero_5 hinj (i j f)]
    show ((AlgEquiv.ofInjective evalEqZero_5 hinj) ((AlgEquiv.ofInjective evalEqZero_5 hinj).symm ⟨ev j f, hinImpl j f⟩) : ℂ) = ev j f
    rw [AlgEquiv.apply_symm_apply]
  refine ⟨i, ?_, ?_⟩
  · intro j n y hy
    have isAlgebraicInProof_148 : LinearIndependent AlgebraicClosureCarrier ((F j).val.toLinearMap ∘ y) :=
      hy.map' _ (LinearMap.ker_eq_bot.2 Subtype.val_injective)
    have hE := hind j n _ isAlgebraicInProof_148
    rw [linearIndependent_iff'] at hE ⊢
    intro s c hs k hk
    have hmem : ∀ b ∈ IntermediateField.adjoin AlgebraicClosureCarrier (⋃ (j' : J) (_ : j' ≠ j), Set.range (i j')),
        evalEqZero_5 b ∈ IntermediateField.adjoin AlgebraicClosureCarrier (⋃ (j' : J) (_ : j' ≠ j), Set.range (ev j')) := by
      intro b hb
      have hb' : evalEqZero_5 b ∈ (IntermediateField.adjoin AlgebraicClosureCarrier (⋃ (j' : J) (_ : j' ≠ j), Set.range (i j'))).map evalEqZero_5 :=
        ⟨b, hb, rfl⟩
      rw [IntermediateField.adjoin_map] at hb'
      refine IntermediateField.adjoin.mono _ _ _ ?_ hb'
      rintro _ ⟨a, ha, rfl⟩
      simp only [Set.mem_iUnion, Set.mem_range] at ha ⊢
      obtain ⟨j', hj', f, rfl⟩ := ha
      exact ⟨j', hj', f, (hi j' f).symm⟩
    have := hE s (fun k => ⟨evalEqZero_5 (c k), hmem _ (c k).2⟩) (by
      have h := congrArg evalEqZero_5 hs
      simp only [map_sum, map_zero, Function.comp_apply] at h
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Function.comp_apply, Algebra.smul_def, map_mul, hi]
      rfl) k hk
    have h0 := congrArg Subtype.val this
    exact Subtype.ext (hinj (by simpa using h0))
  · refine eq_top_iff.2 fun a _ => ?_
    set Φ := IntermediateField.adjoin AlgebraicClosureCarrier (⋃ j, Set.range (i j))
    haveI : Countable Φ := Subtype.countable
    obtain ⟨φ, hφ⟩ := (schemeInProof_20 Φ (evalEqZero_5.comp Φ.val)).1 (evalEqZero_5 a) fun σ hWittVector_2 => by
      have hfix : ∀ j (f : F j), σ (ev j f) = ev j f := fun j f => by
        have := hWittVector_2 ⟨i j f, IntermediateField.subset_adjoin _ _ (Set.mem_iUnion.2 ⟨j, f, rfl⟩)⟩
        simpa only [AlgHom.comp_apply, IntermediateField.val_mk, hi] using this
      exact (key σ).2 hfix a
    have : (φ : Ψ) = a := hinj hφ
    exact this ▸ φ.2

end Arithmetic.AbelianHeights.Dual
