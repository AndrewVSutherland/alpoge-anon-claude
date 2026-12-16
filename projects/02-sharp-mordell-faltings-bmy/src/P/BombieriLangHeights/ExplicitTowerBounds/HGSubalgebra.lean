module
public import P.BombieriLangHeights.ExplicitTowerBounds.DerivIdealSheafIteratePowLe

@[expose] public section

noncomputable section
namespace Arithmetic.TowerFactorials
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.ExplicitHeights.LiftLangCondition

namespace LamCondition_20

private theorem boundedDegreeRename {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {b : ℕ}
    {P : MvPolynomial σ ℤ} (h : Bounded b P) : Bounded b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using h.2

private theorem algOfSize_66 {κ ι K : Type} [CommRing K] {g : ℕ} {y : ι → K} {φ : κ → ι}
    (hφ : Function.Injective φ) {x : K} (h : AlgOfSize g (y ∘ φ) x) : AlgOfSize g y x := by
  obtain ⟨H, hH0, boundedDegree_138, hH⟩ := h
  have heq : (fun o : Option ι => o.elim x y) ∘ Option.map φ = fun o => o.elim x (y ∘ φ) := by
    funext o
    cases o <;> rfl
  refine ⟨rename (Option.map φ) H, fun h0 => hH0 (rename_injective _ (Option.map_injective hφ) ?_),
    boundedDegreeRename (Option.map_injective hφ) boundedDegree_138, ?_⟩
  · rw [h0, map_zero]
  · rw [aeval_rename, heq]
    exact hH

private theorem finiteIndexInProof_11 {M ι κ : Type} [Field M] [CharZero M] {O : ValuationSubring M} {S S' : Set M}
    {ξ : ι → M} {finiteIndexInProof : κ → M} {R : Subalgebra ℚ M} (h : IdealMvPolynomialCutMoveData O S ξ R) (hS : S' ⊆ S)
    (hξ : ∀ j, ∃ l, ξ j = finiteIndexInProof l) : IdealMvPolynomialCutMoveData O S' finiteIndexInProof R := by
  obtain ⟨hfg, hO, hmem, hD⟩ := h
  refine ⟨hfg, hO, fun s hs => hmem s (hS hs), fun D aevalInProof_89 => ?_⟩
  obtain ⟨h₁, h₂⟩ := hD D fun j => by
    obtain ⟨l, hl⟩ := hξ j
    rw [hl]
    exact aevalInProof_89 l
  exact ⟨h₁, fun s hs => h₂ s (hS hs)⟩

private theorem subIff_3 {M σ : Type} [Field M] [CharZero M] [IsEmpty σ] {g : ℕ} {w : σ → M} {x : M}
    (h : QuotOfSize g w x) : x ∈ (⊥ : Subalgebra ℚ M) := by
  obtain ⟨A, B, -, -, hB, hAB⟩ := h
  rw [eq_C_of_isEmpty A, eq_C_of_isEmpty B, aeval_C, aeval_C] at *
  simp only [algebraMap_int_eq, eq_intCast] at hB hAB
  have hx : x = ((A.coeff 0 / B.coeff 0 : ℚ) : M) := by
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
    exact eq_div_of_mul_eq hB (by rw [mul_comm]; exact hAB)
  rw [hx]
  exact Algebra.mem_bot.2 ⟨_, eq_ratCast _ _⟩

private theorem quotOfSize_21 {M σ ι : Type} [Field M] [CharZero M] [IsEmpty σ] (O : ValuationSubring M)
    (hq : ∀ q : ℚ, (q : M) ∈ O) (g : ℕ) (w : σ → M) (ξ : ι → M) :
    IdealMvPolynomialCutMoveData O {x | QuotOfSize g w x} ξ ⊥ := by
  have hD : ∀ (D : Derivation ℚ M M) (r : M), r ∈ (⊥ : Subalgebra ℚ M) → D r = 0 := by
    intro D r hr
    obtain ⟨q, rfl⟩ := Algebra.mem_bot.1 hr
    exact D.map_algebraMap q
  refine ⟨Subalgebra.fg_bot, fun r hr => ?_, fun s hs _ => subIff_3 hs, fun D _ => ⟨fun r hr => ?_, fun s hs => ?_⟩⟩
  · obtain ⟨q, rfl⟩ := Algebra.mem_bot.1 hr
    simpa using hq q
  · rw [hD D r hr]
    exact isIntegral_zero
  · rw [hD D s (subIff_3 hs), zero_div]
    exact isIntegral_zero

end LamCondition_20

open LamCondition_20 in
theorem hGSubalgebra : TowerFactorials.LamCondition_20 := by
  intro a G G' hG hG' hAlg hCompInProof_10 M _ _ _ O n g t hq ht hn
  classical
  have binaryPolynomialLam : ∀ k ≤ n, ∀ h, ∃ (α : Fin n → M) (R : Subalgebra ℚ M),
      (∀ j : Fin n, (j : ℕ) < k →
        AlgOfSize (G^[2 * k] h) (fun l : {l : Fin n // (l : ℕ) < j} => t l) (α j)) ∧
      IdealMvPolynomialCutMoveData O {x | AlgOfSize h (fun l : {l : Fin n // (l : ℕ) < k} => t l) x}
        (fun l : {l : Fin n // (l : ℕ) < k} => t l - α l) R := by
    intro k
    induction k with
    | zero =>
      intro _ h
      have : IsEmpty {l : Fin n // (l : ℕ) < 0} := ⟨fun l => Nat.not_lt_zero _ l.2⟩
      obtain ⟨R, hR⟩ := hAlg M {l : Fin n // (l : ℕ) < 0} {l : Fin n // (l : ℕ) < 0} O n h t Subtype.val
        (fun l => t l - (0 : Fin n → M) l) ⊥ hq ht hn Subtype.val_injective (quotOfSize_21 O hq _ _ _)
      exact ⟨0, R, fun j hj => absurd hj (Nat.not_lt_zero _), hR⟩
    | succ k ih =>
      intro hk h
      obtain ⟨α, R, htriImpl, hR⟩ := ih (by omega) (G (G h))
      let kkImpl : Fin n := ⟨k, by omega⟩
      let e : Option {l : Fin n // (l : ℕ) < k} → Fin n := fun o => o.elim kkImpl Subtype.val
      have he : Function.Injective e := by
        rintro (_ | a) (_ | b) hab
        · rfl
        · have : k = (b : Fin n) := congrArg Fin.val hab
          exact absurd b.2 (by omega)
        · have : ((a : Fin n) : ℕ) = k := congrArg Fin.val hab
          exact absurd a.2 (by omega)
        · exact congrArg some (Subtype.ext hab)
      obtain ⟨β, R₁, hβ, hR₁⟩ := hCompInProof_10 M {l : Fin n // (l : ℕ) < k} {l : Fin n // (l : ℕ) < k} O (G h) (t ∘ e)
        (fun l => t l - α l) R (ht.1.comp e he) hR
      obtain ⟨R₂, hR₂⟩ := hAlg M _ _ O n h t e _ R₁ hq ht hn he hR₁
      refine ⟨Function.update α kkImpl β, R₂, fun j hj => ?_, finiteIndexInProof_11 hR₂ ?_ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
        · rw [Function.update_of_ne (fun h' => by rw [h'] at hj; exact lt_irrefl _ hj)]
          have hsize : G^[2 * (k + 1)] h = G^[2 * k] (G (G h)) := by
            rw [show 2 * (k + 1) = 2 * k + 2 by ring, Function.iterate_add_apply]
            rfl
          rw [hsize]
          exact htriImpl j hj
        · have hj' : j = kkImpl := Fin.ext hj
          subst hj'
          rw [Function.update_self]
          exact algOfSize (hG.powBoundInProof_6 (i := 2) (by omega) le_rfl) hβ
      · intro x hx
        let φ : {l : Fin n // (l : ℕ) < k + 1} → Option {l : Fin n // (l : ℕ) < k} :=
          fun l => if hl : (l : ℕ) < k then some ⟨l, hl⟩ else none
        have hEqInProof_44 : ∀ l, e (φ l) = l := by
          intro l
          simp only [φ]
          split_ifs with hl
          · rfl
          · show kkImpl = (l : Fin n)
            exact Fin.ext (show k = ((l : Fin n) : ℕ) by have := l.2; omega)
        have hφ : Function.Injective φ := fun l m hlm => Subtype.ext (by rw [← hEqInProof_44 l, ← hEqInProof_44 m, hlm])
        have hcomp : (t ∘ e) ∘ φ = fun l : {l : Fin n // (l : ℕ) < k + 1} => t l := by
          funext l
          simp only [Function.comp_apply, hEqInProof_44]
        exact algOfSize_66 hφ (hcomp ▸ hx)
      · rintro (_ | m)
        · refine ⟨⟨kkImpl, Nat.lt_succ_self k⟩, ?_⟩
          show (t ∘ e) none - β = t kkImpl - Function.update α kkImpl β kkImpl
          rw [Function.update_self]
          rfl
        · refine ⟨⟨m, Nat.lt_succ_of_lt m.2⟩, ?_⟩
          have hm : (m : Fin n) ≠ kkImpl := fun h' =>
            absurd (congrArg Fin.val h') (show ((m : Fin n) : ℕ) ≠ k from m.2.ne)
          show t m - α m = t m - Function.update α kkImpl β m
          rw [Function.update_of_ne hm]
  obtain ⟨α, R, htriImpl, hR⟩ := binaryPolynomialLam n le_rfl g
  refine ⟨α, R, fun j => ?_, finiteIndexInProof_11 hR (fun x hx => ?_) fun l => ⟨l, rfl⟩⟩
  · have hsize : G^[2 * n] g ≤ G' g :=
      (hG.powBoundInProof_6 (by omega) le_rfl).trans (hG' g)
    refine algOfSize_66 (φ := fun l : Set.Iio j => (⟨l, Set.mem_Iio.1 l.2⟩ : {l : Fin n // (l : ℕ) < j}))
      (fun l m hlm => Subtype.ext (congrArg Subtype.val hlm)) ?_
    exact algOfSize hsize (htriImpl j j.isLt)
  · exact algOfSize_66 (φ := fun j : Fin n => (⟨j, j.isLt⟩ : {l : Fin n // (l : ℕ) < n}))
      (fun l m hlm => congrArg Subtype.val hlm) hx

end Arithmetic.TowerFactorials
