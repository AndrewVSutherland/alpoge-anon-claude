import P.CurvesOverFunctionFields.AdelicNormedSpaces.CutOutInWeight
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Pair

open Module

namespace HheadAddSubAddRightTheory

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

theorem powMem (hL : CardInjectiveSupportMonomialPrimes) (P : PlaceImpl k F) {a : F} (ha : P.oneLeFinrank 0 a) (m : ℕ) :
    P.oneLeFinrank 0 (a ^ m) := by
  induction m with
  | zero => exact Or.inr (by rw [pow_zero, P.valuationIdentityIffExp hL.unfoldVAdd])
  | succ m ih => simpa [pow_succ] using P.algebraMapInProof_3 hL.unfoldVAdd ih ha

theorem valueEqZero_926 (hL : CardInjectiveSupportMonomialPrimes) {s s' : F} {Γ : Finset (PlaceImpl k F)} {W : Submodule k F}
    (hΓ : ∀ P ∈ Γ, P.valuationIdentity s = 1 ∧ P.valuationIdentity s' = 0) (hs' : s' ≠ 0)
    (hW : ∀ w ∈ W, (∀ P ∈ Γ, P.oneLeFinrank 0 w) ∧ ((∀ P ∈ Γ, P.oneLeFinrank 1 w) → w = 0))
    (n : ℕ) (w : Fin (n + 1) → F) (hw : ∀ i, w i ∈ W)
    (h : ∑ i : Fin (n + 1), s ^ (i : ℕ) * s' ^ (n - i) * w i = 0) : w 0 = 0 := by
  have hM := hL.unfoldVAdd
  refine (hW _ (hw 0)).2 fun P hP => ?_
  obtain ⟨h1, h0⟩ := hΓ P hP
  have hs1 : P.oneLeFinrank 1 s := Or.inr h1.ge
  have hs0 : P.oneLeFinrank 0 s := P.leTransInProof (by norm_num) hs1
  have hFinitePlaceIdentity_2 : P.oneLeFinrank 0 s' := Or.inr h0.ge
  rw [Fin.sum_univ_succ] at h
  simp only [Fin.val_zero, pow_zero, one_mul, Nat.sub_zero, Fin.val_succ] at h
  have hrestImpl : P.oneLeFinrank 1 (∑ i : Fin n, s ^ ((i : ℕ) + 1) * s' ^ (n - ((i : ℕ) + 1)) * w i.succ) := by
    refine P.sumMembership hL.addValuationWithTop _ 1 _ fun i _ => ?_
    have hp : P.oneLeFinrank (0 + 1) (s ^ (i : ℕ) * s) := P.algebraMapInProof_3 hM (powMem hL P hs0 _) hs1
    rw [← pow_succ] at hp
    have := P.algebraMapInProof_3 hM (P.algebraMapInProof_3 hM hp (powMem hL P hFinitePlaceIdentity_2 (n - ((i : ℕ) + 1))))
      ((hW _ (hw i.succ)).1 P hP)
    exact P.leTransInProof (by norm_num) this
  have hhead : P.oneLeFinrank 1 (s' ^ n * w 0) := by
    rw [eq_neg_of_add_eq_zero_left h]
    exact P.unfoldMapNeg hM hrestImpl
  by_cases hw0 : w 0 = 0
  · exact Or.inl hw0
  rcases hhead with hz | hz
  · exact absurd hz (mul_ne_zero (pow_ne_zero _ hs') hw0)
  refine Or.inr ?_
  rw [hM k F P _ _ (pow_ne_zero _ hs') hw0, P.orderIdentity_3 hM hs', h0, mul_zero, zero_add] at hz
  exact hz

theorem valueEqZero_854 (hL : CardInjectiveSupportMonomialPrimes) {s s' : F} {Γ : Finset (PlaceImpl k F)} {W : Submodule k F}
    (hΓ : ∀ P ∈ Γ, P.valuationIdentity s = 1 ∧ P.valuationIdentity s' = 0) (hs : s ≠ 0) (hs' : s' ≠ 0)
    (hW : ∀ w ∈ W, (∀ P ∈ Γ, P.oneLeFinrank 0 w) ∧ ((∀ P ∈ Γ, P.oneLeFinrank 1 w) → w = 0)) (n : ℕ) :
    ∀ w : Fin (n + 1) → F, (∀ i, w i ∈ W) →
      ∑ i : Fin (n + 1), s ^ (i : ℕ) * s' ^ (n - i) * w i = 0 → ∀ i, w i = 0 := by
  induction n with
  | zero =>
    intro w hw h i
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact valueEqZero_926 hL hΓ hs' hW 0 w hw h
  | succ n ih =>
    intro w hw h
    have h0 := valueEqZero_926 hL hΓ hs' hW (n + 1) w hw h
    rw [Fin.sum_univ_succ, h0, mul_zero, zero_add] at h
    have hsum : s * ∑ i : Fin (n + 1), s ^ (i : ℕ) * s' ^ (n - i) * w i.succ = 0 := by
      rw [Finset.mul_sum, ← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.val_succ, Nat.add_sub_add_right, pow_succ]
      ring
    have hrestImpl := ih (fun i => w i.succ) (fun i => hw _) ((mul_eq_zero.mp hsum).resolve_left hs)
    intro i
    exact Fin.cases h0 hrestImpl i

def homOfLEImpl (s s' : F) (W : Submodule k F) (n : ℕ) : (Fin (n + 1) → W) →ₗ[k] F where
  toFun w := ∑ i : Fin (n + 1), s ^ (i : ℕ) * s' ^ (n - i) * (w i : F)
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum]

end HheadAddSubAddRightTheory

open HheadAddSubAddRightTheory in
theorem hsInjective : TowerConstantsFinrankCondition := by
  intro hL k F _ _ _ _ s s' Γ W n hs hs' hΓ hWfImpl hW
  have hinj : Function.Injective (homOfLEImpl s s' W n) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    change ∑ i : Fin (n + 1), s ^ (i : ℕ) * s' ^ (n - i) * (w i : F) = 0 at hw
    have h0 := valueEqZero_854 hL hΓ hs hs' hW n (fun i => (w i : F)) (fun i => (w i).2) hw
    funext i
    exact Subtype.ext (h0 i)
  have hmem : ∀ x ∈ ({s, s'} : Set F), x ∈ Submodule.span k {s, s'} := fun x hx =>
    Submodule.subset_span hx
  have hrange : LinearMap.range (homOfLEImpl s s' W n) ≤
      (Submodule.span k {s, s'} ^ n * W : Submodule k F) := by
    rintro _ ⟨w, rfl⟩
    change ∑ i : Fin (n + 1), s ^ (i : ℕ) * s' ^ (n - i) * (w i : F) ∈ _
    refine Submodule.sum_mem _ fun i _ => Submodule.mul_mem_mul ?_ (w i).2
    have hp := Submodule.mul_mem_mul
      (Submodule.pow_mem_pow _ (hmem s (by simp)) (i : ℕ))
      (Submodule.pow_mem_pow _ (hmem s' (by simp)) (n - i))
    rwa [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp i.2)] at hp
  have : Module.Finite k (Submodule.span k {s, s'} ^ n * W : Submodule k F) :=
    Module.Finite.iff_fg.mpr ((Submodule.FG.pow (Submodule.fg_span (Set.toFinite _)) n).mul
      (Module.Finite.iff_fg.mp hWfImpl))
  calc (n + 1) * finrank k W = finrank k (Fin (n + 1) → W) := by
        simp [Module.finrank_pi_fintype]
    _ = finrank k (LinearMap.range (homOfLEImpl s s' W n)) :=
        (LinearMap.finrank_range_of_inj hinj).symm
    _ ≤ _ := Submodule.finrank_mono hrange

end Arithmetic.FunctionFieldCurves.Pair
