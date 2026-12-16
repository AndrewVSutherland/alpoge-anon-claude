module
public import P.Framework.DyadicCycleBound.SparseCompaction.Count

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition normedFieldEqNorm valuationLeOne kIdentity powStrictBound injectiveInProof sumIdentity)
open Fintype (card)
noncomputable section
namespace CardNatAbsCondition
variable {T : ℕ}

def mvPolynomialIdentity (T i : ℕ) : zMod T := fun j => if j.1 = i then 1 else 0

lemma addEqZero_14 (i : ℕ) : mvPolynomialIdentity T i + mvPolynomialIdentity T i = 0 := by
  funext j
  exact CharTwo.add_self_eq_zero _

def zMod_155 (c : zMod T → ℕ) : ℕ → zMod T → ℕ
  | 0, g => c g
  | i + 1, g => zMod_155 c i g + zMod_155 c i (g + mvPolynomialIdentity T i)

variable {c : zMod T → ℕ} {m : ℕ}

lemma powBoundInProof_730 (h : ∀ g, c g ≤ m) : ∀ i g, zMod_155 c i g ≤ 2 ^ i * m
  | 0, g => by simpa [zMod_155] using h g
  | i + 1, g => by
    rw [zMod_155, pow_succ, mul_right_comm, mul_two]
    exact add_le_add (powBoundInProof_730 h i g) (powBoundInProof_730 h i _)

lemma sumIdentity_391 : ∀ i, ∑ g, zMod_155 c i g = 2 ^ i * ∑ g, c g
  | 0 => by simp [zMod_155]
  | i + 1 => by
    simp only [zMod_155, sum_add_distrib]
    rw [Fintype.sum_equiv (Equiv.addRight (mvPolynomialIdentity T i)) (fun x => zMod_155 c i (x + mvPolynomialIdentity T i)) (zMod_155 c i)
      fun _ => rfl, sumIdentity_391 i]
    ring

lemma addIdentity_481 : ∀ i j, j < i → ∀ g, zMod_155 c i (g + mvPolynomialIdentity T j) = zMod_155 c i g
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | i + 1, j, h, g => by
    rcases (Nat.lt_succ_iff.1 h).eq_or_lt with rfl | h
    · rw [zMod_155, zMod_155, add_assoc, addEqZero_14, add_zero, add_comm]
    · rw [zMod_155, zMod_155, addIdentity_481 i j h, add_right_comm, addIdentity_481 i j h]

lemma singleInductionOnEq (h : ∀ j < T, ∀ g, c (g + mvPolynomialIdentity T j) = c g) (g) : c g = c 0 := by
  have hu (i : Fin T) : Pi.single i 1 = mvPolynomialIdentity T i := by
    funext j
    simp [mvPolynomialIdentity, Pi.single_apply, Fin.ext_iff, eq_comm]
  have := @cNeAlgebraMap_2 Val.aevalEqZero_2 T (fun g => adjoinEqTop (c g = c 0)) (fun g i => by
    simp only [hu, h i i.2]) g
  simpa [adjoinEqTop] using this

lemma sumIdentity_276 (g) : zMod_155 c T g = ∑ g, c g := by
  have hc := singleInductionOnEq (c := zMod_155 c T) (fun j hj g => addIdentity_481 T j hj g)
  have := sumIdentity_391 (c := c) T
  simp only [hc, sum_const, card_univ, smul_eq_mul] at this
  rw [hc]
  simpa [zMod] using this

lemma succIff (r : zMod T → Fin (T + 1) → ℕ) : (∀ g i, r g i = zMod_155 c i g) ↔
    ∀ g, r g 0 = c g ∧ ∀ i : Fin T, r g i.succ = r g i.castSucc + r (g + mvPolynomialIdentity T i) i.castSucc := by
  refine ⟨fun h g => ⟨by simp [h, zMod_155], fun i => by simp [h, zMod_155]⟩, fun h g i => ?_⟩
  induction i using Fin.induction generalizing g with
  | zero => simpa [zMod_155] using (h g).1
  | succ i ih => rw [(h g).2 i, ih, ih]; simp [zMod_155]

variable [Val] {ι J : Type} [Fintype J]

lemma sumGt_46 {a : (ι → F) → J → F} (ha : ∀ j, CompCondition (a · j)) {σ : ℕ} (hσ : σ < 2 ^ (2 * T + 1))
    (hJImpl : card J ≤ 2 ^ T) : subalgebraInProof_7 (100 * (card J + (T + 1) ^ 2)) fun x : zMod T → ι → F =>
      adjoinEqTop (∑ g, wt (a (x g)) ≤ σ) := by
  set w := 2 * T + 1 with hw
  let B := Fin (T + 1) × Fin w
  let R (y : zMod T × (ι ⊕ B) → F) (h : zMod T) (i : Fin (T + 1)) : Fin w → F := fun k => y (h, .inr (i, k))
  have : Nonempty (zMod T × (ι ⊕ B)) := ⟨(0, .inr (0, 0))⟩
  have hR (h i) : ∀ k, CompCondition fun y : zMod T × (ι ⊕ B) → F => R y h i k := fun k => ⟨(h, .inr (i, k)), id, fun _ => rfl⟩
  have hK (v : F) : CompCondition fun _ : zMod T × (ι ⊕ B) → F => v := ⟨(0, .inr (0, 0)), fun _ => v, fun _ => rfl⟩
  have ha' (j) : CompCondition fun y : zMod T × (ι ⊕ B) → F => a (fun i => y (0, .inl i)) j := by
    obtain ⟨i, φ, e⟩ := ha j
    exact ⟨(0, .inl i), φ, fun y => e _⟩
  have h1 := countImpl (a := fun y : zMod T × (ι ⊕ B) → F => a (fun i => y (0, .inl i))) ha' (hR 0 0)
  have h2 := submoduleGt (p := fun (i : Fin T) (y : zMod T × (ι ⊕ B) → F) =>
      normedFieldEqNorm (R y 0 i.succ) = normedFieldEqNorm (R y 0 i.castSucc) + normedFieldEqNorm (R y (mvPolynomialIdentity T i) i.castSucc) + (0 : F).val)
    fun i => submoduleGtAdd w (hR 0 i.castSucc) (hR (mvPolynomialIdentity T i) i.castSucc) (hR 0 i.succ) (hK 0)
  have h3 := submoduleSubmoduleGt_5.submoduleGt_7 w (a := fun y => R y 0 (Fin.last T)) (b := fun _ => valuationLeOne w σ)
    (hR 0 (Fin.last T)) (fun i => hK (valuationLeOne w σ i)) (hK 1) (hK 1)
  have hS := elimGt_2 (B := B) (prodGt_3 (T := T) (submoduleGt_3 h1 (submoduleGt_3 h2 h3)))
  refine submoduleArg hS ?_ fun x => ?_
  · simp only [B, Fintype.card_prod, Fintype.card_fin, w]
    nlinarith
  · simp only [prodIdentity, R, Sum.elim_inr, Sum.elim_inl, add_zero, ZMod.val_zero, true_iff, and_true,
      kIdentity hσ]
    set c : zMod T → ℕ := fun g => wt (a (x g)) with hc
    have hf (i : Fin (T + 1)) (g) : zMod_155 c i g < 2 ^ w := by
      refine (powBoundInProof_730 (m := card J) (fun g => eNNRealLeMul _) i g).trans_lt ?_
      calc 2 ^ (i : ℕ) * card J ≤ 2 ^ T * 2 ^ T :=
            Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (Nat.lt_succ_iff.1 i.2)) hJImpl
        _ < 2 ^ w := by rw [← pow_add, hw]; exact Nat.pow_lt_pow_right one_lt_two (by omega)
    symm
    refine submoduleSubmoduleGt_5.sumEqCountP (fun g (p : B) => valuationLeOne w (zMod_155 c p.1 g) p.2) fun b => ⟨fun H => ?_, ?_⟩
    · have hr := (succIff (c := c) fun g i => normedFieldEqNorm fun k => b g (i, k)).2
        fun g => ⟨(H g).1, fun i => (H g).2.1 i⟩
      refine ⟨funext fun g => funext fun p => congrFun (aIdentity_2 (hr g p.1)) p.2, ?_⟩
      have := (H 0).2.2
      rw [hr, Fin.val_last, sumIdentity_276] at this
      exact le_iff_lt_or_eq.2 this
    · rintro ⟨rfl, hs⟩ g
      have hr (g) (i : Fin (T + 1)) : normedFieldEqNorm (valuationLeOne w (zMod_155 c i g)) = zMod_155 c i g := kIdentity (hf i g)
      have e := (succIff _).1 hr g
      have hl : normedFieldEqNorm (valuationLeOne w (zMod_155 c T g)) ≤ σ := (hr g (Fin.last T)).trans_le (by rw [Fin.val_last, sumIdentity_276]; exact hs)
      exact ⟨e.1, e.2, Nat.lt_or_eq_of_le hl⟩

lemma sqrtLeAdd {a : (ι → F) → J → F} (ha : ∀ j, CompCondition (a · j)) (σ : ℕ) (hJImpl : card J ≤ 2 ^ T) :
    subalgebraInProof_7 (100 * (card J + (T + 1) ^ 2)) fun x : zMod T → ι → F => adjoinEqTop (∑ g, wt (a (x g)) ≤ σ) := by
  by_cases hσ : σ < 2 ^ (2 * T + 1)
  · exact sumGt_46 ha hσ hJImpl
  refine submoduleArg (prodGt_3 (T := T) (oneGt (ι := zMod T × ι) (s := 100 * (card J + (T + 1) ^ 2))))
    le_rfl fun x => ?_
  rw [prod_const_one, oneIdentity_2]
  calc ∑ g, wt (a (x g)) ≤ ∑ _g : zMod T, card J := sum_le_sum fun g _ => eNNRealLeMul _
    _ = 2 ^ T * card J := by simp [zMod]
    _ ≤ 2 ^ T * 2 ^ T := Nat.mul_le_mul_left _ hJImpl
    _ ≤ σ := by rw [← pow_add]; exact (Nat.pow_le_pow_right two_pos (by omega)).trans (not_lt.1 hσ)

end CardNatAbsCondition
end
end ArithmeticProofFramework.DyadicCycleBound
