module
public import P.BinaryFormInterpolation.BinaryFormHeights.ToFSub

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry
namespace IsGaloisSubTheory
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {k : ℕ}

namespace ClogOfOneLtClogOneRightTheory

def inrInProof_14 (h : SubmoduleMaskElimMaskData L) (q : ℕ) {r : ℕ} (x : Fin (r - q) → h.W.M.W) : Fin r → h.W.M.W :=
  fun j => if hj : q ≤ (j : ℕ) then x ⟨j - q, by have := j.isLt; omega⟩ else 0

open Polynomial in
theorem arithmeticActionEqInr (q r : ℕ) (x : Fin (r - q) → h.W.M.W) :
    ArithmeticProofFramework.arithmeticAction h.W.M.W (toF (𝔽 := L) (BinaryForms.polyMulMatrix (X ^ q : (𝓞 L)[X]) (r - q) r)) x = inrInProof_14 h q x := by
  funext j
  rw [ArithmeticProofFramework.arithmeticActionEqSum]
  simp only [toF, Matrix.map_apply, BinaryForms.polyMulMatrix, ← pow_add, Polynomial.coeff_X_pow]
  unfold inrInProof_14
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨(j : ℕ) - q, by have := j.isLt; omega⟩]
    · have e : (j : ℕ) = q + ((j : ℕ) - q) := by omega
      simp only [Fin.val_mk]
      rw [if_pos e]
      simp
    · intro b _ hb
      have : (j : ℕ) ≠ q + (b : ℕ) := by
        intro e
        apply hb
        ext
        simp only
        omega
      simp [this]
    · simp
  · apply Finset.sum_eq_zero
    intro i _
    have : (j : ℕ) ≠ q + (i : ℕ) := by omega
    simp [this]

theorem arithmeticActionToF {e : ℕ} (he : 0 < e) (x : Fin e → h.W.M.W) :
    ArithmeticProofFramework.arithmeticAction h.W.M.W (toF (𝔽 := L) (BinaryForms.coordImpl (𝓞 L) e 0)) x = fun _ => x ⟨0, he⟩ := by
  funext u
  rw [ArithmeticProofFramework.arithmeticActionEqSum]
  simp only [toF, Matrix.map_apply, BinaryForms.coordImpl]
  rw [Finset.sum_eq_single ⟨0, he⟩]
  · simp
  · intro b _ hb
    have : (b : ℕ) ≠ 0 := fun e => hb (Fin.ext e)
    simp [this]
  · simp

theorem inrIff_9 {q r : ℕ} {G : h.W.M.Sub (Fin r)} {x : Fin (r - q) → h.W.M.W} :
    x ∈ (subInProof_59 h q G).1 ↔ inrInProof_14 h q x ∈ G.1 := by
  unfold subInProof_59
  rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, arithmeticActionEqInr]

theorem iffUnfoldEvalDistinct {i r : ℕ} (hi : i < r) {G : h.W.M.Sub (Fin r)} {c : Unit → h.W.M.W} :
    c ∈ (subInProof_27 h i G).1 ↔ ∃ g ∈ G.1, (∀ j : Fin r, (j : ℕ) < i → g j = 0) ∧ g ⟨i, hi⟩ = c () := by
  unfold subInProof_27
  rw [SubmoduleSystem.Sub.specIffTop]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [inrIff_9] at hx
    refine ⟨inrInProof_14 h i x, hx, fun j hj => ?_, ?_⟩
    · simp [inrInProof_14, not_le.mpr hj]
    · rw [arithmeticActionToF (by omega)]
      simp [inrInProof_14]
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨fun j => g ⟨i + j, by have := j.isLt; omega⟩, ?_, ?_⟩
    · rw [inrIff_9]
      convert hg using 1
      funext j
      unfold inrInProof_14
      split_ifs with hj
      · exact congrArg g (Fin.ext (show i + ((j : ℕ) - i) = (j : ℕ) by omega))
      · exact (h0 j (by omega)).symm
    · rw [arithmeticActionToF (by omega)]
      funext u
      simpa using hc

theorem arithmeticActionIdentity_15 {κ κ' : Type} [Fintype κ] [DecidableEq κ'] (σ : κ ≃ κ') (x : κ → h.W.M.W) :
    ArithmeticProofFramework.arithmeticAction h.W.M.W (reindexMatrix L σ) x = x ∘ σ.symm := by
  funext k'
  rw [ArithmeticProofFramework.arithmeticActionEqSum, Finset.sum_eq_single (σ.symm k')]
  · simp [reindexMatrix]
  · intro b _ hb
    have : σ b ≠ k' := fun e => hb (by rw [← e]; simp)
    simp [reindexMatrix, this]
  · simp

theorem iffSub {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ'] (σ : κ ≃ κ') {S : h.W.M.Sub κ}
    {y : κ' → h.W.M.W} : y ∈ (S.map (reindexMatrix L σ)).1 ↔ y ∘ σ ∈ S.1 := by
  rw [SubmoduleSystem.Sub.specIffTop]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [arithmeticActionIdentity_15]
    convert hx using 1
    funext i
    simp
  · intro hy
    refine ⟨y ∘ σ, hy, ?_⟩
    rw [arithmeticActionIdentity_15]
    funext k'
    simp

theorem arithmeticActionCastRingHom {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (x : κ' → h.W.M.W) :
    ArithmeticProofFramework.arithmeticAction h.W.M.W ((inclRightMatrix κ κ').map (Int.castRingHom L)) x = Sum.elim (0 : κ → h.W.M.W) x := by
  funext j
  rw [ArithmeticProofFramework.arithmeticActionEqSum]
  rcases j with i | k'
  · simp [inclRightMatrix]
  · simp [inclRightMatrix]

theorem arithmeticActionEqInl {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (x : κ ⊕ κ' → h.W.M.W) :
    ArithmeticProofFramework.arithmeticAction h.W.M.W ((projLeftMatrix κ κ').map (Int.castRingHom L)) x = x ∘ Sum.inl := by
  funext i
  rw [ArithmeticProofFramework.arithmeticActionEqSum, Fintype.sum_sum_type]
  simp [projLeftMatrix]

theorem flatIffElim {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] {S : h.W.M.Sub (κ ⊕ κ')}
    {x : κ' → h.W.M.W} : x ∈ (S.comap ((inclRightMatrix κ κ').map (Int.castRingHom L))).1 ↔ Sum.elim (0 : κ → h.W.M.W) x ∈ S.1 := by
  rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, arithmeticActionCastRingHom]

theorem castRingHomIffElim {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] {S : h.W.M.Sub (κ ⊕ κ')}
    {y : κ → h.W.M.W} : y ∈ (S.map ((projLeftMatrix κ κ').map (Int.castRingHom L))).1 ↔ ∃ z, Sum.elim y z ∈ S.1 := by
  rw [SubmoduleSystem.Sub.specIffTop]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x ∘ Sum.inr, ?_⟩
    rw [arithmeticActionEqInl, Sum.elim_comp_inl_inr]
    exact hx
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, by rw [arithmeticActionEqInl]; rfl⟩

def zMod_72 (a r : ℕ) (ha : a ≤ r) : Fin a ⊕ Fin (r - a) ≃ Fin r :=
  finSumFinEquiv.trans (finCongr (by omega))

theorem inlIdentity_49 {a r : ℕ} (ha : a ≤ r) (i : Fin a) :
    zMod_72 a r ha (.inl i) = ⟨i, by have := i.isLt; omega⟩ := by
  ext
  simp [zMod_72]

theorem inrEqAdd_2 {a r : ℕ} (ha : a ≤ r) (k : Fin (r - a)) :
    zMod_72 a r ha (.inr k) = ⟨a + k, by have := k.isLt; omega⟩ := by
  ext
  simp [zMod_72]

theorem inlIdentity_41 {a r : ℕ} (ha : a ≤ r) (j : Fin r) (hj : (j : ℕ) < a) :
    (zMod_72 a r ha).symm j = .inl ⟨j, hj⟩ := by
  rw [Equiv.symm_apply_eq, inlIdentity_49]

theorem flatIdentity_10 {a r : ℕ} (ha : a ≤ r) (G : h.W.M.Sub (Fin r)) :
    (G.map (reindexMatrix L (zMod_72 a r ha).symm)).comap ((inclRightMatrix (Fin a) (Fin (r - a))).map (Int.castRingHom L)) =
      subInProof_59 h a G := by
  refine SubmoduleSystem.Sub.ext fun x => ?_
  rw [flatIffElim, iffSub, inrIff_9]
  suffices e : (Sum.elim (0 : Fin a → h.W.M.W) x ∘ (zMod_72 a r ha).symm) = inrInProof_14 h a x by rw [e]
  funext j
  obtain ⟨p, rfl⟩ := (zMod_72 a r ha).surjective j
  rcases p with i | k
  · have := i.isLt
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Pi.zero_apply]
    simp only [inlIdentity_49, inrInProof_14]
    rw [dif_neg (show ¬ a ≤ (i : ℕ) from not_le.mpr this)]
  · simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
    simp only [inrEqAdd_2, inrInProof_14]
    rw [dif_pos (by simp)]
    exact (congrArg x (Fin.ext (show a + (k : ℕ) - a = (k : ℕ) by omega))).symm

theorem matrixIdentity_508 {a r i : ℕ} (ha : a ≤ r) (hi : i < a) (G : h.W.M.Sub (Fin r)) :
    subInProof_27 h i ((G.map (reindexMatrix L (zMod_72 a r ha).symm)).map ((projLeftMatrix (Fin a) (Fin (r - a))).map
      (Int.castRingHom L))) = subInProof_27 h i G := by
  refine SubmoduleSystem.Sub.ext fun c => ?_
  rw [iffUnfoldEvalDistinct hi, iffUnfoldEvalDistinct (by omega)]
  constructor
  · rintro ⟨g, hg, h0, hc⟩
    rw [castRingHomIffElim] at hg
    obtain ⟨z, hz⟩ := hg
    rw [iffSub] at hz
    refine ⟨_, hz, fun j hj => ?_, ?_⟩
    · simp only [Function.comp_apply, inlIdentity_41 ha j (by omega), Sum.elim_inl]
      exact h0 _ hj
    · simp only [Function.comp_apply, inlIdentity_41 ha ⟨i, (by omega : i < r)⟩ hi, Sum.elim_inl]
      exact hc
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨g ∘ zMod_72 a r ha ∘ Sum.inl, ?_, fun j hj => ?_, ?_⟩
    · rw [castRingHomIffElim]
      refine ⟨g ∘ zMod_72 a r ha ∘ Sum.inr, ?_⟩
      rw [iffSub]
      convert hg using 1
      funext j
      obtain ⟨p, rfl⟩ := (zMod_72 a r ha).surjective j
      rcases p with i | k <;> simp
    · simp only [Function.comp_apply, inlIdentity_49]
      exact h0 _ hj
    · simp only [Function.comp_apply, inlIdentity_49]
      exact hc

theorem addIdentity_302 {a r j : ℕ} (ha : a ≤ r) (hj : j < r - a) (G : h.W.M.Sub (Fin r)) :
    subInProof_27 h j (subInProof_59 h a G) = subInProof_27 h (a + j) G := by
  refine SubmoduleSystem.Sub.ext fun c => ?_
  rw [iffUnfoldEvalDistinct hj, iffUnfoldEvalDistinct (by omega)]
  constructor
  · rintro ⟨f, hf, h0, hc⟩
    rw [inrIff_9] at hf
    refine ⟨_, hf, fun t ht => ?_, ?_⟩
    · unfold inrInProof_14
      split_ifs with h'
      · exact h0 _ (by simp only; omega)
      · rfl
    · unfold inrInProof_14
      rw [dif_pos (by simp)]
      refine (congrArg f (Fin.ext ?_)).trans hc
      show a + j - a = j
      omega
  · rintro ⟨g, hg, h0, hc⟩
    refine ⟨fun t => g ⟨a + t, by have := t.isLt; omega⟩, ?_, fun t ht => h0 _ (by simp only; omega), ?_⟩
    · rw [inrIff_9]
      convert hg using 1
      funext t
      unfold inrInProof_14
      split_ifs with h'
      · exact congrArg g (Fin.ext (show a + ((t : ℕ) - a) = (t : ℕ) by omega))
      · exact (h0 t (by omega)).symm
    · exact hc

theorem finOneEquivIdentity (G : h.W.M.Sub (Fin 1)) : subInProof_27 h 0 G = G.map (reindexMatrix L finOneEquiv) := by
  refine SubmoduleSystem.Sub.ext fun c => ?_
  rw [iffUnfoldEvalDistinct (by norm_num), iffSub]
  constructor
  · rintro ⟨g, hg, -, hc⟩
    convert hg using 1
    funext j
    rw [Fin.fin_one_eq_zero j]
    exact hc.symm
  · intro hc
    exact ⟨_, hc, fun j hj => absurd hj (Nat.not_lt_zero _), rfl⟩

theorem cardLeComapSubmodule {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (S : h.W.M.Sub (κ ⊕ κ')) (hS : h.W.IsStepGenerated S) :
    h.onePoint S - Fintype.card (κ ⊕ κ') * Real.log 2 ≤
      h.onePoint (S.comap ((inclRightMatrix κ κ').map (Int.castRingHom L))) +
        h.onePoint (S.map ((projLeftMatrix κ κ').map (Int.castRingHom L))) := by
  have hc := h.matrixLeComapSubmodule S hS
  have key : ∀ X : ℝ, 0 ≤ X → h.onePoint S - Fintype.card (κ ⊕ κ') * Real.log 2 ≤
      h.onePoint S + X - Fintype.card (κ ⊕ κ') * Real.log 2 := fun X hX => by linarith
  refine le_trans (key _ (div_nonneg ?_ (Nat.cast_nonneg _))) hc
  exact tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg

theorem clogLeRange_2 {r : ℕ} {G : h.W.M.Sub (Fin r)} (hG : h.W.IsStepGenerated G) :
    h.onePoint G - r * Nat.clog 2 r * Real.log 2 ≤ ∑ i ∈ Finset.range r, h.onePoint (subInProof_27 h i G) := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  rcases Nat.lt_or_ge r 2 with hr | hr
  · obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · simpa using h.valueNonpos_2 G hG
    · simp only [Nat.cast_one, Nat.clog_one_right, Nat.cast_zero, mul_zero, zero_mul, sub_zero,
        Finset.sum_range_one]
      rw [finOneEquivIdentity, h.matrixIdentity_135 _ _            hG]
  · set a := (r + 1) / 2 with ha
    have completionEqZero : a ≤ r := by omega
    have ha1Impl : a < r := by omega
    have hb : r - a ≤ a := by omega
    have hb1 : r - a < r := by omega
    have hG' : h.W.IsStepGenerated (G.map (reindexMatrix L (zMod_72 a r completionEqZero).symm)) := SubmoduleSystem.GeneratedBy.map _ hG
    have hdegImpl : h.onePoint (G.map (reindexMatrix L (zMod_72 a r completionEqZero).symm)) = h.onePoint G := h.matrixIdentity_135 _ _ hG
    have hCutEqMin := cardLeComapSubmodule _ hG'
    have hcard : (Fintype.card (Fin a ⊕ Fin (r - a)) : ℝ) = r := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' completionEqZero]
    rw [flatIdentity_10, hdegImpl, hcard] at hCutEqMin
    have h1 := ih a ha1Impl (G := (G.map (reindexMatrix L (zMod_72 a r completionEqZero).symm)).map
      ((projLeftMatrix (Fin a) (Fin (r - a))).map (Int.castRingHom L))) (SubmoduleSystem.GeneratedBy.map _ hG')
    have h2 := ih (r - a) hb1 (G := subInProof_59 h a G) (SubmoduleSystem.GeneratedBy.comap _ hG)
    have hs1 : ∑ i ∈ Finset.range a, h.onePoint (subInProof_27 h i ((G.map (reindexMatrix L (zMod_72 a r completionEqZero).symm)).map
        ((projLeftMatrix (Fin a) (Fin (r - a))).map (Int.castRingHom L)))) =
        ∑ i ∈ Finset.range a, h.onePoint (subInProof_27 h i G) :=
      Finset.sum_congr rfl fun i hi => by rw [matrixIdentity_508 completionEqZero (Finset.mem_range.1 hi)]
    have hs2Impl : ∑ j ∈ Finset.range (r - a), h.onePoint (subInProof_27 h j (subInProof_59 h a G)) =
        ∑ j ∈ Finset.range (r - a), h.onePoint (subInProof_27 h (a + j) G) :=
      Finset.sum_congr rfl fun j hj => by rw [addIdentity_302 completionEqZero (Finset.mem_range.1 hj)]
    have hsplit := Finset.sum_range_add (fun i => h.onePoint (subInProof_27 h i G)) a (r - a)
    rw [Nat.add_sub_cancel' completionEqZero] at hsplit
    rw [hs1] at h1
    rw [hs2Impl] at h2
    rw [hsplit]
    have logInProof_162 : Nat.clog 2 r = Nat.clog 2 a + 1 := by
      rw [Nat.clog_of_one_lt (by norm_num) (by omega)]
      congr 2
    have hClogEqClogMonoRight : Nat.clog 2 (r - a) ≤ Nat.clog 2 a := Nat.clog_mono_right _ hb
    have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hCastSubIdentity : (r : ℝ) = a + ((r - a : ℕ) : ℝ) := by rw [Nat.cast_sub completionEqZero]; ring
    have hmono : ((r - a : ℕ) : ℝ) * (Nat.clog 2 (r - a) : ℝ) * Real.log 2 ≤
        ((r - a : ℕ) : ℝ) * (Nat.clog 2 a : ℝ) * Real.log 2 := by
      have : (Nat.clog 2 (r - a) : ℝ) ≤ Nat.clog 2 a := by exact_mod_cast hClogEqClogMonoRight
      have h0 : (0 : ℝ) ≤ ((r - a : ℕ) : ℝ) := Nat.cast_nonneg _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h0) hL.le
    have hexpImpl : (r : ℝ) * (Nat.clog 2 r : ℝ) * Real.log 2 =
        r * Real.log 2 + a * (Nat.clog 2 a : ℝ) * Real.log 2 +
          ((r - a : ℕ) : ℝ) * (Nat.clog 2 a : ℝ) * Real.log 2 := by
      rw [logInProof_162]
      push_cast
      rw [hCastSubIdentity]
      ring
    linarith

end ClogOfOneLtClogOneRightTheory

open ClogOfOneLtClogOneRightTheory in
theorem clogLeRange : ∃ c : ℝ, 0 ≤ c ∧ ∀ {r q : ℕ}, q ≤ r → ∀ {G : h.W.M.Sub (Fin r)}, h.W.IsStepGenerated G →
    h.onePoint G - c * ((r : ℝ) * (1 + (Nat.clog 2 r : ℝ)) * Real.log 2) ≤
      ∑ i ∈ Finset.range q, h.onePoint (subInProof_27 h i G) + h.onePoint (subInProof_59 h q G) := by
  refine ⟨1, zero_le_one, ?_⟩
  intro r q hq G hG
  rw [one_mul]
  have hG' : h.W.IsStepGenerated (G.map (reindexMatrix L (zMod_72 q r hq).symm)) := SubmoduleSystem.GeneratedBy.map _ hG
  have hdegImpl : h.onePoint (G.map (reindexMatrix L (zMod_72 q r hq).symm)) = h.onePoint G := h.matrixIdentity_135 _ _ hG
  have hCutEqMin := cardLeComapSubmodule _ hG'
  have hcard : (Fintype.card (Fin q ⊕ Fin (r - q)) : ℝ) = r := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_sub_cancel' hq]
  rw [flatIdentity_10, hdegImpl, hcard] at hCutEqMin
  have h1 := clogLeRange_2 (SubmoduleSystem.GeneratedBy.map ((projLeftMatrix (Fin q) (Fin (r - q))).map (Int.castRingHom L)) hG')
  have hs1 : ∑ i ∈ Finset.range q, h.onePoint (subInProof_27 h i ((G.map (reindexMatrix L (zMod_72 q r hq).symm)).map
      ((projLeftMatrix (Fin q) (Fin (r - q))).map (Int.castRingHom L)))) =
      ∑ i ∈ Finset.range q, h.onePoint (subInProof_27 h i G) :=
    Finset.sum_congr rfl fun i hi => by rw [matrixIdentity_508 hq (Finset.mem_range.1 hi)]
  rw [hs1] at h1
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have logInProof_162 : (Nat.clog 2 q : ℝ) ≤ Nat.clog 2 r := by exact_mod_cast Nat.clog_mono_right _ hq
  have hqr : (q : ℝ) ≤ r := by exact_mod_cast hq
  have hmono : (q : ℝ) * (Nat.clog 2 q : ℝ) * Real.log 2 ≤ r * (Nat.clog 2 r : ℝ) * Real.log 2 := by
    have h0Impl : (0 : ℝ) ≤ Nat.clog 2 q := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul hqr logInProof_162 h0Impl (Nat.cast_nonneg _)) hL.le
  have hexpImpl : (r : ℝ) * (1 + (Nat.clog 2 r : ℝ)) * Real.log 2 =
      r * Real.log 2 + r * (Nat.clog 2 r : ℝ) * Real.log 2 := by ring
  linarith

end IsGaloisSubTheory
end ZeroFreeHalfPlane.Field
