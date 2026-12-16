module
public import P.Framework.DyadicCycleBound.MatchingTransfer.CardMatrixCondition
public import P.Framework.DyadicCycleBound.MatchingTransfer.BoxProdProdType

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.MatrixTranslateIsSymmPhaseCases
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Comp (CompCondition)
open Fintype (card)
noncomputable section

lemma aLeMul_4 {a b : ℕ} (hb : 0 < b) (h : b ≤ a) : a ≤ 2 * b * (a / b) := by
  have h1 := Nat.lt_mul_div_succ a hb
  have h2 : b ≤ b * (a / b) := Nat.le_mul_of_pos_right b (Nat.div_pos h hb)
  nlinarith

lemma oneLePowLeTrans {K x C C₀ C₀' β w h PrimrecPredEncCondition : ℕ} (hC : 8 * (x + 2) ≤ C) (hw : 1 ≤ w) (hN : C ≤ PrimrecPredEncCondition)
    (h1 : 256 * C * h ≤ C₀ * (PrimrecPredEncCondition * w)) (h2 : 512 * C ^ 2 ≤ C₀) (h3 : 256 * C ^ 2 * (x + 2) * (C₀ + β) ≤ C₀') :
    (valInProof_7 K (x + 1) C₀ C₀' β w).SignIdentityWittVectorCondition h (C * PrimrecPredEncCondition) (PrimrecPredEncCondition / (8 * (x + 2))) := by
  have hx : 8 * (x + 2) ≤ PrimrecPredEncCondition := hC.trans hN
  have hσ := aLeMul_4 (a := PrimrecPredEncCondition) (b := 8 * (x + 2)) (by omega) hx
  have hIntegrableGtMul : 1 + 4 * (x + 1) * C ≤ C ^ 2 := by
    have := Nat.mul_le_mul_right C hC
    nlinarith
  have hcomapImpl : 16 ≤ C := by omega
  have hC0Impl : 32 ≤ C₀ * w := by
    have : 512 ≤ 512 * C ^ 2 := Nat.le_mul_of_pos_right _ (pow_pos (by omega) 2)
    exact (show 32 ≤ C₀ by omega).trans (Nat.le_mul_of_pos_right _ hw)
  have hAlgebraMapNeMapZero : 32 ≤ C₀' * w := by
    have hp : 0 < C ^ 2 * (x + 2) * (C₀ + β) := Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) 2) (by omega)) (by omega)
    have he : 256 * C ^ 2 * (x + 2) * (C₀ + β) = 256 * (C ^ 2 * (x + 2) * (C₀ + β)) := by ring
    exact (show 32 ≤ C₀' by omega).trans (Nat.le_mul_of_pos_right _ hw)
  have hE := aLeMul_4 (a := C₀ * w) (b := 32) (by norm_num) hC0Impl
  have hZImpl := aLeMul_4 (a := C₀' * w) (b := 32) (by norm_num) hAlgebraMapNeMapZero
  simp only [AddMonoidAlgebraData.SignIdentityWittVectorCondition, valInProof_7]
  generalize PrimrecPredEncCondition / (8 * (x + 2)) = σ at hσ ⊢
  generalize C₀ * w / 32 = E at hE ⊢
  generalize C₀' * w / 32 = Z at hZImpl ⊢
  constructor
  · have key : 2048 * (x + 2) * (h + 2 * (C * PrimrecPredEncCondition)) ≤ 2048 * (x + 2) * (E * σ) :=
      calc 2048 * (x + 2) * (h + 2 * (C * PrimrecPredEncCondition)) = 2048 * (x + 2) * h + 4096 * (x + 2) * (C * PrimrecPredEncCondition) := by ring
        _ ≤ 256 * C * h + 512 * C * (C * PrimrecPredEncCondition) :=
          Nat.add_le_add (Nat.mul_le_mul_right h (by omega)) (Nat.mul_le_mul_right _ (by omega))
        _ ≤ C₀ * (PrimrecPredEncCondition * w) + C₀ * PrimrecPredEncCondition * w := by
          refine Nat.add_le_add h1 ?_
          calc 512 * C * (C * PrimrecPredEncCondition) = 512 * C ^ 2 * PrimrecPredEncCondition := by ring
            _ ≤ C₀ * PrimrecPredEncCondition := Nat.mul_le_mul_right PrimrecPredEncCondition h2
            _ ≤ C₀ * PrimrecPredEncCondition * w := Nat.le_mul_of_pos_right _ hw
        _ = C₀ * w * PrimrecPredEncCondition * 2 := by ring
        _ ≤ 2 * 32 * E * (2 * (8 * (x + 2)) * σ) * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul hE hσ)
        _ = 2048 * (x + 2) * (E * σ) := by ring
    exact Nat.le_of_mul_le_mul_left key (by omega)
  · have modelInProof : C ^ 2 * ((C₀ + β) * w * PrimrecPredEncCondition) ≤ 4 * (Z * σ) := by
      have key : 256 * (x + 2) * (C ^ 2 * ((C₀ + β) * w * PrimrecPredEncCondition)) ≤ 256 * (x + 2) * (4 * (Z * σ)) :=
        calc 256 * (x + 2) * (C ^ 2 * ((C₀ + β) * w * PrimrecPredEncCondition)) = 256 * C ^ 2 * (x + 2) * (C₀ + β) * (w * PrimrecPredEncCondition) := by ring
          _ ≤ C₀' * (w * PrimrecPredEncCondition) := Nat.mul_le_mul_right _ h3
          _ = C₀' * w * PrimrecPredEncCondition := by ring
          _ ≤ 2 * 32 * Z * (2 * (8 * (x + 2)) * σ) := Nat.mul_le_mul hZImpl hσ
          _ = 256 * (x + 2) * (4 * (Z * σ)) := by ring
      exact Nat.le_of_mul_le_mul_left key (by omega)
    have key : 4 * (h + (C₀ + β) * (x + 1) * w * (C * PrimrecPredEncCondition)) ≤ 4 * (Z * σ) :=
      calc 4 * (h + (C₀ + β) * (x + 1) * w * (C * PrimrecPredEncCondition))
          = 4 * h + 4 * (x + 1) * C * ((C₀ + β) * w * PrimrecPredEncCondition) := by ring
        _ ≤ (C₀ + β) * w * PrimrecPredEncCondition + 4 * (x + 1) * C * ((C₀ + β) * w * PrimrecPredEncCondition) := by
          refine Nat.add_le_add_right ?_ _
          calc 4 * h ≤ 256 * C * h := Nat.mul_le_mul_right h (by omega)
            _ ≤ C₀ * (PrimrecPredEncCondition * w) := h1
            _ ≤ (C₀ + β) * (PrimrecPredEncCondition * w) := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
            _ = (C₀ + β) * w * PrimrecPredEncCondition := by ring
        _ = (1 + 4 * (x + 1) * C) * ((C₀ + β) * w * PrimrecPredEncCondition) := by ring
        _ ≤ C ^ 2 * ((C₀ + β) * w * PrimrecPredEncCondition) := Nat.mul_le_mul_right _ hIntegrableGtMul
        _ ≤ 4 * (Z * σ) := modelInProof
    exact Nat.le_of_mul_le_mul_left key (by omega)

lemma submodulePowLePowRight [Val] {D i x w s s' : ℕ} {p : AddMonoidAlgebraData} (h : AddSubgroupSubmoduleCondition_3 D i p x w s) (e : s ≤ s') : AddSubgroupSubmoduleCondition_3 D i p x w s' := by
  obtain ⟨A, h1, h2, h3⟩ := h
  refine ⟨A, fun b => submoduleInProof_27 (h1 b) e, fun b y => ⟨(h2 b y).1, (h2 b y).2.trans ?_⟩, h3⟩
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma boxFrame_3 [Val] {T : ℕ} {Q J submoduleSubmonoidEnd Kv tupleInProof_2 : Type} [Fintype Q] [Fintype J] [Fintype submoduleSubmonoidEnd] [Fintype Kv] [Fintype tupleInProof_2]
    {frameInProof : Frame} {h i : ℕ} {p : AddBoxData} (hvImpl : card Kv ≤ card tupleInProof_2)
    (H : Box frameInProof h i p (submoduleInProof_87 (T := T) (Q := Q) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := tupleInProof_2))) :
    Box frameInProof h i p (submoduleInProof_87 (T := T) (Q := Q) (J := J) (submoduleSubmonoidEnd := submoduleSubmonoidEnd) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hvImpl
  let r : (Q × J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ Kv) → F) → Q × J × ((Bool ⊕ submoduleSubmonoidEnd) ⊕ tupleInProof_2) → F := fun y c =>
    Sum.elim (fun t => y (c.1, c.2.1, .inl t))
      (fun k' => (Function.partialInv e k').elim 0 fun k => y (c.1, c.2.1, .inr k)) c.2.2
  have hr : ∀ c, CompCondition (r · c) := by
    rintro ⟨q, j, t | k'⟩
    · exact ⟨(q, j, .inl t), id, fun _ => rfl⟩
    · cases hk : Function.partialInv e k' with
      | none => exact ⟨(q, j, .inl (.inl true)), fun _ => 0, fun y => by simp [r, hk]⟩
      | some k => exact ⟨(q, j, .inr k), id, fun y => by simp [r, hk]⟩
  have H' := Box.use (SubmoduleCardCondition_4.comp r hr) H
  have hp : p + (⟨0, 0, 0 + 0, 0, 0⟩ : AddBoxData) = p := by cases p; rfl
  rw [hp] at H'
  refine Box.congr H' fun x => ?_
  simp only [submoduleInProof_87]
  refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun q _ => ?_
  simp only [PrImpl]
  congr 1
  apply propext
  refine and_congr Iff.rfl (forall₂_congr fun a b => imp_congr_right fun _ => ?_)
  constructor
  · intro H k'
    cases hk : Function.partialInv e k' with
    | none => simp [r, hk]
    | some k => simp [r, hk, H]
  · intro H k
    simpa [r, Function.partialInv_left e.injective] using H (e k)

lemma powBoundInProof_361 (e l : ℕ) : ∃ x j : ℕ, 100 * (x + 2) ^ 2 ≤ 2 ^ j * 64 ∧ (64 * l ^ 2 * (j + 1) ^ 5) ^ e ≤ x := by
  obtain ⟨b₀, hb⟩ := @powGe Val.aevalEqZero_2 (64 * l ^ 2 + 6) (6 * e)
  have ht : b₀ ≤ max b₀ 1 := le_max_left _ _
  have ht1Impl : 1 ≤ max b₀ 1 := le_max_right _ _
  generalize max b₀ 1 = t at ht ht1Impl
  refine ⟨2 ^ t, 2 * t + 5, ?_, ?_⟩
  · have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have h2 : 2 ^ (2 * t + 5) = (2 ^ t) ^ 2 * 32 := by rw [pow_add, pow_mul']; norm_num
    rw [h2]
    nlinarith
  · have hk : 6 * t ≤ (64 * l ^ 2 + 6) * t := Nat.mul_le_mul_right t (by omega)
    have hk' : 64 * l ^ 2 ≤ (64 * l ^ 2 + 6) * t := by nlinarith
    calc (64 * l ^ 2 * (2 * t + 5 + 1) ^ 5) ^ e
        ≤ (((64 * l ^ 2 + 6) * t + 2) ^ 6) ^ e := by
          refine Nat.pow_le_pow_left ?_ e
          rw [pow_succ' _ 5]
          exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 5)
      _ = ((64 * l ^ 2 + 6) * t + 2) ^ (6 * e) := by rw [← pow_mul]
      _ ≤ 2 ^ t := hb t ht

lemma idealLeValuationBound {T C W u : ℕ} (hC : 1 ≤ C) (hW : 2 ^ (T / 2 + C) ≤ W) (h0 : 1 ≤ T) (hT : T ≤ u) :
    (T + 1) ^ 2 ≤ 2 * (W * u) := by
  have hk : T / 2 < 2 ^ (T / 2) := Nat.lt_two_pow_self
  have h2 : 2 ^ (T / 2 + 1) ≤ W := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hW
  rw [pow_succ] at h2
  have h3 : T + 1 ≤ W := by
    generalize 2 ^ (T / 2) = P at hk h2
    omega
  have h4 : T + 1 ≤ 2 * u := by omega
  calc (T + 1) ^ 2 = (T + 1) * (T + 1) := sq _
    _ ≤ W * (2 * u) := Nat.mul_le_mul h3 h4
    _ = 2 * (W * u) := by ring

lemma boxFrame_2 {E R B C W N w s t U : ℕ} (hC : 400000 * (E + 2) + E * (2 * R + 6) + 5 * B ≤ C) (hw : 1 ≤ w) (hs : w ≤ s)
    (ht : t ≤ 2 * (W * (N * w))) (hU : C * (W * N * s) = U) :
    W * (E * N * w + E * N * (R * (s + 1) + w) + E * N * (s + 2)) + W * (E * N * w) + B * (W * N) * (2 * w) ≤ U ∧
    4 * (10 ^ 5 * (W * (E * N) + t)) + W * (E * N * (R * (s + 1) + w)) + W * (E * N * w) +
      (B * (W * N) * (3 * w) + B * (W * N) * (2 * w)) ≤ U := by
  subst hU
  have hs1 : 1 ≤ s := hw.trans hs
  have f1 := Nat.mul_le_mul_left (W * N * E) hs
  have f2 := Nat.mul_le_mul_left (W * N * (E * R)) hs1
  have f3Impl := Nat.mul_le_mul_left (W * N * E) hs1
  have f4 := Nat.mul_le_mul_left (W * N * B) hs
  have f5 := Nat.mul_le_mul_left (W * N) hs
  have pairIdentity_2 := Nat.mul_le_mul_right (W * N * s) hC
  constructor <;> nlinarith

end
end ArithmeticProofFramework.DyadicCycleBound.MatrixTranslateIsSymmPhaseCases
