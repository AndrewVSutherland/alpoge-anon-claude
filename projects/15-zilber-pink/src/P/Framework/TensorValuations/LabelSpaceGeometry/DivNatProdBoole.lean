module

public import P.Framework.TensorValuations.LabelSpaceGeometry.CutAndInteriorCoordinates
public import P.Framework.TensorValuations.LabelSpaceGeometry.ComapSubmodule

@[expose] public section

open Finset

namespace ArithmeticProofFramework

namespace GridTensorNetworks.AlgImpl
variable {g k : ℕ} {Q : Type}

def algInProof_8 (i : Fin 2) (a n : Fin g) : LamDenseIsDenseLamData g := fun t => if t = i then a else n

theorem succIdentity_18 (i : Fin 2) (a n : Fin g) (b : Bool) :
    succCastSucc (algInProof_8 i a n) (i, b) = (i, if b then a.succ else a.castSucc, n) := by
  have : i.rev ≠ i := by fin_cases i <;> decide
  simp [succCastSucc, algInProof_8, this]

theorem vIdentity_28 (v : MeasureProdCondition g) : ∃ s l, succCastSucc s l = v := by
  obtain ⟨i, p, n⟩ := v
  induction p using Fin.lastCases with
  | last =>
    obtain _ | g := g
    · exact n.elim0
    exact ⟨algInProof_8 i (Fin.last g) n, (i, true), by simp [succIdentity_18]⟩
  | cast a => exact ⟨algInProof_8 i a n, (i, false), by simp [succIdentity_18]⟩

theorem iffSuccSuccIdentity (e : MeasureProdCondition g → Q) :
    (∀ s i, e (succCastSucc s (i, true)) = e (succCastSucc s (i, false))) ↔
      ∀ i a n, e (i, a, n) = e (i, 0, n) := by
  refine ⟨fun h i a n => ?_, fun h s i => (h i _ _).trans (h i _ _).symm⟩
  induction a using Fin.induction with
  | zero => rfl
  | succ b ih =>
    exact (by simpa [succIdentity_18] using h (algInProof_8 i b n) i :
      e (i, b.succ, n) = e (i, b.castSucc, n)).trans ih

variable [Fintype Q] [DecidableEq Q]

theorem cutAndInteriorCoordinatesEqEval : algebraMapIdentity_15 (fun _ : LamDenseIsDenseLamData g => cutAndInteriorCoordinates Q) = evalIdentity_9 g Q := by
  funext x
  have key : ∀ e : MeasureProdCondition g → Q, ((∀ p, e (lastInProof p) = x p) ∧
      ∀ s i, e (succCastSucc s (i, true)) = e (succCastSucc s (i, false))) ↔
      e = (fun v => x (v.1, false, v.2.2)) ∧ ∀ i j, x (i, true, j) = x (i, false, j) := by
    intro e
    rw [iffSuccSuccIdentity]
    constructor
    · rintro ⟨hp, ha⟩
      have h0 : ∀ i n, e (i, 0, n) = x (i, false, n) := fun i n => hp (i, false, n)
      refine ⟨funext fun ⟨i, a, n⟩ => (ha i a n).trans (h0 i n), fun i j => ?_⟩
      rw [← hp (i, true, j), ← h0]
      exact ha i _ j
    · rintro ⟨rfl, hx⟩
      refine ⟨fun ⟨i, b, n⟩ => ?_, fun _ _ _ => rfl⟩
      cases b
      · rfl
      · exact (hx i n).symm
  simp only [algebraMapIdentity_15, cutAndInteriorCoordinates, Fintype.prod_boole, ← ite_and]
  rw [Finset.sum_congr rfl fun e _ => if_congr (key e) rfl rfl]
  simp [ite_and, evalIdentity_9]

theorem algPolynomialGt {ι : Type} [Fintype ι] [DecidableEq ι] (B : LamDenseIsDenseLamData g → ι → (weierstrassCurveSubmodule → Q) → ℚ) :
    algebraMapIdentity_15 (fun s => ∑ i, B s i) = ∑ i : LamDenseIsDenseLamData g → ι, algebraMapIdentity_15 fun s => B s (i s) := by
  funext x
  simp only [algebraMapIdentity_15, Finset.sum_apply, Fintype.prod_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem valueEqZero_772 {B : LamDenseIsDenseLamData g → (weierstrassCurveSubmodule → Q) → ℚ} {s : LamDenseIsDenseLamData g} (h : B s = 0) : algebraMapIdentity_15 B = 0 := by
  funext x
  refine Finset.sum_eq_zero fun e _ => ite_eq_right_iff.2 fun _ => ?_
  exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [h])

theorem iteTrueNotForallGt (c : LamDenseIsDenseLamData g → Prop) [DecidablePred c] (B : LamDenseIsDenseLamData g → (weierstrassCurveSubmodule → Q) → ℚ) :
    algebraMapIdentity_15 (fun s => if c s then B s else 0) = if ∀ s, c s then algebraMapIdentity_15 B else 0 := by
  split_ifs with h
  · exact congrArg algebraMapIdentity_15 (funext fun s => if_pos (h s))
  · obtain ⟨s, hs⟩ := not_forall.1 h
    exact valueEqZero_772 (s := s) (if_neg hs)

theorem sumBound_25 (B : LamDenseIsDenseLamData g → (weierstrassCurveSubmodule → Q) → ℚ) (x) :
    |(algebraMapIdentity_15 B x : ℝ)| ≤ ∏ s, ∑ z, |(B s z : ℝ)| := by
  let φ : (MeasureProdCondition g → Q) → LamDenseIsDenseLamData g → weierstrassCurveSubmodule → Q := fun e s l => e (succCastSucc s l)
  have hφ : Function.Injective φ := fun e e' h => funext fun v => by
    obtain ⟨s, l, rfl⟩ := vIdentity_28 v
    exact congrFun (congrFun h s) l
  have h1 : |(algebraMapIdentity_15 B x : ℝ)| ≤ ∑ e : MeasureProdCondition g → Q, ∏ s, |(B s (φ e s) : ℝ)| := by
    simp only [algebraMapIdentity_15, Rat.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    split_ifs
    · exact le_of_eq (by rw [Rat.cast_prod, abs_prod])
    · rw [Rat.cast_zero, abs_zero]
      exact Finset.prod_nonneg fun _ _ => abs_nonneg _
  have h2 := Finset.sum_image (f := fun w : LamDenseIsDenseLamData g → weierstrassCurveSubmodule → Q => ∏ s, |(B s (w s) : ℝ)|)
    (s := Finset.univ) fun e _ e' _ h => hφ h
  have h3 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun w : LamDenseIsDenseLamData g → weierstrassCurveSubmodule → Q =>
    ∏ s, |(B s (w s) : ℝ)|) (Finset.subset_univ (Finset.univ.image φ))
    fun _ _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _
  rw [Fintype.prod_sum]
  exact h1.trans (h2.symm.trans_le h3)

theorem pushGt_2 (B : LamDenseIsDenseLamData g → (weierstrassCurveSubmodule → Q) → ℚ) :
    MaxCondition (push lastInProof (algebraMapIdentity_15 B)) (integralInProof fun s => push (succCastSucc s) (B s)) := by
  refine ⟨fun v a b => ∑ q : Q, if b = (fun _ _ => q) ∧ ∀ p, lastInProof p = v → a p = q then 1 else 0,
    fun x => ?_⟩
  simp only [Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero, ite_and]
  rw [sumIdentity_104]
  simp only [Finset.sum_apply, prodIdentity_8, push, integralInProof, algebraMapIdentity_15]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Fintype.prod_boole, ite_mul, one_mul, zero_mul]
  refine if_congr ⟨fun h v p hp => by subst hp; exact (h p).symm, fun h p => (h _ p rfl).symm⟩
    rfl rfl

theorem polynomialBound_5 {P : Type} (F : TensorValuation P) (B : LamDenseIsDenseLamData g → (weierstrassCurveSubmodule → Q) → ℚ) (Φ : MeasureProdCondition g → P) :
    F.val (labelledTensor (algebraMapIdentity_15 B) (Φ ∘ lastInProof)) ≤ ∑ s, F.val (labelledTensor (B s) (Φ ∘ succCastSucc s)) := by
  by_cases hB : ∀ s, B s ≠ 0
  · rw [← F.push' lastInProof (algebraMapIdentity_15 B) Φ]
    refine (F.finrankBound (pushGt_2 B).finrankBound Φ).trans_eq ?_
    rw [F.integralInProof _ (fun s => pushNeZero (hB s) _) Φ]
    exact Finset.sum_congr rfl fun s _ => F.push' _ _ _
  · obtain ⟨s, hs⟩ := not_forall_not.1 hB
    rw [valueEqZero_772 hs, F.zero]
    exact Finset.sum_nonneg fun _ _ => F.valueNonneg_3 _

omit [Fintype Q] in
theorem evalIdentityIdentity_15 (n : ℕ) (x : mvPolynomialMatrix g → Fin n → Q) :
    tensorPower n (evalIdentity_9 g Q) x = if ∀ i d l, x (d, true, l) i = x (d, false, l) i then 1 else 0 := by
  simp only [tensorPower, evalIdentity_9, Fintype.prod_boole]
  congr 1

omit [Fintype Q] in
theorem existsTopGt [Nonempty Q] {a h j n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : ∀ _ : mvPolynomialMatrix (a * h), (Fin n → Q) → Fin j → Fin k → Q, ∀ x : mvPolynomialMatrix a → Fin n → Q,
      tensorPower n (evalIdentity_9 a Q) x = tensorPower j (evalIdentity_9 (a * h) (Fin k → Q)) fun e => r e (x (existsTop e)) := by
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := Fin h × Fin j × Fin k)
    (by simp only [Fintype.card_prod, Fintype.card_fin]
        linarith [show h * k * j = h * (j * k) by ring])
  refine ⟨fun e u j' k' =>
    Function.extend ι u (fun _ => Classical.arbitrary Q) (e.2.2.modNat, j', k'),
    fun x => ?_⟩
  rw [evalIdentityIdentity_15, evalIdentityIdentity_15]
  refine if_congr ⟨fun hx j' d L => funext fun k' => ?_, fun hx i d l => ?_⟩ rfl rfl
  · simp only [existsTop]
    rw [show x (d, true, L.divNat) = x (d, false, L.divNat) from funext fun i => hx i d _]
  · have H := congrFun (hx (ι i).2.1 d (finProdFinEquiv (l, (ι i).1))) (ι i).2.2
    have e := finProdFinEquiv.symm_apply_apply (l, (ι i).1)
    rw [finProdFinEquiv_symm_apply, Prod.mk.injEq] at e
    simp only [existsTop, e.1, e.2, Prod.mk.eta, ι.injective.extend_apply] at H
    exact H

end GridTensorNetworks.AlgImpl

end ArithmeticProofFramework
