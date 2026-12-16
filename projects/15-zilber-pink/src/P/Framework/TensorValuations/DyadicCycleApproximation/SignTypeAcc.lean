module

public import P.Framework.TensorValuations.DyadicCycleApproximation.DyadicFourCycleTable
public import P.Framework.TensorValuations.LabelledTensors.Right

@[expose] public section

open Finset

namespace ArithmeticProofFramework.ForAllDataTranscendentalCondition.ProdUnivFourSignTypeTheory

variable {X Y R A B A' B' : Type}

def mvPolynomialGtBit [DecidableEq X] (x : Fin 4 → X) : ℤ := if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0

def signType_2 [Fintype A] [Fintype B] (T : Fin 4 → X → A → B → SignType) (x : Fin 4 → X) : ℤ :=
  ∑ hAbel, ∑ i₂₃, ∑ signType_10, ∑ signType_9, (T 0 (x 0) hAbel signType_10 : ℤ) * (T 1 (x 1) hAbel signType_9 : ℤ) *
    (T 2 (x 2) i₂₃ signType_9 : ℤ) * (T 3 (x 3) i₂₃ signType_10 : ℤ)

theorem integrableEqExp {N : ℕ} (t : DyadicFourCycleTable N) (x : Fin 4 → Fin (2 ^ N)) :
    t.contract x = signType_2 t.table x / 2 ^ t.h := by
  simp [DyadicFourCycleTable.contract, signType_2]

theorem cardSignType [Fintype A] [Fintype B] (T : Fin 4 → X → A → B → SignType)
    (x : Fin 4 → X) :
    |signType_2 T x| ≤ (Fintype.card A * Fintype.card B : ℕ) ^ 2 := by
  have key : ∀ {ι : Type} [Fintype ι] (f : ι → ℤ) c, (∀ i, |f i| ≤ c) →
      |∑ i, f i| ≤ Fintype.card ι * c := fun f c h =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ c fun i _ => h i).trans (by simp))
  unfold signType_2
  refine (key _ _ fun _ => key _ _ fun _ => key _ _ fun _ => key _ 1 fun _ => ?_).trans_eq
    (by push_cast; ring)
  simp only [← SignType.coe_mul]
  exact (by decide : ∀ s : SignType, |(s : ℤ)| ≤ 1) _

private theorem sumIdentity_213 [Fintype A] [Fintype A'] {e : A → A'} (he : Function.Injective e)
    (f : A' → ℤ) (h : ∀ a', a' ∉ Set.range e → f a' = 0) : ∑ a', f a' = ∑ a, f (e a) :=
  (Fintype.sum_of_injective e he _ f h fun _ => rfl).symm

private theorem extendIdentity_5 [Fintype A] [Fintype B] [Fintype B']
    (T : Fin 4 → X → A → B → SignType) {e : B → B'} (he : Function.Injective e) :
    signType_2 (fun v x i => Function.extend e (T v x i) 0) = signType_2 T := by
  funext x
  simp only [signType_2]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sumIdentity_213 he _ fun b hb => by simp [Function.extend_apply' _ _ _ hb]]
  refine sum_congr rfl fun k _ => ?_
  rw [sumIdentity_213 he _ fun b hb => by simp [Function.extend_apply' _ _ _ hb]]
  simp [he.extend_apply]

private theorem extendIdentity_4 [Fintype A] [Fintype A'] [Fintype B]
    (T : Fin 4 → X → A → B → SignType) {e : A → A'} (he : Function.Injective e) :
    signType_2 (fun v x => Function.extend e (T v x) 0) = signType_2 T := by
  funext x
  simp only [signType_2]
  rw [sumIdentity_213 he _ fun a ha => by simp [Function.extend_apply' _ _ _ ha]]
  refine sum_congr rfl fun i _ => ?_
  rw [sumIdentity_213 he _ fun a ha => by simp [Function.extend_apply' _ _ _ ha]]
  simp [he.extend_apply]

def SignTypeCondition_2 (N : ℕ) (f : (Fin 4 → X) → ℤ) : Prop :=
  ∃ p ≤ N, ∃ T : Fin 4 → X → Fin (2 ^ p) → Fin (2 ^ (N - p)) → SignType, f = signType_2 T

theorem embeddingNonemptyOfCardLe_3 [Fintype A] [Fintype B] (T : Fin 4 → X → A → B → SignType) {p q N : ℕ}
    (hN : p + q ≤ N) (hA : Fintype.card A ≤ 2 ^ p) (hB : Fintype.card B ≤ 2 ^ q) :
    SignTypeCondition_2 N (signType_2 T) := by
  obtain ⟨eA⟩ := Function.Embedding.nonempty_of_card_le (β := Fin (2 ^ p)) (by simpa using hA)
  obtain ⟨eB⟩ := Function.Embedding.nonempty_of_card_le (β := Fin (2 ^ (N - p)))
    (by simpa using hB.trans (Nat.pow_le_pow_right two_pos (by omega)))
  exact ⟨p, by omega, _, ((extendIdentity_4 _ eA.injective).trans
    (extendIdentity_5 T eB.injective)).symm⟩

theorem SignTypeCondition_2.mono {N N' : ℕ} {f : (Fin 4 → X) → ℤ} (h : SignTypeCondition_2 N f) (hN : N ≤ N') :
    SignTypeCondition_2 N' f := by
  obtain ⟨p, hp, T, rfl⟩ := h
  exact embeddingNonemptyOfCardLe_3 T (p := p) (q := N - p) (by omega) (by simp) (by simp)

theorem SignTypeCondition_2.intermediateFieldGt {N : ℕ} {f : (Fin 4 → X) → ℤ} (h : SignTypeCondition_2 N f) (a : Fin 4 → Y → SignType)
    (g : Y → X) : SignTypeCondition_2 N fun y => (∏ v, (a v (y v) : ℤ)) * f fun v => g (y v) := by
  obtain ⟨p, hp, T, rfl⟩ := h
  refine ⟨p, hp, fun v y i k => a v y * T v (g y) i k, funext fun y => ?_⟩
  simp only [signType_2, mul_sum, SignType.coe_mul, Fin.prod_univ_four]
  ring_nf

def CardAccCondition_2 (X : Type) [DecidableEq X] (N : ℕ) (J θ acc : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (f : ι → (Fin 4 → X) → ℤ) (h : ι → ℕ) (Z : (Fin 4 → X) → ℤ),
    (Fintype.card ι : ℝ) ≤ J ∧ (∀ i, SignTypeCondition_2 N (f i)) ∧
    ∀ x, |θ * mvPolynomialGtBit x - ∑ i, (f i x : ℝ) / 2 ^ h i - Z x| ≤ acc

variable {N n : ℕ} {J θ acc : ℝ}

theorem CardAccCondition_2.accBound (h : CardAccCondition_2 (Fin (2 ^ n)) N J θ acc) (hN : N ≤ n) :
    ∃ J' : ℕ, (J' : ℝ) ≤ J ∧ HasDyadicCycleApproximation n J' θ acc := by
  obtain ⟨ι, _, f, hh, Z, hJImpl, hf, hZImpl⟩ := h
  choose p hp T hT using fun i => (hf i).mono hN
  let t : ι → DyadicFourCycleTable n := fun i => ⟨p i, hp i, hh i, T i⟩
  refine ⟨_, hJImpl, t ∘ (Fintype.equivFin ι).symm, Z, fun x => ?_⟩
  have := hZImpl x
  rw [← (Fintype.equivFin ι).symm.sum_comp] at this
  simpa [integrableEqExp, t, hT, mvPolynomialGtBit, oppositePairIndicator] using this

private theorem signTypeIdentity_7 [Fintype R] [DecidableEq R] (x : Fin 4 → R) :
    ∑ a : R × R, ∏ v, (((if x v = ![a.1, a.2, a.1, a.2] v then 1 else 0 : SignType) : ℤ))
      = mvPolynomialGtBit x := by
  rw [Fintype.sum_eq_single (x 0, x 1)]
  · rw [mvPolynomialGtBit, if_congr (and_congr eq_comm eq_comm) rfl rfl]
    by_cases h2 : x 2 = x 0 <;> by_cases h3 : x 3 = x 1 <;> simp [Fin.prod_univ_four, h2, h3]
  · rintro ⟨a, b⟩ hab
    by_cases h0 : x 0 = a <;> by_cases h1 : x 1 = b <;> simp [Fin.prod_univ_four, h0, h1] at hab ⊢

theorem CardAccCondition_2.mvPolynomialIdentity_6 [DecidableEq X] [DecidableEq Y] [Fintype R] [DecidableEq R]
    (h : CardAccCondition_2 X N J θ acc) (e : Y ≃ X × R) :
    CardAccCondition_2 Y N (J * Fintype.card R ^ 2) θ acc := by
  obtain ⟨ι, _, f, hh, Z, hJImpl, hf, hZImpl⟩ := h
  let s (a : R × R) (v : Fin 4) (r : R) : SignType := if r = ![a.1, a.2, a.1, a.2] v then 1 else 0
  let p1 (y : Fin 4 → Y) (v : Fin 4) := (e (y v)).1
  let p2 (y : Fin 4 → Y) (v : Fin 4) := (e (y v)).2
  refine ⟨ι × (R × R), inferInstance, fun ia y => (∏ v, (s ia.2 v (p2 y v) : ℤ)) * f ia.1 (p1 y),
    fun ia => hh ia.1, fun y => mvPolynomialGtBit (p2 y) * Z (p1 y), ?_,
    fun ia => (hf ia.1).intermediateFieldGt (fun v y => s ia.2 v (e y).2) fun y => (e y).1, fun y => ?_⟩
  · push_cast [Fintype.card_prod, sq]; gcongr
  have hc : (mvPolynomialGtBit y : ℝ) = mvPolynomialGtBit (p2 y) * mvPolynomialGtBit (p1 y) := by
    simp only [mvPolynomialGtBit, p1, p2, ← e.injective.eq_iff, Prod.ext_iff]
    split_ifs <;> simp_all
  have key : ∑ ia : ι × (R × R), (((∏ v, (s ia.2 v (p2 y v) : ℤ)) * f ia.1 (p1 y) : ℤ) : ℝ) /
      2 ^ hh ia.1 = mvPolynomialGtBit (p2 y) * ∑ i, (f i (p1 y) : ℝ) / 2 ^ hh i := by
    rw [Fintype.sum_prod_type, mul_sum, ← signTypeIdentity_7 (p2 y)]
    push_cast [s, sum_mul, mul_div_assoc]
    rfl
  have h1 : |(mvPolynomialGtBit (p2 y) : ℝ)| ≤ 1 := by unfold mvPolynomialGtBit; split_ifs <;> simp
  rw [key, hc]
  exact Eq.trans_le (by rw [← abs_mul]; push_cast; congr 1; ring)
    ((mul_le_of_le_one_left (abs_nonneg _) h1).trans (hZImpl (p1 y)))

end ArithmeticProofFramework.ForAllDataTranscendentalCondition.ProdUnivFourSignTypeTheory
