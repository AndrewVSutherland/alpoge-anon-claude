module

public import P.Framework.TensorValuations.LiouvilleFlats.TargetPush

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

open GridTensorNetworks

namespace IntegralPushTheory

def PolynomialTargetCondition (ε : ℝ) (m q : ℕ) : Prop := ∀ (h k : ℕ), 0 < h →
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (L : Fin 3 → (weierstrassCurveSubmodule → Q) → ℚ) (τ : GeneratorsCondition (2 * m * h) k)
    (μ : LamDenseIsDenseLamData (2 * m * h) → ℕ), (∀ s, μ s ≤ τ s 0) → ∀ (F : TensorValuation (TendstoFinsetSumCondition m)) (σ : ℝ), DistBoundDistCondition F.d →
    (∀ α, F.val (labelledTensor (L 0) (target α)) ≤ σ) →
    F.val (labelledTensor (elimEqMatrix L τ) fun e => elimCenterInvariant (existsTop e)) +
        h * k * q * Real.log (Fintype.card Q) * distBound_61 F.d ≤
      ((∑ s, (μ s : ℝ)) * σ +
          (k * (2 * m * h : ℕ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
        4 * ∑ s, Real.log (k.choose (μ s))) / (2 * m * h : ℕ) +
      (ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2)) * Real.log (Fintype.card Q)

abbrev generatorsCondition (g k : ℕ) := {p : GeneratorsCondition g k × (LamDenseIsDenseLamData g → Fin (k + 1)) // ∀ s, (p.2 s : ℕ) ≤ p.1 s 0}

def rangeIffComap {g k : ℕ} (p : generatorsCondition g k) : ℕ := ∑ s, (p.1.2 s : ℕ)

theorem cardEqPow_8 (g : ℕ) : Fintype.card (LamDenseIsDenseLamData g) = g ^ 2 := by
  simp

theorem powBoundInProof_848 {g k : ℕ} (p : generatorsCondition g k) : rangeIffComap p ≤ k * g ^ 2 := by
  refine (sum_le_card_nsmul _ _ k fun s _ => Nat.le_of_lt_succ (p.1.2 s).2).trans ?_
  rw [card_univ, cardEqPow_8, smul_eq_mul, mul_comm]

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q : ℕ} {ε : ℝ}

def pushExistsTop (q : ℕ) (B : (mvPolynomialMatrix (2 * m * h) → Fin k → Q) → ℚ) :
    (TendstoFinsetSumCondition m → (mvPolynomialMatrix (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) → ℚ :=
  tensorKroneckerProduct (push (fun e => elimCenterInvariant (existsTop e)) B) (wittVector_3 m (Fin (h * k * q) → Q))

noncomputable def hgaugeInProof (ε : ℝ) (q : ℕ) (p : generatorsCondition (2 * m * h) k) : ℝ :=
  (k * (2 * m * h : ℕ) ^ 2 - rangeIffComap p) * 4 / (2 * m * h : ℕ) +
    (5 * ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2))

theorem valueNonneg_125 (hε : 0 ≤ ε) (p : generatorsCondition (2 * m * h) k) : 0 ≤ hgaugeInProof ε q p := by
  have : (rangeIffComap p : ℝ) ≤ k * ((2 * m * h : ℕ) : ℝ) ^ 2 := by exact_mod_cast powBoundInProof_848 p
  exact add_nonneg (div_nonneg (by nlinarith) (Nat.cast_nonneg _)) (by positivity)

theorem polynomialBound_26 [Nonempty Q] (F : TensorValuation (TendstoFinsetSumCondition m)) (B : (mvPolynomialMatrix (2 * m * h) → Fin k → Q) → ℚ) :
    F.val (labelledTensor (pushExistsTop q B) id) ≤
      F.val (labelledTensor B fun e => elimCenterInvariant (existsTop e)) +
        h * k * q * Real.log (Fintype.card Q) * distBound_61 F.d := by
  refine (F.mulLeMax _ _ id).trans (le_of_eq ?_)
  rw [F.push', polynomialEqLog_2, Function.id_comp, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Real.log_pow]
  push_cast
  ring

theorem logBound_461 {g : ℕ} (μ : LamDenseIsDenseLamData g → ℕ) (hμ : ∀ s, μ s ≤ k) :
    ∑ s, Real.log (k.choose (μ s)) ≤ g ^ 2 * (k * Real.log 2) := by
  refine (sum_le_card_nsmul _ _ (k * Real.log 2) fun s _ => ?_).trans (by simp)
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast Nat.choose_pos (hμ s))
    (by exact_mod_cast Nat.choose_le_two_pow k (μ s))

theorem polynomialLeLog_7 [Nonempty Q] (hb : PolynomialTargetCondition ε m q) (hm : 0 < m) (hh : 0 < h)
    (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q)) (L : Fin 3 → (weierstrassCurveSubmodule → Q) → ℚ)
    (p : generatorsCondition (2 * m * h) k) (F : TensorValuation (TendstoFinsetSumCondition m)) (σ : ℝ) (hF : DistBoundDistCondition F.d)
    (hσ : ∀ α, F.val (labelledTensor (L 0) (target α)) ≤ σ) :
    F.val (labelledTensor (pushExistsTop q (elimEqMatrix L p.1.1)) id) ≤
      rangeIffComap p / (2 * m * h : ℕ) * σ + hgaugeInProof ε q p * Real.log (Fintype.card Q) := by
  have hb' := hb h k hh Q L p.1.1 (fun s => p.1.2 s) p.2 F σ hF hσ
  have hd := polynomialBound_26 (q := q) F (elimEqMatrix L p.1.1)
  have hc := logBound_461 (k := k) (fun s => (p.1.2 s : ℕ)) fun s =>
    Nat.le_of_lt_succ (p.1.2 s).2
  have hg : (0 : ℝ) < (2 * m * h : ℕ) := Nat.cast_pos.2 (Nat.mul_pos (Nat.mul_pos two_pos hm) hh)
  have h4 : 4 * (∑ s, Real.log (k.choose (p.1.2 s))) / (2 * m * h : ℕ) ≤
      4 * (ε * k * (2 * m * h : ℕ) * Real.log (Fintype.card Q)) := by
    rw [div_le_iff₀ hg]
    nlinarith [mul_le_mul_of_nonneg_left hu
      (by positivity : (0 : ℝ) ≤ ((2 * m * h : ℕ) : ℝ) ^ 2 * k)]
  simp only [hgaugeInProof, rangeIffComap, Nat.cast_sum]
  linear_combination hd + hb' + h4

theorem logBound_92 [Nonempty Q] (hb : PolynomialTargetCondition ε m q) (hm : 0 < m) (hh : 0 < h) (hε : 0 ≤ ε)
    (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q)) (L : Fin 3 → (weierstrassCurveSubmodule → Q) → ℚ)
    {D : (weierstrassCurveSubmodule → Q) → ℚ} (hD : ∀ (F : TensorValuation (TendstoFinsetSumCondition m)) y, F.val (labelledTensor (L 0) y) ≤ F.val (labelledTensor D y))
    (p : generatorsCondition (2 * m * h) k)
    (F : TensorValuation (TendstoFinsetSumCondition m)) :
    F.val (labelledTensor (pushExistsTop q (elimEqMatrix L p.1.1)) id) ≤
      rangeIffComap p / (2 * m * h : ℕ) * F.val (labelledTensor (framePre m D) id) +
      hgaugeInProof ε q p * F.val (labelledTensor (expLen (liouvilleInProof_71 m) distInProof_3 (Real.log (Fintype.card Q))) id) := by
  obtain ⟨s, hs0, hsdImpl, hsg⟩ := F.genEqAlgebraMap (distPos hm)
  have hU := Real.log_natCast_nonneg (Fintype.card Q)
  have key : ∀ s' > s, F.val (labelledTensor (pushExistsTop q (elimEqMatrix L p.1.1)) id) ≤ rangeIffComap p / (2 * m * h : ℕ) *
      F.val (labelledTensor (framePre m D) id) + hgaugeInProof ε q p * Real.log (Fintype.card Q) * s' := by
    intro s' hs'
    have h0 : 0 < s' := hs0.trans_lt hs'
    have hi : 0 ≤ s'⁻¹ := inv_nonneg.2 h0.le
    have hoff := evalIffInvNonneg F h0 fun e he =>
      (hsdImpl e he).trans (mul_le_mul_of_nonneg_right hs'.le (distPos hm e he).le)
    have := polynomialLeLog_7 hb hm hh hu L p (F.evalIff s'⁻¹ hi)
      (s'⁻¹ * F.val (labelledTensor (framePre m D) id)) hoff
      fun α => by
        rw [TensorValuation.evalIffEqMul_2]
        exact mul_le_mul_of_nonneg_left ((hD F _).trans (polynomialBound_13 F D α)) hi
    rw [TensorValuation.evalIffEqMul_2, inv_mul_le_iff₀ h0, mul_add, mul_left_comm,
      mul_inv_cancel_left₀ h0.ne'] at this
    linarith
  refine (ge_of_tendsto (x := 𝓝[>] s)
    ((Continuous.tendsto (f := fun s' : ℝ => _ + _ * s') (by fun_prop) s).mono_left
      nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun s' hs' => key s' hs')).trans ?_
  have := mul_le_mul_of_nonneg_left (hsg _ hU) (valueNonneg_125 (q := q) hε p)
  linarith

end IntegralPushTheory

end ArithmeticProofFramework
