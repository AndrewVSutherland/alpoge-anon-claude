module

public import P.Framework.TensorValuations.LiouvilleFlats.TargetLeLog
public import P.Framework.TensorValuations.LiouvilleFlats.ExpLen
public import P.Framework.TensorValuations.DyadicCycleApproximation.OrderDualIntegral
public import P.Framework.TensorValuations.LiouvilleFlats.TargetPush
import P.Framework.TensorValuations.LiouvilleFlats.Below
import P.Framework.TensorValuations.LiouvilleFlats.EncodeBound

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

open GridTensorNetworks IntegralPushTheory

private theorem polynomialBound_31 {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
    {X Y₁ Y₂ : Λ → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)]
    {S : (∀ v, X v) → ℚ} {T₁ : (∀ v, Y₁ v) → ℚ} {T₂ : (∀ v, Y₂ v) → ℚ} {F : TensorValuation Λ} (hF : F.MemUnivCondition)
    (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) {a β : ℕ}
    (h : MemExpCondition MemConstMaxMaxData.memUniv S (tensorKroneckerProduct (tensorPower a T₁) (tensorPower β T₂))) :
    F.val (labelledTensor S id) ≤ a * F.val (labelledTensor T₁ id) + β * F.val (labelledTensor T₂ id) := by
  refine (TensorValuation.distLeAdd.le' hF ((h₁.1.finrankEqSubmodule a).kroneckerMapEqTrace (h₂.1.finrankEqSubmodule β))
    (valueNeZero_9 (valueNeZero_8 h₁.2 a) (valueNeZero_8 h₂.2 β)) h id).trans ?_
  exact (F.mulLeMax _ _ id).trans_eq (by rw [F.pow, F.pow])

private theorem logLePolynomial_4 {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] {m q ρ β : ℕ}
    {ε e b c : ℝ} {L : Fin 3 → (weierstrassCurveSubmodule → Q) → ℚ} (hL : ArithmeticCondition L e b)
    (hErrBound : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2) (hb : PolynomialTargetCondition ε m q) (hm : 0 < m) (hε : 0 ≤ ε)
    (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q)) (hβ : hkjInProof ε m q (ρ + 2) + 1 ≤ β) (F : Flat)
    (hF : F.MemUnivCondition)
    (hc₁ : ∀ D : (weierstrassCurveSubmodule → Q) → ℚ,
      (F.comapSubmodule withLpToLp).val (labelledTensor (framePre m D) id) ≤ F.val (labelledTensor D euclideanSpaceSingle_2) + c)
    (hc₂ : ∀ u : ℝ, 0 ≤ u →
      (F.comapSubmodule withLpToLp).val (labelledTensor (expLen (liouvilleInProof_71 m) distInProof_3 u) id) ≤ u + c) :
    (8 * m + 8 * √2 * q) * (ρ + 2 : ℕ) * Real.log (Fintype.card Q) ≤
      (2 * m + 1) * (F.val (labelledTensor (L 0) euclideanSpaceSingle_2) + c) + β * (Real.log (Fintype.card Q) + c) := by
  obtain ⟨D, hDi, hD0, hDv⟩ := coeffEqMvPolynomial (L 0)
  have h₁ : Integral (framePre m D) ∧ framePre m D ≠ 0 := ⟨integralFramePre hDi, framePreNeZero hm hD0⟩
  have h := polynomialBound_31 (TensorValuation.distLeAdd.comapSubmodule hF withLpToLp) h₁
    ⟨integralExpLen, expLenNeZero (injectivePos hm)⟩ (memUniv_2 hL hErrBound
      (fun _ _ hh p G => logBound_92 hb hm hh hε hu L (fun G y => (hDv _ G y).ge) p G) h₁
      ⟨integralExpLen, expLenNeZero (injectivePos hm)⟩ hε hm hβ)
  have h0 := logLeComapSubmodule (A := Fin (ρ + 2) → Q) (B := Fin ((ρ + 2) * q) → Q) hm F
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h0
  have h3 :=
    mul_le_mul_of_nonneg_left ((hc₁ D).trans_eq (by rw [hDv])) (Nat.cast_nonneg (2 * m + 1))
  have h4 :=
    mul_le_mul_of_nonneg_left (hc₂ _ (Real.log_natCast_nonneg (Fintype.card Q))) (Nat.cast_nonneg β)
  push_cast at h h0 h3 ⊢
  linarith

theorem cutAndInteriorCoordinatesLe (K ε : ℝ) (hε : 0 < ε) : ∃ q₀ : ℕ,
    ∀ (Q : Type) [Fintype Q] [DecidableEq Q], q₀ ≤ Fintype.card Q → ∀ F : Flat, F.MemUnivCondition →
      ∀ (D : (weierstrassCurveSubmodule → Q) → ℚ) (Z : (weierstrassCurveSubmodule → Q) → ℤ),
      (∀ z, |(cutAndInteriorCoordinates Q z : ℝ) / 2 - D z - Z z| ≤ 1 / (Fintype.card Q : ℝ) ^ 6) →
      (∀ z, |(D z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ K) →
      (4 - ε) * Real.log (Fintype.card Q) ≤ F.val (labelledTensor D euclideanSpaceSingle_2) := by
  set ρ := 2 * (⌈K⌉₊ + 7) + 1
  set ε' := ε / (10 * ((ρ + 2 : ℕ) : ℝ)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨m, ⟨q, hb⟩, hm, hPowEqPowLtPowLeft⟩ := ((targetLeLog hε'0).and
    ((eventually_gt_atTop 0).and (eventually_ge_atTop ⌈7 / ε⌉₊))).exists
  obtain ⟨c, hc⟩ := valuationIdentity_23 hm
  have hr := valueNonneg_106 (m := m) (q := q) hε'0.le (show 1 ≤ ρ + 2 by omega)
  set β := ⌈hkjInProof ε' m q (ρ + 2) + 1⌉₊
  have hBBound_7 : (β : ℝ) ≤ hkjInProof ε' m q (ρ + 2) + 2 := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ hkjInProof ε' m q (ρ + 2) + 1 by linarith)]
  refine ⟨max (2 * 3 ^ (ρ + 2)) ⌈Real.exp (max (Real.log 2 / ε') ((2 * m + 1 + β) * c))⌉₊,
    fun Q _ _ hQ F hF D Z hE hD => ?_⟩
  have hQ2Impl : 2 ≤ Fintype.card Q :=
    le_trans (by have := Nat.one_le_pow (ρ + 2) 3 (by norm_num); omega) (le_of_max_le_left hQ)
  haveI : Nonempty Q := Fintype.card_pos_iff.1 (by omega)
  have hBoundedDegreeIdentity_3 : (1 : ℝ) ≤ Fintype.card Q := Nat.one_le_cast.2 (by omega)
  have hML := (Real.le_log_iff_exp_le (zero_lt_one.trans_le hBoundedDegreeIdentity_3)).2
    ((Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hQ))
  have hu := (div_le_iff₀' hε'0).1 ((le_max_left _ _).trans hML)
  have hS := encodeBoundCard hQ2Impl hE fun z => (hD z).trans (by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hBoundedDegreeIdentity_3 (Nat.le_ceil K))
  have hV := logLePolynomial_4 (ρ := ρ) (β := β) hS (finsuppBound (by exact_mod_cast le_of_max_le_left hQ))
    hb hm hε'0.le hu (Nat.le_ceil _) F hF (fun D => (hc F).1 Q D) (hc F).2
  rw [encodeBound, Matrix.cons_val_zero, F.smul two_ne_zero] at hV
  have h7 := (div_le_iff₀ hε).1 (Nat.ceil_le.1 hPowEqPowLtPowLeft)
  set L := Real.log (Fintype.card Q)
  have hL0Impl : 0 ≤ L := Real.log_natCast_nonneg _
  have h10Impl : 10 * ε' * m * ((ρ + 2 : ℕ) : ℝ) * L = ε * m * L := by rw [hε']; field_simp
  have hMulMemLattice_3 := mul_le_mul_of_nonneg_right hBBound_7 hL0Impl
  unfold hkjInProof at hMulMemLattice_3
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * m + 1)
  push_cast at hML
  linarith [(le_max_right _ _).trans hML, mul_nonneg (sub_nonneg.2 h7) hL0Impl, mul_nonneg hε.le hL0Impl]

end ArithmeticProofFramework
