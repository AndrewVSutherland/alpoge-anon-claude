module

public import P.Framework.TensorValuations.DyadicCycleApproximation.LoadDistCondition
public import P.Framework.TensorValuations.DyadicCycleApproximation.MemConst
import P.Framework.TensorValuations.DyadicCycleApproximation.LogBound

@[expose] public section

open Finset

namespace ArithmeticProofFramework.ForAllDataTranscendentalCondition.OffDiagOneLtTwoTheory
open GridTensorNetworks

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {κ h k n u J β : ℕ} {pos : Λ → EuclideanPlane} {hm : mvPolynomialMatrix κ → Λ}
  {L : Fin 3 → (weierstrassCurveSubmodule → Fin (2 ^ u)) → ℚ} {H : ℝ}

def LogIdentityLogCondition (u J : ℕ) (L : Fin 3 → (weierstrassCurveSubmodule → Fin (2 ^ u)) → ℚ) (H : ℝ) : Prop :=
  ∀ (k : ℕ) (τ : Fin 3 → ℕ), τ 0 ≤ k →
    ∃ (R : Fin (u * k + 1) → (weierstrassCurveSubmodule → Fin k → Fin (2 ^ u)) → ℚ) (sz : Fin (u * k + 1) → Fin 4 → ℕ),
      expIntegral L k τ = ∑ P, R P ∧ ∀ P, (∀ i, 0 < sz P i) ∧
        MaxConditionCondition (H ^ k) (R P) (logIdentity loadInProof fun i => Fin (sz P i)) ∧
        ∑ z, |(R P z : ℝ)| ≤ H ^ k ∧
        ∑ i, Real.log (sz P i) ≤
          (2 * u * k + 2 * u * (k - τ 0) + 3 * k) * Real.log 2 + 3 * k * Real.log J

theorem pushIdentity_4 [Nontrivial Λ] (hpos : Function.Injective pos) (hh : 0 < h)
    (hcoImpl : LoadDistCondition pos hm h)
    (hu : 300 ≤ u) (hJ0Impl : 0 < J) (hJImpl : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ))) (hH : LogIdentityLogCondition u J L H)
    (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) (hk : 100 * (h * k) ≤ 101 * n)
    (hE : #(univ : Finset Λ).offDiag ≤ n) {τ : Fin 1 → GeneratorsCondition (κ * h) k}
    (hτ : τ ∈ comapBoundZeroLeOneLe (κ * h) k 1 (k * (κ * h) ^ 2 / 100 + 1) (k * (κ * h) ^ 2 / 100 + 1)) :
    ∃ R : (LamDenseIsDenseLamData (κ * h) → Fin (u * k + 1)) → (mvPolynomialMatrix (κ * h) → Fin k → Fin (2 ^ u)) → ℚ,
      elimEqMatrix L (τ 0) = ∑ P, R P ∧
      ∀ P, MaxConditionCondition ((H ^ k) ^ (κ * h) ^ 2) (push (hm ∘ existsTop) (R P)) (tensorPower n (tensorPower β (expLenUniv pos u))) ∧
        ∀ x, |(R P x : ℝ)| ≤ (H ^ k) ^ (κ * h) ^ 2 := by
  choose R sz hR using fun s : LamDenseIsDenseLamData (κ * h) => hH k (fun c => τ 0 s c) (Fin.is_le _)
  refine ⟨fun P => algebraMapIdentity_15 fun s => R s (P s),
    (congrArg algebraMapIdentity_15 (funext fun s => (hR s).1)).trans (algPolynomialGt _),
    fun P => ⟨?_, fun x => ?_⟩⟩
  · refine (pushExistsTop_2 hpos hcoImpl _ _ (fun s => ((hR s).2 (P s)).1)
      (fun s => ((hR s).2 (P s)).2.1) (by omega) (m := n * β) ?_).leRfl_5 (ofIsomorphicEquiv _ n β).1
    have hX := cardInlLeCard (g := κ * h) hu hJ0Impl hJImpl hτ _ fun s => ((hR s).2 (P s)).2.2.2
    have hl := logBound_126 (κ := κ) (h := h) (k := k) (n := n) (u := u) (by positivity)
      (by exact_mod_cast hh) (by positivity) (by positivity) (by exact_mod_cast hk)
      (by push_cast at hX; exact hX)
    have hEImpl : (#(univ : Finset Λ).offDiag : ℝ) ≤ n := by exact_mod_cast hE
    have hu0 : (0 : ℝ) ≤ u := by positivity
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hEImpl hu0,
      mul_le_mul_of_nonneg_left hβ (mul_nonneg hu0 (Nat.cast_nonneg n))]
  · calc |(algebraMapIdentity_15 (fun s => R s (P s)) x : ℝ)| ≤ ∏ s, ∑ z, |(R s (P s) z : ℝ)| := sumBound_25 _ x
      _ ≤ ∏ _s : LamDenseIsDenseLamData (κ * h), H ^ k :=
        prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
          fun s _ => ((hR s).2 (P s)).2.2.1
      _ = _ := by simp

theorem pushEvalIdentity_2 [Nontrivial Λ] (hpos : Function.Injective pos) (hh : 0 < h)
    (hcoImpl : LoadDistCondition pos hm h) (hu : 300 ≤ u) (hJ0Impl : 0 < J) (hJImpl : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    (hH : LogIdentityLogCondition u J L H) {e b : ℝ}
    (hL : ArithmeticCondition L e b) (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) (hn : n ≤ h * k)
    (hk : 100 * (h * k) ≤ 101 * n) (hE : #(univ : Finset Λ).offDiag ≤ n) (θ : ℝ) :
    CardAccCondition θ (1 / 2 ^ (k * (κ * h) ^ 2 / 100 + 1) +
        3 ^ (k * (κ * h) ^ 2) * e ^ (k * (κ * h) ^ 2 / 100 + 1) *
        b ^ (k * (κ * h) ^ 2 - (k * (κ * h) ^ 2 / 100 + 1)))
      ((((k + 1) ^ 3) ^ (κ * h) ^ 2 * (u * k + 1) ^ (κ * h) ^ 2 : ℕ) : ℝ) ((H ^ k) ^ (κ * h) ^ 2)
      (tensorPower n (push hm (evalIdentity_9 κ (Fin (2 ^ u))))) (tensorPower n (tensorPower β (expLenUniv pos u))) := by
  obtain ⟨r, hr⟩ :=
    existsTopGt (Q := Fin (2 ^ u)) (a := κ) (k := k) (j := 1) (by simpa using hn)
  obtain ⟨θ₁, Z, hZImpl⟩ :=
    powerSeriesExpand L hL (κ * h) k 1 (k * (κ * h) ^ 2 / 100 + 1) (k * (κ * h) ^ 2 / 100 + 1) θ
  choose R hR using fun τ : comapBoundZeroLeOneLe (κ * h) k 1 _ _ =>
    pushIdentity_4 hpos hh hcoImpl hu hJ0Impl hJImpl hH hβ hk hE τ.2
  refine ⟨_ × (LamDenseIsDenseLamData (κ * h) → Fin (u * k + 1)), inferInstance,
    fun i x => R i.1 i.2 fun e => r e (fun j => x (hm (existsTop e)) j (existsTop e)) 0, fun _ => θ₁,
    fun x => Z fun e => r e fun j => x (hm (existsTop e)) j (existsTop e), ?_,
    fun i => ⟨?_, fun _ => (hR i.1).2 i.2 |>.2 _⟩,
    fun x => ?_⟩
  · norm_cast
    rw [Fintype.card_prod, Fintype.card_coe]
    exact Nat.mul_le_mul ((card_le_univ _).trans_eq (by simp)) (by simp)
  · exact (MaxCondition.sub' (fun _ (w : Fin n → mvPolynomialMatrix κ → Fin (2 ^ u)) e => r e (fun j => w j (existsTop e)) 0)
      fun _ => rfl).leMulOfOneLeRightZeroLeOne ((hR i.1).2 i.2).1
  · have h1 := hZImpl fun e => r e fun j => x (hm (existsTop e)) j (existsTop e)
    rw [one_mul, ← sum_coe_sort (s := comapBoundZeroLeOneLe (κ * h) k 1 _ _)] at h1
    beta_reduce
    rw [show (tensorPower n (push hm (evalIdentity_9 κ (Fin (2 ^ u)))) x : ℝ) = _ from
        congrArg _ (hr fun v j => x (hm v) j v),
      ← mul_sum, Fintype.sum_prod_type]
    refine Eq.trans_le ?_ h1
    congr 4
    refine sum_congr rfl fun τ _ => ?_
    rw [integralInProof, Fin.prod_univ_one, (hR τ).1, Finset.sum_apply, Rat.cast_sum]

theorem pushEvalIdentity [Nontrivial Λ] (hpos : Function.Injective pos) (hκ : 20 ≤ κ)
    (hcoImpl : ∀ h, 0 < h → LoadDistCondition pos hm h) (hu : 300 ≤ u) (hJ0Impl : 0 < J)
    (hJImpl : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    (expInProof_149 : 1 ≤ H) (hH : LogIdentityLogCondition u J L H) (hL : ArithmeticCondition L (1 / 2 ^ (1100 * u)) (2 ^ (8 * u)))
    (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) :
    MemExpCondition memConst (push hm (evalIdentity_9 κ (Fin (2 ^ u)))) (tensorPower β (expLenUniv pos u)) := by
  refine MemExpCondition.algebraMapIdentity_20 (integralExpLen.finrankEqSubmodule β) fun η hη => ?_
  obtain ⟨n₁, hn₁⟩ := logLeMul_10 (16 * κ ^ 2) (3 * u) (by positivity) (by norm_cast; omega) hη
  obtain ⟨n₂, hn₂⟩ := expBound_69 (4 * κ ^ 2 * Real.log H) hη
  obtain ⟨M, hPowEqLeTrans_8, coreInProof_94, hM1, hM2⟩ :
      ∃ M : ℝ, 200 ≤ M ∧ #(univ : Finset Λ).offDiag ≤ M ∧ n₁ ≤ M ∧ n₂ ≤ M :=
    ⟨max (max 200 #(univ : Finset Λ).offDiag) (max n₁ n₂),
      by simp only [le_max_iff, le_refl, true_or, or_true, and_self]⟩
  refine ⟨fun C => M * C ^ 3, ⟨_, fun _ _ => le_rfl⟩, fun C hC n hn θ => ?_⟩
  beta_reduce at hn
  have hC3 : C ≤ C ^ 3 := le_self_pow₀ hC (by norm_num)
  have hNLeAdd : M ≤ n := by
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hC : (1 : ℝ) ≤ C ^ 3) (by linarith : 0 ≤ M)]
  have hMulEqBy_276 : 200 * C ≤ n := by
    nlinarith [mul_le_mul_of_nonneg_right hPowEqLeTrans_8 (by positivity : (0 : ℝ) ≤ C ^ 3)]
  have hcomapImpl : C ≤ ⌈C⌉₊ := Nat.le_ceil C
  have submoduleMatrix_8 : (⌈C⌉₊ : ℝ) < C + 1 := Nat.ceil_lt_add_one (by linarith)
  generalize ⌈C⌉₊ = h at hcomapImpl submoduleMatrix_8
  have hh : 0 < h := by exact_mod_cast (by linarith : (0 : ℝ) < h)
  have hmarkedImpl : 100 * h ≤ n := by exact_mod_cast (by linarith : (100 * h : ℝ) ≤ n)
  have hk1Impl : n ≤ h * (n / h + 1) := (Nat.lt_mul_div_succ n hh).le
  have hk2Impl : h * (n / h + 1) ≤ n + h := by
    rw [mul_add, mul_one]; exact Nat.add_le_add_right (Nat.mul_div_le n h) h
  have hk3 : n / h + 1 ≤ 2 * n := by have := Nat.div_le_self n h; omega
  generalize n / h + 1 = k at hk1Impl hk2Impl hk3
  have hE : #(univ : Finset Λ).offDiag ≤ n := by exact_mod_cast coreInProof_94.trans hNLeAdd
  refine (pushEvalIdentity_2 hpos hh (hcoImpl h hh) hu hJ0Impl hJImpl hH hL hβ hk1Impl (by omega) hE θ).mono ?_ ?_ ?_
  · refine powLeExp_15 (by omega) (by omega) hC ?_
    have := mul_le_mul (by exact_mod_cast hκ : (20 : ℝ) ≤ κ) (by exact_mod_cast hκ : (20 : ℝ) ≤ κ)
      (by norm_num) (by positivity)
    have h2 : (n : ℝ) * C ≤ h * k * h :=
      mul_le_mul (by exact_mod_cast hk1Impl) hcomapImpl (by positivity) (by positivity)
    push_cast
    nlinarith [mul_le_mul this h2 (by positivity) (by positivity)]
  · refine (finsuppLeCard (by omega) (by omega) hk3).trans (Real.exp_le_exp.2 ?_)
    have hl := hn₁ C hC n ((mul_le_mul_of_nonneg_right hM1 (by positivity)).trans hn)
    have h0 : 0 ≤ Real.log (3 * u * n) := Real.log_nonneg (by norm_cast; nlinarith)
    have : (h : ℝ) ^ 2 ≤ (2 * C) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * κ ^ 2)) h0]
  · rw [← pow_mul, ← Real.exp_log (by positivity : 0 < H ^ (k * (κ * h) ^ 2)), Real.log_pow]
    refine Real.exp_le_exp.2
      ((mul_le_mul_of_nonneg_right (c := 4 * (κ : ℝ) ^ 2 * n ^ 2) ?_ (Real.log_nonneg expInProof_149)).trans
      ((le_of_eq (by ring)).trans (hn₂ n (by positivity) (hM2.trans hNLeAdd))))
    have h2 : (h * k * h : ℝ) ≤ 2 * n * n :=
      mul_le_mul (by exact_mod_cast (by omega : h * k ≤ 2 * n))
        (by exact_mod_cast (by omega : h ≤ n))
        (by positivity) (by positivity)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ κ ^ 2)]

end ArithmeticProofFramework.ForAllDataTranscendentalCondition.OffDiagOneLtTwoTheory
