module

public import P.ResidueBoxFamilies.OrderReduction.BoxValCastOfLt
public import P.RationalPointApproximation.BoxShearEstimates.ResLeSum
public import P.RationalPointApproximation.BoxShearEstimates.AddBound
import P.GaloisPrimeEstimates.ScaleParameters.ZModLeSubmodule

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.MeasureTheoryBigOperatorsTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem coordGt {q : σ → ℕ} [∀ α, NeZero (q α)] {X : MixedSampleSpace → Box q} (hX : IsUniformLocal X) (α : σ) :
    IsUniformLocal fun o => X o α := by
  exact ((ArithmeticProofFramework.ResidueGeometry.iffCardSubmoduleIndep (E := fun β o => X o β)).mp hX).1 α

theorem notArtinLSeries (e : InjectiveElimCondition Unit Empty σ) : ¬ e.LimitsPullbackCondition (e.lo ()) := by
  rintro ⟨π, h⟩
  simp [InjectiveElimCondition.up, InjectiveElimCondition.lo] at h

theorem surjectiveFinCasesEq (e : InjectiveElimCondition Unit Empty σ) (α : σ) : α = e.up () ∨ α = e.lo () := by
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨⟨⟩, i⟩ | x
  · fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact x.elim

theorem bijectiveBoxGt (e : InjectiveElimCondition Unit Empty σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {X : MixedSampleSpace → Box q}
    (hX : IsUniformLocal X) : IsUniformLocal (pairVariables (fun o => X o (e.up ())) (fun o => X o (e.lo ()))) := by
  have hNeInProof : e.up () ≠ e.lo () := fun h => notArtinLSeries e ⟨(), h⟩
  have hbij : Function.Bijective fun b : Box q => (b (e.up ()), b (e.lo ())) := by
    constructor
    · intro b b' h
      simp only [Prod.mk.injEq] at h
      funext α
      rcases surjectiveFinCasesEq e α with rfl | rfl
      · exact h.1
      · exact h.2
    · rintro ⟨x, y⟩
      refine ⟨Function.update (Function.update (0 : Box q) (e.up ()) x) (e.lo ()) y, ?_⟩
      simp [Function.update_of_ne hNeInProof]
  exact ExportDependsOnTheory.submoduleIndep hX (Equiv.ofBijective _ hbij)

theorem matrixEqFamBox (e : InjectiveElimCondition Unit Empty σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {sc : UltrafilterTendstoAtTopRepData}
    {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (q α) (st α)) (s : ℤ) (X : MixedSampleSpace → Box q) :
    (comapSubmodule (e.mvPolynomialDvdAeval s) (e.submoduleCondition_3 s) (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)).Y X =
      (J (e.up ())).Y (fun o => e.mvPolynomialDvdAeval s (X o) (e.up ())) ⊞₂ (J (e.lo ())).Y (fun o => X o (e.lo ())) := by
  have hlo : (fun o => e.mvPolynomialDvdAeval s (X o) (e.lo ())) = fun o => X o (e.lo ()) :=
    funext fun o => InjectiveElimCondition.boxSurjectiveEq e s (X o) (e.lo ()) (notArtinLSeries e)
  show (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y (fun o => e.mvPolynomialDvdAeval s (X o)) = _
  rw [famIdentity_7 e]
  exact congrArg (_ ⊞₂ ·) (congrArg (J (e.lo ())).Y hlo)

theorem zModLeSubmodule_6 (e : InjectiveElimCondition Unit Empty σ) {sc : UltrafilterTendstoAtTopRepData} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (q α) (st α)) {X : MixedSampleSpace → Box q} (hX : IsUniformLocal X)
    {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E₁ E₂ : MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal (pairVariables E₁ E₂) ∧
      eventProbability (fun o => E₁ o ≠ submoduleInProof_2 _ (lieLeNorm fun o => X o (e.up ())) o) ≤ sc.τ ∧
      eventProbability (fun o => E₂ o ≠ submoduleInProof_2 _ (lieLeNorm fun o => X o (e.lo ())) o) ≤ sc.τ := by
  have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
  have hSumMemRange : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPY _
  have hPowEqPowPos_4 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
  have hq : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) / (q α) ≤ sc.τ := by
    intro α
    have hq0Impl : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    rw [div_le_iff₀ hq0Impl]
    push_cast
    linarith only [hSumMemRange, hPowEqPowPos_4, (J α).hat]
  obtain ⟨E₁, E₂, hE, h₁, h₂, -⟩ := zModLeSubmodule (bijectiveBoxGt e hX) ((P : ℕ) ^ sc.n)
  exact ⟨E₁, E₂, hE, h₁.trans (hq _), h₂.trans (hq _)⟩

theorem sqrtBound_6 {T : ℝ} (hT : 100 ≤ T) : 30 / T ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := by
  have hT0Impl : 0 < T := by linarith
  have hLogBound_37 : Real.log 100 ≤ Real.log T := Real.log_le_log (by norm_num) hT
  have h4 : 4 * Real.log 30 ≤ 3 * Real.log 100 := by
    have h1 : Real.log ((30 : ℝ) ^ 4) ≤ Real.log ((100 : ℝ) ^ 3) :=
      Real.log_le_log (by norm_num) (by norm_num)
    simpa [Real.log_pow] using h1
  have hLogEqLogNonneg_5 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have e1 : 30 / T = Real.exp (Real.log 30 - Real.log T) := by
    rw [Real.exp_sub, Real.exp_log (by norm_num), Real.exp_log hT0Impl]
  have e2 : ((1 / 3 : ℝ)) ^ 5 = 1 / 243 := by norm_num
  rw [e1, Real.rpow_def_of_pos hT0Impl, e2]
  apply Real.exp_le_exp.2
  linarith

theorem sqrtBound {T G t Λ : ℝ} (hT : 100 ≤ T) (hIndepGt : T ≤ G) (ht : 1 ≤ t) (hΛ : (t * G * T) ^ 1000 ≤ Λ) :
    (G * T ^ 2) ^ 10 ≤ Λ ∧
    (t * ((G + G + 1 / (G * T ^ 2)) + (G + G + 10 ^ 4 * (G + G + 1) * Real.log (G * T ^ 2)) + 1) * T) ^ 100 ≤ Λ ∧
    ((t * ((G + G + 1 / (G * T ^ 2)) + (G + G + 10 ^ 4 * (G + G + 1) * Real.log (G * T ^ 2)) + 1) * T) ^ 10 +
        (G + G + 10 ^ 4 * (G + G + 1) * Real.log (G * T ^ 2)) + 2000 * (3 * G) * (2 * (3 * G) / (1 / T))) /
      ((8 * (3 * G) * T ^ 2)⁻¹ * Λ) ≤ 1 / 4 ∧
    T ^ 6 ≤ Λ / 100 := by
  have hG : 100 ≤ G := hT.trans hIndepGt
  have hT0Impl : 0 ≤ T := by linarith
  have hG0Impl : 0 ≤ G := by linarith
  have ht0Impl : 0 ≤ t := by linarith
  have htT : 1 ≤ t * T := by nlinarith
  have realInProof_49 : 1 ≤ t * G := by nlinarith
  have hEvalNeZero : G ≤ t * G * T := by
    calc G = G * 1 := by ring
      _ ≤ G * (t * T) := mul_le_mul_of_nonneg_left htT hG0Impl
      _ = t * G * T := by ring
  have hEvalGtInl : T ≤ t * G * T := by
    calc T = T * 1 := by ring
      _ ≤ T * (t * G) := mul_le_mul_of_nonneg_left realInProof_49 hT0Impl
      _ = t * G * T := by ring
  have hMulEqBy_189 : t * T ≤ t * G * T := by
    calc t * T = t * T * 1 := by ring
      _ ≤ t * T * G := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = t * G * T := by ring
  have hGT : 100 * 100 ≤ G * T := mul_le_mul hG hT (by norm_num) hG0Impl
  have hMulEqBy_279 : G * T ≤ t * G * T := by
    calc G * T = G * T * 1 := by ring
      _ ≤ G * T * t := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = t * G * T := by ring
  have hPowEqBy_691 : G * T ^ 2 ≤ (t * G * T) ^ 2 := by
    have e : G * T ^ 2 = (G * T) * T := by ring
    rw [e, sq]
    exact mul_le_mul hMulEqBy_279 hEvalGtInl hT0Impl (by positivity)
  have hPowIdentity_908 : 0 < G * T ^ 2 := by positivity
  have hPowIdentity_617 : 1 ≤ G * T ^ 2 := by nlinarith
  have hK : 2000 * (3 * G) * (2 * (3 * G) / (1 / T)) = 36000 * (G * (G * T)) := by
    have hAlgebraMapNeMapNeZero_2 : T ≠ 0 := by positivity
    field_simp
    ring
  have hK1 : G * (G * T) ≤ (t * G * T) ^ 2 := by
    rw [sq]; exact mul_le_mul hEvalNeZero hMulEqBy_279 (by positivity) (by positivity)
  have hc0 : 0 < 8 * (3 * G) * T ^ 2 := by positivity
  have hcx : 8 * (3 * G) * T ^ 2 ≤ 24 * (t * G * T) ^ 2 := by nlinarith
  have hinv : 1 / (G * T ^ 2) ≤ 1 := by rw [div_le_iff₀ hPowIdentity_908]; linarith
  have hDivPosIdentity : 0 ≤ 1 / (G * T ^ 2) := by positivity
  have hL0Impl : 0 ≤ Real.log (G * T ^ 2) := Real.log_nonneg hPowIdentity_617
  have hOneLeLog : Real.log (G * T ^ 2) ≤ (t * G * T) ^ 2 := by
    have := Real.log_le_sub_one_of_pos hPowIdentity_908
    linarith
  rw [hK]
  generalize Real.log (G * T ^ 2) = L at hL0Impl hOneLeLog ⊢
  generalize 1 / (G * T ^ 2) = I at hinv hDivPosIdentity ⊢
  generalize 8 * (3 * G) * T ^ 2 = c at hc0 hcx ⊢
  generalize t * G * T = x at hEvalNeZero hEvalGtInl hMulEqBy_189 hMulEqBy_279 hPowEqBy_691 hK1 hcx hOneLeLog hΛ ⊢
  have hx : 10000 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hAevalEqPow : ∀ {a b : ℕ}, a ≤ b → x ^ a ≤ x ^ b := fun h => pow_le_pow_right₀ hx1 h
  have hValueNonneg_23 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hPowLeX_3 : x ≤ x ^ 4 := by simpa using hAevalEqPow (a := 1) (b := 4) (by norm_num)
  have hprodImpl : (10 : ℝ) ^ 4 * (G + G + 1) * L ≤ x * (3 * x) * x ^ 2 :=
    mul_le_mul (mul_le_mul (by linarith [show (10 : ℝ) ^ 4 = 10000 by norm_num]) (by linarith)
      (by positivity) hx0) hOneLeLog hL0Impl (by positivity)
  have hB0 : 0 ≤ G + G + 10 ^ 4 * (G + G + 1) * L := by
    have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 ^ 4) (by linarith : (0 : ℝ) ≤ G + G + 1)) hL0Impl
    linarith
  have hordle : G + G + 10 ^ 4 * (G + G + 1) * L ≤ 5 * x ^ 4 := by
    have e : x * (3 * x) * x ^ 2 = 3 * x ^ 4 := by ring
    linarith
  generalize G + G + 10 ^ 4 * (G + G + 1) * L = B at hB0 hordle ⊢
  have hS0 : 0 ≤ G + G + I + B + 1 := by linarith
  have hSLeStep : G + G + I + B + 1 ≤ 9 * x ^ 4 := by linarith
  have hM0Impl : 0 ≤ t * (G + G + I + B + 1) * T := by positivity
  have hAevalEqZero : t * (G + G + I + B + 1) * T ≤ x ^ 6 := by
    calc t * (G + G + I + B + 1) * T = (G + G + I + B + 1) * (t * T) := by ring
      _ ≤ (9 * x ^ 4) * x := mul_le_mul hSLeStep hMulEqBy_189 (by positivity) (by positivity)
      _ = 9 * x ^ 5 := by ring
      _ ≤ x * x ^ 5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = x ^ 6 := by ring
  generalize t * (G + G + I + B + 1) * T = M at hM0Impl hAevalEqZero ⊢
  have hK2 : 36000 * (G * (G * T)) ≤ 4 * x ^ 4 := by
    have hx2 : 10000 ≤ x ^ 2 := by nlinarith
    have e : x ^ 4 = x ^ 2 * x ^ 2 := by ring
    nlinarith [mul_nonneg (sq_nonneg x) (by linarith : (0 : ℝ) ≤ x ^ 2 - 9000)]
  generalize 36000 * (G * (G * T)) = K at hK2 ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (G * T ^ 2) ^ 10 ≤ (x ^ 2) ^ 10 := pow_le_pow_left₀ hPowIdentity_908.le hPowEqBy_691 10
      _ = x ^ 20 := by ring
      _ ≤ x ^ 1000 := hAevalEqPow (by norm_num)
      _ ≤ Λ := hΛ
  · calc M ^ 100 ≤ (x ^ 6) ^ 100 := pow_le_pow_left₀ hM0Impl hAevalEqZero 100
      _ = x ^ 600 := by ring
      _ ≤ x ^ 1000 := hAevalEqPow (by norm_num)
      _ ≤ Λ := hΛ
  · have hPowEqPowLePowLeft_9 : M ^ 10 ≤ x ^ 60 := by
      calc M ^ 10 ≤ (x ^ 6) ^ 10 := pow_le_pow_left₀ hM0Impl hAevalEqZero 10
        _ = x ^ 60 := by ring
    have h9Impl : 9 * x ^ 4 ≤ x ^ 60 := by
      calc 9 * x ^ 4 ≤ x * x ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = x ^ 5 := by ring
        _ ≤ x ^ 60 := hAevalEqPow (by norm_num)
    have hN : M ^ 10 + B + K ≤ 2 * x ^ 60 := by linarith
    have key : 4 * (M ^ 10 + B + K) * c ≤ Λ := by
      calc 4 * (M ^ 10 + B + K) * c ≤ 4 * (2 * x ^ 60) * (24 * x ^ 2) :=
            mul_le_mul (by linarith) hcx hc0.le (by positivity)
        _ = 192 * x ^ 62 := by ring
        _ ≤ x * x ^ 62 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = x ^ 63 := by ring
        _ ≤ x ^ 1000 := hAevalEqPow (by norm_num)
        _ ≤ Λ := hΛ
    rw [div_le_iff₀ (mul_pos (inv_pos.2 hc0) hValueNonneg_23)]
    calc M ^ 10 + B + K = 1 / 4 * (c⁻¹ * (4 * (M ^ 10 + B + K) * c)) := by
          rw [mul_comm (4 * (M ^ 10 + B + K)) c, ← mul_assoc c⁻¹ c, inv_mul_cancel₀ hc0.ne', one_mul]; ring
      _ ≤ 1 / 4 * (c⁻¹ * Λ) := by gcongr
  · rw [le_div_iff₀ (by norm_num)]
    calc T ^ 6 * 100 ≤ x ^ 6 * x := mul_le_mul (pow_le_pow_left₀ hT0Impl hEvalGtInl 6) (by linarith) (by norm_num) (by positivity)
      _ = x ^ 7 := by ring
      _ ≤ x ^ 1000 := hAevalEqPow (by norm_num)
      _ ≤ Λ := hΛ

end ArtinLSeries.BoxShearEstimates.MeasureTheoryBigOperatorsTheory_2
