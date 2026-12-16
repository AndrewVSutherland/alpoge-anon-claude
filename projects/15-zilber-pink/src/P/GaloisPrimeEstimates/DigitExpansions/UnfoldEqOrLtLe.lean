module
public import P.ResidueConePoints.PrimewiseSpans.MeasurableConditionCardCondition
public import P.ResidueConePoints.ProfileSpans.LabSpanRange
import P.ResidueConePoints.PrimewiseSpans.DistLeLog
import P.GaloisReductionEstimates.UniformModularVariables.DistLeCard
import P.ResidueConePoints.TransvectionCones.AppIncGt
import P.ResidueConePoints.ProfileSpans.SqrtBound
import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules
import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem PairMemDomUpperData.coreIdentity_3 (w : PairMemDomUpperData) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) :
    w.lNeCard P n a E = (w.core P).evalEqZero_2 (Cone.lNeCard (w.sys P h7) n a fun o α => E α o) := by
  unfold PairMemDomUpperData.lNeCard Cone.lNeCard
  rw [spanIdentity_10]
  simp only [PairMemDomUpperData.coneImpl, dif_pos h7]

theorem indepGt_11 {m : ℕ} [NeZero m] {E : σ → MixedSampleSpace → ZMod m} {E' : σ' → MixedSampleSpace → ZMod m}
    (h : IsUniformLocal fun o α => Sum.elim E E' α o) :
    IsUniformLocal (fun o α => E α o) ∧ IsUniformLocal (fun o α => E' α o) ∧ Indep (fun o α => E α o) (fun o α => E' α o) :=
  indepIff.1 (ExportDependsOnTheory.submoduleIndep h (Equiv.sumArrowEquivProdArrow σ σ' (ZMod m)))

section Core
variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (IsSymmSubCondition : ArithmeticProofFramework.PrimePowerModules.PrimePowerFiltrationSystem D) {n : ℕ}

theorem coneIdentity_16 {A : σ → ℕ → ℝ → ℝ≥0} {A' : σ' → ℕ → ℝ → ℝ≥0} (hA : ∀ α, MeasurableCondition n (A α))
    (hA' : ∀ α, MeasurableCondition n (A' α)) {E : σ → MixedSampleSpace → ZMod (p ^ n)} {E' : σ' → MixedSampleSpace → ZMod (p ^ n)}
    (hU : IsUniformLocal fun o α => Sum.elim E E' α o) {Γ : Type} {V : MixedSampleSpace → Γ}
    (hi : Indep (fun o α => E' α o) (pairVariables V fun o α => E α o)) :
    projFixedByStabilizer V (Cone.lNeCard IsSymmSubCondition n (Sum.elim A A') fun o α => Sum.elim E E' α o) =
      projFixedByStabilizer V (Cone.lNeCard IsSymmSubCondition n A fun o α => E α o) := by
  obtain ⟨hE, hEImpl, -⟩ := indepGt_11 hU
  have hIntegrableGtMul_2 : ∀ α, MeasurableCondition n (Sum.elim A A' α) := by
    rintro (α | α)
    · exact hA α
    · exact hA' α
  rw [Cone.inlIdentity_7 IsSymmSubCondition hIntegrableGtMul_2 hU, RadialMetricAction.boxMidIdentityEq]
  exact projectionToBaseCongrMatrixEq hi (fun ω ω' h => congrArg Prod.fst h) ((Cone.spanIdentityEqv IsSymmSubCondition hA').isCentered _ hEImpl)
    (Cone.submoduleMatrix_15 IsSymmSubCondition hA' hEImpl) ((Cone.submoduleMatrix_15 IsSymmSubCondition hA hE).mono fun ω ω' h => congrArg Prod.snd h)

theorem distLeCard_4 {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, MeasurableCondition n (A α)) {ϱ : ℝ≥0}
    (hLamBound_3 : ∀ α i μ, A α i μ ≤ ϱ) {E : σ → MixedSampleSpace → ZMod (p ^ n)} {V : σ → MixedSampleSpace → ℤ} (hV : ∀ α, Loc (V α)) {τ' : ℝ}
    (isSymmInProof_32 : 0 ≤ τ') (hτ₁ : τ' ≤ 1 / 4) (hE : SubmoduleCondition_2 τ' E V) :
    dist (Cone.lNeCard IsSymmSubCondition n A fun o α => E α o) (projFixedByStabilizer (fun o α => V α o) (Cone.lNeCard IsSymmSubCondition n A fun o α => E α o)) ≤
      4 * ϱ * Fintype.card σ * toFunToLex (2 * τ') (n * Real.log p) :=
  distLeCard_3 IsSymmSubCondition hA hLamBound_3 hE.1 (Loc.productSubmodules hV) (f := fun α z => (z α : ZMod (p ^ n))) isSymmInProof_32 hτ₁ fun α => hE.2 α

end Core

theorem sqrtLePow_4 {S : ℝ} (hS : 100 ≤ S) {N : ℕ} (hN : S ^ 20 ≤ N) {k : ℝ} (hk : k ≤ S⁻¹ ^ 4) :
    S⁻¹ ^ 9 / 2 + 2 * S ^ 3 / Real.sqrt (N * (S⁻¹ ^ 9 / 2)) + k ≤ S⁻¹ ^ 2 := by
  have hS0 : 0 < S := by linarith
  have hkeyImpl : 4 * S ^ 5 ≤ Real.sqrt (N * (S⁻¹ ^ 9 / 2)) := by
    rw [show 4 * S ^ 5 = Real.sqrt ((4 * S ^ 5) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have h1 : S ^ 20 * (S⁻¹ ^ 9 / 2) ≤ (N : ℝ) * (S⁻¹ ^ 9 / 2) :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    have h2 : S ^ 20 * (S⁻¹ ^ 9 / 2) = S ^ 10 * S / 2 := by
      field_simp
    have h3 : (4 * S ^ 5) ^ 2 ≤ S ^ 10 * S / 2 := by
      have h10Impl : 0 < S ^ 10 := by positivity
      nlinarith
    linarith
  have hsq : 0 < Real.sqrt (N * (S⁻¹ ^ 9 / 2)) := lt_of_lt_of_le (by positivity) hkeyImpl
  have h3 : 2 * S ^ 3 / Real.sqrt (N * (S⁻¹ ^ 9 / 2)) ≤ S⁻¹ ^ 2 / 2 := by
    rw [div_le_iff₀ hsq]
    calc 2 * S ^ 3 = S⁻¹ ^ 2 / 2 * (4 * S ^ 5) := by field_simp; ring
      _ ≤ S⁻¹ ^ 2 / 2 * Real.sqrt (N * (S⁻¹ ^ 9 / 2)) := by gcongr
  have ht0Impl : 0 < S⁻¹ := inv_pos.2 hS0
  have ht1Impl : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
  have h4 : S⁻¹ ^ 9 / 2 + S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 / 2 := by
    have h7 : S⁻¹ ^ 7 ≤ 1 / 100 := le_trans (pow_le_of_le_one ht0Impl.le (by linarith) (by norm_num)) ht1Impl
    have h2 : S⁻¹ ^ 2 ≤ 1 / 100 := le_trans (pow_le_of_le_one ht0Impl.le (by linarith) (by norm_num)) ht1Impl
    have intermediateFieldIndepConditionMap : S⁻¹ ^ 9 = S⁻¹ ^ 2 * S⁻¹ ^ 7 := by ring
    have e4 : S⁻¹ ^ 4 = S⁻¹ ^ 2 * S⁻¹ ^ 2 := by ring
    have hp : 0 ≤ S⁻¹ ^ 2 := by positivity
    have a1 : S⁻¹ ^ 2 * S⁻¹ ^ 7 ≤ S⁻¹ ^ 2 * (1 / 100) := mul_le_mul_of_nonneg_left h7 hp
    have a2 : S⁻¹ ^ 2 * S⁻¹ ^ 2 ≤ S⁻¹ ^ 2 * (1 / 100) := mul_le_mul_of_nonneg_left h2 hp
    rw [intermediateFieldIndepConditionMap, e4]
    linarith
  linarith

theorem algebraMapLePow {S G : ℝ} (hS : 100 ≤ S) (hG : 1 ≤ G) (differentiableOnEqExp : Real.log G ≤ S) {N : ℕ}
    (hN : (N : ℝ) ≤ 2 * S ^ 20) : 4 * 10 ^ 5 * (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2) ≤ S ^ 30 := by
  have hS0 : 0 < S := by linarith
  have hAlgebraMapNeZero : 0 ≤ Real.log G := Real.log_nonneg hG
  have hl : Real.log (G ^ 2) ≤ 2 * S := by rw [Real.log_pow]; push_cast; linarith
  have hl2Impl : 0 ≤ Real.log (G ^ 2) := by rw [Real.log_pow]; positivity
  have h3 : S ^ 3 + 1 ≤ 2 * S ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (show (1:ℝ) ≤ S by linarith) 3]
  calc 4 * 10 ^ 5 * (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2)
      ≤ 4 * 10 ^ 5 * (2 * S ^ 20) * (2 * S ^ 3) * (2 * S) := by gcongr
    _ = 3200000 * S ^ 24 := by ring
    _ ≤ S ^ 6 * S ^ 24 := by
        gcongr
        calc (3200000 : ℝ) ≤ 100 ^ 6 := by norm_num
          _ ≤ S ^ 6 := by gcongr
    _ = S ^ 30 := by ring

theorem powPos_4 {ω : TotalDegreeRegularCondition} {S G : ℝ} (h : UltrafilterFilterAtTopUniformOnData ω S G) :
    0 < S ∧ 1 ≤ G ∧ 100 ≤ G ^ 2 ∧ 1 / G ^ 2 ≤ S⁻¹ ^ 9 / 2 ∧ S ^ 3 ≤ G ^ 2 ∧ 4 * G ≤ G ^ 2 ∧
      2 * S ^ 20 ≤ G ^ 2 ∧ (G ^ 2) ^ 140 ≤ ω.Λ := by
  obtain ⟨hS, hSLeSubmoduleCompletion, -, hΛ⟩ := h
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hLamEqZeroLe : ∀ k ≤ 50, S ^ k ≤ G := fun k hk => le_trans (pow_le_pow_right₀ hS1 hk) hSLeSubmoduleCompletion
  have hSqrt_8 : S ≤ G := by simpa using hLamEqZeroLe 1 (by norm_num)
  have hG1Impl : 1 ≤ G := by linarith
  have liftInProof_38 : G ≤ G ^ 2 := by nlinarith
  have hPowEqLeRfl : 2 * S ^ 20 ≤ S ^ 21 := by
    rw [pow_succ]; nlinarith [pow_pos hS0 20]
  have hPowEqBy_263 : 2 * S ^ 9 ≤ S ^ 10 := by
    rw [pow_succ]; nlinarith [pow_pos hS0 9]
  refine ⟨hS0, hG1Impl, by nlinarith, ?_, le_trans (hLamEqZeroLe 3 (by norm_num)) liftInProof_38, by nlinarith,
    le_trans hPowEqLeRfl (le_trans (hLamEqZeroLe 21 (by norm_num)) liftInProof_38), ?_⟩
  · have h9Impl : 2 * S ^ 9 ≤ G ^ 2 := le_trans hPowEqBy_263 (le_trans (hLamEqZeroLe 10 (by norm_num)) liftInProof_38)
    have hp : 0 < 2 * S ^ 9 := by positivity
    calc 1 / G ^ 2 ≤ 1 / (2 * S ^ 9) := one_div_le_one_div_of_le hp h9Impl
      _ = S⁻¹ ^ 9 / 2 := by field_simp
  · calc (G ^ 2) ^ 140 = G ^ 280 := by ring
      _ ≤ G ^ 1000 := pow_le_pow_right₀ hG1Impl (by norm_num)
      _ ≤ ω.Λ := hΛ

theorem sqrtBound_12 {S : ℝ} (hS : 100 ≤ S) {N : ℕ} (hN : S ^ 20 ≤ N) :
    S⁻¹ ^ 9 / 2 + 2 * S ^ 3 / Real.sqrt N ≤ 1 / S := by
  have hS0 : 0 < S := by linarith
  have hkeyImpl : S ^ 10 ≤ Real.sqrt N := by
    rw [show S ^ 10 = Real.sqrt ((S ^ 10) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by rw [← pow_mul]; exact hN)
  have hsq : 0 < Real.sqrt N := lt_of_lt_of_le (by positivity) hkeyImpl
  have h1 : 2 * S ^ 3 / Real.sqrt N ≤ 1 / (2 * S) := by
    rw [div_le_div_iff₀ hsq (by positivity)]
    have h6Impl : 4 ≤ S ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS 6)
    calc 2 * S ^ 3 * (2 * S) = 4 * S ^ 4 := by ring
      _ ≤ S ^ 6 * S ^ 4 := by gcongr
      _ = 1 * S ^ 10 := by ring
      _ ≤ 1 * Real.sqrt N := by gcongr
  have h2 : S⁻¹ ^ 9 / 2 ≤ 1 / (2 * S) := by
    have ht0Impl : 0 < S⁻¹ := inv_pos.2 hS0
    have : S⁻¹ ^ 9 ≤ S⁻¹ := pow_le_of_le_one ht0Impl.le (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
    have e : 1 / (2 * S) = S⁻¹ / 2 := by field_simp
    rw [e]; linarith
  have e : 1 / S = 1 / (2 * S) + 1 / (2 * S) := by field_simp; ring
  linarith

theorem sumBound_30 (ω : TotalDegreeRegularCondition) {f : Nat.Primes → ℝ} {Q : Nat.Primes → Prop} [DecidablePred Q]
    {C ε c : ℝ} (hC : 0 ≤ C) (hQ : ω.EvalGtNcardCondition ε Q) :
    ∑ P ∈ ω.S, ω.w P * (f P + c + (if Q P then 0 else C)) ≤ ∑ P ∈ ω.S, ω.w P * f P + c + C * ε := by
  have hQ' : ∑ P ∈ ω.S, (if ¬ Q P then ω.w P else 0) ≤ ε := by
    unfold TotalDegreeRegularCondition.EvalGtNcardCondition at hQ
    rw [Finset.sum_filter] at hQ
    convert hQ
  have hsum : ∑ P ∈ ω.S, ω.w P * (f P + c + (if Q P then 0 else C)) =
      ∑ P ∈ ω.S, ω.w P * f P + c * ∑ P ∈ ω.S, ω.w P + ∑ P ∈ ω.S, ω.w P * (if Q P then 0 else C) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun P _ => by ring
  have hUnivGtGood : ∑ P ∈ ω.S, ω.w P * (if Q P then 0 else C) ≤ C * ε := by
    calc ∑ P ∈ ω.S, ω.w P * (if Q P then 0 else C)
        ≤ ∑ P ∈ ω.S, C * (if ¬ Q P then ω.w P else 0) := by
          refine Finset.sum_le_sum fun P _ => ?_
          by_cases hq : Q P
          · simp [hq]
          · simp [hq, mul_comm]
      _ = C * ∑ P ∈ ω.S, (if ¬ Q P then ω.w P else 0) := by rw [Finset.mul_sum]
      _ ≤ C * ε := mul_le_mul_of_nonneg_left hQ' hC
  rw [hsum, ω.expLeAdd, mul_one]
  linarith

theorem submoduleIndepEquivGt {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)] [∀ α, Fintype (Δ α)] {E : (α : σ) → MixedSampleSpace → Γ α}
    {Q : (α : σ) → MixedSampleSpace → Δ α} (h : IsUniformLocal fun o α => (E α o, Q α o)) : IsUniformLocal fun o α => E α o :=
  ExportDependsOnTheory.submoduleSubmoduleHA (E := fun o α => E α o) (E' := fun o α => Q α o)
    (ExportDependsOnTheory.submoduleIndep h (Equiv.arrowProdEquivProdArrow σ Γ Δ))

theorem elimGt_11 {m : ℕ} [NeZero m] {E : σ → MixedSampleSpace → ZMod m} {E' : σ' → MixedSampleSpace → ZMod m}
    (h : IsUniformLocal fun o α => E α o) (h' : IsUniformLocal fun o α => E' α o)
    (hi : Indep (fun o α => E α o) (fun o α => E' α o)) : IsUniformLocal fun o α => Sum.elim E E' α o := by
  have := ExportDependsOnTheory.submoduleIndep (indepIff.2 ⟨h, h', hi⟩) (Equiv.sumArrowEquivProdArrow σ σ' (ZMod m)).symm
  convert this using 1
  funext o β
  cases β <;> rfl

theorem submoduleLeT {m q : ℕ} [NeZero m] {X : MixedSampleSpace → ZMod q} {E : MixedSampleSpace → ZMod m} {Q : MixedSampleSpace → ℕ} {t : ℝ}
    (h : eventProbability (fun o => lieLeNorm X o ≠ lieLeNorm E o + (m : ℤ) * (Q o : ℤ)) ≤ t) : eventProbability (fun o => E o ≠ submoduleInProof_2 m (lieLeNorm X) o) ≤ t := by
  refine le_trans (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe (B := fun o => lieLeNorm X o ≠ lieLeNorm E o + (m : ℤ) * (Q o : ℤ)) fun o ho heq => ho ?_) h
  show E o = ((lieLeNorm X o : ℤ) : ZMod m)
  rw [heq]
  simp [lieLeNorm, ZMod.natCast_self, ZMod.natCast_zmod_val]

theorem unfoldEqOrLtLe {S : ℝ} (hS : 100 ≤ S) {m q : ℕ} (hq : 4 * (m : ℝ) * S ^ 20 ≤ q) :
    (m : ℝ) / q ≤ rankLeMinpoly S := by
  unfold rankLeMinpoly
  have hS0 : 0 < S := by linarith
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0; simp only [Nat.cast_zero, zero_div]; positivity
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hq0Impl : 0 < (q : ℝ) := lt_of_lt_of_le (by positivity) hq
  rw [div_le_iff₀ hq0Impl, inv_pow]
  have h1 : (m : ℝ) * S ^ 20 ≤ q := by nlinarith [pow_pos hS0 20]
  calc (m : ℝ) = (S ^ 20)⁻¹ * (m * S ^ 20) := by field_simp
    _ ≤ (S ^ 20)⁻¹ * q := by gcongr

end ZeroFreeHalfPlane
