import P.NumberFieldAbc.DenominatorBounds.ArithmeticVariantsCondition
import P.NumberFieldAbc.DenominatorBounds.NumberFieldInfinitePlaceCondition
import P.NumberFieldAbc.DenominatorBounds.WittVector
import P.NumberFieldAbc.RelativeForm.ValueNonnegUnfold

noncomputable section
namespace Arithmetic.Variants.BelowCondition
open NumberField Module Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open Arithmetic.modularFormCard (varLocalHeight)
open AbcStatement (ht)

namespace EffectiveFormLiftCondition_2

variable {F : Type} [Field F] [NumberField F]

theorem oneBound_11 (F : Type) [Field F] [NumberField F] : 1 ≤ cfInProof_2 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h1 : 0 ≤ Real.log (finrank ℚ F : ℝ) := Real.log_nonneg hd
  have h2 := valueNonneg_11 F
  unfold cfInProof_2
  nlinarith

theorem mulLeAdd_2 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h := Height.logHeight₁_mul_le x y
  rw [← DegreeOneTransferLemmas.NumberFieldFinrankCondition_10.NumberFieldInfinitePlaceCondition_11.finrankEqLog, ← DegreeOneTransferLemmas.NumberFieldFinrankCondition_10.NumberFieldInfinitePlaceCondition_11.finrankEqLog,
    ← DegreeOneTransferLemmas.NumberFieldFinrankCondition_10.NumberFieldInfinitePlaceCondition_11.finrankEqLog, ← mul_add] at h
  exact le_of_mul_le_mul_left h hd

theorem powEqMul_3 (x : F) (n : ℕ) : ht (x ^ n) = n * ht x := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have h := Height.logHeight₁_pow x n
  rw [← DegreeOneTransferLemmas.NumberFieldFinrankCondition_10.NumberFieldInfinitePlaceCondition_11.finrankEqLog, ← DegreeOneTransferLemmas.NumberFieldFinrankCondition_10.NumberFieldInfinitePlaceCondition_11.finrankEqLog] at h
  apply mul_left_cancel₀ hd
  rw [h]; ring

theorem logBound_11 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv]
  exact (mulLeAdd_2 x y⁻¹).trans_eq (by rw [(DegreeOneTransferLemmas.NumberFieldFinrankCondition_10.heightLogHeight_2 F).1 y])

theorem mulLeAdd_3 (x y : 𝓞 F) : varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y := ((Arithmetic.V.DegreeOneTransfer.finrankFinrankPos F).2 x y).1

theorem powLeMul (x : 𝓞 F) (n : ℕ) : varLocalHeight (x ^ n) ≤ n * varLocalHeight x := by
  induction n with
  | zero =>
    have h := ((Arithmetic.V.DegreeOneTransfer.finrankFinrankPos F).2 x x).2.2.2.2.2.2.2.2.2 1
    simp only [Int.cast_one] at h
    simp [h, Arithmetic.intLogHeight]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [mulLeAdd_3 (x ^ n) x]

theorem sumLeLog {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, varLocalHeight (g i) ≤ B) :
    varLocalHeight (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := ((Arithmetic.V.DegreeOneTransfer.finrankFinrankPos F).2 0 0).2.2.2.2.2.2.2.2.2 0
    simp only [Int.cast_zero] at h0
    simp [h0, Arithmetic.intLogHeight, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := ((Arithmetic.V.DegreeOneTransfer.finrankFinrankPos F).2 (g a) (∑ i ∈ s, g i)).2.1
    push_cast
    have h4 : max (varLocalHeight (g a)) (varLocalHeight (∑ i ∈ s, g i)) ≤ B + s.card :=
        max_le (by linarith [s.card.cast_nonneg (α := ℝ)]) h2
    linarith

theorem supportGtLog_3 {x : F} (hx : x ≠ 0) :
    (Function.support fun w : FinitePlace F => Real.log (w x)).Finite := by
  refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw => ?_
  intro h
  apply hw
  simp only at h ⊢
  rw [h, Real.log_one]

theorem mulLePow_54 {a b e g A' s c' : ℝ} (ha : 0 ≤ a) (ha' : a ≤ A') (hb : 0 ≤ b) (hb' : b ≤ s)
    (he : 0 ≤ e)
    (heImpl : e ≤ s) (hg : 0 ≤ g) (hg' : g ≤ c') : a * b * e * g ≤ A' * s ^ 2 * c' := by
  have h1 : a * b ≤ A' * s := mul_le_mul ha' hb' hb (ha.trans ha')
  have h2 : a * b * e ≤ A' * s * s := mul_le_mul h1 heImpl he (by nlinarith)
  have h3 : a * b * e * g ≤ A' * s * s * c' :=
    mul_le_mul h2 hg' hg (mul_nonneg (mul_nonneg (ha.trans ha') (hb.trans hb')) (hb.trans hb'))
  linarith

theorem valuePos_109 (w : FinitePlace F) {x : F} (hx : x ≠ 0) : 0 < w x :=
  (by positivity : 0 ≤ w x).lt_of_ne (Ne.symm (by simpa using hx))

omit [NumberField F] in
theorem valuePos_162 (v : InfinitePlace F) {x : F} (hx : x ≠ 0) : 0 < v x :=
  (by positivity : 0 ≤ v x).lt_of_ne (Ne.symm (by simpa using hx))

theorem finitePlaceLeCard {φ : Type} [Fintype φ] (A : ℕ) (R : ℝ) {U Θ : F} {n β : φ → F}
    (b : FinitePlace F → φ)
    (hU : U ≠ 0) (hΘ : Θ ≠ 0) (hn : ∀ f, n f ≠ 0) (hβ : ∀ f, β f ≠ 0)
    (hdivImpl : ∀ w : FinitePlace F, w (U * (n (b w) ^ A / (β (b w) * Θ))) ≤ 1)
    (hfin : ∀ f (S : Finset (FinitePlace F)), (∀ w ∈ S, b w = f) → ∑ w ∈ S,
        -Real.log (w (n f)) ≤ R) :
    ∑ᶠ w : FinitePlace F, Real.log (w U) ≤
      A * (Fintype.card φ * R) + ∑ᶠ w : FinitePlace F, Real.log (w (β (b w))) +
        ∑ᶠ w : FinitePlace F, Real.log (w Θ) := by
  classical
  set S : Finset (FinitePlace F) := (supportGtLog_3 hU).toFinset ∪
      (supportGtLog_3 hΘ).toFinset ∪
    Finset.univ.biUnion fun f => (supportGtLog_3 (hβ f)).toFinset with hS
  have hsU : Function.support (fun w : FinitePlace F => Real.log (w U)) ⊆ S :=
      fun w hw => Finset.mem_coe.2 (by
    rw [hS]; exact Finset.mem_union_left _
        (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 hw)))
  have hSupportEqMemCoe : Function.support (fun w : FinitePlace F => Real.log (w Θ)) ⊆ S :=
      fun w hw => Finset.mem_coe.2 (by
    rw [hS]; exact Finset.mem_union_left _
        (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hw)))
  have hSDistinct : Function.support (fun w : FinitePlace F => Real.log (w (β (b w)))) ⊆ S := fun w hw =>
    Finset.mem_coe.2 (by
      rw [hS]
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b w, Finset.mem_univ _,
        (Set.Finite.mem_toFinset (supportGtLog_3 (hβ (b w)))).2 hw⟩))
  rw [finsum_eq_sum_of_support_subset _ hsU, finsum_eq_sum_of_support_subset _ hSDistinct,
    finsum_eq_sum_of_support_subset _ hSupportEqMemCoe]
  have hptImpl : ∀ w : FinitePlace F, Real.log (w U) ≤
      -(A * Real.log (w (n (b w)))) + Real.log (w (β (b w))) + Real.log (w Θ) := fun w => by
    have h1 := hdivImpl w
    have hU' := valuePos_109 w hU
    have hn' := valuePos_109 w (hn (b w))
    have hβ' := valuePos_109 w (hβ (b w))
    have hCarrierBound := valuePos_109 w hΘ
    simp only [map_mul, map_div₀, map_pow] at h1
    have h2 : Real.log (w U * (w (n (b w)) ^ A / (w (β (b w)) * w Θ))) ≤ 0 :=
      Real.log_nonpos (by positivity) h1
    rw [Real.log_mul hU'.ne' (by positivity), Real.log_div (by positivity) (by positivity),
        Real.log_pow,
      Real.log_mul hβ'.ne' hCarrierBound.ne'] at h2
    linarith
  have hsum : -∑ w ∈ S, Real.log (w (n (b w))) ≤ Fintype.card φ * R := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_fiberwise S b]
    calc ∑ f, ∑ w ∈ S with b w = f, -Real.log (w (n (b w)))
        = ∑ f, ∑ w ∈ S with b w = f, -Real.log (w (n f)) :=
          Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun w hw => by
            rw [(Finset.mem_filter.1 hw).2]
      _ ≤ ∑ _f : φ, R := Finset.sum_le_sum fun f _ => hfin f _ fun w hw =>
          (Finset.mem_filter.1 hw).2
      _ = Fintype.card φ * R := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  calc ∑ w ∈ S, Real.log (w U)
      ≤ ∑ w ∈ S, (-(A * Real.log (w (n (b w)))) + Real.log (w (β (b w))) + Real.log (w Θ)) :=
        Finset.sum_le_sum fun w _ => hptImpl w
    _ = A * -∑ w ∈ S, Real.log (w (n (b w))) + ∑ w ∈ S, Real.log (w (β (b w))) +
        ∑ w ∈ S, Real.log (w Θ) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
            ← Finset.mul_sum]; ring
    _ ≤ A * (Fintype.card φ * R) + ∑ w ∈ S, Real.log (w (β (b w))) + ∑ w ∈ S, Real.log (w Θ) := by
        gcongr

theorem addLeFactorial {A k p c E J : ℝ} (hA : 0 ≤ A) (hk : 0 ≤ k) (hp : 0 ≤ p) (hc : 0 ≤ c)
    (hE : 1 ≤ E)
    (hELeJ : E ≤ J) :
    p * (A * ((k * c + 2) * J) + c * J +
        ((p + 2) * E + A * ((k * c + 2) * J) + (p * c + 2) * J + p) +
        (p * c + 2) * J) + (p + 5) * E ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * J ∧
      (k * c + 2) * J ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * J ∧
      (p + 2) * E ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * J ∧
      4 * E ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * E ∧
      (p + 2) * E + 2 * A * p * E + 2 * A ≤ 100 * ((A + 2) * (k + p + 2) ^ 2 * (c + 1)) * E := by
  set K := (A + 2) * (k + p + 2) ^ 2 * (c + 1) with hK
  have hJ0Impl : 0 ≤ J := by linarith
  have hE0 : 0 ≤ E := by linarith
  have hA' : A ≤ A + 2 := by linarith
  have hAddEqAddMem : (1 : ℝ) ≤ A + 2 := by linarith
  have mulIdentity_8 : k ≤ k + p + 2 := by linarith
  have hps : p ≤ k + p + 2 := by linarith
  have h1s : (1 : ℝ) ≤ k + p + 2 := by linarith
  have hcc : c ≤ c + 1 := by linarith
  have lamInProof_88 : (1 : ℝ) ≤ c + 1 := by linarith
  have m1 := mulLePow_54 hA hA' hp hps hk mulIdentity_8 hc hcc
  have prodEqMul := mulLePow_54 hA hA' hp hps zero_le_one h1s zero_le_one lamInProof_88
  have maxLeMaxRightMap := mulLePow_54 zero_le_one hAddEqAddMem hp hps zero_le_one h1s hc hcc
  have modelInProof := mulLePow_54 zero_le_one hAddEqAddMem hp hps hp hps zero_le_one lamInProof_88
  have sizeInProof := mulLePow_54 zero_le_one hAddEqAddMem hp hps hp hps hc hcc
  have modelInProof_3 := mulLePow_54 zero_le_one hAddEqAddMem hp hps zero_le_one h1s zero_le_one lamInProof_88
  have lieInProof_5 := mulLePow_54 zero_le_one hAddEqAddMem zero_le_one h1s zero_le_one h1s zero_le_one lamInProof_88
  have modelInProof_4 := mulLePow_54 zero_le_one hAddEqAddMem hk mulIdentity_8 zero_le_one h1s hc hcc
  rw [← hK] at m1 prodEqMul maxLeMaxRightMap modelInProof sizeInProof modelInProof_3 lieInProof_5 modelInProof_4
  have e1 : p * (p + 2) * E ≤ p * (p + 2) * J := mul_le_mul_of_nonneg_left hELeJ (by positivity)
  have e2 : (p + 5) * E ≤ (p + 5) * J := mul_le_mul_of_nonneg_left hELeJ (by positivity)
  have e3Impl : p * p ≤ p * p * J := le_mul_of_one_le_right (by positivity) (by linarith)
  have e4 : (p + 2) * E ≤ (p + 2) * J := mul_le_mul_of_nonneg_left hELeJ (by positivity)
  have e5 : 2 * A ≤ 2 * A * E := le_mul_of_one_le_right (by positivity) hE
  have j1Impl := mul_le_mul_of_nonneg_right m1 hJ0Impl
  have j2Impl := mul_le_mul_of_nonneg_right prodEqMul hJ0Impl
  have hValuationSubringGtPowerSeries := mul_le_mul_of_nonneg_right maxLeMaxRightMap hJ0Impl
  have hPowerSeriesGt := mul_le_mul_of_nonneg_right modelInProof hJ0Impl
  have gcdCondition_10 := mul_le_mul_of_nonneg_right sizeInProof hJ0Impl
  have hMulLeMulOfNonnegLeftIdentity_7 := mul_le_mul_of_nonneg_right modelInProof_3 hJ0Impl
  have hMulLeMulOfNonnegRightIdentity_13 := mul_le_mul_of_nonneg_right lieInProof_5 hJ0Impl
  have hMulLeMulOfNonnegRightIdentity_29 := mul_le_mul_of_nonneg_right modelInProof_4 hJ0Impl
  have f2 := mul_le_mul_of_nonneg_right prodEqMul hE0
  have pairIdentity_2 := mul_le_mul_of_nonneg_right modelInProof_3 hE0
  have valueEqZero_24 := mul_le_mul_of_nonneg_right lieInProof_5 hE0
  have g2 : A * 1 * 1 * 1 ≤ K := mulLePow_54 hA hA' zero_le_one h1s zero_le_one h1s zero_le_one lamInProof_88
  have hMulLeMulOfNonnegRightIdentity_2 := mul_le_mul_of_nonneg_right g2 hE0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

end EffectiveFormLiftCondition_2

open EffectiveFormLiftCondition_2 in
theorem oneBoundMax : EffectiveFormLiftCondition_2 := by
  classical
  intro hden hdom hcomImpl ζ φ _ _ A C F _ _ J z β a b hJImpl hz hβ hzb hza
  have hE1 := oneBound_11 F
  have hJ1 : 1 ≤ J := hE1.trans hJImpl
  have hJ0Impl : 0 ≤ J := by linarith
  have hc0 : 0 ≤ max C 0 := le_max_right _ _
  have hCc : C ≤ max C 0 := le_max_left _ _
  have hd0Impl : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hzcImpl : ∀ f i, ht (z f i) ≤ max C 0 * J :=
      fun f i => (hz f i).trans (mul_le_mul_of_nonneg_right hCc hJ0Impl)
  have hCStrictBound : ∀ f, ht (β f) ≤ max C 0 * J :=
      fun f => (hβ f).2.trans (mul_le_mul_of_nonneg_right hCc hJ0Impl)
  obtain ⟨ν, hν⟩ : ∃ x : ℝ, x = ((Fintype.card ζ : ℝ) * max C 0 + 2) * J := ⟨_, rfl⟩
  have hAdjIdentity : ∀ f, ∑ i, ht (z f i) + 2 * cfInProof_2 F ≤ ν := fun f => by
    have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hzcImpl f i
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    rw [hν]; nlinarith
  choose n w hLe_49 hlistInProof hMinimalPeriod_2 using fun f => hden F ζ (z f) ν (hAdjIdentity f)
  have hn0Impl : ∀ f s, (n f s : F) ≠ 0 := fun f s h => (hLe_49 f s).1 (by exact_mod_cast h)
  obtain ⟨y, hy, hHlist_3⟩ := hdom F φ fun f => (n f true : F) ^ A / β f
  obtain ⟨Θ, hΘ⟩ : ∃ x : F, x = ∑ f, (y f : F) * n f true ^ A / β f := ⟨_, rfl⟩
  have hSingleIdentity_5 : ∑ f', (y f' : F) * ((n f' true : F) ^ A / β f') = Θ := by
    rw [hΘ]; exact Finset.sum_congr rfl fun f _ => (mul_div_assoc _ _ _).symm
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hx0 : ∀ f, (n f true : F) ^ A / β f ≠ 0 :=
      fun f => div_ne_zero (pow_ne_zero _ (hn0Impl f true)) (hβ f).1
  have hFrameIdentity_4 : Θ ≠ 0 := by
    intro h0
    have h := hHlist_3 v₀ (a v₀)
    rw [hSingleIdentity_5, h0, map_zero] at h
    exact (valuePos_162 v₀ (hx0 (a v₀))).not_ge h
  obtain ⟨g, U, M, μ, hU0Impl, hM0Impl, hHlist, hlist, hENNRealIdentity, hHlist_2⟩ :=
    hcomImpl F φ fun f => (n f false : F) ^ A / (β f * Θ)
  have hIdealDistinct_4 : (U : F) ≠ 0 := fun h => hU0Impl (by exact_mod_cast h)
  obtain ⟨measureInProof_22, hDivPosIdentity_3⟩ : ∃ x : ℝ, x = ((Fintype.card φ : ℝ) * max C 0 + 2) * J := ⟨_, rfl⟩
  have hSumEqBy_8 : ∑ f, ht ((β f)⁻¹) + 2 * cfInProof_2 F ≤ measureInProof_22 := by
    have h := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) =>
      ((DegreeOneTransferLemmas.NumberFieldFinrankCondition_10.heightLogHeight_2 F).1 (β f)).trans_le (hCStrictBound f)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    rw [hDivPosIdentity_3]; nlinarith
  obtain ⟨D, q, hAdjoinMembership_3, -, -⟩ := hden F φ (fun f => (β f)⁻¹) measureInProof_22 hSumEqBy_8
  have hD0 : (D true : F) ≠ 0 := fun h => (hAdjoinMembership_3 true).1 (by exact_mod_cast h)
  have hquotInProof_2 : ((∑ f, y f * n f true ^ A * q true f : 𝓞 F) : F) = D true * Θ := by
    rw [hΘ, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun f _ => ?_
    have hqf : ((q true f : 𝓞 F) : F) = D true * (β f)⁻¹ := ((hAdjoinMembership_3 true).2.2 f).1
    show (y f : F) * (n f true : F) ^ A * (q true f : F) = _
    rw [hqf]
    field_simp [(hβ f).1]
  have hCardEqBy_58 : 0 ≤ (Fintype.card φ + 2 : ℝ) * cfInProof_2 F + A * ν + measureInProof_22 := by
    have : 0 ≤ measureInProof_22 := by rw [hDivPosIdentity_3]; positivity
    have : 0 ≤ ν := by rw [hν]; positivity
    have : 0 ≤ cfInProof_2 F := by linarith
    positivity
  have hSumBound_5 : varLocalHeight (∑ f, y f * n f true ^ A * q true f) ≤
      ((Fintype.card φ + 2 : ℝ) * cfInProof_2 F + A * ν + measureInProof_22) + Fintype.card φ := by
    have h := sumLeLog Finset.univ (fun f => y f * n f true ^ A * q true f) hCardEqBy_58 fun f _ => by
      have h1 := mulLeAdd_3 (y f * n f true ^ A) (q true f)
      have h2 := mulLeAdd_3 (y f) (n f true ^ A)
      have h3 := powLeMul (n f true) A
      have h4 : (A : ℝ) * varLocalHeight (n f true) ≤ A * ν :=
          mul_le_mul_of_nonneg_left (hLe_49 f true).2.1 (Nat.cast_nonneg A)
      linarith [(hy f), ((hAdjoinMembership_3 true).2.2 f).2]
    rwa [Finset.card_univ] at h
  have hCardEqBy_85 : ht Θ ≤ ((Fintype.card φ + 2 : ℝ) * cfInProof_2 F + A * ν + measureInProof_22 + Fintype.card φ) +
      measureInProof_22 := by
    have hq : Θ = ((∑ f, y f * n f true ^ A * q true f : 𝓞 F) : F) / D true := by
      rw [hquotInProof_2]; field_simp
    rw [hq]
    have h1 := logBound_11 ((∑ f, y f * n f true ^ A * q true f : 𝓞 F) : F) (D true : F)
    have h2 := Arithmetic.V.DegreeOneTransfer.oneNeZeroHspanLe (∑ f, y f * n f true ^ A * q true f)
    have h3 := Arithmetic.V.DegreeOneTransfer.oneNeZeroHspanLe (D true)
    linarith [(hAdjoinMembership_3 true).2.1]
  have hMaxIdentity_10 : ∀ f, ht ((n f false : F) ^ A / (β f * Θ)) ≤ A * ν + max C 0 * J + ht Θ := fun f => by
    have h1 := logBound_11 ((n f false : F) ^ A) (β f * Θ)
    have h2 := mulLeAdd_2 (β f) Θ
    rw [powEqMul_3] at h1
    have h3 : (A : ℝ) * ht (n f false : F) ≤ A * ν := mul_le_mul_of_nonneg_left
      ((Arithmetic.V.DegreeOneTransfer.oneNeZeroHspanLe _).trans (hLe_49 f false).2.1) (Nat.cast_nonneg A)
    linarith [hCStrictBound f]
  have hCardBound_18 : ∑ f, ht ((n f false : F) ^ A / (β f * Θ)) + (Fintype.card φ + 5) * cfInProof_2 F ≤
      Fintype.card φ * (A * ν + max C 0 * J +
          (((Fintype.card φ + 2 : ℝ) * cfInProof_2 F + A * ν + measureInProof_22 +
        Fintype.card φ) + measureInProof_22)) + (Fintype.card φ + 5) * cfInProof_2 F := by
    have h := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) =>
      (show ht ((n f false : F) ^ A / (β f * Θ)) ≤
          A * ν + max C 0 * J + (((Fintype.card φ + 2 : ℝ) * cfInProof_2 F +
        A * ν + measureInProof_22 + Fintype.card φ) + measureInProof_22) by linarith [hMaxIdentity_10 f, hCardEqBy_85])
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    linarith
  obtain ⟨hK1, hK2, subgroupInProof_124, extInProof_14, hAnalyticAtEqFunProp⟩ := addLeFactorial (Nat.cast_nonneg A)
      (Nat.cast_nonneg (Fintype.card ζ))
    (Nat.cast_nonneg (Fintype.card φ)) hc0 hE1 hJImpl
  have extInProof_15 : 100 * ((A + 2) * ((Fintype.card ζ : ℝ) + Fintype.card φ + 2) ^ 2 * (max C 0 + 1)) ≤
      (cardMax ζ φ A C : ℝ) := by
    unfold cardMax
    refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
    push_cast; ring
  have hNLeJ := mul_le_mul_of_nonneg_right extInProof_15 hJ0Impl
  have intermediateFieldInProof_132 := mul_le_mul_of_nonneg_right extInProof_15 (by linarith : (0 : ℝ) ≤ cfInProof_2 F)
  have hMulIdentity_202 : ∀ x ∈ U :: μ :: (Finset.univ.toList.map g), varLocalHeight x ≤ cardMax ζ φ A C * J :=
      fun x hx => by
    have h := hlist x hx
    rw [hν, hDivPosIdentity_3] at hCardBound_18
    linarith
  have hLogIdentity_25 := hMulIdentity_202 U List.mem_cons_self
  have hMemConsOfMemIdentity := hMulIdentity_202 μ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hCardMaxIdentity : ∀ f, varLocalHeight (g f) ≤ cardMax ζ φ A C * J := fun f => hMulIdentity_202 (g f)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.2 ⟨f, Finset.mem_toList.2 (Finset.mem_univ f), rfl⟩)))
  have hinf : ∀ v : InfinitePlace F, A * (ν - 2) - Real.log (v (β (a v))) ≤ Real.log (v Θ) :=
      fun v => by
    have h := hHlist_3 v (a v)
    rw [hSingleIdentity_5] at h
    have hValuationLeOne := valuePos_162 v (hn0Impl (a v) true)
    have hWittVectorEqEval := valuePos_162 v (hβ (a v)).1
    simp only [map_div₀, map_pow] at h
    have h1 := Real.log_le_log (by positivity) h
    rw [Real.log_div (by positivity) hWittVectorEqEval.ne', Real.log_pow] at h1
    have h2 : (A : ℝ) * (ν - 2) ≤ A * Real.log (v (n (a v) true : F)) :=
      mul_le_mul_of_nonneg_left (hlistInProof (a v) v fun i => hza v i) (Nat.cast_nonneg A)
    linarith
  have hmult : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hFinrankBound_3 : (finrank ℚ F : ℝ) * (A * (ν - 2)) - ∑ v : InfinitePlace F,
      v.mult * Real.log (v (β (a v))) ≤
      ∑ v : InfinitePlace F, v.mult * Real.log (v Θ) := by
    have h := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hinf v) (Nat.cast_nonneg (v.mult))
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmult] at h
    linarith
  have hLevelBound_2 := finitePlaceLeCard A (finrank ℚ F * (2 * cfInProof_2 F)) b hIdealDistinct_4 hFrameIdentity_4 (fun f => hn0Impl f false)
    (fun f => (hβ f).1) (fun w => hHlist_2 w (b w))
    (fun f S hS => hMinimalPeriod_2 f S fun w hw i => by have h := hzb w i; rwa [hS w hw] at h)
  have hPU := DegreeOneTransferLemmas.NumberFieldFinrankCondition_10.logProdAbsEqOne F (U : F) hIdealDistinct_4
  have evalAeval_9 := DegreeOneTransferLemmas.NumberFieldFinrankCondition_10.logProdAbsEqOne F Θ hFrameIdentity_4
  have hlpImpl : Arithmetic.intLogHeight (Algebra.norm ℤ U) = ∑ v : InfinitePlace F, v.mult * Real.log (v (U : F)) :=
    ((Arithmetic.V.DegreeOneTransfer.finrankFinrankPos F).2 U U).2.2.2.2.2.2.2.1 hU0Impl
  have hkeyImpl : Arithmetic.V.infinitePlaceMult_2 β a b ≤ Arithmetic.intLogHeight
      (Algebra.norm ℤ U) - finrank ℚ F * A * ν + 2 * finrank ℚ F * A +
      2 * A * Fintype.card φ * finrank ℚ F * cfInProof_2 F := by
    unfold Arithmetic.V.infinitePlaceMult_2
    linarith
  have hArithmeticBound_3 : Arithmetic.V.infinitePlaceMult_2 β a b / finrank ℚ F ≤
      Arithmetic.intLogHeight (Algebra.norm ℤ U) / finrank ℚ F - A * ν + 2 * A +
      2 * A * Fintype.card φ * cfInProof_2 F := by
    rw [div_le_iff₀ hd0Impl]
    have e : Arithmetic.intLogHeight (Algebra.norm ℤ U) / finrank ℚ F * finrank ℚ F = Arithmetic.intLogHeight (Algebra.norm ℤ U) :=
      div_mul_cancel₀ _ hd0Impl.ne'
    linarith
  refine ⟨n, w, y, g, U, M, μ, ν, (Fintype.card φ + 2) * cfInProof_2 F, fun f s => hLe_49 f s,
    fun f => ⟨hy f, hCardMaxIdentity f⟩, ?_, ?_, hU0Impl, hLogIdentity_25, hM0Impl, ?_, hMemConsOfMemIdentity, ?_, ?_, ?_⟩
  · rw [hν]; linarith
  · linarith
  · linarith
  · rw [← hΘ]; exact hFrameIdentity_4
  · rw [← hΘ, hENNRealIdentity]
    have h : (∑ f, (g f : F) * ((n f false : F) ^ A / (β f * Θ))) * Θ = ∑ f,
        (g f : F) * n f false ^ A / β f := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      field_simp [(hβ f).1, hFrameIdentity_4]
    rw [← h]; ring
  · unfold Arithmetic.AllDegreesForm.normFinrank
    linarith

end Arithmetic.Variants.BelowCondition
