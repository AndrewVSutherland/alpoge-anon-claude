module
public import P.EffectiveVojtaInequality.SumProductEstimates.BGtPrimePrimeSetoidData
public import P.EffectiveVojtaInequality.SumProductEstimates.SuppIdentityRefin
public import P.EffectiveVojtaInequality.SumProductEstimates.SizesCondition
public import P.EffectiveVojtaInequality.SumProductEstimates.AddSubgroup
public import P.EffectiveVojtaInequality.SumProductEstimates.UnfoldMatrixGt
public import P.EffectiveVojtaInequality.SumProductEstimates.MulEdivAddEmodHeightOneSpectrum
public import P.EffectiveVojtaInequality.SumProductEstimates.PowBound
public import P.EffectiveVojtaInequality.SumProductEstimates.MatrixBound2
public import P.EffectiveVojtaInequality.SumProductEstimates.AddSubgroupBound
public import P.EffectiveVojtaInequality.SumProductEstimates.AddSubgroupLeMvPolynomial
public import P.EffectiveVojtaInequality.SumProductEstimates.AddStrictBound
public import P.EffectiveVojtaInequality.SumProductEstimates.ExpLog
public import P.EffectiveVojtaInequality.SumProductEstimates.CorollariesSumProduct2
public import P.EffectiveVojtaInequality.SumProductEstimates.MuIseqv

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct
open Finset NumberField IsDedekindDomain SubringOrderCondition MulEdivAddEmodEmodLtOfPosTheory
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

private lemma unfoldMatrix_2 {Ω γ : Type} (μ : matrixInProof_18 Ω) (hμ : μ.SuppCondition) (W : Ω → γ) : (μ.mvPolynomialIffAeval_2 W).SuppCondition := by
  refine ⟨IseqvProductTheory.valueNonneg_72 μ hμ W, ?_⟩
  have h := SndSwapFstSwapTheory.unfoldMatrixGt_3 μ W hμ fun _ => True
  simp only [matrixInProof_18.arithmeticOrder, filter_true] at h
  rw [h]
  exact hμ.2

private lemma addSubgroupAddMemEq (q : HeightOneSpectrum (𝓞 K)) {k : ℤ} {x y : K}
    (h : x - y ∈ addSubgroupInProof_16 q k) : addSubgroupInProof_21 q k x = addSubgroupInProof_21 q k y := by
  ext z
  constructor
  · intro hz
    change z - y ∈ addSubgroupInProof_16 q k
    have := (addSubgroupInProof_16 q k).add_mem (show z - x ∈ addSubgroupInProof_16 q k from hz) h
    rwa [sub_add_sub_cancel] at this
  · intro hz
    change z - x ∈ addSubgroupInProof_16 q k
    have := (addSubgroupInProof_16 q k).sub_mem (show z - y ∈ addSubgroupInProof_16 q k from hz) h
    rwa [sub_sub_sub_cancel_right] at this

private lemma xMembership_44 (q : HeightOneSpectrum (𝓞 K)) (k : ℤ) (x : K) : x ∈ addSubgroupInProof_21 q k x := by
  change x - x ∈ addSubgroupInProof_16 q k
  rw [sub_self]
  exact (addSubgroupInProof_16 q k).zero_mem

private def comapEqValuation {X : Type} [Zero X] (s : Set X) : X := if h : s.Nonempty then h.some else 0

private lemma reduceDIteMem {X : Type} [Zero X] {s : Set X} (h : s.Nonempty) : comapEqValuation s ∈ s := by
  simp only [comapEqValuation, h, ↓reduceDIte]
  exact h.some_mem

private def classesTable_2 (q : HeightOneSpectrum (𝓞 K)) (Δ : ℕ) (v : ℤ × Set K × Set K × Set K × Set K) : ℤ × Set K :=
  (v.1, addSubgroupInProof_21 q (lift Δ + v.1) ((comapEqValuation v.2.2.1 - comapEqValuation v.2.1) / (comapEqValuation v.2.2.2.1 - comapEqValuation v.2.2.2.2)))

private lemma classesTableEqLift {P : Finset (HeightOneSpectrum (𝓞 K))} {B C : Finset K} {σ : MvPolynomialSmallAevalIsLeftData K}
    (muInProof : (0 : K) ∉ C) {q : HeightOneSpectrum (𝓞 K)} (hq : q ∈ P) {Δ : ℕ} (hΔ : 1 ≤ Δ) (m : K → ℤ)
    {x : (K × K × K) × (K × K × K)}
    (hx : x ∈ ((σ.castGtNeSec B C).mvPolynomialIffAeval_2 fun ω => (ω.1 + ω.2.1, existsPresheafStalk P σ.n ω.1)).supp)
    (hG : x.1.1 - x.2.1 ∉ addSubgroupInProof_16 q (σ.n q + 1)) :
    classesTable_2 q Δ (existsLogCard q m Δ x.1.2.2, addSubgroupInProof_21 q (σ.n q + lift Δ + existsLogCard q m Δ x.1.2.2) (x.1.1 * x.1.2.2),
        addSubgroupInProof_21 q (σ.n q + lift Δ + existsLogCard q m Δ x.1.2.2) (x.2.1 * x.1.2.2),
        addSubgroupInProof_21 q (σ.n q + lift Δ) x.1.2.1, addSubgroupInProof_21 q (σ.n q + lift Δ) x.2.2.1) =
      (existsLogCard q m Δ x.1.2.2, addSubgroupInProof_21 q (lift Δ + existsLogCard q m Δ x.1.2.2) x.1.2.2) := by
  obtain ⟨⟨a, b, c⟩, ⟨a', b', c'⟩⟩ := x
  simp only [matrixInProof_18.mvPolynomialIffAeval_2, MvPolynomialSmallAevalIsLeftData.castGtNeSec, matrixInProof_18.iocLeB, mem_filter, mem_product, Prod.mk.injEq] at hx
  obtain ⟨⟨⟨-, -, hc⟩, -⟩, hsum, hres⟩ := hx
  simp only at hG ⊢
  have hc0 : c ≠ 0 := fun h => muInProof (h ▸ hc)
  have hres' : a - a' ∈ addSubgroupInProof_16 q (σ.n q) := (addSubgroupIff_5 q σ.n a a' hq).1 (congrFun hres q)
  have ht : a' - a ≠ 0 := by
    intro h
    apply hG
    rw [sub_eq_zero.1 h, sub_self]
    exact (addSubgroupInProof_16 q _).zero_mem
  have hn : valuationIdentity q (a' - a) = σ.n q := by
    rw [valuationIdentityIdentity_63]
    rcases hres' with h | h
    · exact absurd (by rw [h]; exact (addSubgroupInProof_16 q _).zero_mem) hG
    · by_contra hNeInProof
      exact hG (Or.inr (by omega))
  have hlift : 1 ≤ lift Δ := by unfold lift analyticAtEqEval; omega
  have he := valuationIdentityBound_2 q m hΔ c
  set e := existsLogCard q m Δ c
  set k := σ.n q + lift Δ
  have hY := reduceDIteMem ⟨b, xMembership_44 q k b⟩
  have hY' := reduceDIteMem ⟨b', xMembership_44 q k b'⟩
  have hX := reduceDIteMem ⟨a * c, xMembership_44 q (k + e) (a * c)⟩
  have hX' := reduceDIteMem ⟨a' * c, xMembership_44 q (k + e) (a' * c)⟩
  have ht₀ : (comapEqValuation (addSubgroupInProof_21 q k b) - comapEqValuation (addSubgroupInProof_21 q k b')) - (a' - a) ∈ addSubgroupInProof_16 q (σ.n q + lift Δ) := by
    have h1 : (comapEqValuation (addSubgroupInProof_21 q k b) - comapEqValuation (addSubgroupInProof_21 q k b')) - (a' - a) =
        (comapEqValuation (addSubgroupInProof_21 q k b) - b) - (comapEqValuation (addSubgroupInProof_21 q k b') - b') + ((a + b) - (a' + b')) := by ring
    rw [h1, hsum, sub_self, add_zero]
    exact (addSubgroupInProof_16 q k).sub_mem hY hY'
  have minimalPeriodInProof : (comapEqValuation (addSubgroupInProof_21 q (k + e) (a' * c)) - comapEqValuation (addSubgroupInProof_21 q (k + e) (a * c))) - (a' - a) * c ∈
      addSubgroupInProof_16 q (σ.n q + lift Δ + e) := by
    have h1 : (comapEqValuation (addSubgroupInProof_21 q (k + e) (a' * c)) - comapEqValuation (addSubgroupInProof_21 q (k + e) (a * c))) - (a' - a) * c =
        (comapEqValuation (addSubgroupInProof_21 q (k + e) (a' * c)) - a' * c) - (comapEqValuation (addSubgroupInProof_21 q (k + e) (a * c)) - a * c) := by ring
    rw [h1]
    exact (addSubgroupInProof_16 q (k + e)).sub_mem hX' hX
  have hmem := subMemAddSubgroup_3 q ht hn hlift hc0 he ht₀ minimalPeriodInProof
  simp only [classesTable_2, Prod.mk.injEq, true_and]
  refine addSubgroupAddMemEq q ?_
  have := (addSubgroupInProof_16 q (lift Δ + e)).neg_mem hmem
  rwa [neg_sub] at this

private theorem expBound_216 (hE : MatrixLogCondition) (hC' : MatrixExpCondition_4) {ε κ mvPolynomialInProof_61 icoInProof_12 : ℝ} (hκ : 0 < κ) {R₀ : ℕ}
    {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : MvPolynomialSmallAevalIsLeftData K} (hB : B.Nonempty)
    (hC : C.Nonempty) (muInProof : (0 : K) ∉ C) (hst : σ.IsAdmissibleCondition P A B C ε κ R₀) {q : HeightOneSpectrum (𝓞 K)}
    (hq : q ∈ P) {Δ : ℕ} (hΔ : 1 ≤ Δ) (m : K → ℤ)
    (h1 : κ < ((σ.castGtNeSec B C).mvPolynomialIffAeval_2 fun ω => (ω.1 + ω.2.1, existsPresheafStalk P σ.n ω.1)).arithmeticOrder
      fun p => p.1.1 - p.2.1 ∉ addSubgroupInProof_16 q (σ.n q + 1))
    (hy : (σ.castGtNeSec B C).suppInProof (fun ω => addSubgroupInProof_21 q (σ.n q + lift Δ) ω.2.1) (fun ω => existsPresheafStalk P σ.n ω.2.1) ≤ mvPolynomialInProof_61)
    (hξ : (σ.castGtNeSec B C).suppInProof
      (fun ω => (existsLogCard q m Δ ω.2.2, addSubgroupInProof_21 q (σ.n q + lift Δ + existsLogCard q m Δ ω.2.2) (ω.1 * ω.2.2)))
      (fun ω => Quotient.mk σ.F (ω.1, ω.2.2)) ≤ icoInProof_12) :
    (κ / 8 * Real.exp (-8 * (2 * mvPolynomialInProof_61 + 2 * icoInProof_12) / κ)) ^ 2 ≤ σ.submatrixValuationIdentity B C q Δ R₀ := by
  have hμ := IseqvProductTheory.isProbabilityMeasureInProof hst.1.2.1 hB hC
  have hν := unfoldMatrix_2 (σ.castGtNeSec B C) hμ fun ω => (ω.1 + ω.2.1, existsPresheafStalk P σ.n ω.1)
  have hMap_7 := FilterFilterProductTheory.addSubgroupBound_6 hB hC hst q (σ.n q + 1) h1
  have h5 := EbFilterTrueTheory.addSubgroupLeMvPolynomial hE hB hC hst m hy hξ
  obtain ⟨τ, hτ⟩ := hC' _ _ _ (fun x => x.1.1 - x.2.1 ∉ addSubgroupInProof_16 q (σ.n q + 1) ∧ R₀ ≤ σ.submatrixInProof C x.1.1 x.1.2.2) _ _ hν
    (by positivity : (0 : ℝ) < κ / 4) h5 hMap_7
  have hExpIdentity_64 : κ / 4 / 2 * Real.exp (-2 * (2 * mvPolynomialInProof_61 + 2 * icoInProof_12) / (κ / 4)) =
      κ / 8 * Real.exp (-8 * (2 * mvPolynomialInProof_61 + 2 * icoInProof_12) / κ) := by
    congr 1
    · ring
    · congr 1; field_simp; ring
  rw [hExpIdentity_64] at hτ
  have h6Impl : κ / 8 * Real.exp (-8 * (2 * mvPolynomialInProof_61 + 2 * icoInProof_12) / κ) ≤ (σ.castGtNeSec B C).arithmeticOrder fun ω =>
      (existsLogCard q m Δ ω.2.2, addSubgroupInProof_21 q (lift Δ + existsLogCard q m Δ ω.2.2) ω.2.2) =
        classesTable_2 q Δ (τ (Quotient.mk σ.F (ω.1, ω.2.2), existsPresheafStalk P σ.n ω.2.1)) ∧ R₀ ≤ σ.submatrixInProof C ω.1 ω.2.2 := by
    rw [← SndSwapFstSwapTheory.unfoldMatrixGt_3 (σ.castGtNeSec B C) (fun ω => (ω.1 + ω.2.1, existsPresheafStalk P σ.n ω.1)) hμ]
    refine hτ.trans (IseqvProductTheory.unfoldMatrixLe_3 _ hν.1 fun x hx hx' => ?_)
    obtain ⟨⟨hG2Impl, hrx⟩, hT⟩ := hx'
    refine ⟨?_, hrx⟩
    rw [← hT]
    exact (classesTableEqLift muInProof hq hΔ m hx hG2Impl).symm
  obtain ⟨b₀, -, hb⟩ := SumProductSumFilterTheory.matrixBound_162 σ.A' B C hB fun a b c =>
    (existsLogCard q m Δ c, addSubgroupInProof_21 q (lift Δ + existsLogCard q m Δ c) c) =
      classesTable_2 q Δ (τ (Quotient.mk σ.F (a, c), existsPresheafStalk P σ.n b)) ∧ R₀ ≤ σ.submatrixInProof C a c
  exact IseqvProductTheory.powBoundInProof_760 hB hC muInProof hst.1 q hΔ m R₀
    (fun f => classesTable_2 q Δ (τ (f, existsPresheafStalk P σ.n b₀))) (by positivity) (h6Impl.trans hb)

end Corollaries.SumProduct

namespace Corollaries.SumProduct.ExplicitConstantsForm
open Finset NumberField IsDedekindDomain
open scoped Classical

theorem logNonneg_100 (t : ℕ) (ht : (1 : ℝ) ≤ t) :
    0 ≤ IseqvMuTheory.logInProof_77 t ∧ IseqvMuTheory.logInProof_77 t ≤ 7 * t := by
  unfold IseqvMuTheory.logInProof_77
  have h1 : 0 ≤ Real.log (2 + 3 * (t : ℝ)) := Real.log_nonneg (by linarith)
  have h2 : Real.log (2 + 3 * (t : ℝ)) ≤ 2 + 3 * t - 1 := Real.log_le_sub_one_of_pos (by linarith)
  constructor <;> linarith

theorem expLeExpLog (t : ℕ) (ε : ℝ) (hOneLeMul_9 : 1 ≤ ε * t) :
    1 / (4 * t) * Real.exp (-(84 * (t : ℝ) ^ 3)) ≤ LeAbsFxyTheory.expLog_6 ε (1 / t) t := by
  have ht0Impl : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hε : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have ht : (1 : ℝ) ≤ t := by
    have subIff_4 : t ≠ 0 := by
      rintro rfl
      norm_num at hOneLeMul_9
    exact Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr subIff_4)
  have hinv : 1 / ε ≤ t := by rw [div_le_iff₀ hε]; linarith
  obtain ⟨hL0Impl, frameInProof_24⟩ := logNonneg_100 t ht
  have hLeq : LeAbsFxyTheory.logInProof_77 t = IseqvMuTheory.logInProof_77 t := rfl
  have hbc : LeAbsFxyTheory.logInProof_115 ε t ≤ 21 * (t : ℝ) ^ 2 := by
    unfold LeAbsFxyTheory.logInProof_115
    rw [hLeq]
    have h1 : 2 * IseqvMuTheory.logInProof_77 t / ε ≤ 2 * IseqvMuTheory.logInProof_77 t * t := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv (by linarith)
    have h2 : IseqvMuTheory.logInProof_77 t * t ≤ 7 * t * t := mul_le_mul_of_nonneg_right frameInProof_24 ht0Impl
    nlinarith
  unfold LeAbsFxyTheory.expLog_6
  have e : -4 * LeAbsFxyTheory.logInProof_115 ε t / (1 / (t : ℝ)) = -(4 * t * LeAbsFxyTheory.logInProof_115 ε t) := by
    field_simp
  have e2 : 1 / (4 * (t : ℝ)) = 1 / t / 4 := by ring
  rw [e, e2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have h3 := mul_le_mul_of_nonneg_left hbc (by positivity : (0 : ℝ) ≤ 4 * t)
  nlinarith

theorem powLeExp_38 (t : ℕ) (ε κ : ℝ) (hOneLeMul_9 : 1 ≤ ε * t) (hOneLeMul_8 : 1 ≤ κ * t) :
    1 / (2 : ℝ) ^ 2 ^ (200 * t ^ 3) ≤
      (κ / 8 * Real.exp (-8 * (2 * (2 * Real.log 2 / (ε * LeAbsFxyTheory.expLog_6 ε (1 / t) t)) + 2 *
          (IseqvMuTheory.logInProof_77 t +
        (IseqvMuTheory.logInProof_77 t + 2 * Real.log 2 / (ε * LeAbsFxyTheory.expLog_6 ε
            (1 / t) t)) / ε)) / κ)) ^ 2 := by
  have ht0Impl : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hε : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have hκ : 0 < κ := by
    rcases lt_or_ge 0 κ with h | h
    · exact h
    · nlinarith
  have subIff_4 : t ≠ 0 := by
    rintro rfl
    norm_num at hOneLeMul_9
  have hOneLeIffNeZeroIdentity_12 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr subIff_4
  have ht : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr hOneLeIffNeZeroIdentity_12
  have hDivLeIffIdentity_2 : 1 / ε ≤ t := by rw [div_le_iff₀ hε]; linarith
  have hDivLeIffIdentity_5 : 1 / κ ≤ t := by rw [div_le_iff₀ hκ]; linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (84 * (t : ℝ) ^ 3) := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by rw [hE]; exact Real.one_le_exp (by positivity)
  have hs := expLeExpLog t ε hOneLeMul_9
  have hExpEqExpNeg : Real.exp (-(84 * (t : ℝ) ^ 3)) = 1 / E := by rw [hE, Real.exp_neg, one_div]
  rw [hExpEqExpNeg] at hs
  set sF := LeAbsFxyTheory.expLog_6 ε (1 / t) t with hsF
  set L := IseqvMuTheory.logInProof_77 t with hL
  obtain ⟨hL0Impl, frameInProof_24⟩ := logNonneg_100 t ht
  have hs0 : 0 < 1 / (4 * t) * (1 / E) := by positivity
  have hsF0 : 0 < sF := lt_of_lt_of_le hs0 hs
  have hl2Impl := Real.log_two_gt_d9
  have hLogEqLogNonneg := Real.log_two_lt_d9
  set mvPolynomialInProof_61 := 2 * Real.log 2 / (ε * sF) with hMvPolynomialNonneg_2
  have hMvPolynomialEqMulNonneg : 0 ≤ mvPolynomialInProof_61 := div_nonneg (by linarith) (by positivity)
  have hMvPolynomialEqBy_20 : mvPolynomialInProof_61 ≤ 8 * (t : ℝ) ^ 2 * E := by
    have hden : 1 / (4 * (t : ℝ) ^ 2 * E) ≤ ε * sF := by
      have h1 : 1 / (t : ℝ) ≤ ε := by rw [div_le_iff₀ (by linarith)]; linarith
      calc 1 / (4 * (t : ℝ) ^ 2 * E) = 1 / t * (1 / (4 * t) * (1 / E)) := by field_simp
        _ ≤ ε * sF := mul_le_mul h1 hs hs0.le hε.le
    have honeImpl : 1 ≤ 4 * (t : ℝ) ^ 2 * E * (ε * sF) := by
      rw [div_le_iff₀ (by positivity)] at hden
      linarith
    rw [hMvPolynomialNonneg_2, div_le_iff₀ (by positivity)]
    nlinarith
  have hMvPolynomialEqBy_12 : (L + mvPolynomialInProof_61) / ε ≤ (7 * t + 8 * (t : ℝ) ^ 2 * E) * t := by
    calc (L + mvPolynomialInProof_61) / ε = (L + mvPolynomialInProof_61) * (1 / ε) := by ring
      _ ≤ (L + mvPolynomialInProof_61) * t := mul_le_mul_of_nonneg_left    hDivLeIffIdentity_2 (by linarith)
      _ ≤ (7 * t + 8 * (t : ℝ) ^ 2 * E) * t := mul_le_mul_of_nonneg_right (by linarith) ht0Impl
  have hMvPolynomialEqDivNonneg : 0 ≤ (L + mvPolynomialInProof_61) / ε := div_nonneg (by linarith) hε.le
  have ht2Impl : (t : ℝ) ≤ (t : ℝ) ^ 3 := le_self_pow₀ ht (by norm_num)
  have addBound_7 : (t : ℝ) ^ 2 ≤ (t : ℝ) ^ 3 := pow_le_pow_right₀ ht (by norm_num)
  have idealMembershipAddBound : (t : ℝ) ≤ (t : ℝ) ^ 4 := le_self_pow₀ ht (by norm_num)
  have hA3 : (t : ℝ) ^ 3 ≤ (t : ℝ) ^ 3 * E := le_mul_of_one_le_right (by positivity) hE1
  have hA2 : (t : ℝ) ^ 2 * E ≤ (t : ℝ) ^ 3 * E := mul_le_mul_of_nonneg_right addBound_7 (by linarith)
  set X := 2 * mvPolynomialInProof_61 + 2 * (L + (L + mvPolynomialInProof_61) / ε) with hX
  have hClosedBallMembership : 0 ≤ X := by rw [hX]; linarith
  have hXLeMax : X ≤ 60 * (t : ℝ) ^ 3 * E := by
    have h1 : (7 * t + 8 * (t : ℝ) ^ 2 * E) * t = 7 * (t : ℝ) ^ 2 + 8 * ((t : ℝ) ^ 3 * E) := by ring
    rw [hX]
    nlinarith
  have hE2Impl : E ≤ (2 : ℝ) ^ (122 * t ^ 3) := by
    have e : (2 : ℝ) ^ (122 * t ^ 3) = Real.exp (((122 * t ^ 3 : ℕ) : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [hE, e, Real.exp_le_exp]
    push_cast
    have : (0 : ℝ) ≤ (t : ℝ) ^ 3 := by positivity
    nlinarith
  have hnatImpl : 2048 * t ^ 4 * 2 ^ (122 * t ^ 3) ≤ 2 ^ (200 * t ^ 3) := by
    have h4 : t ^ 4 ≤ 2 ^ (4 * t) := by
      rw [pow_mul', ]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 4
    have h3 : t ≤ t ^ 3 := Nat.le_self_pow (by norm_num) t
    have h31 : 1 ≤ t ^ 3 := Nat.one_le_pow _ _ hOneLeIffNeZeroIdentity_12
    calc 2048 * t ^ 4 * 2 ^ (122 * t ^ 3) ≤ 2 ^ 11 * 2 ^ (4 * t) * 2 ^ (122 * t ^ 3) := by
          gcongr
          norm_num
      _ = 2 ^ (11 + 4 * t + 122 * t ^ 3) := by rw [pow_add, pow_add]
      _ ≤ 2 ^ (200 * t ^ 3) := Nat.pow_le_pow_right (by norm_num) (by linarith)
  have hRealEqTrue : (2048 : ℝ) * (t : ℝ) ^ 4 * 2 ^ (122 * t ^ 3) ≤ (2 : ℝ) ^ (200 * t ^ 3) := by exact_mod_cast hnatImpl
  have hP : (0 : ℝ) ≤ (2 : ℝ) ^ (200 * t ^ 3) := by positivity
  have key : 16 * (t : ℝ) + 16 * t * X ≤ (2 : ℝ) ^ (200 * t ^ 3) * Real.log 2 := by
    have hX' : 16 * (t : ℝ) * X ≤ 16 * t * (60 * (t : ℝ) ^ 3 * E) := mul_le_mul_of_nonneg_left hXLeMax (by positivity)
    have hT : (t : ℝ) ≤ (t : ℝ) ^ 4 * E := idealMembershipAddBound.trans (le_mul_of_one_le_right (by positivity) hE1)
    have hB : (t : ℝ) ^ 4 * E ≤ (t : ℝ) ^ 4 * 2 ^ (122 * t ^ 3) := mul_le_mul_of_nonneg_left hE2Impl (by positivity)
    have e : 16 * (t : ℝ) * (60 * (t : ℝ) ^ 3 * E) = 960 * ((t : ℝ) ^ 4 * E) := by ring
    nlinarith
  have hy : Real.exp (-((2 : ℝ) ^ (200 * t ^ 3) * Real.log 2) / 2) ≤ κ / 8 * Real.exp (-8 * X / κ) := by
    have h1 : 1 / (8 * (t : ℝ)) ≤ κ / 8 := by
      have : 1 / (t : ℝ) ≤ κ := by rw [div_le_iff₀ (by linarith)]; linarith
      calc 1 / (8 * (t : ℝ)) = 1 / t / 8 := by ring
        _ ≤ κ / 8 := by gcongr
    have h2 : -(8 * t * X) ≤ -8 * X / κ := by
      have : 8 * X * (1 / κ) ≤ 8 * X * t := mul_le_mul_of_nonneg_left hDivLeIffIdentity_5 (by linarith)
      have e : -8 * X / κ = -(8 * X * (1 / κ)) := by ring
      rw [e]
      linarith
    have h3 : Real.exp (-(8 * (t : ℝ))) ≤ 1 / (8 * t) := by
      rw [Real.exp_neg, ← one_div]
      apply one_div_le_one_div_of_le (by positivity)
      have := Real.add_one_le_exp (8 * (t : ℝ))
      linarith
    calc Real.exp (-((2 : ℝ) ^ (200 * t ^ 3) * Real.log 2) / 2) ≤ Real.exp (-(8 * (t : ℝ)) + -(8 * t * X)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-(8 * (t : ℝ))) * Real.exp (-(8 * t * X)) := Real.exp_add _ _
      _ ≤ κ / 8 * Real.exp (-8 * X / κ) :=
          mul_le_mul (h3.trans h1) (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le (by positivity)
  have e1 : (1 : ℝ) / 2 ^ 2 ^ (200 * t ^ 3) = Real.exp (-(((2 ^ (200 * t ^ 3) : ℕ) : ℝ) * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]
  have e2 : ((2 ^ (200 * t ^ 3) : ℕ) : ℝ) = (2 : ℝ) ^ (200 * t ^ 3) := by push_cast; ring
  have e3Impl : Real.exp (-((2 : ℝ) ^ (200 * t ^ 3) * Real.log 2)) =
      Real.exp (-((2 : ℝ) ^ (200 * t ^ 3) * Real.log 2) / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [e1, e2, e3Impl]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hy 2

theorem hCCastNonneg : MatrixConditionNumberFieldCondition_2 := by
  intro t ε κ hOneLeMul_9 hOneLeMul_8 hA R₀ K _ _ P A B C σ hB hC muInProof hst q hq Δ m hscImpl
  have hE : MatrixLogCondition := suppIdentityRefin
  have hC' : MatrixExpCondition_4 := sizesCondition suppIdentityRefin
  have ht0Impl : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hε : 0 < ε := by
    rcases lt_or_ge 0 ε with h | h
    · exact h
    · nlinarith
  have hκ : 0 < κ := by
    rcases lt_or_ge 0 κ with h | h
    · exact h
    · nlinarith
  have subIff_4 : t ≠ 0 := by
    rintro rfl
    norm_num at hOneLeMul_9
  have hK₁ : (0 : ℝ) < t := by exact_mod_cast Nat.pos_of_ne_zero subIff_4
  have hκ₁ : (0 : ℝ) < 1 / t := by positivity
  set mvPolynomialInProof_61 := 2 * Real.log 2 / (ε * LeAbsFxyTheory.expLog_6 ε (1 / t) t) with hMvPolynomialNonneg_2
  set icoInProof_12 := IseqvMuTheory.logInProof_77 t + (IseqvMuTheory.logInProof_77 t + mvPolynomialInProof_61) / ε with hMvPolynomialEqBy_12
  have hqPImpl : q ∈ P := (mem_filter.1 hq).1
  have h1 := MatrixConditionNumberFieldCondition.SumProductRightMkAddTheory.addStrictBound_6 hA hB hC hst hqPImpl
  obtain ⟨x₀, hx₀⟩ := LeAbsFxyTheory.expLogLeFilter hE hC' hε hκ₁ hK₁ hB hC muInProof hst hqPImpl hscImpl
  have hpos : 0 < LeAbsFxyTheory.expLog_6 ε (1 / t) t := by
    unfold LeAbsFxyTheory.expLog_6; positivity
  have hy := ProductSubsetProductCardSdiffAddTheory.liftLeLog_2 hE hε hpos hB hC hst hqPImpl hscImpl.1 x₀ hx₀
  have hξ := IseqvMuTheory.liftLeLog hE hε hK₁ hB hC muInProof hst hqPImpl hscImpl hy
  exact (powLeExp_38 t ε κ hOneLeMul_9 hOneLeMul_8).trans (expBound_216 hE hC' hκ hB hC muInProof hst hqPImpl hscImpl.1 m h1 hy hξ)


end Corollaries.SumProduct.ExplicitConstantsForm
