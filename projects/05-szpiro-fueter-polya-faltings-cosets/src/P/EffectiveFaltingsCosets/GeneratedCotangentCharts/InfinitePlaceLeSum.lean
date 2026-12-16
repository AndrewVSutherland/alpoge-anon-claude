module
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.ExistsMvPolynomialCard
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.LogHeightBound
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.FinitePlaceLeSum
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.OptionElimBounded
import P.EffectiveFaltingsCosets.EffectiveSpecialisation.LogNonneg

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace EffectiveFormImpl
open Arithmetic.V.EffectiveForm

variable {r : ℕ} {B : Finset (Fin (r + 1))}

private lemma valueNeZero_669 {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k] {θ : k}
    {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
    {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
    {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ} (IsDomainHenselianLocalRingCondition : NumberFieldMvPolynomialRelationsData G θ ρ μ qs e z o B m₀) :
    z o ≠ 0 := by
  intro h0
  have hnfImpl : (EffectiveFormCarrier.coordImpl o : EffectiveFormCarrier r B) ∉ univErase_3 o := by
    simp [univErase_3, EffectiveFormCarrier.coordImpl]
  have h := IsDomainHenselianLocalRingCondition.etale.1 _ fun h => hnfImpl (IsDomainHenselianLocalRingCondition.hTSubsetUnivErase h)
  rw [IsDomainHenselianLocalRingCondition.keep _ hnfImpl] at h
  simp [mvPolynomialEmpty, EffectiveFormCarrier.coordImpl, algebraMapAeval, idealEqZero, h0] at h

private lemma valueNeZero_453 {k : Type} [Field k] [NumberField k] {Z : IsAlgClosedCharZeroCondition_2 k r}
    {w : EffectiveFormCarrier r B → Z.K} {F : Type} [Field F] {φ : Arithmetic.V.PointImpl Z.K F}
    {I : Fin Z.n → EffectiveFormCarrier r B} (h : matrixLead Z w φ I ≠ 0) (t : Fin Z.n) :
    φ.val (w (I t)) ≠ 0 := by
  intro h0
  apply h
  unfold matrixLead
  exact Matrix.det_eq_zero_of_column_eq_zero t fun j => by simp [h0]

private lemma powBoundInProof_1246 {G : ℕ → ℕ} (hG : ValuationCondition G) (m d : ℕ) :
    d * G^[2] m + (G^[2] m + 1) * d * G^[2] m +
        G^[2] m * (d * (G^[2] m + 1) + (G^[2] m + 1) * d * G^[2] m) ≤ G (G^[12] m + d) := by
  set K := G^[2] m
  set b := G^[12] m + d
  have aevalPderiv_5 : K ≤ G^[12] m := hG.powLeSize (by norm_num) le_rfl
  have hK : 1000 ≤ K := hG.powBoundInProof_7 m
  have hd : d ≤ b + 2 := by omega
  have hK1 : K + 1 ≤ b + 2 := by omega
  have hK2 : K ≤ b + 2 := by omega
  have h5 : 5 ≤ b + 2 := by omega
  calc d * K + (K + 1) * d * K + K * (d * (K + 1) + (K + 1) * d * K)
        ≤ (b + 2) * (b + 2) + (b + 2) * (b + 2) * (b + 2) +
          (b + 2) * ((b + 2) * (b + 2) + (b + 2) * (b + 2) * (b + 2)) := by gcongr
    _ = (b + 2) ^ 2 + 2 * (b + 2) ^ 3 + (b + 2) ^ 4 := by ring
    _ ≤ (b + 2) ^ 4 + 2 * (b + 2) ^ 4 + (b + 2) ^ 4 :=
        Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_right (by omega) (by norm_num))
          (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by norm_num)))) le_rfl
    _ = 4 * (b + 2) ^ 4 := by ring
    _ ≤ (b + 2) * (b + 2) ^ 4 := Nat.mul_le_mul_right _ (by omega)
    _ = (b + 2) ^ 5 := by ring
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) h5
    _ ≤ G b := hG.2 b

open Classical in
theorem infinitePlaceLeSum {G : ℕ → ℕ} (hG : ValuationCondition G) {g : ℕ} {k : Type} [Field k]
    [NumberField k] {θ : k} {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : MvPolynomialHomogeneousIsData_2 ρ) (hdata : IntermediateFieldAdjoinCondition_2 g θ ρ ω) {qs : MvPolynomial (Option (Fin (r + 1))) ℤ}
    (hq : Bounded g qs) {e : ℕ} (hs : (specialise θ qs).IsHomogeneous e) {F : Type} [Field F]
    [NumberField F] [Algebra k F] {z : Fin (r + 1) → F} (heightLeFinrank : aeval z (specialise θ qs) ≠ 0)
    {o : Fin (r + 1)} (hB : ∀ b, b ∈ B ↔ z b ≠ 0)
    {μ : MvPolynomial Unit ℤ} {m₀ : ℕ} (hm₀ : G g ≤ m₀) (IsDomainHenselianLocalRingCondition : NumberFieldMvPolynomialRelationsData G θ ρ μ qs e z o B m₀)
    (posLogInProof_3 : MvPolynomialCardCondition_4 G (atSum G)) (φ : Arithmetic.V.PointImpl IsDomainHenselianLocalRingCondition.Z.K F)
    (hφ : ∀ i, IsDomainHenselianLocalRingCondition.w i ∈ φ.A ∧ φ.val (IsDomainHenselianLocalRingCondition.w i) = algebraMapAeval θ qs e z o i)
    (hD : ∀ j i, IsDomainHenselianLocalRingCondition.Z.D j (IsDomainHenselianLocalRingCondition.w i) ∈ φ.A) (bv : AbsoluteValue F ℝ → Fin (r + 1))
    (hpos : ∀ v : AbsoluteValue F ℝ,
      0 < univImageEffectiveForm IsDomainHenselianLocalRingCondition.Z ω (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)) e φ v (bv v))
    (absoluteValueInProof_15 : AbsoluteValue F ℝ → Fin IsDomainHenselianLocalRingCondition.Z.n → EffectiveFormCarrier r B)
    (hI : ∀ v, matrixLead IsDomainHenselianLocalRingCondition.Z IsDomainHenselianLocalRingCondition.w φ (absoluteValueInProof_15 v) ≠ 0 ∧
      univImageEffectiveForm IsDomainHenselianLocalRingCondition.Z ω (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)) e φ v (bv v) ≤
        (if IsNonarchimedean v then 1 else (G^[2] IsDomainHenselianLocalRingCondition.m : ℝ)) *
          max 1 (v (algebraMap k F θ)) ^ (G^[2] IsDomainHenselianLocalRingCondition.m) * v (matrixLead IsDomainHenselianLocalRingCondition.Z IsDomainHenselianLocalRingCondition.w φ (absoluteValueInProof_15 v)) ∧
      (∀ t, (∃ (l : Fin (r + 1)) (b' : B), b'.1 = bv v ∧
          (absoluteValueInProof_15 v t = EffectiveFormCarrier.adjoinRootMaximalIdeal l b' ∨ absoluteValueInProof_15 v t = EffectiveFormCarrier.shift l b')) ∨
        ∃ b' : B, b'.1 = bv v ∧ absoluteValueInProof_15 v t = EffectiveFormCarrier.isClosedImmersionEqRange b') ∧
      (IsNonarchimedean v → v (algebraMap k F θ) ≤ 1 → ∀ t, v (φ.val (IsDomainHenselianLocalRingCondition.w (absoluteValueInProof_15 v t))) = 1 ∨
        ∃ b' : B, absoluteValueInProof_15 v t = EffectiveFormCarrier.isClosedImmersionEqRange b' ∧ v (φ.val (IsDomainHenselianLocalRingCondition.w (absoluteValueInProof_15 v t))) ≤ 1)) :
    ∑ v : InfinitePlace F,
        v.mult * Real.log (univImageEffectiveForm IsDomainHenselianLocalRingCondition.Z ω (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)) e φ v.1 (bv v.1)) +
        ∑ᶠ w : FinitePlace F,
          Real.log (univImageEffectiveForm IsDomainHenselianLocalRingCondition.Z ω (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)) e φ w.1 (bv w.1)) ≤
      sumInProof_2 z (aeval z (specialise θ qs)) e +
        ((Fintype.card (EffectiveFormCarrier r B) * (e + 2) : ℕ) : ℝ) / (effectiveForm_15 G IsDomainHenselianLocalRingCondition.m + 1) * logHeight z +
        effectiveForm_14 G IsDomainHenselianLocalRingCondition.m (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  set d := finrank ℚ F
  set K := G^[2] IsDomainHenselianLocalRingCondition.m
  set t := algebraMap k F θ
  set g' := effectiveForm_15 G IsDomainHenselianLocalRingCondition.m
  have ho : z o ≠ 0 := valueNeZero_669 IsDomainHenselianLocalRingCondition
  obtain ⟨μ', hRenameInjectiveDistinct, hBoundedDegreeEqArithmetic, hHdata⟩ := hdata.pNeNatDegree_4
  have hH : logHeight₁ t ≤ d * g := logHeightLeFinrank_20 hRenameInjectiveDistinct hBoundedDegreeEqArithmetic hHdata F
  have hgm : g ≤ IsDomainHenselianLocalRingCondition.m := ((hG.valuationStrictBound_2 g).le.trans hm₀).trans IsDomainHenselianLocalRingCondition.powBoundInProof_64
  have hMinpolyIdentity : IsDomainHenselianLocalRingCondition.m ≤ K := hG.bLePow 2 IsDomainHenselianLocalRingCondition.m
  have hK1 : (1 : ℝ) ≤ K := by have := hG.powBoundInProof_7 IsDomainHenselianLocalRingCondition.m; exact_mod_cast (by omega : 1 ≤ K)
  have hAddEqAddMul_2 : IsDomainHenselianLocalRingCondition.m ≤ g' := hG.bLePow 10 IsDomainHenselianLocalRingCondition.m
  obtain ⟨σ, ν, _, _, _, _, ρ', x', v', eqv, τ, hcard, hbdd, htan, hx', hAevalDistinct_7, hjacImpl⟩ :=
    existsMvPolynomialCard hG ω hdata hm₀ IsDomainHenselianLocalRingCondition
  rcases posLogInProof_3 g' σ ν ρ' (hcard.trans hAddEqAddMul_2) (fun i => Bounded.mono hAddEqAddMul_2 (hbdd i)) F x' v' htan
    with hex | hfr
  · refine absurd (Exceptional.mono ?_ hex) hAevalDistinct_7
    change G (G^[10] IsDomainHenselianLocalRingCondition.m) ≤ G^[16] IsDomainHenselianLocalRingCondition.m
    rw [← Function.iterate_succ_apply' G 10 IsDomainHenselianLocalRingCondition.m]
    exact hG.powLeSize (by norm_num) le_rfl
  set J : AbsoluteValue F ℝ → F := fun v => matrixLead IsDomainHenselianLocalRingCondition.Z IsDomainHenselianLocalRingCondition.w φ (absoluteValueInProof_15 v)
  set Q : AbsoluteValue F ℝ → ℝ :=
    fun v => univImageEffectiveForm IsDomainHenselianLocalRingCondition.Z ω (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)) e φ v (bv v)
  have hJImpl : ∀ v, matrixDet_3 x' v' (fun s => eqv (absoluteValueInProof_15 v (τ.symm s))) = J v :=
    fun v => (hjacImpl φ hφ hD (absoluteValueInProof_15 v)).symm
  have hf := hfr (fun v s => eqv (absoluteValueInProof_15 v.1 (τ.symm s))) (fun w s => eqv (absoluteValueInProof_15 w.1 (τ.symm s)))
    (fun v => by rw [hJImpl]; exact (hI v.1).1) (fun w => by rw [hJImpl]; exact (hI w.1).1)
  unfold Arithmetic.V.infinitePlaceMult atSum at hf
  simp only [hJImpl] at hf
  set finitePlaceEqv : FinitePlace F → Prop := fun w => ∃ i : σ, w (x' (eqv (absoluteValueInProof_15 w.1 (τ.symm i)))) ≠ 1
  set finitePlace_33 : FinitePlace F → ℝ :=
    fun w => if finitePlaceEqv w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0
  have hInfinitePlace_15 : ∀ v : InfinitePlace F,
      Real.log (Q v.1) ≤ Real.log (v.1 (J v.1)) + (Real.log K + K * Real.posLog (v.1 t)) := by
    intro v
    have hJ0Impl : 0 < v.1 (J v.1) := v.1.pos (hI v.1).1
    have hK' : (if IsNonarchimedean v.1 then 1 else (K : ℝ)) ≤ K := by
      split_ifs
      · exact hK1
      · exact le_rfl
    have h2 : Q v.1 ≤ K * max 1 (v.1 t) ^ K * v.1 (J v.1) :=
      (hI v.1).2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK'
        (by positivity)) (v.1.nonneg _))
    have hl := Real.log_le_log (hpos v.1) h2
    rw [Real.log_mul (by positivity) hJ0Impl.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow, ← Real.posLog_eq_log_max_one (v.1.nonneg t)] at hl
    linarith
  have hByIdentity_223 : ∀ w : FinitePlace F,
      Real.log (Q w.1) ≤ Real.log (w.1 (J w.1)) + K * Real.posLog (w.1 t) := by
    intro w
    have hJ0Impl : 0 < w.1 (J w.1) := w.1.pos (hI w.1).1
    have h2 : Q w.1 ≤ max 1 (w.1 t) ^ K * w.1 (J w.1) := by
      have := (hI w.1).2.1
      have hna : IsNonarchimedean w.1 := FinitePlace.add_le w
      rwa [ite_eq_left hna, one_mul] at this
    have hl := Real.log_le_log (hpos w.1) h2
    rw [Real.log_mul (by positivity) hJ0Impl.ne', Real.log_pow,
      ← Real.posLog_eq_log_max_one (w.1.nonneg t)] at hl
    linarith
  have hSupportEqBy_13 : (Function.support fun w : FinitePlace F => Real.log (Q w.1)).Finite := by
    refine supportGt (fun w : FinitePlace F => bv w.1) (fun b w => Real.log
      (⨆ f : IsDomainHenselianLocalRingCondition.Z.univImage_3 (effectiveForm_5 IsDomainHenselianLocalRingCondition.Z ω) (aeval IsDomainHenselianLocalRingCondition.Z.ξ (specialise θ qs)) e b,
        w (φ.val f))) fun w₀ => ?_
    refine supportGtLog_5 _ _ ?_
    by_contra hallImpl
    simp only [not_exists, not_and, not_not] at hallImpl
    have h0 : Q w₀.1 ≤ 0 := Real.iSup_le (fun f => by simp [hallImpl f f.2]) le_rfl
    exact absurd (hpos w₀.1) (not_lt.mpr h0)
  have hSupportIdentity_19 : (Function.support fun w : FinitePlace F => Real.log (w (J w.1))).Finite :=
    supportGt (fun w : FinitePlace F => absoluteValueInProof_15 w.1)
      (fun I w => Real.log (w (matrixLead IsDomainHenselianLocalRingCondition.Z IsDomainHenselianLocalRingCondition.w φ I)))
      fun w₀ => hCorollariesGeneratedCotangent.supportGtLog_7 _
  have hSupportEqBy_39 : (Function.support finitePlace_33).Finite := by
    refine supportGt (fun w : FinitePlace F => absoluteValueInProof_15 w.1) (fun I w => if ∃ i : σ,
      w (x' (eqv (I (τ.symm i)))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)
      fun w₀ => ?_
    have hNeInProof : ∀ i : σ, x' (eqv (absoluteValueInProof_15 w₀.1 (τ.symm i))) ≠ 0 := fun i => by
      rw [hx', ← (hφ _).2]
      exact valueNeZero_453 (hI w₀.1).1 _
    refine (Set.finite_iUnion fun i => FinitePlace.hasFiniteMulSupport (hNeInProof i)).subset
      fun w hw => ?_
    by_contra hout
    simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hout
    exact hw (by simp [hout])
  have hPosLog := hCorollariesGeneratedCotangent.supportGtPosLog (F := F) t
  have hSupportIdentity_17 :
      (Function.support fun w : FinitePlace F => Real.log (w (J w.1)) - finitePlace_33 w).Finite :=
    (hSupportIdentity_19.union hSupportEqBy_39).subset (Function.support_sub _ _)
  have hSupportIdentity_26 : (Function.support fun w : FinitePlace F => (K : ℝ) * Real.posLog (w t)).Finite :=
    hPosLog.subset fun w hw => right_ne_zero_of_mul hw
  have hLogIdentity_21 : ∑ᶠ w : FinitePlace F, Real.log (Q w.1) ≤
      ∑ᶠ w : FinitePlace F, (Real.log (w (J w.1)) - finitePlace_33 w) +
        ∑ᶠ w : FinitePlace F, finitePlace_33 w + K * ∑ᶠ w : FinitePlace F, Real.posLog (w t) := by
    have hUnionIdentity_15 := (hSupportIdentity_17.union hSupportEqBy_39).subset (Function.support_add _ _)
    rw [mul_finsum, ← finsum_add_distrib hSupportIdentity_17 hSupportEqBy_39, ← finsum_add_distrib hUnionIdentity_15 hSupportIdentity_26]
    refine finsum_le_finsum hSupportEqBy_13 ((hUnionIdentity_15.union hSupportIdentity_26).subset (Function.support_add _ _))
      fun w => ?_
    have := hByIdentity_223 w
    change Real.log (Q w.1) ≤
      Real.log (w.1 (J w.1)) - finitePlace_33 w + finitePlace_33 w + K * Real.posLog (w.1 t)
    linarith
  have hT : ∀ w : FinitePlace F, finitePlaceEqv w → w t ≤ 1 →
      ∃ b, w (aeval z (specialise θ qs)) < w (z b) ^ e := by
    rintro w ⟨i, hi⟩ hwt
    have hvalImpl : x' (eqv (absoluteValueInProof_15 w.1 (τ.symm i))) = φ.val (IsDomainHenselianLocalRingCondition.w (absoluteValueInProof_15 w.1 (τ.symm i))) := by
      rw [hx', (hφ _).2]
    rw [hvalImpl] at hi
    rcases (hI w.1).2.2.2 (FinitePlace.add_le w) hwt (τ.symm i) with h1 | ⟨b', hb', hle⟩
    · exact absurd h1 hi
    · have hlt : w.1 (φ.val (IsDomainHenselianLocalRingCondition.w (absoluteValueInProof_15 w.1 (τ.symm i)))) < 1 := lt_of_le_of_ne hle hi
      have hzb : z b'.1 ≠ 0 := (hB b'.1).mp b'.2
      rw [(hφ _).2, hb', aevalIdentity_326 θ hs ho b' hzb] at hlt
      refine ⟨b'.1, ?_⟩
      have hPowEqPowPos_10 : 0 < w (z b'.1) ^ e := pow_pos (FinitePlace.pos_iff.mpr hzb) e
      change w (aeval z (specialise θ qs) / z b'.1 ^ e) < 1 at hlt
      rwa [map_div₀, map_pow, div_lt_one hPowEqPowPos_10] at hlt
  have hnuImpl : ∑ᶠ w : FinitePlace F, finitePlace_33 w ≤ sumInProof_2 z (aeval z (specialise θ qs)) e +
      ∑ᶠ w : FinitePlace F, Real.posLog (w t) := by
    convert finitePlaceLeSum z heightLeFinrank e t finitePlaceEqv hT
  have hInfinitePlaceMult : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Q v.1) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (J v.1)) +
        (d * Real.log K + K * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v t)) := by
    have hsmImpl : ∑ v : InfinitePlace F, (v.mult : ℝ) = d := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    calc ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Q v.1)
        ≤ ∑ v : InfinitePlace F, ((v.mult : ℝ) * Real.log (v (J v.1)) +
            ((v.mult : ℝ) * Real.log K + K * ((v.mult : ℝ) * Real.posLog (v t)))) :=
          Finset.sum_le_sum fun v _ => by
            have := mul_le_mul_of_nonneg_left (hInfinitePlace_15 v) (Nat.cast_nonneg (α := ℝ) v.mult)
            change _ ≤ (v.mult : ℝ) *
              (Real.log (v.1 (J v.1)) + (Real.log K + K * Real.posLog (v.1 t))) at this
            change (v.mult : ℝ) * Real.log (Q v.1) ≤ (v.mult : ℝ) * Real.log (v.1 (J v.1)) +
              ((v.mult : ℝ) * Real.log K + K * ((v.mult : ℝ) * Real.posLog (v.1 t)))
            linarith
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hsmImpl,
            ← Finset.mul_sum]
  have hhx : ∑ l, logHeight₁ (x' l) ≤ (Fintype.card (EffectiveFormCarrier r B) : ℝ) *
      ((e + 1) * logHeight z + d * (g + 1) + (g + 1) * logHeight₁ t) := by
    rw [← Fintype.sum_equiv eqv (fun i => logHeight₁ (x' (eqv i))) _ (fun i => rfl)]
    calc ∑ i, logHeight₁ (x' (eqv i)) ≤ ∑ _i : EffectiveFormCarrier r B,
          ((e + 1) * logHeight z + d * (g + 1) + (g + 1) * logHeight₁ t) :=
          Finset.sum_le_sum fun i _ => by rw [hx']; exact logHeightBound_52 hq hs ho hB i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hf' : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (J v.1)) +
      ∑ᶠ w : FinitePlace F, (Real.log (w (J w.1)) - finitePlace_33 w) ≤
        1 / (g' + 1) * ∑ l, logHeight₁ (x' l) +
          (G (g' + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    convert hf using 4
    simp only [finitePlace_33, finitePlaceEqv]
    split_ifs <;> rfl
  have hHt : logHeight₁ t = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v t) +
      ∑ᶠ w : FinitePlace F, Real.posLog (w t) := NumberField.logHeight₁_eq t
  have hInfinitePlaceIdentity_5 : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v t) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have hFinitePlaceIdentity_5 : 0 ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w t) :=
    finsum_nonneg fun w => Real.posLog_nonneg
  have hL := logNonneg F
  have realInProof_80 : Real.log K ≤ K := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < K); linarith
  have hN : (Fintype.card (EffectiveFormCarrier r B) : ℝ) ≤ K := by
    have : Fintype.card (EffectiveFormCarrier r B) = Fintype.card (σ ⊕ ν) := Fintype.card_congr eqv
    exact_mod_cast (this ▸ hcard).trans hMinpolyIdentity
  have hToNatIdentity : (g : ℝ) ≤ K := by exact_mod_cast hgm.trans hMinpolyIdentity
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have listHeightLog := logHeight_nonneg z
  have hH0 := zero_le_logHeight₁ t
  have monicInProof_33 : (G (g' + d) : ℝ) ≤ G (G^[12] IsDomainHenselianLocalRingCondition.m + d) := by
    exact_mod_cast hG.1 (Nat.add_le_add_right (hG.powLeSize (by norm_num) le_rfl) d)
  have hconst : (d * K + (K + 1) * d * K + K * (d * (K + 1) + (K + 1) * d * K) : ℝ) ≤
      G (G^[12] IsDomainHenselianLocalRingCondition.m + d) := by exact_mod_cast powBoundInProof_1246 hG IsDomainHenselianLocalRingCondition.m d
  have hBaseMembership : (0 : ℝ) ≤ G (G^[12] IsDomainHenselianLocalRingCondition.m + d) := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ 1 / (g' + 1) := by positivity
  have hc1 : 1 / ((g' : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg g' : (0 : ℝ) ≤ g')]
  have hX : (0 : ℝ) ≤ d * (g + 1) + (g + 1) * logHeight₁ t := by positivity
  have hsplit : 1 / ((g' : ℝ) + 1) * ((Fintype.card (EffectiveFormCarrier r B) : ℝ) *
      ((e + 1) * logHeight z + d * (g + 1) + (g + 1) * logHeight₁ t)) =
      (Fintype.card (EffectiveFormCarrier r B) * (e + 1)) / (g' + 1) * logHeight z +
        1 / ((g' : ℝ) + 1) *
          ((Fintype.card (EffectiveFormCarrier r B) : ℝ) * (d * (g + 1) + (g + 1) * logHeight₁ t)) := by
    ring
  have hcoefImpl : (Fintype.card (EffectiveFormCarrier r B) * (e + 1) : ℝ) / (g' + 1) * logHeight z ≤
      ((Fintype.card (EffectiveFormCarrier r B) * (e + 2) : ℕ) : ℝ) / (g' + 1) * logHeight z := by
    push_cast
    gcongr
    linarith
  have hrestImpl : 1 / ((g' : ℝ) + 1) *
      ((Fintype.card (EffectiveFormCarrier r B) : ℝ) * (d * (g + 1) + (g + 1) * logHeight₁ t)) ≤
      K * (d * (K + 1) + (K + 1) * d * K) := by
    calc _ ≤ 1 * ((Fintype.card (EffectiveFormCarrier r B) : ℝ) * (d * (g + 1) + (g + 1) * logHeight₁ t)) :=
          mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ ≤ K * (d * (K + 1) + (K + 1) * (d * K)) := by
          rw [one_mul]
          gcongr
          nlinarith
      _ = _ := by ring
  have hCardEqCastNonneg_3 : (0 : ℝ) ≤ Fintype.card (EffectiveFormCarrier r B) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hhx hc0
  have fderivInProof_22 : (K : ℝ) * logHeight₁ t ≤ (K : ℝ) * (d * K) :=
    mul_le_mul_of_nonneg_left (hH.trans (by gcongr)) (by linarith)
  have hFinrankLeFactorial : (d : ℝ) * Real.log K ≤ d * K := mul_le_mul_of_nonneg_left realInProof_80 hd0Impl
  have hHK : logHeight₁ t ≤ d * K := hH.trans (by gcongr)
  have logMax_19 : (G (g' + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      G (G^[12] IsDomainHenselianLocalRingCondition.m + d) * (1 + Real.log |(discr F : ℝ)|) := by gcongr
  have hLogIdentity_155 : (G (G^[12] IsDomainHenselianLocalRingCondition.m + d) : ℝ) ≤ G (G^[12] IsDomainHenselianLocalRingCondition.m + d) * (1 + Real.log |(discr F : ℝ)|) :=
    le_mul_of_one_le_right hBaseMembership (by linarith)
  have hclosureImpl : (effectiveForm_14 G IsDomainHenselianLocalRingCondition.m d : ℝ) * (1 + Real.log |(discr F : ℝ)|) =
      G (G^[12] IsDomainHenselianLocalRingCondition.m + d) * (1 + Real.log |(discr F : ℝ)|) +
        G (G^[12] IsDomainHenselianLocalRingCondition.m + d) * (1 + Real.log |(discr F : ℝ)|) := by
    unfold effectiveForm_14; push_cast; ring
  have hIntermediateFieldNonneg : (K : ℝ) * (d * K) + d * K = (K + 1) * d * K := by ring
  have hKP : (K : ℝ) * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v t) +
      K * ∑ᶠ w : FinitePlace F, Real.posLog (w t) = K * logHeight₁ t := by rw [hHt]; ring
  change ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Q v.1) +
    ∑ᶠ w : FinitePlace F, Real.log (Q w.1) ≤ _
  linarith [hInfinitePlaceMult, hLogIdentity_21, hnuImpl, hf', hHt, hsplit, hmul, hcoefImpl, hrestImpl, logMax_19, hLogIdentity_155, hFinrankLeFactorial, fderivInProof_22, hHK,
    hconst, hclosureImpl, hIntermediateFieldNonneg, hKP]

end EffectiveFormImpl

end Corollaries.GeneratedCotangent
