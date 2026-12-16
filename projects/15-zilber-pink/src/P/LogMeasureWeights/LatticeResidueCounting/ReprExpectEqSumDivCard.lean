module
public import P.LogMeasureWeights.LatticeResidueCounting.Submodule
public import P.LogMeasureWeights.LatticeResidueCounting.CardAlgebraMap
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.CardNeZero
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData
public import P.LogMeasureWeights.LatticeResidueCounting.CardKey

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

namespace PairMemDomUpperData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

def reprInProof_2 (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') : 𝓞 L := ∑ c, (((j c : ℕ) + 1 : ℕ) : ℤ) • w.linearIndependentMemSubmodule β c

def subfieldInProof_6 (β : L ≃ₐ[ℚ] L) {H' : ℕ} (θ : Bool × (w.D → Fin H')) : Bool × 𝓞 L := (θ.1, w.reprInProof_2 β θ.2)

def reprInProof (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') : Bool × 𝓞 L := (false, w.reprInProof_2 β j)

end PairMemDomUpperData

namespace PairMemDomUpperData.IdealPrimesAlgebraMapAbsNormEqData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {Y : ℕ} {ζ : ℝ}
  (T : w.IdealPrimesAlgebraMapAbsNormEqData ω Y ζ)

def reprInProof_3 (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) {H' : ℕ} (j : w.D → Fin H') : Bool × 𝓞 L := (true, w.reprInProof_2 β j + T.u P)

def zMod_178 (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' : ℕ) : Finset (ZMod P) :=
  Finset.univ.image fun θ : Bool × (w.D → Fin H') => ((T.idealInProof P n (w.subfieldInProof_6 β θ) : ℤ) : ZMod P)

theorem cardEqDisjoint (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' k : ℕ)
    (h : (T.zMod_178 β P n H').card + k ≤ (P : ℕ)) :
    ∃ N' : Finset (ZMod P), N'.card = k ∧ Disjoint N' (T.zMod_178 β P n H') := by
  haveI : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  have hc : k ≤ (Finset.univ \ T.zMod_178 β P n H').card := by
    rw [Finset.card_univ_diff, ZMod.card]
    omega
  obtain ⟨N', hExistsSubsetCardEq, hCoeffEqBind⟩ := Finset.exists_subset_card_eq hc
  exact ⟨N', hCoeffEqBind, Finset.disjoint_left.2 fun x hx hm => (Finset.mem_sdiff.1 (hExistsSubsetCardEq hx)).2 hm⟩

open Classical in
def zMod_49 (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' k : ℕ) : Finset (ZMod P) :=
  if h : (T.zMod_178 β P n H').card + k ≤ (P : ℕ) then (T.cardEqDisjoint β P n H' k h).choose else ∅

theorem zModLeCard_6 (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' : ℕ) :
    (T.zMod_178 β P n H').card ≤ 2 * H' ^ Fintype.card w.D := by
  unfold zMod_178
  refine Finset.card_image_le.trans ?_
  simp

theorem idealNotMemZMod (β : L ≃ₐ[ℚ] L) (P : Nat.Primes) (n H' k : ℕ)
    (h : 2 * H' ^ Fintype.card w.D + k ≤ (P : ℕ)) :
    (T.zMod_49 β P n H' k).card = k ∧
      ∀ θ : Bool × (w.D → Fin H'), ((T.idealInProof P n (w.subfieldInProof_6 β θ) : ℤ) : ZMod P) ∉ T.zMod_49 β P n H' k := by
  have h' : (T.zMod_178 β P n H').card + k ≤ (P : ℕ) := by
    have := T.zModLeCard_6 β P n H'
    omega
  have hoff : T.zMod_49 β P n H' k = (T.cardEqDisjoint β P n H' k h').choose := by
    unfold zMod_49
    rw [dif_pos h']
  obtain ⟨h1, h2⟩ := (T.cardEqDisjoint β P n H' k h').choose_spec
  refine ⟨by rw [hoff]; exact h1, fun θ hθ => ?_⟩
  rw [hoff] at hθ
  have hm : ((T.idealInProof P n (w.subfieldInProof_6 β θ) : ℤ) : ZMod P) ∈ T.zMod_178 β P n H' := by
    unfold zMod_178
    exact Finset.mem_image.2 ⟨θ, Finset.mem_univ _, rfl⟩
  exact Finset.disjoint_left.1 h2 hθ hm

theorem subfieldInProof_57 (β : L ≃ₐ[ℚ] L) {S : ℝ} {P : Nat.Primes} (hIn : w.subalgebraInProof ω) (hP : P ∈ ω.S) (hS : 100 ≤ S)
    (hc : w.algebraMapInProof ^ 10 ≤ S) (hζ : ζ ≤ S⁻¹ ^ 300) (hHImpl : 1 ≤ w.cardInProof_9 Y S) (f : Bool × 𝓞 L → ℝ) (C : ℝ)
    (hf : ∀ l, |f l| ≤ C) :
    𝔼 θ : Bool × (w.D → Fin (w.cardInProof_9 Y S)), f (w.subfieldInProof_6 β θ) ≤
      𝔼 j : w.D → Fin (w.cardInProof_9 Y S), (f (w.reprInProof β j) + f (T.reprInProof_3 β P j)) / 2 + C * w.cardAlgebraMap Y S := by
  have hd : 1 ≤ Fintype.card w.D := Fintype.card_pos_iff.2 (w.linearIndependentMemSubmodule β).index_nonempty
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf (true, 0))
  have hc0 : 0 ≤ w.algebraMapInProof := by linarith [w.algebraMapInProof_5.hundred]
  have hr0 : 0 ≤ w.cardInProof_8 Y := Real.rpow_nonneg (Nat.cast_nonneg _) _
  unfold PairMemDomUpperData.cardAlgebraMap
  set H' := w.cardInProof_9 Y S with hLogHeight_14
  have hHHIdentity : (1 : ℝ) ≤ H' := by exact_mod_cast hHImpl
  have hValuePos_6 : (0 : ℝ) < H' := by linarith
  set t : w.D → ℤ := fun c => (w.linearIndependentMemSubmodule β).repr (T.u P) c with ht
  set g : (w.D → ℤ) → ℝ := fun x => f (true, ∑ c, (x c + 1) • w.linearIndependentMemSubmodule β c) with hg
  have e1 : ∀ j : w.D → Fin H', f (true, w.reprInProof_2 β j) = g (fun c => (j c : ℤ)) := by
    intro j
    simp only [hg, PairMemDomUpperData.reprInProof_2]
    congr 2
  have e2 : ∀ j : w.D → Fin H', f (T.reprInProof_3 β P j) = g (fun c => (j c : ℤ) + t c) := by
    intro j
    simp only [hg, PairMemDomUpperData.IdealPrimesAlgebraMapAbsNormEqData.reprInProof_3, PairMemDomUpperData.reprInProof_2]
    congr 2
    conv_lhs => rw [← (w.linearIndependentMemSubmodule β).sum_repr (T.u P)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← add_smul]
    congr 1
    simp only [ht]
    push_cast
    ring
  have prodMulDistribHprod := FunSplitAtCardSubtypeEqTheory.cardKey_2 H' g (fun x => hf _) t
  have hT : ∑ c, |(t c : ℝ)| ≤ Fintype.card w.D * (w.algebraMapInProof * (S⁻¹ ^ 300 * w.cardInProof_8 Y)) := by
    have hu := T.hNumberFieldLeCard P hP
    have hzr : ζ * w.cardInProof_8 Y ≤ S⁻¹ ^ 300 * w.cardInProof_8 Y := mul_le_mul_of_nonneg_right hζ hr0
    calc ∑ c, |(t c : ℝ)| ≤ ∑ _c : w.D, w.algebraMapInProof * (S⁻¹ ^ 300 * w.cardInProof_8 Y) := by
          apply Finset.sum_le_sum
          intro c _
          exact ((w.algebraMapInProof_5.house β (T.u P)).1 c).trans (mul_le_mul_of_nonneg_left (hu.trans hzr) hc0)
      _ = _ := by simp
  have hL : 𝔼 θ : Bool × (w.D → Fin H'), f (w.subfieldInProof_6 β θ) =
      (∑ j : w.D → Fin H', g (fun c => (j c : ℤ)) + ∑ j : w.D → Fin H', f (w.reprInProof β j)) /
        (2 * (H' : ℝ) ^ Fintype.card w.D) := by
    rw [Finset.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [PairMemDomUpperData.subfieldInProof_6, PairMemDomUpperData.reprInProof, e1, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  have hR : 𝔼 j : w.D → Fin H', (f (w.reprInProof β j) + f (T.reprInProof_3 β P j)) / 2 =
      (∑ j : w.D → Fin H', f (w.reprInProof β j) + ∑ j : w.D → Fin H', g (fun c => (j c : ℤ) + t c)) /
        (2 * (H' : ℝ) ^ Fintype.card w.D) := by
    rw [Finset.expect_eq_sum_div_card, ← Finset.sum_div, Finset.sum_add_distrib]
    simp only [e2, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  rw [hL, hR]
  set A := ∑ j : w.D → Fin H', f (w.reprInProof β j)
  set B := ∑ j : w.D → Fin H', g (fun c => (j c : ℤ))
  set B' := ∑ j : w.D → Fin H', g (fun c => (j c : ℤ) + t c)
  set M := (H' : ℝ) ^ (Fintype.card w.D - 1)
  set submoduleZMod_30 := ∑ c, |(t c : ℝ)|
  have hN : (H' : ℝ) ^ Fintype.card w.D = H' * M := by
    rw [← pow_succ']
    congr 1
    omega
  have hM : 0 < M := by positivity
  have habs : B - B' ≤ 2 * C * submoduleZMod_30 * M := (le_abs_self _).trans prodMulDistribHprod
  rw [hN]
  have key : (B + A) / (2 * (H' * M)) - (A + B') / (2 * (H' * M)) = (B - B') / (2 * (H' * M)) := by ring
  have k2Impl : (B - B') / (2 * (H' * M)) ≤ C * submoduleZMod_30 / H' := by
    rw [div_le_div_iff₀ (by positivity) hValuePos_6]
    have := mul_le_mul_of_nonneg_right habs hValuePos_6.le
    nlinarith
  have k3 : C * submoduleZMod_30 / H' ≤ C * ((Fintype.card w.D : ℝ) * w.algebraMapInProof * S⁻¹ ^ 300 * w.cardInProof_8 Y / H') := by
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    apply div_le_div_of_nonneg_right _ hValuePos_6.le
    linarith [hT]
  linarith

private theorem reprEqAdd (β : L ≃ₐ[ℚ] L) {H' : ℕ} (j : w.D → Fin H') (c : w.D) :
    (w.linearIndependentMemSubmodule β).repr (w.reprInProof_2 β j) c = (((j c : ℕ) + 1 : ℕ) : ℤ) := by
  unfold PairMemDomUpperData.reprInProof_2
  exact congrFun ((w.linearIndependentMemSubmodule β).repr_sum_self _) c

open Classical in
theorem univFilter_22 (β : L ≃ₐ[ℚ] L) {P : Nat.Primes} {n H' : ℕ} (hIn : w.subalgebraInProof ω) (hP : P ∈ ω.S) (hn : 1 ≤ n)
    (hHImpl : 1 ≤ H') (hc : 1 ≤ w.algebraMapInProof) (algebraMapInProof_158 : (2 * w.algebraMapInProof ^ 3 * H') ^ Fintype.card w.D < P) (c : ZMod P) :
    ((Finset.univ.filter fun θ : Bool × (w.D → Fin H') => ((T.idealInProof P n (w.subfieldInProof_6 β θ) : ℤ) : ZMod P) = c).card : ℝ) /
      Fintype.card (Bool × (w.D → Fin H')) ≤ 1 / H' := by
  have errInProof_14 : P ∈ w.submoduleAddSubmonoid := hIn hP
  have hd : 1 ≤ Fintype.card w.D := Fintype.card_pos_iff.2 (w.linearIndependentMemSubmodule β).index_nonempty
  have hHHIdentity : (1 : ℝ) ≤ H' := by exact_mod_cast hHImpl
  have hc3 : 1 ≤ w.algebraMapInProof ^ 3 := one_le_pow₀ hc
  have hcc : w.algebraMapInProof ≤ w.algebraMapInProof ^ 3 := le_self_pow₀ hc (by norm_num)
  have hbase : (1 : ℝ) ≤ 2 * w.algebraMapInProof ^ 3 * H' := by nlinarith
  have hAlgebraMapEqLeSelfPow : 2 * w.algebraMapInProof ^ 3 * H' ≤ (2 * w.algebraMapInProof ^ 3 * H') ^ Fintype.card w.D := le_self_pow₀ hbase (by omega)
  have hByIdentity_322 : (T.m₀ : ℝ) < (P : ℕ) := by
    have : w.algebraMapInProof ≤ 2 * w.algebraMapInProof ^ 3 * H' := by nlinarith
    linarith [T.hAlgebraMapBound_3]
  have key : ∀ (b : Bool) (j j' : w.D → Fin H'),
      ((T.idealInProof P n (w.subfieldInProof_6 β (b, j)) : ℤ) : ZMod P) = ((T.idealInProof P n (w.subfieldInProof_6 β (b, j')) : ℤ) : ZMod P) → j = j' := by
    intro b j j' hclImpl
    have hι : w.ι P errInProof_14 (T.existsIdealMvPolynomial (w.subfieldInProof_6 β (b, j))) = w.ι P errInProof_14 (T.existsIdealMvPolynomial (w.subfieldInProof_6 β (b, j'))) := by
      rw [T.idealIdentity_12 hIn hP hn, T.idealIdentity_12 hIn hP hn]
      congr 1
      have := congrArg (algebraMap (ZMod (P : ℕ)) (AlgebraicClosureZMod P)) hclImpl
      simpa only [map_intCast] using this
    have elimNode : T.existsIdealMvPolynomial (w.subfieldInProof_6 β (b, j)) - T.existsIdealMvPolynomial (w.subfieldInProof_6 β (b, j')) =
        (T.m₀ : 𝓞 L) * (w.reprInProof_2 β j - w.reprInProof_2 β j') := by
      cases b <;> simp only [PairMemDomUpperData.IdealPrimesAlgebraMapAbsNormEqData.existsIdealMvPolynomial, PairMemDomUpperData.subfieldInProof_6, if_true, if_false, Bool.false_eq_true] <;> ring
    have hm : w.ι P errInProof_14 ((T.m₀ : 𝓞 L) * (w.reprInProof_2 β j - w.reprInProof_2 β j')) = 0 := by
      rw [← elimNode, map_sub, hι, sub_self]
    have hx : w.fractionRingAlgebraMap P 1 (w.reprInProof_2 β j - w.reprInProof_2 β j') = 0 := by
      rw [map_mul] at hm
      rcases mul_eq_zero.1 hm with h | h
      · exfalso
        rw [w.iffNeZeroPowNeZero errInProof_14, w.zModIdentity_24 errInProof_14] at h
        have hRangeNotMem := (CharP.cast_eq_zero_iff (ZMod ((P : ℕ) ^ 1)) ((P : ℕ) ^ 1) T.m₀).1 h
        rw [pow_one] at hRangeNotMem
        have := Nat.le_of_dvd T.hValuePos_17 hRangeNotMem
        have : ((P : ℕ) : ℝ) ≤ T.m₀ := by exact_mod_cast this
        linarith
      · exact (w.iffNeZeroPowNeZero errInProof_14 _).1 h
    by_contra hNeInProof
    have hx0 : w.reprInProof_2 β j - w.reprInProof_2 β j' ≠ 0 := by
      intro h0
      apply hNeInProof
      funext c
      apply Fin.ext
      have := congrArg (fun v => (w.linearIndependentMemSubmodule β).repr v c) h0
      simp only [map_sub, Finsupp.sub_apply, reprEqAdd, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
      omega
    have hdvd := w.normDivisibility errInProof_14 hx
    have hIdealIdentity_5 : Algebra.norm ℤ (w.reprInProof_2 β j - w.reprInProof_2 β j') ≠ 0 := Algebra.norm_ne_zero_iff.2 hx0
    have hPle : ((P : ℕ) : ℝ) ≤ Ideal.absNorm (Ideal.span {w.reprInProof_2 β j - w.reprInProof_2 β j'}) := by
      rw [Ideal.absNorm_span_singleton]
      have := Int.natAbs_le_of_dvd_ne_zero hdvd hIdealIdentity_5
      rw [Int.natAbs_natCast] at this
      exact_mod_cast this
    have hcoefImpl : ∀ c, |(((w.linearIndependentMemSubmodule β).repr (w.reprInProof_2 β j - w.reprInProof_2 β j') c : ℤ) : ℝ)| ≤ H' := by
      intro c
      rw [map_sub, Finsupp.sub_apply, reprEqAdd, reprEqAdd]
      have h1 : ((j c : ℕ) : ℝ) < H' := by exact_mod_cast (j c).isLt
      have h2 : ((j' c : ℕ) : ℝ) < H' := by exact_mod_cast (j' c).isLt
      have h3 : (0 : ℝ) ≤ ((j c : ℕ) : ℝ) := Nat.cast_nonneg _
      have h4 : (0 : ℝ) ≤ ((j' c : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [abs_le]
      push_cast
      constructor <;> linarith
    have hsum : ∑ c, |(((w.linearIndependentMemSubmodule β).repr (w.reprInProof_2 β j - w.reprInProof_2 β j') c : ℤ) : ℝ)| ≤ w.algebraMapInProof * H' := by
      calc ∑ c, |(((w.linearIndependentMemSubmodule β).repr (w.reprInProof_2 β j - w.reprInProof_2 β j') c : ℤ) : ℝ)| ≤ ∑ _c : w.D, (H' : ℝ) :=
            Finset.sum_le_sum fun c _ => hcoefImpl c
        _ = (Fintype.card w.D : ℝ) * H' := by simp
        _ ≤ w.algebraMapInProof * H' := mul_le_mul_of_nonneg_right w.algebraMapInProof_5.finrankPos (by linarith)
    have logMax_18 : NumberField.house ((w.reprInProof_2 β j - w.reprInProof_2 β j' : 𝓞 L) : L) ≤ 2 * w.algebraMapInProof ^ 3 * H' := by
      have h1 := (w.algebraMapInProof_5.house β (w.reprInProof_2 β j - w.reprInProof_2 β j')).2
      have h2 : w.algebraMapInProof * ∑ c, |(((w.linearIndependentMemSubmodule β).repr (w.reprInProof_2 β j - w.reprInProof_2 β j') c : ℤ) : ℝ)| ≤ w.algebraMapInProof * (w.algebraMapInProof * H') :=
        mul_le_mul_of_nonneg_left hsum (by linarith)
      have h3 : w.algebraMapInProof * (w.algebraMapInProof * H') ≤ 2 * w.algebraMapInProof ^ 3 * H' := by nlinarith
      linarith
    have hpowImpl := pow_le_pow_left₀ (NumberField.house_nonneg _) logMax_18 (Fintype.card w.D)
    have hN := idealLeNumberField (w.linearIndependentMemSubmodule β) (w.reprInProof_2 β j - w.reprInProof_2 β j')
    linarith
  have hcard : (Finset.univ.filter fun θ : Bool × (w.D → Fin H') =>
      ((T.idealInProof P n (w.subfieldInProof_6 β θ) : ℤ) : ZMod P) = c).card ≤ 2 := by
    have k1Impl : ∀ b : Bool, ∑ j : w.D → Fin H',
        (if ((T.idealInProof P n (w.subfieldInProof_6 β (b, j)) : ℤ) : ZMod P) = c then 1 else 0) ≤ 1 := by
      intro b
      rw [← Finset.card_filter, Finset.card_le_one]
      intro j hj j' hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
      exact key b j j' (hj.trans hj'.symm)
    rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    have := k1Impl true
    have := k1Impl false
    omega
  have hpowImpl : (H' : ℝ) ≤ (H' : ℝ) ^ Fintype.card w.D := le_self_pow₀ hHHIdentity (by omega)
  have h2 : ((Finset.univ.filter fun θ : Bool × (w.D → Fin H') =>
      ((T.idealInProof P n (w.subfieldInProof_6 β θ) : ℤ) : ZMod P) = c).card : ℝ) ≤ 2 := by exact_mod_cast hcard
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin,
    div_le_div_iff₀ (by positivity) (by linarith)]
  push_cast
  nlinarith

end PairMemDomUpperData.IdealPrimesAlgebraMapAbsNormEqData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
