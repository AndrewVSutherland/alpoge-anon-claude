module
public import P.LogMeasureWeights.LatticeResidueCounting.Submodule
public import P.LogMeasureWeights.LatticeResidueCounting.CardAlgebraMap
public import P.LogMeasureWeights.LatticeResidueCounting.SubmoduleSizeLog
public import P.LogMeasureWeights.LatticeResidueCounting.LocNIdentity
public import P.LogMeasureWeights.LatticeResidueCounting.SurjInvSurjInvEq
public import P.LogMeasureWeights.LatticeResidueCounting.ReprLeAlgebraMap
public import P.LogMeasureWeights.LatticeResidueCounting.ReprLeCard
public import P.LogMeasureWeights.LatticeResidueCounting.SubmoduleSizeIdentity
public import P.LogMeasureWeights.LatticeResidueCounting.LogBound
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.QBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.OneLeDivIffPiFinTwoEquivTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

theorem unfoldMeasureRealMonoLe_3 {A B : MixedSampleSpace → Prop} (h : ∀ o, A o → B o) : eventProbability A ≤ eventProbability B := by
  unfold eventProbability
  exact measureReal_mono (fun o ho => h o ho)

theorem addBound_285 {A B C : MixedSampleSpace → Prop} (h : ∀ o, A o → B o ∨ C o) : eventProbability A ≤ eventProbability B + eventProbability C := by
  unfold eventProbability
  calc productUniformMeasure.real {o | A o} ≤ productUniformMeasure.real ({o | B o} ∪ {o | C o}) := measureReal_mono (fun o ho => h o ho)
    _ ≤ productUniformMeasure.real {o | B o} + productUniformMeasure.real {o | C o} := measureReal_union_le _ _

def valuationIff_41 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {n : ℕ} {v : ℤ} {submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)}
    {I₀ : Finset MixedAlphabetIndex} {L L' : MixedSampleSpace → ℤ} {η η' : ℝ} (M : SubmoduleZModFinLamData W n v submoduleZMod_135 submoduleZMod_136 I₀ L L' η) (h : η ≤ η') :
    SubmoduleZModFinLamData W n v submoduleZMod_135 submoduleZMod_136 I₀ L L' η' :=
  { M with isOpenMemTarget := M.isOpenMemTarget.trans h, valuationIff_2 := M.valuationIff_2.trans h, hDistBound_5 := M.hDistBound_5.trans h }

theorem zModIdentity_183 (p n : ℕ) [NeZero p] (y : ZMod (p ^ (n + 1))) :
    (p : ZMod (p ^ (n + 1))) * ((((y.val : ℕ) : ZMod (p ^ n)).val : ℕ) : ZMod (p ^ (n + 1))) =
      (p : ZMod (p ^ (n + 1))) * y := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← ZMod.natCast_zmod_val y, ← Nat.mod_add_div y.val (p ^ n)]
  have h0 : (p : ZMod (p ^ (n + 1))) * ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) = 0 := by
    rw [← Nat.cast_mul, ← pow_succ', ZMod.natCast_self]
  rw [Nat.cast_add, Nat.cast_mul, mul_add, ← mul_assoc, h0, zero_mul, add_zero]

theorem zModIdentity_146 (p n : ℕ) [NeZero p] (a y : ZMod (p ^ (n + 1))) (v : ℤ) :
    (((a + (v : ZMod (p ^ (n + 1))) * y).val : ℕ) : ZMod (p ^ n)) - (v : ZMod (p ^ n)) * ((y.val : ℕ) : ZMod (p ^ n)) =
      ((a.val : ℕ) : ZMod (p ^ n)) := by
  have hd : p ^ n ∣ p ^ (n + 1) := pow_dvd_pow p (Nat.le_succ n)
  simp only [ZMod.natCast_val]
  rw [ZMod.cast_add hd, ZMod.cast_mul hd, ZMod.cast_intCast hd]
  ring

end ZeroFreeHalfPlane.Field.QuantitativeImpl.OneLeDivIffPiFinTwoEquivTheory

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory RadialMetricAction ZeroFreeHalfPlane.Field

namespace PairMemDomUpperData.IdealPrimesAlgebraMapAbsNormEqData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : PairMemDomUpperData L} {ω : TotalDegreeRegularCondition} {Y : ℕ} {ζ : ℝ}
  (T : w.IdealPrimesAlgebraMapAbsNormEqData ω Y ζ)


theorem coreIdeal (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {S : ℝ} {P : Nat.Primes} {n : ℕ}
    (hIn : w.subalgebraInProof ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) (hY : 2 ≤ Y) (hN : 2 ≤ N') (hYBound : Y < (P : ℕ))
    (hPY : (P : ℕ) ≤ 2 * Y) (hQ : (P : ℕ) ^ (n + 1) ≤ Y * N') (hS : 100 ≤ S) (hc : w.algebraMapInProof ^ 10 ≤ S)
    (hζ : ζ ≤ S⁻¹ ^ 300) {E : Fin 2 → MixedSampleSpace → ZMod ((P : ℕ) ^ n)}
    (hE : w.SubmoduleCondition_2 P n (PowLeNamesEtaSideData.rangeInProof_2 P n N') E (T.V β N')) (hτ : w.rangeCard_2 S P n Y N' ≤ 1) {u : 𝓞 L}
    (hu : NumberField.house (u : L) ≤ 3 * w.algebraMapInProof ^ 2 * w.cardInProof_9 Y S) :
    Nonempty (SubmoduleZModFinLamData (w.core P).W' n (T.idealInProof P n (false, u)) (E 0) (T.submoduleZMod_23 P n (E 1)) (w.cardInProof_6 Y N')
      (T.subringInProof β N' (false, u)) (T.subringInProof β N' (true, u + T.u P)) (w.rangeCardLog S P n Y N')) := by
  classical
  have errInProof_14 : P ∈ w.submoduleAddSubmonoid := hIn hP
  have hP0 : 0 < (P : ℕ) := P.2.pos
  haveI : NeZero (P : ℕ) := ⟨hP0.ne'⟩
  have hQPos : 0 < (P : ℕ) ^ (n + 1) := pow_pos hP0 _
  have hHahnSeriesIdentity : 1 ≤ Y := by omega
  obtain ⟨c₁, hc₁⟩ : ∃ c, c = Y * N' / (P : ℕ) ^ (n + 1) := ⟨_, rfl⟩
  have hPowPosIdentity : 0 < c₁ := hc₁ ▸ Nat.div_pos hQ hQPos
  haveI : NeZero c₁ := ⟨hPowPosIdentity.ne'⟩
  have hcle : c₁ * (P : ℕ) ^ (n + 1) ≤ Y * N' := hc₁ ▸ Nat.div_mul_le_self _ _
  have hd : 1 ≤ Fintype.card w.D := Fintype.card_pos_iff.mpr (w.linearIndependentMemSubmodule β).index_nonempty
  obtain ⟨ρ', fractionRingMvPolynomial_13, frameFrame, iN, bIdentity, bIdentity_56⟩ := ZeroHomSurjInvEqTheory.fEqCoeff w β errInProof_14 n c₁
  obtain ⟨KInProof, frInProof_2⟩ : ∃ f : MixedSampleSpace → 𝓞 L, f = T.IntermediateFieldFiniteDimensional_2 β N' (false, u) := ⟨_, rfl⟩
  obtain ⟨Lt, hBlockTriangularEqBy⟩ : ∃ f : MixedSampleSpace → 𝓞 L, f = T.IntermediateFieldFiniteDimensional_2 β N' (true, u + T.u P) := ⟨_, rfl⟩
  have hSubmodule : ∀ (l : Bool × 𝓞 L) (o : MixedSampleSpace),
      T.IntermediateFieldFiniteDimensional_2 β N' l (extendByZero (w.cardInProof_6 Y N') (submoduleSize (w.cardInProof_6 Y N') o)) = T.IntermediateFieldFiniteDimensional_2 β N' l o := by
    intro l o
    exact (haveICountable L).injective (T.subringSubmoduleSize β hY hN l _ o (submoduleSizeEqX _ _))
  obtain ⟨minpolyIdentity, hmdImpl⟩ : ∃ f : 𝓞 L → expIdentity w.D (c₁ * (P : ℕ) ^ (n + 1)),
      f = expIdentity_2 (w.linearIndependentMemSubmodule β) (c₁ * (P : ℕ) ^ (n + 1)) := ⟨_, rfl⟩
  have hiv : ∀ z : 𝓞 L, (∀ j, 0 ≤ (w.linearIndependentMemSubmodule β).repr z j ∧
      (w.linearIndependentMemSubmodule β).repr z j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) → lieLeNorm (w.linearIndependentMemSubmodule β) (minpolyIdentity z) = z := by
    intro z hz
    refine (w.linearIndependentMemSubmodule β).ext_elem fun j => ?_
    rw [ZeroFreeHalfPlane.Field.reprIdentity, hmdImpl]
    simp only [expIdentity_2]
    rw [ZMod.val_intCast]
    exact Int.emod_eq_of_lt (hz j).1 (hz j).2
  obtain ⟨subringInProof_27, toExtInProof_20⟩ : ∃ f : 𝓞 L → ρ', f = fun z => (bIdentity.symm (minpolyIdentity z)).2 := ⟨_, rfl⟩
  have hcode : ∀ z : 𝓞 L, (∀ j, 0 ≤ (w.linearIndependentMemSubmodule β).repr z j ∧
      (w.linearIndependentMemSubmodule β).repr z j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) → bIdentity (w.fractionRingAlgebraMap P (n + 1) z, subringInProof_27 z) = minpolyIdentity z := by
    intro z hz
    have h := bIdentity_56 (bIdentity.symm (minpolyIdentity z)).1 (bIdentity.symm (minpolyIdentity z)).2
    rw [Prod.mk.eta, Equiv.apply_symm_apply, hiv z hz] at h
    rw [h, toExtInProof_20]
    exact Equiv.apply_symm_apply bIdentity (minpolyIdentity z)
  obtain ⟨dec, hDecZMod⟩ : ∃ f : ZMod ((P : ℕ) ^ (n + 1)) × ρ' → ℤ,
      f = fun ar => haveICountable L (lieLeNorm (w.linearIndependentMemSubmodule β) (bIdentity ar)) := ⟨_, rfl⟩
  have hReprBound : ∀ z : 𝓞 L, (∀ j, 0 ≤ (w.linearIndependentMemSubmodule β).repr z j ∧
      (w.linearIndependentMemSubmodule β).repr z j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) → dec (w.fractionRingAlgebraMap P (n + 1) z, subringInProof_27 z) = haveICountable L z := by
    intro z hz
    rw [hDecZMod]
    simp only
    rw [hcode z hz, hiv z hz]
  have hdec : Function.Injective dec := by
    intro a b h
    rw [hDecZMod] at h
    exact bIdentity.injective (ZeroFreeHalfPlane.Field.injectiveGt_3 (w.linearIndependentMemSubmodule β) ((haveICountable L).injective h))
  have hAddIdentity_108 : ∀ o, w.fractionRingAlgebraMap P (n + 1) (Lt o) = w.fractionRingAlgebraMap P (n + 1) (KInProof o) +
      ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) *
        ((((T.submoduleZMod_12 β N' P n o).val : ℕ) : ZMod ((P : ℕ) ^ n)).val : ZMod ((P : ℕ) ^ (n + 1))) := by
    intro o
    rw [OneLeDivIffPiFinTwoEquivTheory.zModIdentity_183, hBlockTriangularEqBy, frInProof_2, T.addEqIdeal β hIn hP hn, T.addEqIdeal β hIn hP hn, T.idealIdentity_14 hIn hP hn]
    ring
  obtain ⟨good, hgood⟩ : ∃ g : MixedSampleSpace → Prop, g = fun o => ∀ j,
      (0 ≤ (w.linearIndependentMemSubmodule β).repr (KInProof o) j ∧ (w.linearIndependentMemSubmodule β).repr (KInProof o) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) ∧
      (0 ≤ (w.linearIndependentMemSubmodule β).repr (Lt o) j ∧ (w.linearIndependentMemSubmodule β).repr (Lt o) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) :=
    ⟨_, rfl⟩
  obtain ⟨φ, hDerivativeIdentity_4⟩ : ∃ f : ((m : w.cardInProof_6 Y N') → Fin (CoordinateAlphabet.size (m : MixedAlphabetIndex))) →
      ZMod ((P : ℕ) ^ (n + 1)) × ZMod ((P : ℕ) ^ n) × ρ' × ρ',
      f = fun x => (w.fractionRingAlgebraMap P (n + 1) (KInProof (extendByZero _ x)),
        (((T.submoduleZMod_12 β N' P n (extendByZero _ x)).val : ℕ) : ZMod ((P : ℕ) ^ n)),
        subringInProof_27 (KInProof (extendByZero _ x)), subringInProof_27 (Lt (extendByZero _ x))) := ⟨_, rfl⟩
  obtain ⟨TwoFamGenSymData, differentiableAtInProof_33⟩ : ∃ G : Set ((m : w.cardInProof_6 Y N') → Fin (CoordinateAlphabet.size (m : MixedAlphabetIndex))),
      G = {x | good (extendByZero _ x)} := ⟨_, rfl⟩
  have hDec_3 : ∀ x ∈ TwoFamGenSymData, ∀ j,
      (0 ≤ (w.linearIndependentMemSubmodule β).repr (KInProof (extendByZero _ x)) j ∧
        (w.linearIndependentMemSubmodule β).repr (KInProof (extendByZero _ x)) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) ∧
      (0 ≤ (w.linearIndependentMemSubmodule β).repr (Lt (extendByZero _ x)) j ∧
        (w.linearIndependentMemSubmodule β).repr (Lt (extendByZero _ x)) j < ((c₁ * (P : ℕ) ^ (n + 1) : ℕ) : ℤ)) := by
    intro x hx
    rw [differentiableAtInProof_33, Set.mem_setOf_eq, hgood] at hx
    exact hx
  have hφ : Set.InjOn φ TwoFamGenSymData := by
    intro x hx x' hx' h
    have hx1 := hDec_3 x hx
    have hx2 := hDec_3 x' hx'
    rw [hDerivativeIdentity_4] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hDec : KInProof (extendByZero _ x) = KInProof (extendByZero _ x') := by
      apply (haveICountable L).injective
      rw [← hReprBound _ (fun j => (hx1 j).1), ← hReprBound _ (fun j => (hx2 j).1), h1, h3]
    have hDec_2 : Lt (extendByZero _ x) = Lt (extendByZero _ x') := by
      apply (haveICountable L).injective
      rw [← hReprBound _ (fun j => (hx1 j).2), ← hReprBound _ (fun j => (hx2 j).2), hAddIdentity_108, hAddIdentity_108, h1, h2, h4]
    rw [frInProof_2] at hDec
    rw [hBlockTriangularEqBy] at hDec_2
    have := AddRightCancelHUTheory.submoduleSizeIdentity_10 T β hY hN hP u hDec hDec_2
    rwa [submoduleSizeEqX, submoduleSizeEqX] at this
  obtain ⟨ℓ, contDiffAtInProof_19⟩ : ∃ f : ((m : w.cardInProof_6 Y N') → Fin (CoordinateAlphabet.size (m : MixedAlphabetIndex))) → ℤ,
      f = fun x => haveICountable L (KInProof (extendByZero _ x)) := ⟨_, rfl⟩
  obtain ⟨hMap_8, hCardSize⟩ : ∃ f : ((m : w.cardInProof_6 Y N') → Fin (CoordinateAlphabet.size (m : MixedAlphabetIndex))) → ℤ,
      f = fun x => haveICountable L (Lt (extendByZero _ x)) := ⟨_, rfl⟩
  have hℓ : ∀ x ∈ TwoFamGenSymData, ℓ x = dec ((φ x).1, (φ x).2.2.1) := by
    intro x hx
    rw [contDiffAtInProof_19, hDerivativeIdentity_4]
    exact (hReprBound _ fun j => (hDec_3 x hx j).1).symm
  have hDecIdentity : ∀ x ∈ TwoFamGenSymData, hMap_8 x = dec ((φ x).1 + ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) *
      (((φ x).2.1.val : ℕ) : ZMod ((P : ℕ) ^ (n + 1))), (φ x).2.2.2) := by
    intro x hx
    rw [hCardSize, hDerivativeIdentity_4]
    simp only
    rw [← hAddIdentity_108]
    exact (hReprBound _ fun j => (hDec_3 x hx j).2).symm
  have hDec_4 := DivLeDivRightIndexNonemptyTheory.sizeEqMul_2 w hY hN
  have hcard : Fintype.card (ZMod ((P : ℕ) ^ (n + 1)) × ZMod ((P : ℕ) ^ n) × ρ' × ρ') ≤
      Fintype.card ((m : w.cardInProof_6 Y N') → Fin (CoordinateAlphabet.size (m : MixedAlphabetIndex))) := by
    have hr : Fintype.card ρ' * (P : ℕ) ^ (n + 1) = (c₁ * (P : ℕ) ^ (n + 1)) ^ Fintype.card w.D := by
      have h := Fintype.card_congr bIdentity
      rw [Fintype.card_prod, ZMod.card, PairMemDomUpperData.cardIdentity_3] at h
      rw [mul_comm]
      exact h
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, hDec_4]
    exact DivLeDivRightIndexNonemptyTheory.powBoundInProof_327 hd hHahnSeriesIdentity hYBound hr hcle
  have ArithmeticUnivCondition := T.submoduleZModSubmodule β hIn hP hn hE
  have toNNRealInProof_27 : IsUniformLocal (pairVariables (E 0) (T.submoduleZMod_23 P n (E 1))) := by
    have := submoduleIndep ArithmeticUnivCondition.1 (piFinTwoEquiv fun _ => ZMod ((P : ℕ) ^ n))
    exact this
  have hSubmodule_4 : ∀ (i : Fin 2) (o : MixedSampleSpace),
      T.submoduleInProof_189 β N' P n i (extendByZero (w.cardInProof_6 Y N') (submoduleSize (w.cardInProof_6 Y N') o)) = T.submoduleInProof_189 β N' P n i o :=
    fun i o => submoduleSizeIdentity (T.dependsOnSubmodule_2 β hY hN i) o
  have submoduleZMod_124 : eventProbability (fun o => (E 0 o, T.submoduleZMod_23 P n (E 1) o) ≠
      ((((φ (submoduleSize (w.cardInProof_6 Y N') o)).1.val : ℕ) : ZMod ((P : ℕ) ^ n)) -
        ((T.idealInProof P n (false, u) : ℤ) : ZMod ((P : ℕ) ^ n)) * (φ (submoduleSize (w.cardInProof_6 Y N') o)).2.1,
        (φ (submoduleSize (w.cardInProof_6 Y N') o)).2.1)) ≤ 2 * PowLeNamesEtaSideData.rangeInProof_2 P n N' := by
    have h0 := ArithmeticUnivCondition.2 0
    have h1 := ArithmeticUnivCondition.2 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1
    calc _ ≤ eventProbability (fun o => E 0 o ≠ submoduleInProof_2 ((P : ℕ) ^ n) (T.submoduleInProof_189 β N' P n 0) o) +
          eventProbability (fun o => T.submoduleZMod_23 P n (E 1) o ≠ submoduleInProof_2 ((P : ℕ) ^ n) (T.submoduleInProof_189 β N' P n 1) o) := by
          apply OneLeDivIffPiFinTwoEquivTheory.addBound_285
          intro o ho
          by_contra hNeInProof
          push_neg at hNeInProof
          apply ho
          rw [hNeInProof.1, hNeInProof.2, hDerivativeIdentity_4]
          simp only [submoduleInProof_2]
          rw [← hSubmodule_4 0 o, ← hSubmodule_4 1 o]
          simp only [PairMemDomUpperData.IdealPrimesAlgebraMapAbsNormEqData.submoduleInProof_189, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
            Int.cast_natCast]
          rw [frInProof_2, T.addEqIdeal β hIn hP hn, OneLeDivIffPiFinTwoEquivTheory.zModIdentity_146]
      _ ≤ PowLeNamesEtaSideData.rangeInProof_2 P n N' + PowLeNamesEtaSideData.rangeInProof_2 P n N' := add_le_add h0 h1
      _ = 2 * PowLeNamesEtaSideData.rangeInProof_2 P n N' := by ring
  have hIsProbabilityMeasureEqUnfold : eventProbability (fun o => submoduleSize (w.cardInProof_6 Y N') o ∉ TwoFamGenSymData) ≤
      2 * Fintype.card w.D * (2 * (4 * w.algebraMapInProof ^ 7 * S⁻¹ ^ 200) + ((P : ℕ) ^ (n + 1) : ℕ) / ((Y : ℝ) * N')) := by
    have hb := HmodltModAddDivTheory.reprLeCard T β hY hN hQPos hQ (t := 4 * w.algebraMapInProof ^ 7 * S⁻¹ ^ 200) (u := u)
      (u' := u + T.u P) (fun o j => HouseNatMulHouseAddLeTheory.reprLeAlgebraMap T β hP hY hN hS hζ hu o j)
    rw [← hc₁] at hb
    refine le_trans (OneLeDivIffPiFinTwoEquivTheory.unfoldMeasureRealMonoLe_3 ?_) hb
    intro o ho hg
    apply ho
    rw [differentiableAtInProof_33, Set.mem_setOf_eq, hgood, frInProof_2, hBlockTriangularEqBy]
    beta_reduce
    rw [hSubmodule, hSubmodule]
    exact hg
  have isSymmInProof_32 : 0 ≤ PowLeNamesEtaSideData.rangeInProof_2 P n N' := by unfold PowLeNamesEtaSideData.rangeInProof_2; positivity
  have hAddEqLeTrans : 4 * PowLeNamesEtaSideData.rangeInProof_2 P n N' + 2 * eventProbability (fun o => submoduleSize (w.cardInProof_6 Y N') o ∉ TwoFamGenSymData) ≤ w.rangeCard_2 S P n Y N' := by
    unfold PairMemDomUpperData.rangeCard_2
    push_cast at hIsProbabilityMeasureEqUnfold ⊢
    nlinarith [hIsProbabilityMeasureEqUnfold]
  have hτ' : 4 * PowLeNamesEtaSideData.rangeInProof_2 P n N' + 2 * eventProbability (fun o => submoduleSize (w.cardInProof_6 Y N') o ∉ TwoFamGenSymData) ≤ 1 := hAddEqLeTrans.trans hτ
  obtain ⟨M⟩ := GeneralPositionImpl.submoduleSizeLog (w.core P).W' toNNRealInProof_27 φ hφ hcard ℓ hMap_8 dec hdec hℓ hDecIdentity (T.idealInProof P n (false, u)) isSymmInProof_32 submoduleZMod_124 hτ'
  have hf1 : (fun o => ℓ (submoduleSize (w.cardInProof_6 Y N') o)) = T.subringInProof β N' (false, u) := by
    funext o
    rw [contDiffAtInProof_19, frInProof_2]
    beta_reduce
    rw [hSubmodule]
    rfl
  have hf2 : (fun o => hMap_8 (submoduleSize (w.cardInProof_6 Y N') o)) = T.subringInProof β N' (true, u + T.u P) := by
    funext o
    rw [hCardSize, hBlockTriangularEqBy]
    beta_reduce
    rw [hSubmodule]
    rfl
  rw [hf1, hf2] at M
  refine ⟨OneLeDivIffPiFinTwoEquivTheory.valuationIff_41 M ?_⟩
  have hM1 : 1 ≤ w.cardInProof_5 Y N' := by
    unfold PairMemDomUpperData.cardInProof_5
    rw [Nat.one_le_div_iff (by omega)]
    calc Y ≤ Y * N' := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ (Y * N') ^ Fintype.card w.D := Nat.le_self_pow (by omega) _
  unfold PairMemDomUpperData.rangeCardLog
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply DivLeDivRightIndexNonemptyTheory.unfoldSqrtLeSqrtLe (by have := valueNonneg_6 (fun o => submoduleSize (w.cardInProof_6 Y N') o ∉ TwoFamGenSymData); positivity) hAddEqLeTrans
  · have := Real.log_natCast_nonneg (Fintype.card ((m : w.cardInProof_6 Y N') → Fin (CoordinateAlphabet.size (m : MixedAlphabetIndex))))
    linarith
  · rw [hDec_4]
    linarith [DivLeDivRightIndexNonemptyTheory.logBound_35 hHahnSeriesIdentity hM1]

end PairMemDomUpperData.IdealPrimesAlgebraMapAbsNormEqData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
