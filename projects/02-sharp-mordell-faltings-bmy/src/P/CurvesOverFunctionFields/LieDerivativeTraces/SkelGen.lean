import P.CurvesOverFunctionFields.LieDerivativeTraces.Matrix
import P.CurvesOverFunctionFields.LieDerivativeTraces.SupportIdentity

namespace Arithmetic.FunctionFieldCurves.Height

open scoped Classical

namespace SingleEqSameCoeAddTheory

variable {L : Type} [Field L] (S : FintFieldAlgRedData L)

noncomputable def skelInProof (i : S.ι) : EqnLocallyOpensToBaseData L (S.K i) := (3 : ℤ) • (S.X i).K + (3 : ℤ) • S.wittVectorRangeBound i

theorem genNeValuationIdentity_2 (hC : CardInjectiveSupportMonomialPrimes) (hM : SkelGaussSumVertexParData) (i : S.ι) (P : PlaceImpl L (S.K i)) :
    S.gen ⟨i, P⟩ ^ (3 : ℤ) ≠ 0 ∧ P.valuationIdentity (S.gen ⟨i, P⟩ ^ (3 : ℤ)) = skelInProof S i P := by
  obtain ⟨h0, hordImpl⟩ := (hM.skel L S).2.2.1 ⟨i, P⟩
  refine ⟨zpow_ne_zero _ h0, ?_⟩
  rw [P.valuationIdentityIdentity hC.unfoldVAdd h0, hordImpl]
  simp [skelInProof]
  ring

theorem oneIdentity_360 (hM : SkelGaussSumVertexParData) (i : S.ι) : ∀ P ∈ (S.wittVectorRangeBound i).support, S.wittVectorRangeBound i P = 1 := by
  intro P hP
  rw [Finsupp.mem_support_iff, (hM.skel L S).2.1 i P] at hP
  rw [(hM.skel L S).2.1 i P]
  split_ifs at hP ⊢ <;> simp_all

theorem supportMembership (hM : SkelGaussSumVertexParData) {δ : S.endInProof} (hδ : δ ∈ S.rangeBound) : δ.2 ∈ (S.wittVectorRangeBound δ.1).support := by
  rw [Finsupp.mem_support_iff, (hM.skel L S).2.1 δ.1 δ.2]
  simp [hδ]

theorem fMembership_19 (y : ∀ i, S.K i) (hy : ∀ i, y i ∈ pImpl L (skelInProof S i))
    (hnd : ∀ δ ∈ S.rangeBound, δ.2.val (y δ.1 * S.gen δ ^ (3 : ℤ)) =
      (-1) ^ (3 : ℤ) * (S.topInProof δ).2.val (y (S.topInProof δ).1 * S.gen (S.topInProof δ) ^ (3 : ℤ))) : y ∈ S.mvPowerSeries_2 3 0 :=
  Submodule.subset_span ⟨fun i => by simpa [Frame.R, skelInProof] using hy i, hnd⟩

theorem supportIdentity_51 (hC : CardInjectiveSupportMonomialPrimes) (hM : SkelGaussSumVertexParData) (i : S.ι) (hi : 0 < S.d i) (B : EqnLocallyOpensToBaseData L (S.K i))
    (hB : ∀ P ∈ B.support, B P = 1) (hBd : B.asIdealEqP ≤ (S.wittVectorRangeBound i).asIdealEqP + 1) (c : PlaceImpl L (S.K i) → L) :
    ∃ f ∈ pImpl L (skelInProof S i), ∀ P ∈ B.support, P.oneLeFinrank 0 (f * S.gen ⟨i, P⟩ ^ (3 : ℤ)) ∧
      P.val (f * S.gen ⟨i, P⟩ ^ (3 : ℤ)) = c P :=
  supportIdentity_27 hC (skelInProof S i) B hB (by
    have hK := hC.ratFunc_7 L (S.K i) (S.X i)
    have hd : S.d i = ((S.X i).K).asIdealEqP + (S.wittVectorRangeBound i).asIdealEqP := EqnLocallyOpensToBaseData.mLeAdd _ _
    rw [skelInProof, EqnLocallyOpensToBaseData.aevalLeTotalDegree, EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.minpolyLeNatDegree, EqnLocallyOpensToBaseData.minpolyLeNatDegree]
    omega) (fun P => S.gen ⟨i, P⟩ ^ (3 : ℤ)) (fun P _ => genNeValuationIdentity_2 S hC hM i P) c

theorem placeDistinct (hC : CardInjectiveSupportMonomialPrimes) (hM : SkelGaussSumVertexParData) (hS : S.GenusRangeBoundCondition) (j : S.ι) (hj : S.d j = 0) :
    ∃ y ∈ S.mvPowerSeries_2 3 0, (∀ i (P : PlaceImpl L (S.K i)), P.oneLeFinrank 0 (y i * S.gen ⟨i, P⟩ ^ (3 : ℤ))) ∧
      (∀ δ ∈ S.rangeBound, δ.2.val (y δ.1 * S.gen δ ^ (3 : ℤ)) =
        (-1) ^ (3 : ℤ) * (S.topInProof δ).2.val (y (S.topInProof δ).1 * S.gen (S.topInProof δ) ^ (3 : ℤ))) ∧
      y j ≠ 0 ∧ ∀ P : PlaceImpl L (S.K j), P.valuationIdentity (y j * S.gen ⟨j, P⟩ ^ (3 : ℤ)) = 0 := by
  obtain ⟨hd, elimNode⟩ := hS
  obtain ⟨s, hs, hs0, hsP⟩ := cMemAsIdeal hC (skelInProof S j) ((hd j).2 hj) (by
    have h : S.d j = ((S.X j).K).asIdealEqP + (S.wittVectorRangeBound j).asIdealEqP := EqnLocallyOpensToBaseData.mLeAdd _ _
    rw [skelInProof, EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.minpolyLeNatDegree, EqnLocallyOpensToBaseData.minpolyLeNatDegree]
    omega)
  let z : ∀ i, S.K i := Pi.single j s
  have hvImpl : ∀ i, ∃ f : S.K i, 0 < S.d i → f ∈ pImpl L (skelInProof S i) ∧ ∀ P ∈ (S.wittVectorRangeBound i).support,
      P.oneLeFinrank 0 (f * S.gen ⟨i, P⟩ ^ (3 : ℤ)) ∧ P.val (f * S.gen ⟨i, P⟩ ^ (3 : ℤ)) =
        -(S.topInProof ⟨i, P⟩).2.val (z (S.topInProof ⟨i, P⟩).1 * S.gen (S.topInProof ⟨i, P⟩) ^ (3 : ℤ)) := fun i => by
    by_cases hi : 0 < S.d i
    · obtain ⟨f, hf, hfv⟩ := supportIdentity_51 S hC hM i hi (S.wittVectorRangeBound i) (oneIdentity_360 S hM i) (by omega) _
      exact ⟨f, fun _ => ⟨hf, hfv⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose f hf using hvImpl
  let y : ∀ i, S.K i := fun i => if 0 < S.d i then f i else z i
  have hSkelIdentity_5 : ∀ i, y i ∈ pImpl L (skelInProof S i) := fun i => by
    by_cases hi : 0 < S.d i
    · simp only [y, hi, ↓reduceIte]
      exact (hf i hi).1
    · simp only [y, hi, z, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        simpa using hs
      · rw [Pi.single_eq_of_ne hij]
        exact Submodule.zero_mem _
  have hyjImpl : y j = s := by simp [y, hj, z]
  have hnd : ∀ δ ∈ S.rangeBound, δ.2.val (y δ.1 * S.gen δ ^ (3 : ℤ)) =
      (-1) ^ (3 : ℤ) * (S.topInProof δ).2.val (y (S.topInProof δ).1 * S.gen (S.topInProof δ) ^ (3 : ℤ)) := by
    intro δ hδ
    by_cases hi : 0 < S.d δ.1
    · have ihInProof_2 : ¬ 0 < S.d (S.topInProof δ).1 := fun h => by have := (elimNode δ hδ).mpr h; omega
      have := ((hf δ.1 hi).2 δ.2 (supportMembership S hM hδ)).2
      simp only [y, hi, ihInProof_2, ↓reduceIte]
      rw [this]
      norm_num
    · have hDistStrictBound : S.d δ.1 = 0 := le_antisymm (not_lt.mp hi) (hd δ.1).1
      have ihInProof_2 : 0 < S.d (S.topInProof δ).1 := (elimNode δ hδ).mp hDistStrictBound
      have := ((hf _ ihInProof_2).2 _ (supportMembership S hM (S.topMemRangeBound.mpr hδ))).2
      simp only [y, hi, ihInProof_2, ↓reduceIte]
      rw [this, S.hTopIdentity]
      norm_num
  refine ⟨y, fMembership_19 S y hSkelIdentity_5 hnd, fun i P => algebraMapHa hC (hSkelIdentity_5 i) (genNeValuationIdentity_2 S hC hM i P).2, hnd,
    hyjImpl ▸ hs0, fun P => ?_⟩
  rw [hyjImpl, hC.unfoldVAdd L (S.K j) P _ _ hs0 (genNeValuationIdentity_2 S hC hM j P).1, hsP, (genNeValuationIdentity_2 S hC hM j P).2]
  ring

end SingleEqSameCoeAddTheory

open SingleEqSameCoeAddTheory in
theorem elimNodeGen : ArithmeticConditionMatrixCondition := by
  intro hC hM L _ S hS β
  obtain ⟨hd, elimNode⟩ := hS
  have h3 : S.gen β ^ 3 = S.gen β ^ (3 : ℤ) := (zpow_ofNat _ 3).symm
  rw [h3]
  by_cases hb0Impl : S.d β.1 = 0
  · obtain ⟨y, hy, -, -, hy0, hyo⟩ := placeDistinct S hC hM ⟨hd, elimNode⟩ β.1 hb0Impl
    exact ⟨y, hy, hy0, hyo β.2⟩
  by_cases hn : β ∈ S.rangeBound
  · have hj : S.d (S.topInProof β).1 = 0 := by
      have h2 := elimNode β hn
      have := (hd (S.topInProof β).1).1
      by_contra h
      exact hb0Impl (h2.mpr (lt_of_le_of_ne this (Ne.symm h)))
    obtain ⟨y, hy, hreg, hnd, hy0, hyo⟩ := placeDistinct S hC hM ⟨hd, elimNode⟩ _ hj
    have hNeInProof : (S.topInProof β).2.val (y (S.topInProof β).1 * S.gen (S.topInProof β) ^ (3 : ℤ)) ≠ 0 := by
      have hp := hyo (S.topInProof β).2
      have h0 : y (S.topInProof β).1 * S.gen (S.topInProof β) ^ (3 : ℤ) ≠ 0 :=
        mul_ne_zero hy0 (genNeValuationIdentity_2 S hC hM _ (S.topInProof β).2).1
      exact ((S.topInProof β).2.valuationIdentityIff_2 hC h0 (Or.inr hp.ge)).mpr hp
    have hvalImpl : β.2.val (y β.1 * S.gen β ^ (3 : ℤ)) ≠ 0 := by
      rw [hnd β hn]
      simpa using hNeInProof
    have h0 : y β.1 * S.gen β ^ (3 : ℤ) ≠ 0 := fun h => hvalImpl (by rw [h]; exact valueEqZero_2 hC _)
    exact ⟨y, hy, left_ne_zero_of_mul h0, (β.2.valuationIdentityIff_2 hC h0 (hreg β.1 β.2)).mp hvalImpl⟩
  have hi : 0 < S.d β.1 := lt_of_le_of_ne (hd β.1).1 (Ne.symm hb0Impl)
  have filterInProof_54 : S.wittVectorRangeBound β.1 β.2 = 0 := by
    rw [(hM.skel L S).2.1 β.1 β.2]
    simp [hn]
  set B : EqnLocallyOpensToBaseData L (S.K β.1) := S.wittVectorRangeBound β.1 + Finsupp.single β.2 1 with hBdefImpl
  have hB : ∀ P ∈ B.support, B P = 1 := by
    intro P hP
    by_cases hMaxIdentity_5 : P = β.2
    · subst hMaxIdentity_5
      simp [hBdefImpl, filterInProof_54]
    · rw [Finsupp.mem_support_iff] at hP
      simp only [hBdefImpl, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Ne.symm hMaxIdentity_5, ↓reduceIte,
        add_zero] at hP ⊢
      exact oneIdentity_360 S hM β.1 P (Finsupp.mem_support_iff.mpr hP)
  obtain ⟨f, hf, hfv⟩ := supportIdentity_51 S hC hM β.1 hi _ hB
    (by rw [hBdefImpl, EqnLocallyOpensToBaseData.mLeAdd, finsuppEqMul]) (fun P => if P = β.2 then 1 else 0)
  have hsupp : ∀ P, S.wittVectorRangeBound β.1 P ≠ 0 → P ∈ B.support := by
    intro P hP
    by_cases hMaxIdentity_5 : P = β.2
    · subst hMaxIdentity_5; simp [hBdefImpl, filterInProof_54]
    · rw [Finsupp.mem_support_iff]
      simpa [hBdefImpl, Finsupp.single_apply, Ne.symm hMaxIdentity_5] using hP
  let y : ∀ i, S.K i := Pi.single β.1 f
  have hzeroImpl : ∀ δ ∈ S.rangeBound, δ.2.val (y δ.1 * S.gen δ ^ (3 : ℤ)) = 0 := by
    rintro ⟨j, P⟩ hδ
    obtain rfl | hj := eq_or_ne j β.1
    · have hP : P ≠ β.2 := fun h => hn (by subst h; exact hδ)
      have hc := (hfv P (hsupp P (by rw [oneIdentity_360 S hM _ P (supportMembership S hM hδ)]; norm_num))).2
      simp only [y, Pi.single_eq_same]
      simp only [hc, hP, ↓reduceIte]
    · simp only [y, Pi.single_eq_of_ne hj, zero_mul]
      exact valueEqZero_2 hC _
  have hSkelIdentity_5 : ∀ i, y i ∈ pImpl L (skelInProof S i) := fun i => by
    obtain rfl | hij := eq_or_ne i β.1
    · simpa [y] using hf
    · simp only [y, Pi.single_eq_of_ne hij]
      exact Submodule.zero_mem _
  have hy := fMembership_19 S y hSkelIdentity_5 fun δ hδ => by
    rw [hzeroImpl δ hδ, hzeroImpl _ (S.topMemRangeBound.mpr hδ), mul_zero]
  have hSStrictBound : β.2 ∈ B.support := by simp [hBdefImpl, filterInProof_54]
  obtain ⟨hreg, hvalImpl⟩ := hfv β.2 hSStrictBound
  simp only [↓reduceIte] at hvalImpl
  have h0 : f * S.gen β ^ (3 : ℤ) ≠ 0 := fun h => by rw [h, valueEqZero_2 hC] at hvalImpl; exact zero_ne_one hvalImpl
  refine ⟨y, hy, ?_, ?_⟩
  · simpa [y] using left_ne_zero_of_mul h0
  · simp only [y, Pi.single_eq_same]
    exact (β.2.valuationIdentityIff_2 hC h0 hreg).mp (by rw [hvalImpl]; exact one_ne_zero)

end Arithmetic.FunctionFieldCurves.Height
