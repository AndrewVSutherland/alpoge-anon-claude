module
public import P.LogMeasureWeights.InterlacedWeightRecursion.SpanRangeLam
public import P.LogMeasureWeights.LatticeResidueCounting.CardBound
public import P.ResidueConePoints.PrimewiseSpans.DistLeLog
public import P.LogMeasureWeights.LatticeResidueCounting.DistLeMul
public import P.GaloisPrimeEstimates.DigitExpansions.ValLt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.GeneralPositionImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.Cone ZeroFreeHalfPlane.ToNNRealZeroKPosTheory ZeroFreeHalfPlane.AeOfAllMinLtIffTheory

variable {p : ℕ} [Fact p.Prime]

theorem submoduleSizeLog (W : ResidueGaussianGeometry p) {n : ℕ} {I₀ : Finset MixedAlphabetIndex} {submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)}
    (toNNRealInProof_27 : IsUniformLocal (pairVariables submoduleZMod_135 submoduleZMod_136)) {ρ' : Type} [Fintype ρ'] [Nonempty ρ'] [DecidableEq ρ']
    (φ : ((m : I₀) → Fin (CoordinateAlphabet.size (m : MixedAlphabetIndex))) → ZMod (p ^ (n + 1)) × ZMod (p ^ n) × ρ' × ρ')
    {TwoFamGenSymData : Set ((m : I₀) → Fin (CoordinateAlphabet.size (m : MixedAlphabetIndex)))} (hφ : Set.InjOn φ TwoFamGenSymData)
    (hc : Fintype.card (ZMod (p ^ (n + 1)) × ZMod (p ^ n) × ρ' × ρ') ≤
      Fintype.card ((m : I₀) → Fin (CoordinateAlphabet.size (m : MixedAlphabetIndex))))
    (ℓ hMap_8 : ((m : I₀) → Fin (CoordinateAlphabet.size (m : MixedAlphabetIndex))) → ℤ) (dec : ZMod (p ^ (n + 1)) × ρ' → ℤ)
    (hdec : Function.Injective dec) (hℓ : ∀ x ∈ TwoFamGenSymData, ℓ x = dec ((φ x).1, (φ x).2.2.1))
    (hDecIdentity : ∀ x ∈ TwoFamGenSymData, hMap_8 x = dec ((φ x).1 + (p : ZMod (p ^ (n + 1))) * (((φ x).2.1.val : ℕ) : ZMod (p ^ (n + 1))),
      (φ x).2.2.2))
    (v : ℤ) {τ₀ : ℝ} (isSymmInProof_32 : 0 ≤ τ₀)
    (submoduleZMod_124 : eventProbability (fun o => (submoduleZMod_135 o, submoduleZMod_136 o) ≠ ((((φ (submoduleSize I₀ o)).1.val : ℕ) : ZMod (p ^ n)) -
      (v : ZMod (p ^ n)) * (φ (submoduleSize I₀ o)).2.1, (φ (submoduleSize I₀ o)).2.1)) ≤ 2 * τ₀)
    (hτ : 4 * τ₀ + 2 * eventProbability (fun o => submoduleSize I₀ o ∉ TwoFamGenSymData) ≤ 1) :
    Nonempty (SubmoduleZModFinLamData W n v submoduleZMod_135 submoduleZMod_136 I₀ (fun o => ℓ (submoduleSize I₀ o)) (fun o => hMap_8 (submoduleSize I₀ o))
      (2 * toFunToLex (4 * τ₀ + 2 * eventProbability (fun o => submoduleSize I₀ o ∉ TwoFamGenSymData))
        (Real.log (Fintype.card ((m : I₀) → Fin (CoordinateAlphabet.size (m : MixedAlphabetIndex)))) + 2))) := by
  classical
  have hpp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hpp.ne_zero⟩
  haveI : Nonempty ((m : I₀) → Fin (CoordinateAlphabet.size (m : MixedAlphabetIndex))) := by
    refine Fintype.card_pos_iff.mp (lt_of_lt_of_le Fintype.card_pos hc)
  let G : (ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ') → ZMod (p ^ (n + 1)) × ZMod (p ^ n) × ρ' × ρ' :=
    fun t => (zMod_45 p n t.1.1 t.2.1, t.1.2, t.2.2.1, t.2.2.2)
  have hG : Function.Bijective G := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, y⟩, d, r, r'⟩ ⟨⟨x₂, y₂⟩, d₂, r₂, r₂'⟩ h
      simp only [G, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have k := injectiveGtZMod_4 (p := p) (n := n)
        (show (fun constantCoeffDivisibility : ZMod (p ^ n) × ZMod p => zMod_45 p n constantCoeffDivisibility.1 constantCoeffDivisibility.2) (x, d) =
          (fun constantCoeffDivisibility : ZMod (p ^ n) × ZMod p => zMod_45 p n constantCoeffDivisibility.1 constantCoeffDivisibility.2) (x₂, d₂) from h1)
      simp only [Prod.mk.injEq] at k
      obtain ⟨rfl, rfl⟩ := k
      subst h2 h3 h4
      rfl
    · simp only [Fintype.card_prod, ZMod.card]
      ring
  let hDLeG := Equiv.ofBijective G hG
  obtain ⟨V, hVdef⟩ : ∃ V : MixedSampleSpace → (ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ'),
      V = fun o => hDLeG.symm (φ (submoduleSize I₀ o)) := ⟨_, rfl⟩
  have hGNotMemIdeal : ∀ o, G (V o) = φ (submoduleSize I₀ o) := by
    intro o
    rw [hVdef]
    exact Equiv.ofBijective_apply_symm_apply G hG _
  have hc' : Fintype.card ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ')) ≤
      Fintype.card ((m : I₀) → Fin (CoordinateAlphabet.size (m : MixedAlphabetIndex))) := by
    rw [Fintype.card_congr hDLeG]
    exact hc
  have hPowEqMatrix : ∀ A : Finset ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ')),
      eventProbability (fun o => V o ∈ A) ≤ A.card / Fintype.card ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ')) +
        eventProbability (fun o => submoduleSize I₀ o ∉ TwoFamGenSymData) := by
    intro A
    rw [hVdef]
    exact cardBound_45 (submoduleSize_4 I₀) (fun x => hDLeG.symm (φ x)) (hDLeG.symm.injective.comp_injOn hφ) hc' A
  have locInProof_65 : Loc V := by
    rw [hVdef]
    exact (ExportDependsOnTheory.locSubmoduleSize I₀).comp fun x => hDLeG.symm (φ x)
  have hZModIdentity_23 : IsUniformLocal fun o => (submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o, submoduleZMod_136 o) :=
    ExportDependsOnTheory.submoduleIndep toNNRealInProof_27
      ⟨fun differentiableOnIdentity => (differentiableOnIdentity.1 + (v : ZMod (p ^ n)) * differentiableOnIdentity.2, differentiableOnIdentity.2), fun differentiableOnIdentity => (differentiableOnIdentity.1 - (v : ZMod (p ^ n)) * differentiableOnIdentity.2, differentiableOnIdentity.2),
        fun differentiableOnIdentity => by simp, fun differentiableOnIdentity => by simp⟩
  have h0 : eventProbability (fun o => (submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o, submoduleZMod_136 o) ≠ (V o).1) ≤ 2 * τ₀ := by
    refine le_trans (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe ?_) submoduleZMod_124
    intro o hNeInProof heq
    apply hNeInProof
    rw [Prod.mk.injEq] at heq
    obtain ⟨ha, hb⟩ := heq
    have g1 : (φ (submoduleSize I₀ o)).1 = zMod_45 p n (V o).1.1 (V o).2.1 := (congrArg Prod.fst (hGNotMemIdeal o)).symm
    have g2 : (φ (submoduleSize I₀ o)).2.1 = (V o).1.2 := (congrArg (fun t => t.2.1) (hGNotMemIdeal o)).symm
    refine Prod.ext ?_ ?_
    · show submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o = (V o).1.1
      rw [ha, hb, g1, zModEqX_2]
      ring
    · show submoduleZMod_136 o = (V o).1.2
      rw [hb, g2]
  obtain ⟨Z, hZImpl, hZV⟩ := addBound_98 locInProof_65 hPowEqMatrix hZModIdentity_23 h0
  obtain ⟨e, he, hie⟩ := isRatLeSqrt (ZMod p) hZImpl.1
  have hMinGt_2 : IsUniformLocal (pairVariables (pairVariables (fun o => (submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o, submoduleZMod_136 o)) Z) e) :=
    indepIff.2 ⟨hZImpl, he, hie.symm⟩
  let F : ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ')) × ZMod p →
      ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × ρ' × ρ' :=
    fun t => (zMod_45 p n t.1.1.1 t.1.2.1, zMod_45 p n t.1.1.2 t.2, t.1.2.2.1, t.1.2.2.2)
  have hF : Function.Bijective F := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨x, y⟩, d, r, r'⟩, d'⟩ ⟨⟨⟨x₂, y₂⟩, d₂, r₂, r₂'⟩, d₂'⟩ h
      simp only [F, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have k1Impl := injectiveGtZMod_4 (p := p) (n := n)
        (show (fun constantCoeffDivisibility : ZMod (p ^ n) × ZMod p => zMod_45 p n constantCoeffDivisibility.1 constantCoeffDivisibility.2) (x, d) =
          (fun constantCoeffDivisibility : ZMod (p ^ n) × ZMod p => zMod_45 p n constantCoeffDivisibility.1 constantCoeffDivisibility.2) (x₂, d₂) from h1)
      have k2Impl := injectiveGtZMod_4 (p := p) (n := n)
        (show (fun constantCoeffDivisibility : ZMod (p ^ n) × ZMod p => zMod_45 p n constantCoeffDivisibility.1 constantCoeffDivisibility.2) (y, d') =
          (fun constantCoeffDivisibility : ZMod (p ^ n) × ZMod p => zMod_45 p n constantCoeffDivisibility.1 constantCoeffDivisibility.2) (y₂, d₂') from h2)
      simp only [Prod.mk.injEq] at k1Impl k2Impl
      obtain ⟨rfl, rfl⟩ := k1Impl
      obtain ⟨rfl, rfl⟩ := k2Impl
      subst h3 h4
      rfl
    · simp only [Fintype.card_prod, ZMod.card]
      ring
  have naturalInProof_47 := ExportDependsOnTheory.submoduleIndep hMinGt_2 (Equiv.ofBijective F hF)
  have key : ∀ A : MixedSampleSpace → Prop, (∀ o, (submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o, submoduleZMod_136 o) = (V o).1 → Z o = (V o).2 →
      submoduleSize I₀ o ∈ TwoFamGenSymData → ¬ A o) → eventProbability A ≤ 4 * τ₀ + 2 * eventProbability (fun o => submoduleSize I₀ o ∉ TwoFamGenSymData) := by
    intro A hA
    have s1 : eventProbability A ≤ eventProbability (fun o => (submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o, submoduleZMod_136 o) ≠ (V o).1) +
        eventProbability (fun o => Z o ≠ (V o).2 ∨ submoduleSize I₀ o ∉ TwoFamGenSymData) := by
      refine AbsSubLeExpectEqSumDivCardTheory.addBound_5 ?_
      intro o h1 h2 hPrimrecSuccEqZero_5
      push_neg at h1 h2
      exact hA o h1 h2.1 h2.2 hPrimrecSuccEqZero_5
    have s2 : eventProbability (fun o => Z o ≠ (V o).2 ∨ submoduleSize I₀ o ∉ TwoFamGenSymData) ≤
        eventProbability (fun o => Z o ≠ (V o).2) + eventProbability (fun o => submoduleSize I₀ o ∉ TwoFamGenSymData) := by
      refine AbsSubLeExpectEqSumDivCardTheory.addBound_5 ?_
      intro o h1 h2 h3
      exact h3.elim h1 h2
    linarith
  have hZModEqSubmoduleSize : ∀ o, (submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o, submoduleZMod_136 o) = (V o).1 → Z o = (V o).2 →
      (zMod_45 p n (submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o) (Z o).1, submoduleZMod_136 o, (Z o).2.1, (Z o).2.2) =
        φ (submoduleSize I₀ o) := by
    intro o hA hB
    have hA1 : submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o = (V o).1.1 := congrArg Prod.fst hA
    have hA2 : submoduleZMod_136 o = (V o).1.2 := congrArg Prod.snd hA
    rw [hA1, hA2, hB]
    exact hGNotMemIdeal o
  have hτ' : 0 ≤ 4 * τ₀ + 2 * eventProbability (fun o => submoduleSize I₀ o ∉ TwoFamGenSymData) := by
    have := AbsSubLeExpectEqSumDivCardTheory.valueNonneg_6 (fun o => submoduleSize I₀ o ∉ TwoFamGenSymData)
    linarith
  have differentiableOnEqExp : ∀ k : ℕ, k ≤ Fintype.card ((m : I₀) → Fin (CoordinateAlphabet.size (m : MixedAlphabetIndex))) →
      Real.log k ≤ Real.log (Fintype.card ((m : I₀) → Fin (CoordinateAlphabet.size (m : MixedAlphabetIndex)))) + 2 := by
    intro k hk
    have h0Impl : 0 ≤ Real.log (Fintype.card ((m : I₀) → Fin (CoordinateAlphabet.size (m : MixedAlphabetIndex)))) :=
      Real.log_natCast_nonneg _
    rcases Nat.eq_zero_or_pos k with rfl | hk0Impl
    · simp only [Nat.cast_zero, Real.log_zero]
      linarith
    · have := Real.log_le_log (by exact_mod_cast hk0Impl) (Nat.cast_le.mpr hk)
      linarith
  have r₀ : ρ' := Classical.arbitrary ρ'
  have hcard2 : Fintype.card (ZMod (p ^ (n + 1)) × ρ') ≤
      Fintype.card ((m : I₀) → Fin (CoordinateAlphabet.size (m : MixedAlphabetIndex))) := by
    refine le_trans (Fintype.card_le_of_injective (fun a : ZMod (p ^ (n + 1)) × ρ' => (a.1, (0 : ZMod (p ^ n)),
      a.2, r₀)) ?_) hc
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.2.1
  have hMulEqInvMulCancel : ∀ f : ((m : I₀) → Fin (CoordinateAlphabet.size (m : MixedAlphabetIndex))) → ℤ,
      Real.log (Finset.univ.image f).card ≤
        Real.log (Fintype.card ((m : I₀) → Fin (CoordinateAlphabet.size (m : MixedAlphabetIndex)))) + 2 :=
    fun f => differentiableOnEqExp _ (Finset.card_image_le.trans (by rw [Finset.card_univ]))
  refine ⟨{
    ρ := ρ'
    E₁ := fun o => zMod_45 p n (submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o) (Z o).1
    E₂ := fun o => zMod_45 p n (submoduleZMod_136 o) (e o)
    R := fun o => (Z o).2.1
    R' := fun o => (Z o).2.2
    valuationIdentity_2 := naturalInProof_47
    hZModIdentity_2 := fun o => zModEqX_2 _ _
    hZModIdentity := fun o => zModEqX_2 _ _
    submoduleSize_13 := fun o o' h => congrArg ℓ h
    submoduleSize_11 := fun o o' h => congrArg hMap_8 h
    isOpenMemTarget := ?_
    valuationIff_2 := ?_
    hDistBound_5 := ?_ }⟩
  · refine distLeMul_11 W (show Loc fun o => ℓ (submoduleSize I₀ o) from (ExportDependsOnTheory.locSubmoduleSize I₀).comp ℓ)
      (show Loc (pairVariables (fun o => zMod_45 p n (submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o) (Z o).1) fun o => (Z o).2.1) from AbsSubLeExpectEqSumDivCardTheory.locGt hMinGt_2.1 (AbsSubLeExpectEqSumDivCardTheory.locGtC ()) fun t _ => (zMod_45 p n t.1.1.1 t.1.2.1, t.1.2.2.1))
      dec (Function.invFun dec) (Finset.univ.image ℓ) Finset.univ
      (fun o => Finset.mem_image_of_mem ℓ (Finset.mem_univ _)) (fun _ => Finset.mem_univ _) hτ'
      (key _ ?_) (key _ ?_) (hMulEqInvMulCancel ℓ) (differentiableOnEqExp _ (by rw [Finset.card_univ]; exact hcard2))
    · intro o hA hB hG hNeInProof
      apply hNeInProof
      rw [hℓ _ hG, ← hZModEqSubmoduleSize o hA hB]
    · intro o hA hB hG hNeInProof
      apply hNeInProof
      have h1 : ℓ (submoduleSize I₀ o) = dec (zMod_45 p n (submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o) (Z o).1, (Z o).2.1) := by
        rw [hℓ _ hG, ← hZModEqSubmoduleSize o hA hB]
      show _ = Function.invFun dec (ℓ (submoduleSize I₀ o))
      rw [h1, Function.leftInverse_invFun hdec]
  · refine distLeMul_11 W (show Loc fun o => hMap_8 (submoduleSize I₀ o) from (ExportDependsOnTheory.locSubmoduleSize I₀).comp hMap_8)
      (show Loc (pairVariables (fun o => zMod_45 p n (submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o) (Z o).1 +
        (p : ZMod (p ^ (n + 1))) * zMod_45 p n (submoduleZMod_136 o) (e o)) fun o => (Z o).2.2) from AbsSubLeExpectEqSumDivCardTheory.locGt hMinGt_2.1 (AbsSubLeExpectEqSumDivCardTheory.locGtC ()) fun t _ => (zMod_45 p n t.1.1.1 t.1.2.1 +
        (p : ZMod (p ^ (n + 1))) * zMod_45 p n t.1.1.2 t.2, t.1.2.2.2))
      dec (Function.invFun dec) (Finset.univ.image hMap_8) Finset.univ
      (fun o => Finset.mem_image_of_mem hMap_8 (Finset.mem_univ _)) (fun _ => Finset.mem_univ _) hτ'
      (key _ ?_) (key _ ?_) (hMulEqInvMulCancel hMap_8) (differentiableOnEqExp _ (by rw [Finset.card_univ]; exact hcard2))
    all_goals
      intro o hA hB hG
      have hm : (p : ZMod (p ^ (n + 1))) * zMod_45 p n (submoduleZMod_136 o) (e o) =
          (p : ZMod (p ^ (n + 1))) * (((submoduleZMod_136 o).val : ℕ) : ZMod (p ^ (n + 1))) := by
        rw [zModIdentity_53 (Y := ((submoduleZMod_136 o).val : ℤ)) (by simp)]
        push_cast
        ring
      have h1 : hMap_8 (submoduleSize I₀ o) = dec (zMod_45 p n (submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o) (Z o).1 +
          (p : ZMod (p ^ (n + 1))) * zMod_45 p n (submoduleZMod_136 o) (e o), (Z o).2.2) := by
        rw [hDecIdentity _ hG, ← hZModEqSubmoduleSize o hA hB, hm]
      intro hNeInProof
      apply hNeInProof
    · exact h1
    · show _ = Function.invFun dec (hMap_8 (submoduleSize I₀ o))
      rw [h1, Function.leftInverse_invFun hdec]
  · refine distLeMul_11 W (ExportDependsOnTheory.locSubmoduleSize I₀)
      (show Loc fun o => (zMod_45 p n (submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o) (Z o).1, submoduleZMod_136 o, (Z o).2.1, (Z o).2.2) from
        AbsSubLeExpectEqSumDivCardTheory.locGt hMinGt_2.1 toNNRealInProof_27.1 fun t e' => (zMod_45 p n t.1.1.1 t.1.2.1, e'.2, t.1.2.2.1, t.1.2.2.2))
      (Function.invFunOn φ TwoFamGenSymData) φ Finset.univ Finset.univ
      (fun _ => Finset.mem_univ _) (fun _ => Finset.mem_univ _) hτ'
      (key _ ?_) (key _ ?_) (differentiableOnEqExp _ (by rw [Finset.card_univ])) (differentiableOnEqExp _ (by rw [Finset.card_univ]; exact hc))
    · intro o hA hB hG hNeInProof
      apply hNeInProof
      have hx := hZModEqSubmoduleSize o hA hB
      show _ = Function.invFunOn φ TwoFamGenSymData
        (zMod_45 p n (submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o) (Z o).1, submoduleZMod_136 o, (Z o).2.1, (Z o).2.2)
      rw [hx]
      exact (hφ.leftInvOn_invFunOn hG).symm
    · intro o hA hB hG hNeInProof
      exact hNeInProof (hZModEqSubmoduleSize o hA hB)

end ZeroFreeHalfPlane.Field.QuantitativeImpl.GeneralPositionImpl
