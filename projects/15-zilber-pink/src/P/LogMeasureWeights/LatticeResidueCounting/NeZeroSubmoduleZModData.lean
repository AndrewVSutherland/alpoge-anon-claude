module
public import P.GaloisPrimeEstimates.DigitExpansions.Submodule
public import P.LogMeasureWeights.LatticeResidueCounting.CardBound
public import P.LogMeasureWeights.LatticeResidueCounting.SubmoduleSizeLePow

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry

def submoduleInProof_96 (H N' : ℕ) (v : ℤ) : MixedSampleSpace → ℤ := fun o => submoduleInProof_92 H N' o + v * submoduleInProof_95 N' o

def zMod_20 (H N' : ℕ) : Finset MixedAlphabetIndex := {coordIndex H 0, coordIndex N' 1, coordIndex N' 2}

def zMod_70 (p n H N' : ℕ) : ℕ := H * N' / p ^ (n + 1)

structure NeZeroSubmoduleZModData_2 (p n H N' : ℕ) [NeZero p] (v : ℤ) (submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)) (τ : ℝ) where
  E₁ : MixedSampleSpace → ZMod (p ^ (n + 1))
  E₂ : MixedSampleSpace → ZMod (p ^ (n + 1))
  R : MixedSampleSpace → Fin (zMod_70 p n H N')
  R' : MixedSampleSpace → Fin (zMod_70 p n H N')
  valuationIdentity_2 : IsUniformLocal fun o => (E₁ o, E₂ o, R o, R' o)
  hZModIdentity_2 : ∀ o, (((E₁ o).val : ℕ) : ZMod (p ^ n)) = submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o
  hZModIdentity : ∀ o, (((E₂ o).val : ℕ) : ZMod (p ^ n)) = submoduleZMod_136 o
  dec : eventProbability (fun o => submoduleInProof_96 H N' v o ≠ ((E₁ o).val : ℤ) + (p : ℤ) ^ (n + 1) * ((R o : ℕ) : ℤ)) ≤ τ
  bIdentity : eventProbability (fun o => submoduleInProof_96 H N' (v + p) o ≠
    ((E₁ o + (p : ZMod (p ^ (n + 1))) * E₂ o).val : ℤ) + (p : ℤ) ^ (n + 1) * ((R' o : ℕ) : ℤ)) ≤ τ
  top : ∃ (f : ZMod (p ^ (n + 1)) × ZMod (p ^ n) × Fin (zMod_70 p n H N') × Fin (zMod_70 p n H N') →
      ((m : zMod_20 H N') → Fin (CoordinateAlphabet.size (m : MixedAlphabetIndex))))
    (g : ((m : zMod_20 H N') → Fin (CoordinateAlphabet.size (m : MixedAlphabetIndex))) →
      ZMod (p ^ (n + 1)) × ZMod (p ^ n) × Fin (zMod_70 p n H N') × Fin (zMod_70 p n H N')),
    eventProbability (fun o => submoduleSize (zMod_20 H N') o ≠ f (E₁ o, submoduleZMod_136 o, R o, R' o)) ≤ τ ∧
      eventProbability (fun o => (E₁ o, submoduleZMod_136 o, R o, R' o) ≠ g (submoduleSize (zMod_20 H N') o)) ≤ τ

theorem primeOut_6 {p n H N' H' : ℕ} [Fact p.Prime] (hH : 2 ≤ H) (hN : 2 ≤ N') (hHp : H ≤ p) {v : ℤ}
    (hvImpl : |v| ≤ H') (hv' : |v + p - H| ≤ 2 * H') (hQ : p ^ (n + 1) ≤ H * N') {submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)}
    {τ₀ : ℝ} (toNNRealInProof_27 : IsUniformLocal (pairVariables submoduleZMod_135 submoduleZMod_136)) (hi : Indep submoduleZMod_136 (pairVariables (submoduleInProof_92 H N') submoduleZMod_135))
    (h₁ : eventProbability (fun o => submoduleZMod_135 o ≠ submoduleInProof_2 (p ^ n) (submoduleInProof_92 H N') o) ≤ τ₀)
    (h₂ : eventProbability (fun o => submoduleZMod_136 o ≠ submoduleInProof_2 (p ^ n) (submoduleInProof_95 N') o) ≤ τ₀) :
    Nonempty (NeZeroSubmoduleZModData_2 p n H N' v submoduleZMod_135 submoduleZMod_136
      (4 * τ₀ + 4 * (p : ℝ) ^ (n + 1) / (H * N') + 16 * H' / H)) := by
  classical
  have hpp : p.Prime := Fact.out
  have : NeZero p := ⟨hpp.ne_zero⟩
  have hc : 0 < H * N' / p ^ (n + 1) := Nat.div_pos hQ (pow_pos hpp.pos _)
  have : NeZero (H * N' / p ^ (n + 1)) := ⟨hc.ne'⟩
  have hTU : IsUniformLocal (submoduleSize (ltOfLtOfEq_3 H N')) := submoduleSize_4 _
  have hPowEqMatrix := cardBound_45 hTU (zMod_110 p n H N' v) (injOnZMod hH) (cardBound_80 hH hN hHp)
  have locInProof_65 : Loc fun o => zMod_110 p n H N' v (submoduleSize (ltOfLtOfEq_3 H N') o) :=
    (ExportDependsOnTheory.locSubmoduleSize _).comp (zMod_110 p n H N' v)
  have hZModIdentity_23 : IsUniformLocal fun o => (submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o, submoduleZMod_136 o) :=
    ExportDependsOnTheory.submoduleIndep toNNRealInProof_27
      ⟨fun differentiableOnIdentity => (differentiableOnIdentity.1 + (v : ZMod (p ^ n)) * differentiableOnIdentity.2, differentiableOnIdentity.2), fun differentiableOnIdentity => (differentiableOnIdentity.1 - (v : ZMod (p ^ n)) * differentiableOnIdentity.2, differentiableOnIdentity.2),
        fun differentiableOnIdentity => by simp, fun differentiableOnIdentity => by simp⟩
  have h0 : eventProbability (fun o => (submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o, submoduleZMod_136 o) ≠
      (zMod_110 p n H N' v (submoduleSize (ltOfLtOfEq_3 H N') o)).1) ≤ τ₀ + τ₀ := by
    refine le_trans (AbsSubLeExpectEqSumDivCardTheory.addBound_5 ?_) (add_le_add h₁ h₂)
    intro o h1 h2 h3
    apply h3
    have hb1 := not_not.mp h1
    have hb2 := not_not.mp h2
    simp only [submoduleInProof_2] at hb1 hb2
    rw [submoduleSizeIdentity_5 hH hN] at hb1
    rw [submoduleSizeIdentity_3 (H := H) hN] at hb2
    refine Prod.ext ?_ hb2
    show submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o = ((ltOfLtOfEq v (submoduleSize (ltOfLtOfEq_3 H N') o) : ℤ) : ZMod (p ^ n))
    rw [hb1, hb2]
    unfold ltOfLtOfEq
    push_cast
    ring
  obtain ⟨Z, hZImpl, hZV⟩ := addBound_98 locInProof_65 hPowEqMatrix hZModIdentity_23 h0
  obtain ⟨e, he, hie⟩ := isRatLeSqrt (ZMod p) hZImpl.1
  have hMinGt_2 : IsUniformLocal (pairVariables (pairVariables (fun o => (submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o, submoduleZMod_136 o)) Z) e) :=
    indepIff.2 ⟨hZImpl, he, hie.symm⟩
  let F : ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × Fin (H * N' / p ^ (n + 1)) ×
      Fin (H * N' / p ^ (n + 1)))) × ZMod p →
      ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1)) × Fin (H * N' / p ^ (n + 1)) :=
    fun t => (zMod_45 p n t.1.1.1 t.1.2.1, zMod_45 p n t.1.1.2 t.2, t.1.2.2.1, t.1.2.2.2)
  have hF : Function.Bijective F := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨x, y⟩, d, R, R'⟩, d'⟩ ⟨⟨⟨x₂, y₂⟩, d₂, R₂, R₂'⟩, d₂'⟩ h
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
    · simp only [Fintype.card_prod, ZMod.card, Fintype.card_fin]
      ring
  have naturalInProof_47 := ExportDependsOnTheory.submoduleIndep hMinGt_2 (Equiv.ofBijective F hF)
  have hg := submoduleSizeLePow (n := n) hH hN hvImpl hv'
  have hRestrictIdealEqRestrict : eventProbability (fun o => Z o ≠ (zMod_110 p n H N' v (submoduleSize (ltOfLtOfEq_3 H N') o)).2) ≤
      eventProbability (fun o => ¬ ToNatCondition p n H N' v (submoduleSize (ltOfLtOfEq_3 H N') o)) + (τ₀ + τ₀) := hZV
  have key : ∀ A : MixedSampleSpace → Prop, (∀ o, (submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o, submoduleZMod_136 o) =
      (zMod_110 p n H N' v (submoduleSize (ltOfLtOfEq_3 H N') o)).1 → Z o = (zMod_110 p n H N' v (submoduleSize (ltOfLtOfEq_3 H N') o)).2 →
      ToNatCondition p n H N' v (submoduleSize (ltOfLtOfEq_3 H N') o) → ¬ A o) →
      eventProbability A ≤ 4 * τ₀ + 4 * (p : ℝ) ^ (n + 1) / (H * N') + 16 * H' / H := by
    intro A hA
    have s1 : eventProbability A ≤ eventProbability (fun o => (submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o, submoduleZMod_136 o) ≠
        (zMod_110 p n H N' v (submoduleSize (ltOfLtOfEq_3 H N') o)).1) +
        eventProbability (fun o => Z o ≠ (zMod_110 p n H N' v (submoduleSize (ltOfLtOfEq_3 H N') o)).2 ∨
          ¬ ToNatCondition p n H N' v (submoduleSize (ltOfLtOfEq_3 H N') o)) := by
      refine AbsSubLeExpectEqSumDivCardTheory.addBound_5 ?_
      intro o h1 h2 hPrimrecSuccEqZero_5
      refine hA o (not_not.mp h1) ?_ ?_ hPrimrecSuccEqZero_5
      · by_contra h
        exact h2 (Or.inl h)
      · by_contra h
        exact h2 (Or.inr h)
    have s2 : eventProbability (fun o => Z o ≠ (zMod_110 p n H N' v (submoduleSize (ltOfLtOfEq_3 H N') o)).2 ∨
        ¬ ToNatCondition p n H N' v (submoduleSize (ltOfLtOfEq_3 H N') o)) ≤
        eventProbability (fun o => Z o ≠ (zMod_110 p n H N' v (submoduleSize (ltOfLtOfEq_3 H N') o)).2) +
        eventProbability (fun o => ¬ ToNatCondition p n H N' v (submoduleSize (ltOfLtOfEq_3 H N') o)) := by
      refine AbsSubLeExpectEqSumDivCardTheory.addBound_5 ?_
      intro o h1 h2 h3
      exact h3.elim h1 h2
    have e1 : 6 * (H' : ℝ) / H = 6 * ((H' : ℝ) / H) := by ring
    have e2 : 16 * (H' : ℝ) / H = 16 * ((H' : ℝ) / H) := by ring
    have e3Impl : 2 * (p : ℝ) ^ (n + 1) / (H * N') = 2 * ((p : ℝ) ^ (n + 1) / (H * N')) := by ring
    have e4 : 4 * (p : ℝ) ^ (n + 1) / (H * N') = 4 * ((p : ℝ) ^ (n + 1) / (H * N')) := by ring
    have hnn : 0 ≤ (H' : ℝ) / H := by positivity
    rw [e1, e3Impl] at hg
    rw [e2, e4]
    linarith
  have hL : ∀ o w, submoduleInProof_96 H N' w o = ltOfLtOfEq w (submoduleSize (ltOfLtOfEq_3 H N') o) := by
    intro o w
    unfold submoduleInProof_96 ltOfLtOfEq
    rw [submoduleSizeIdentity_5 hH hN, submoduleSizeIdentity_3 hN]
  have hZModEqSubmoduleSize : ∀ o, (submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o, submoduleZMod_136 o) = (zMod_110 p n H N' v (submoduleSize (ltOfLtOfEq_3 H N') o)).1 →
      Z o = (zMod_110 p n H N' v (submoduleSize (ltOfLtOfEq_3 H N') o)).2 → ToNatCondition p n H N' v (submoduleSize (ltOfLtOfEq_3 H N') o) →
      (zMod_45 p n (submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o) (Z o).1, submoduleZMod_136 o, (Z o).2.1, (Z o).2.2) =
        zMod_113 p n H N' v (submoduleSize (ltOfLtOfEq_3 H N') o) := by
    intro o hA hB hG
    have hA1 : submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o = (zMod_110 p n H N' v (submoduleSize (ltOfLtOfEq_3 H N') o)).1.1 :=
      congrArg Prod.fst hA
    have hA2 : submoduleZMod_136 o = (zMod_110 p n H N' v (submoduleSize (ltOfLtOfEq_3 H N') o)).1.2 := congrArg Prod.snd hA
    rw [hA1, hB, zModIdentity_77 hG.1, hA2]
    rfl
  refine ⟨{
    E₁ := fun o => zMod_45 p n (submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o) (Z o).1
    E₂ := fun o => zMod_45 p n (submoduleZMod_136 o) (e o)
    R := fun o => (Z o).2.1
    R' := fun o => (Z o).2.2
    valuationIdentity_2 := naturalInProof_47
    hZModIdentity_2 := fun o => zModEqX_2 _ _
    hZModIdentity := fun o => zModEqX_2 _ _
    dec := ?_
    bIdentity := ?_
    top := ?_ }⟩
  · refine key _ ?_
    intro o hA hB hG hNeInProof
    apply hNeInProof
    have h := congrArg (fun t => t.1) (hZModEqSubmoduleSize o hA hB hG)
    have h' := congrArg (fun t => t.2.2.1) (hZModEqSubmoduleSize o hA hB hG)
    simp only at h h'
    rw [h, h', hL o v]
    have := zModEqL (c := H * N' / p ^ (n + 1)) (Q := p ^ (n + 1)) hG.1 hG.2.1
    push_cast at this
    exact this.symm
  · refine key _ ?_
    intro o hA hB hG hNeInProof
    apply hNeInProof
    have h := congrArg (fun t => t.1) (hZModEqSubmoduleSize o hA hB hG)
    have h' := congrArg (fun t => t.2.2.2) (hZModEqSubmoduleSize o hA hB hG)
    have hY : submoduleZMod_136 o = (ltOfLtOfEq_2 (submoduleSize (ltOfLtOfEq_3 H N') o) : ZMod (p ^ n)) := congrArg Prod.snd hA
    simp only at h h'
    have hsum : zMod_45 p n (submoduleZMod_135 o + (v : ZMod (p ^ n)) * submoduleZMod_136 o) (Z o).1 +
        (p : ZMod (p ^ (n + 1))) * zMod_45 p n (submoduleZMod_136 o) (e o) =
        (ltOfLtOfEq (v + p) (submoduleSize (ltOfLtOfEq_3 H N') o) : ZMod (p ^ (n + 1))) := by
      rw [h, zModIdentity_53 hY, addIdentity_213]
      unfold zMod_113
      push_cast
      ring
    rw [hsum, h', hL o (v + p)]
    have := zModEqL (c := H * N' / p ^ (n + 1)) (Q := p ^ (n + 1)) hG.2.2.1 hG.2.2.2
    push_cast at this
    exact this.symm
  · refine ⟨sizeCarrier_3 p n H N' v, zMod_113 p n H N' v, key _ ?_, key _ ?_⟩
    · intro o hA hB hG hNeInProof
      apply hNeInProof
      exact ((congrArg (sizeCarrier_3 p n H N' v) (hZModEqSubmoduleSize o hA hB hG)).trans (sizeCarrierEqX hH hG)).symm
    · intro o hA hB hG hNeInProof
      exact hNeInProof (hZModEqSubmoduleSize o hA hB hG)

end ZeroFreeHalfPlane
