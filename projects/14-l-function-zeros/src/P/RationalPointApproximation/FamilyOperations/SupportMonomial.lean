module
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CeilSubIntCastAntiTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

section filterPadicAlgCl

variable {L : Type*} [CompleteRankLattice L]

theorem stepIdentity_90 (x y : L2Filtration L) (hx : ∀ a, x.step a = x.step (⌈a⌉ : ℤ))
    (hy : ∀ a, y.step a = y.step (⌈a⌉ : ℤ)) (c : ℝ) :
    (⨆ a, x.step a ⊓ y.step (c - a)) = ⨆ a, x.step a ⊓ y.step ((⌈c⌉ : ℤ) - a) := by
  apply le_antisymm
  · refine iSup_le fun a => le_iSup_of_le ((⌈a⌉ : ℤ) : ℝ) ?_
    rw [hx a]
    refine inf_le_inf_left _ ?_
    have h1 : y.step (c - a) ≤ y.step (c - (⌈a⌉ : ℤ)) := y.anti (by linarith [Int.le_ceil a])
    have h2 : y.step (c - (⌈a⌉ : ℤ)) = y.step ((⌈c⌉ : ℤ) - (⌈a⌉ : ℤ)) := by
      rw [hy (c - (⌈a⌉ : ℤ)), Int.ceil_sub_intCast]
      push_cast
      rfl
    exact h1.trans h2.le
  · exact iSup_le fun a => le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [Int.le_ceil c])))

theorem stepEqConv (x y : L2Filtration L) (hx : ∀ a, x.step a = x.step (⌈a⌉ : ℤ))
    (hy : ∀ a, y.step a = y.step (⌈a⌉ : ℤ)) (c : ℝ) : (x ⊞₂ y).step c = (x ⊞₂ y).step (⌈c⌉ : ℤ) := by
  apply le_antisymm
  · rw [L2Filtration.stepEqIcc x y ((⌈c⌉ : ℤ) : ℝ)]
    refine le_iInf₂ fun c'' hcImpl => ?_
    rcases lt_or_ge c'' c with h | h
    · rw [L2Filtration.stepEqIcc]
      exact iInf₂_le c'' h
    · have hc1 : ((⌈c⌉ : ℤ) : ℝ) < c + 1 := Int.ceil_lt_add_one c
      have hcImpl : (c'' : ℝ) < (⌈c⌉ : ℤ) := hcImpl
      set c' : ℝ := (c + (((⌈c⌉ : ℤ) : ℝ) - 1)) / 2 with algebraMapInProof_190
      have hCInProof_5 : c' < c := by rw [algebraMapInProof_190]; linarith
      have e1 : ⌈c'⌉ = ⌈c⌉ := by
        rw [Int.ceil_eq_iff]
        constructor
        · rw [algebraMapInProof_190]; linarith
        · rw [algebraMapInProof_190]; linarith [Int.le_ceil c]
      have e2 : ⌈c''⌉ = ⌈c⌉ := by
        rw [Int.ceil_eq_iff]
        exact ⟨by linarith, hcImpl.le⟩
      have f1 := stepIdentity_90 x y hx hy c''
      have f2 := stepIdentity_90 x y hx hy c'
      rw [e2] at f1
      rw [e1] at f2
      rw [f1, ← f2, L2Filtration.stepEqIcc]
      exact iInf₂_le c' hCInProof_5
  · exact (x ⊞₂ y).anti (Int.le_ceil c)

end filterPadicAlgCl

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem K}

theorem supportMonomial_23 {x y : M.F} {R R' : ℕ} (hx : BinaryForms.IsIntegerStepWithin x R) (hy : BinaryForms.IsIntegerStepWithin y R') :
    BinaryForms.IsIntegerStepWithin (x ⊞₂ y) (R + R') := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  obtain ⟨hy1, hy2, hy3Impl⟩ := hy
  refine ⟨stepEqConv x y hx1 hy1, ?_, ?_⟩
  · apply le_antisymm le_top
    rw [L2Filtration.stepEqIcc]
    refine le_iInf₂ fun c' hc' => le_iSup_of_le (-(R : ℝ)) ?_
    have hcImpl : c' < -((R + R' : ℕ) : ℝ) := hc'
    push_cast at hcImpl
    rw [hx2]
    refine le_inf le_rfl ?_
    rw [← hy2]
    exact y.anti (by linarith)
  · apply le_antisymm _ bot_le
    rw [L2Filtration.stepEqIcc]
    have hlt : ((R + R' : ℕ) : ℝ) + 1 / 2 < ((R + R' : ℕ) : ℝ) + 1 := by linarith
    have hmem : ((R + R' : ℕ) : ℝ) + 1 / 2 ∈ Set.Iio (((R + R' : ℕ) : ℝ) + 1) := hlt
    refine (iInf₂_le _ hmem).trans ?_
    refine iSup_le fun a => ?_
    push_cast
    rcases le_or_gt a R with ha | ha
    · refine inf_le_right.trans ?_
      rw [hy1]
      have hlt2 : (R' : ℤ) < ⌈(R : ℝ) + R' + 1 / 2 - a⌉ := by
        rw [Int.lt_ceil]
        push_cast
        linarith
      rw [← hy3Impl]
      refine y.anti ?_
      have : ((R' : ℤ) + 1 : ℤ) ≤ ⌈(R : ℝ) + R' + 1 / 2 - a⌉ := hlt2
      exact_mod_cast this
    · refine inf_le_left.trans ?_
      rw [hx1]
      have hlt2 : (R : ℤ) < ⌈a⌉ := by
        rw [Int.lt_ceil]
        exact_mod_cast ha
      rw [← hx3]
      refine x.anti ?_
      have : ((R : ℤ) + 1 : ℤ) ≤ ⌈a⌉ := hlt2
      exact_mod_cast this

end ArtinLSeries.CeilSubIntCastAntiTheory
