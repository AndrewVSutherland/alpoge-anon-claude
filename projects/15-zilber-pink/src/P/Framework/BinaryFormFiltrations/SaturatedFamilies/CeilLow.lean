module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction
namespace BinaryForms.LeISupIdemTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

def cellInProof (δ θ : ℝ) (R : ℕ) (a : ℝ) : ℝ := (⌊max (-R : ℝ) (min R (a / δ + θ))⌋ : ℤ)

variable {δ θ : ℝ} {R : ℕ}

theorem mulIff_35 (hδ : 0 < δ) {m : ℤ} {a : ℝ} : m ≤ cellInProof δ θ R a ↔ m ≤ -(R : ℤ) ∨ (m ≤ R ∧ (m - θ) * δ ≤ a) := by
  rw [cellInProof, Int.cast_le, Int.le_floor, le_max_iff, le_min_iff, ← sub_le_iff_le_add, le_div_iff₀ hδ]
  norm_cast

theorem monotoneInProof_24 (hδ : 0 < δ) : Monotone (cellInProof δ θ R) := fun a b h =>
  Int.cast_le.2 (Int.floor_mono (max_le_max le_rfl (min_le_min le_rfl (by gcongr))))

theorem rBound_21 (a : ℝ) : |cellInProof δ θ R a| ≤ R := by
  rw [cellInProof, abs_le]
  exact ⟨by exact_mod_cast Int.le_floor.2 (by push_cast; exact le_max_left _ _),
    (Int.floor_le _).trans (max_le (by simp) (min_le_left _ _))⟩

private theorem sqrtLeExp (a : ℝ) : (R : ℝ) ≤ R * (1 + |a|) :=
  le_mul_of_one_le_right R.cast_nonneg (by linarith [abs_nonneg a])

theorem monotoneRBound (hδ : 0 < δ) : L2Filtration.PrimesPminLogPminData (cellInProof δ θ R) :=
  ⟨monotoneInProof_24 hδ, R, fun a => (rBound_21 a).trans (sqrtLeExp a)⟩

theorem negLeNegMonotoneGt (hδ : 0 < δ) : L2Filtration.PrimesPminLogPminData fun a => -cellInProof δ θ R (-a) :=
  ⟨((monotoneInProof_24 hδ).comp_antitone monotone_id.neg).neg, R,
    fun a => by rw [abs_neg]; exact (rBound_21 _).trans (sqrtLeExp a)⟩

theorem monotoneRBoundEqZIdentity {δ : ℝ≥0} (hδ : (0 : ℝ) < δ) (n : M.F) :
    L2Filtration.comp (cellInProof δ θ R) (monotoneRBound hδ) n = roundedTruncation R ((δ⁻¹ • n).shift θ) := by
  refine L2Filtration.ext (funext fun a => ?_)
  have key b : a ≤ cellInProof δ θ R b ↔ _ := Int.ceil_le.symm.trans (Int.cast_le.symm.trans (mulIff_35 hδ))
  simp [L2Filtration.comp_step, roundedTruncation, L2Filtration.inlBoundEqStep, L2Filtration.stepIdentity, L2Filtration.natAbsEqStep,
    L2Filtration.stepBoundInProof (inv_ne_zero (NNReal.coe_pos.1 hδ).ne'), div_inv_eq_mul]
  norm_cast
  split_ifs with h₁ h₂
  · exact top_le_iff.1 (n.top.symm.le.trans (iSup_le fun b =>
      le_biSup n.step ((key b).2 (.inl h₁))))
  · exact le_antisymm (iSup₂_le fun b hb => n.anti (((key b).1 hb).resolve_left h₁).2)
      (le_biSup n.step ((key ((⌈a⌉ - θ) * δ)).2 (.inr ⟨h₂, le_rfl⟩)))
  · exact iSup₂_eq_bot.2 fun b hb => (h₂ (((key b).1 hb).resolve_left h₁).1).elim

theorem stepCut (hδ : 0 < δ) (n' : M.F) {m : ℤ} (low : -(R : ℤ) < m) (high : m ≤ R) :
    (L2Filtration.comp _ (negLeNegMonotoneGt (θ := θ) (R := R) hδ) n').step (1 - m) = ⨆ b > -((m - θ) * δ), n'.step b := by
  refine iSup_congr fun b => iSup_congr_Prop ?_ fun _ => rfl
  obtain ⟨k, hk⟩ : ∃ k : ℤ, cellInProof δ θ R (-b) = k := ⟨_, rfl⟩
  have h := mulIff_35 (θ := θ) (R := R) hδ (m := m) (a := -b)
  rw [or_iff_right (by omega), and_iff_right high] at h
  simp only [Set.mem_ofPred_eq, gt_iff_lt]
  rw [neg_lt, ← not_le, ← h, not_le, hk]
  norm_cast
  omega

end BinaryForms.LeISupIdemTheory
end ArithmeticProofFramework
