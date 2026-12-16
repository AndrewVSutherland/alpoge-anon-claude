import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction
open Arithmetic.E (submoduleInProof_16)
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

namespace DepPrimesCondition

variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {ι : Type}

theorem depInProof_106 {σ : Type} {r : ℕ} (φ ψ : (σ → ℤ) → σ → ℤ) : updateTopUpdate (r := r) (ψ ∘ φ) = updateTopUpdate ψ ∘ updateTopUpdate φ := by
  funext v l
  by_cases h : l.2 = ∅ <;> simp [updateTopUpdate, h]

theorem depInProof_121 {σ : Type} {r : ℕ} : updateTopUpdate (r := r) (id : (σ → ℤ) → σ → ℤ) = id := by
  funext v ⟨α, I⟩
  by_cases h : I = ∅ <;> simp [updateTopUpdate, h]

section
variable (K : RealDepData A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)

def depInProof_54 (u : ℤ) (c : FamElimInrDepNilData dep → ℕ) (v : toLexInProof K dep → ℤ) : toLexInProof K dep → ℤ
  | .inl x => if top K τ (G.FamElimInrDepNilData.submatrixIdentity x.1) ≤ c x.1 + x.2 then depInProof_8 K dep τ u v (.inl x) else v (.inl x)
  | .inr x => v (.inr x)

variable {K dep τ}

theorem depEqId (u : ℤ) : depInProof_54 K dep τ u 0 = id := by
  funext v x
  cases x with
  | inl x => simp +contextual [depInProof_54, depInProof_8, not_lt.2]
  | inr x => rfl

theorem depIdentity_91 (u : ℤ) : depInProof_54 K dep τ u (fun β => top K τ (G.FamElimInrDepNilData.submatrixIdentity β)) = depInProof_8 K dep τ u := by
  funext v x
  cases x with
  | inl x => exact if_pos (Nat.le_add_right _ _)
  | inr x => rfl

variable [Fintype ι] (bGt : RangeInclusionDepDepData K dep τ)
include bGt

theorem depEqRange_2 (u : ℤ) (c : FamElimInrDepNilData dep → ℕ) (v : toLexInProof K dep → ℤ) (β : FamElimInrDepNilData dep) {i : ℕ}
    (hT : i ≤ top K τ (G.FamElimInrDepNilData.submatrixIdentity β)) : depInProof_54 K dep τ u c v (zModGtSub K dep τ β i) =
      if i ≤ c β then ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (zModGtSub K dep τ β k) else v (zModGtSub K dep τ β i) := by
  cases i with
  | zero => simp [depInProof_54, zModGtSub]
  | succ j =>
    obtain ⟨x, hx⟩ : ∃ x, zModGtSub K dep τ β (j + 1) = .inl x := ⟨_, rfl⟩
    obtain ⟨rfl, -, e⟩ := bGt.hDepEqInl_3 _ _ x hT hx
    simp only [hx, depInProof_54, depInProof_8, ← e, Nat.add_le_add_iff_right, Nat.add_sub_cancel,
      show (x.2 : ℕ) < j + 1 + x.2 by omega, ↓reduceIte]

theorem depEqUpdateTop [DecidableEq ι] (u : ℤ) (c : FamElimInrDepNilData dep → ℕ) (β : FamElimInrDepNilData dep)
    (hc : c β + 1 ≤ top K τ (G.FamElimInrDepNilData.submatrixIdentity β)) : depInProof_54 K dep τ u (c + Pi.single β 1) =
      updateTop (zModGtSub K dep τ β (c β + 1)) (zModGtSub K dep τ β (c β)) u ∘ depInProof_54 K dep τ u c := by
  funext v x
  simp only [Function.comp_apply, updateTop]
  by_cases hx : x = zModGtSub K dep τ β (c β + 1)
  · subst hx
    rw [Function.update_self, depEqRange_2 bGt u c v β hc, depEqRange_2 bGt u _ v β hc,
      depEqRange_2 bGt u c v β (by omega), if_pos (by simp), if_neg (by omega), if_pos le_rfl,
      Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ c β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show c β + 1 - k = (c β - k) + 1 by omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    cases x with
    | inr x => rfl
    | inl x =>
      refine if_congr ?_ rfl rfl
      by_cases hb : x.1 = β
      · subst hb
        have hNeInProof : top K τ (G.FamElimInrDepNilData.submatrixIdentity x.1) ≠ c x.1 + 1 + x.2 := fun he => hx (by
          rw [← bGt.hDepEqInl x (by omega), he, Nat.add_sub_cancel])
        simp only [Pi.add_apply, Pi.single_eq_same]
        omega
      · simp [hb]

end

theorem sumEqDep [Fintype ι] [DecidableEq ι] (depInProof_138 : PrimesLocCondition) {K : RealDepData A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (bGt : RangeInclusionDepDepData K dep τ) {q : Nat.Primes}
    (Z : toLexInProof K dep × K.C → submoduleInProof_16) (pt : A.X q) (u : ℤ)
    {p δ : ℝ} (hZImpl : ∀ α, Loc (Z α))
    (hstepImpl : ∀ (β : FamElimInrDepNilData dep) (i : ℕ), i + 1 ≤ top K τ (G.FamElimInrDepNilData.submatrixIdentity β) →
      SubgroupEquivSubmoduleCondition Z pt (updateTopUpdate (updateTop (zModGtSub K dep τ β (i + 1)) (zModGtSub K dep τ β i) u)) p δ) :
    ∀ (N : ℕ) (c : FamElimInrDepNilData dep → ℕ), (∀ β, c β ≤ top K τ (G.FamElimInrDepNilData.submatrixIdentity β)) → ∑ β, c β = N →
      SubgroupEquivSubmoduleCondition Z pt (updateTopUpdate (depInProof_54 K dep τ u c)) (N * p) (N * δ) := by
  obtain ⟨hidImpl, -, hcomp, -⟩ := depInProof_138 Z pt hZImpl
  intro N
  induction N with
  | zero =>
    intro c _ hsum
    have hc : c = 0 := funext fun β => (Finset.sum_eq_zero_iff.mp hsum) β (Finset.mem_univ β)
    subst hc
    simpa [depEqId, depInProof_121] using hidImpl
  | succ N ih =>
    intro c hle hsum
    obtain ⟨β, hβ⟩ : ∃ β, c β ≠ 0 := by
      by_contra hallImpl
      push Not at hallImpl
      simp [hallImpl] at hsum
    set c₀ := Function.update c β (c β - 1) with hc₀
    have hsplit : c = c₀ + Pi.single β 1 := by
      funext β'
      by_cases hb : β' = β
      · subst hb; simp [c₀]; omega
      · simp [c₀, hb]
    have hInfinitePlaceEqLog : ∑ β', c₀ β' = N := by
      have := hsum
      rw [hsplit] at this
      simpa [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single'] using this
    have hTopEqBy : ∀ β', c₀ β' ≤ top K τ (G.FamElimInrDepNilData.submatrixIdentity β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simp only [c₀, Function.update_self]; exact (Nat.sub_le _ _).trans (hle _)
      · simp only [c₀, Function.update_of_ne hb]; exact hle β'
    have hAddIdentity_53 : c₀ β + 1 = c β := by simp [c₀]; omega
    have htop : c₀ β + 1 ≤ top K τ (G.FamElimInrDepNilData.submatrixIdentity β) := hAddIdentity_53 ▸ hle β
    have algebraMapInProof_147 := hcomp _ _ _ _ _ _ (ih c₀ hTopEqBy hInfinitePlaceEqLog) (hstepImpl β (c₀ β) htop)
    rw [← depInProof_106, ← depEqUpdateTop bGt u c₀ β htop, ← hsplit] at algebraMapInProof_147
    convert algebraMapInProof_147 using 1 <;> push_cast <;> ring

end DepPrimesCondition

open DepPrimesCondition in
theorem depHshape : DepConditionCondition_10 := by
  intro hLtInProof_13 depInProof_138 A n ι _ _ K dep τ hPreIdentity hshapeImpl q Z pt u p δ hZImpl hp hδ hstepImpl
  have bGt := hLtInProof_13 K dep τ hPreIdentity hshapeImpl
  obtain ⟨-, hmono, -, -⟩ := depInProof_138 Z pt hZImpl
  have hN : ∑ β : FamElimInrDepNilData dep, top K τ (G.FamElimInrDepNilData.submatrixIdentity β) ≤ K.Q ^ 15 :=
    calc ∑ β : FamElimInrDepNilData dep, top K τ (G.FamElimInrDepNilData.submatrixIdentity β) ≤ ∑ _β : FamElimInrDepNilData dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (bGt.top_mem _).2.2.1
      _ = Fintype.card (DepMatrixCarrier K dep) := by simp [DepMatrixCarrier, Fintype.card_prod]
      _ ≤ K.Q ^ 15 := bGt.card.2.1
  have hN' : ((∑ β : FamElimInrDepNilData dep, top K τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    exact_mod_cast hN
  have algebraMapInProof_147 := sumEqDep depInProof_138 bGt Z pt u hZImpl (fun β i hi => hstepImpl β i hi) _
    (fun β => top K τ (G.FamElimInrDepNilData.submatrixIdentity β)) (fun _ => le_rfl) rfl
  rw [depIdentity_91] at algebraMapInProof_147
  exact hmono _ _ _ _ _ algebraMapInProof_147 (mul_le_mul_of_nonneg_right hN' hp)
    (mul_le_mul_of_nonneg_right hN' hδ)

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
