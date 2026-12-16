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

theorem depInProof_92 {σ τ ρ C : Type} (φ : (σ → ℤ) → τ → ℤ)
    (ψ : (τ → ℤ) → ρ → ℤ) :
    powNeZero (C := C) (ψ ∘ φ) = powNeZero ψ ∘ powNeZero φ := rfl

theorem depInProof_90 {σ C : Type} : powNeZero (C := C) (id : (σ → ℤ) → σ → ℤ) = id := rfl

section
variable (K : RealDepData A n) (dep : ι → ℕ)

def depInProof_54 (u : ℤ) (c : FamElimInrDepNilData dep → ℕ) (v : toLexInProof K dep → ℤ) : toLexInProof K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ c x.1 then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (zModGtSub K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)

variable {K dep}

theorem depEqId (u : ℤ) : depInProof_54 K dep u 0 = id := by
  funext v x
  cases x with
  | inl x => simp [depInProof_54]
  | inr x => rfl

theorem depIdentity_54 (τ : ι → ℝ≥0) (u : ℤ) :
    depInProof_54 K dep u (fun β => rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β)) = depInProof_8 K dep τ u := by
  funext v x
  cases x <;> rfl

theorem depEqInl_3 (β : FamElimInrDepNilData dep) {i : ℕ} (h : i < K.Q ^ 13 + 1) :
    zModGtSub K dep β (i + 1) = .inl (β, ⟨i, h⟩) := by
  change Sum.inl (β, Fin.ofNat _ i) = _
  congr
  exact Fin.ext (by simp [Nat.mod_eq_of_lt h])

theorem depEqRange_2 (u : ℤ) (c : FamElimInrDepNilData dep → ℕ) (v : toLexInProof K dep → ℤ)
    (β : FamElimInrDepNilData dep) {i : ℕ} (hi : i ≤ c β) (hQ : i ≤ K.Q ^ 13 + 1) :
    depInProof_54 K dep u c v (zModGtSub K dep β i) =
      ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (zModGtSub K dep β k) := by
  cases i with
  | zero => simp [depInProof_54, zModGtSub]
  | succ j =>
    rw [depEqInl_3 β (by omega)]
    simp only [depInProof_54]
    simp only [hi, ↓reduceIte]

theorem depEqUpdateTop [DecidableEq ι] (u : ℤ) (c : FamElimInrDepNilData dep → ℕ) (β : FamElimInrDepNilData dep)
    (hc : c β < K.Q ^ 13 + 1) :
    depInProof_54 K dep u (c + Pi.single β 1) =
      updateTop (zModGtSub K dep β (c β + 1)) (zModGtSub K dep β (c β)) u ∘ depInProof_54 K dep u c := by
  funext v x
  have hr := depEqInl_3 (K := K) β hc
  simp only [Function.comp_apply, updateTop]
  by_cases hx : x = zModGtSub K dep β (c β + 1)
  · subst hx
    rw [Function.update_self, depEqRange_2 u c v β le_rfl hc.le, hr]
    simp only [depInProof_54, Pi.add_apply, Pi.single_eq_same, le_refl, ↓reduceIte,
      show ¬ (c β + 1 ≤ c β) from by omega]
    rw [Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul, ← hr]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ c β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show c β + 1 - k = (c β - k) + 1 by omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    cases x with
    | inr x => rfl
    | inl x =>
      obtain ⟨β', i'⟩ := x
      have hcondImpl : ((i' : ℕ) + 1 ≤ (c + Pi.single β 1 : FamElimInrDepNilData dep → ℕ) β') ↔
          ((i' : ℕ) + 1 ≤ c β') := by
        by_cases hb : β' = β
        · subst hb
          have hNeInProof : (i' : ℕ) ≠ c β' := by
            intro he
            apply hx
            rw [hr]
            congr
            exact Fin.ext he
          simp only [Pi.add_apply, Pi.single_eq_same]
          omega
        · simp [hb]
      simp only [depInProof_54]
      by_cases h1 : (i' : ℕ) + 1 ≤ c β'
      · simp only [h1, hcondImpl.mpr h1, ↓reduceIte]
      · have h2 := mt hcondImpl.mp h1
        simp only [h1, h2, ↓reduceIte]

end

theorem sumEqDep [Fintype ι] [DecidableEq ι] (depInProof_138 : PrimesLocCondition) {K : RealDepData A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (bGt : RangeInclusionDepDepData K dep τ) {q : Nat.Primes}
    (Z : toLexInProof K dep × K.C → submoduleInProof_16) (pt : A.X q) (u : ℤ)
    {p δ : ℝ} (hZImpl : ∀ α, Loc (Z α))
    (hstepImpl : ∀ (β : FamElimInrDepNilData dep) (i : ℕ), i + 1 ≤ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) →
      SubgroupEquivSubmoduleCondition Z pt (powNeZero (updateTop (zModGtSub K dep β (i + 1)) (zModGtSub K dep β i) u)) p δ) :
    ∀ (N : ℕ) (c : FamElimInrDepNilData dep → ℕ), (∀ β, c β ≤ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β)) → ∑ β, c β = N →
      SubgroupEquivSubmoduleCondition Z pt (powNeZero (depInProof_54 K dep u c)) (N * p) (N * δ) := by
  obtain ⟨hidImpl, -, hcomp, -⟩ := depInProof_138 Z pt hZImpl
  intro N
  induction N with
  | zero =>
    intro c _ hsum
    have hc : c = 0 := funext fun β => (Finset.sum_eq_zero_iff.mp hsum) β (Finset.mem_univ β)
    subst hc
    simpa [depEqId, depInProof_90] using hidImpl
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
    have hTopEqBy : ∀ β', c₀ β' ≤ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simp only [c₀, Function.update_self]; exact (Nat.sub_le _ _).trans (hle _)
      · simp only [c₀, Function.update_of_ne hb]; exact hle β'
    have hAddIdentity_53 : c₀ β + 1 = c β := by simp [c₀]; omega
    have htop : c₀ β + 1 ≤ rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) := hAddIdentity_53 ▸ hle β
    have hQ : c₀ β < K.Q ^ 13 + 1 := by
      have := (bGt.ringHomMembership_2 (G.FamElimInrDepNilData.submatrixIdentity β)).2.1
      omega
    have algebraMapInProof_147 := hcomp _ _ _ _ _ _ (ih c₀ hTopEqBy hInfinitePlaceEqLog) (hstepImpl β (c₀ β) htop)
    rw [← depInProof_92, ← depEqUpdateTop u c₀ β hQ, ← hsplit] at algebraMapInProof_147
    convert algebraMapInProof_147 using 1 <;> push_cast <;> ring

end DepPrimesCondition

open DepPrimesCondition in
theorem depHshape : DepConditionCondition_10 := by
  intro hLtInProof_13 depInProof_138 A n ι _ _ K dep τ hPreIdentity hshapeImpl q Z pt u p δ hZImpl hp hδ hstepImpl
  have bGt := hLtInProof_13 K dep τ hPreIdentity hshapeImpl
  obtain ⟨-, hmono, -, -⟩ := depInProof_138 Z pt hZImpl
  have hN : ∑ β : FamElimInrDepNilData dep, rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) ≤ K.Q ^ 15 :=
    calc ∑ β : FamElimInrDepNilData dep, rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) ≤ ∑ _β : FamElimInrDepNilData dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (bGt.ringHomMembership_2 _).2.1
      _ = Fintype.card (DepMatrixCarrier K dep) := by simp [DepMatrixCarrier, Fintype.card_prod]
      _ ≤ K.Q ^ 15 := bGt.card.2.1
  have hN' : ((∑ β : FamElimInrDepNilData dep, rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    exact_mod_cast hN
  have algebraMapInProof_147 := sumEqDep depInProof_138 bGt Z pt u hZImpl (fun β i hi => hstepImpl β i hi) _
    (fun β => rangeInclusion K τ (G.FamElimInrDepNilData.submatrixIdentity β)) (fun _ => le_rfl) rfl
  rw [depIdentity_54] at algebraMapInProof_147
  exact hmono _ _ _ _ _ algebraMapInProof_147 (mul_le_mul_of_nonneg_right hN' hp)
    (mul_le_mul_of_nonneg_right hN' hδ)

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
