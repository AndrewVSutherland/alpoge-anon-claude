import P.CanonicalClassInequality.NodeLengthInequality.Points
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality.PointsImpl

open Module FunctionFieldCurves
open scoped NNReal Classical

variable {Ω : Type} [Field Ω] {r : ℕ}

def univSup (b : Valuation Ω ℝ≥0) (v : Fin r → Ω) : ℝ≥0 := Finset.univ.sup fun k => b (v k)

theorem valueEqZero_1305 (b : Valuation Ω ℝ≥0) : univSup b (0 : Fin r → Ω) = 0 := by
  simp [univSup]

theorem vEqZero_26 (b : Valuation Ω ℝ≥0) {v : Fin r → Ω} (h : univSup b v = 0) : v = 0 := by
  funext k
  have hk : b (v k) ≤ univSup b v := Finset.le_sup (f := fun k => b (v k)) (Finset.mem_univ k)
  rw [h, nonpos_iff_eq_zero] at hk
  simpa using hk

theorem univSupSubmodule (b : Valuation Ω ℝ≥0) : PeriodPairMatrixPrimData b (univSup b) (⊤ : Submodule Ω (Fin r → Ω)) := by
  refine ⟨r, fun k => Pi.single k 1, ?_, ?_⟩
  · rw [← (Pi.basisFun Ω (Fin r)).span_eq]
    congr 2
    funext k
    simp
  · intro a
    have e : (∑ i, a i • (Pi.single i (1 : Ω) : Fin r → Ω)) = a := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [e]
    rfl

theorem castSuccEqLast (b : Valuation Ω ℝ≥0) (hN : ContinuousEtaleCoordinatesCondition Ω (Fin r → Ω) (Fin r → Ω) b) {W : Type}
    [AddCommGroup W] [Module Ω W] (ev : W →ₗ[Ω] Fin r → Ω) (ψ : W →ₗ[Ω] Ω)
    (hψ : ∀ w, b (ψ w) ≤ univSup b (ev w)) :
    ∃ c : Fin r → Ω, (∀ k, b (c k) ≤ 1) ∧ ∀ w, ψ w = ∑ k, c k * ev w k := by
  obtain ⟨r₁, s₁, e, e', hExistsLinearIndependentCol, hspanImpl, appendInProof_8⟩ := hN.sub (univSup b) ⊤ (LinearMap.range ev) (univSupSubmodule b) le_top
  set f := Fin.append e e' with hf
  have hli : LinearIndependent Ω f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := appendInProof_8 g
    rw [hg, valueEqZero_1305] at h0
    have hi : b (g i) ≤ Finset.univ.sup fun i => b (g i) := Finset.le_sup (f := fun i => b (g i)) (Finset.mem_univ i)
    rw [← h0, nonpos_iff_eq_zero] at hi
    simpa using hi
  let B : Basis (Fin (r₁ + s₁)) Ω (Fin r → Ω) := Basis.mk hli (by rw [hspanImpl])
  have hB : ∀ i, B i = f i := fun i => Basis.mk_apply hli _ i
  have hpre : ∀ j, ∃ w, ev w = e j := by
    intro j
    have : e j ∈ LinearMap.range ev := by
      rw [← hExistsLinearIndependentCol]
      exact Submodule.subset_span (Set.mem_range_self j)
    exact this
  choose pre hpre using hpre
  have hunit : ∀ j, univSup b (e j) = 1 := by
    intro j
    have h := appendInProof_8 (Pi.single (Fin.castAdd s₁ j) 1)
    have hs : (∑ i, (Pi.single (Fin.castAdd s₁ j) (1 : Ω) : Fin (r₁ + s₁) → Ω) i • f i) = e j := by
      rw [Finset.sum_eq_single (Fin.castAdd s₁ j)]
      · simp [hf]
      · intro i _ hi
        simp [hi]
      · simp
    rw [hs] at h
    rw [h]
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      by_cases hi : i = Fin.castAdd s₁ j
      · subst hi
        simp
      · simp [hi]
    · have := Finset.le_sup (f := fun i => b ((Pi.single (Fin.castAdd s₁ j) (1 : Ω) : Fin (r₁ + s₁) → Ω) i))
        (Finset.mem_univ (Fin.castAdd s₁ j))
      simpa using this
  let lam : Fin (r₁ + s₁) → Ω := Fin.append (fun j => ψ (pre j)) 0
  have hlam : ∀ i, b (lam i) ≤ 1 := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [lam, Fin.append_left]
      have := hψ (pre j)
      rwa [hpre j, hunit j] at this
    · simp [lam]
  let Λ : (Fin r → Ω) →ₗ[Ω] Ω := B.constr Ω lam
  have hLamIdentity_36 : ∀ i, Λ (f i) = lam i := by
    intro i
    rw [← hB i]
    exact B.constr_basis Ω lam i
  have hΛ : ∀ v, b (Λ v) ≤ univSup b v := by
    intro v
    have hvImpl : v ∈ Submodule.span Ω (Set.range f) := by rw [hspanImpl]; trivial
    obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hvImpl
    rw [appendInProof_8 g, map_sum]
    refine Valuation.map_sum_le b fun i _ => ?_
    rw [map_smul, hLamIdentity_36, smul_eq_mul, Valuation.map_mul]
    calc b (g i) * b (lam i) ≤ b (g i) * 1 := mul_le_mul' le_rfl (hlam i)
      _ = b (g i) := mul_one _
      _ ≤ Finset.univ.sup fun i => b (g i) := Finset.le_sup (f := fun i => b (g i)) (Finset.mem_univ i)
  have fIdentity : ∀ w, Λ (ev w) = ψ w := by
    intro w
    have hw : ev w ∈ Submodule.span Ω (Set.range e) := by rw [hExistsLinearIndependentCol]; exact LinearMap.mem_range_self ev w
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hw
    have hkerImpl : ev (w - ∑ j, a j • pre j) = 0 := by
      rw [map_sub, map_sum]
      simp only [map_smul, hpre]
      rw [ha, sub_self]
    have h0 := hψ (w - ∑ j, a j • pre j)
    rw [hkerImpl, valueEqZero_1305, nonpos_iff_eq_zero, Valuation.zero_iff, map_sub, sub_eq_zero] at h0
    rw [h0, ← ha, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul]
    congr 1
    have := hLamIdentity_36 (Fin.castAdd s₁ j)
    simpa [hf, lam] using this
  refine ⟨fun k => Λ (Pi.single k 1), fun k => ?_, fun w => ?_⟩
  · refine (hΛ _).trans (Finset.sup_le fun j _ => ?_)
    by_cases hj : j = k
    · subst hj
      simp
    · simp [hj]
  · rw [← fIdentity w]
    conv_lhs => rw [show ev w = ∑ k, ev w k • (Pi.single k (1 : Ω) : Fin r → Ω) by
      funext j; simp [Finset.sum_apply, Pi.single_apply]]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]

end Arithmetic.Parshin.CanonicalClassInequality.PointsImpl
