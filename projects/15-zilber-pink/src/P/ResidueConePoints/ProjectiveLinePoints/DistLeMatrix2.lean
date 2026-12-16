module
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.NoneSome
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.DistLeMatrix
public import P.ResidueConePoints.ProjectiveLinePoints.Isomorphic
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem distLeMatrix_11 (w : PairMemDomUpperData L) (P : Nat.Primes) (hP : P ∈ w.submoduleAddSubmonoid) (h7 : 7 ≤ (P : ℕ)) {n : ℕ}
    {T matrixInProof_20 e₁ e : ℝ} (hT : 1 ≤ T) (hn : n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (lab : L ≃ₐ[ℚ] L)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, MeasurableCondition n (b i)) (hOneLeMatrix : 1 ≤ matrixInProof_20)
    (hMatrixBound_2 : ∀ i m μ, (b i m μ : ℝ) ≤ matrixInProof_20) (hsupp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < (P : ℕ))
    (hint : ∀ m μ, b (some (.inr j), lab) m μ ≤ b (none, lab) m μ ∧
      b (none, lab) (m + 1) μ ≤ b (some (.inr j), lab) m μ) {k : ℕ} (hk : 3 ≤ k)
    (hMatrixBound : ∀ m μ, (b (none, lab) m μ : ℝ) - b (some (.inr j), lab) m μ ≠ 0 → μ ≤ matrixInProof_20 ∧
      2 * μ / k ≤ (b (none, lab) m μ : ℝ) - b (some (.inr j), lab) m μ ∧
      (b (none, lab) m μ : ℝ) - b (some (.inr j), lab) m μ ≤ μ)
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : IsUniformLocal fun o i => E i o)
    (c : Fin k → ℤ) (hc : Function.Injective fun v => (c v : ZMod P)) (z : Fin k → w.W.M.F)
    (hlab : ∀ v, dist (w.polynomialIdentity P (z v))
      (w.derivationInProof.lNeCard P n b (submoduleZMod_3 E (none, lab) (some (.inr j), lab) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (s : ℤ) (x : w.W.M.F)
    (hx : dist (w.polynomialIdentity P x)
      (w.derivationInProof.lNeCard P n b (submoduleZMod_3 E (none, lab) (some (.inr j), lab) (s : ZMod ((P : ℕ) ^ n)))) ≤ e) :
    dist (hZImpl (P : ℕ) c (fun v => w.polynomialIdentity P (z v)) s) (w.polynomialIdentity P ((k : ℝ≥0) • x)) ≤ k * e₁ + 2 * matrixInProof_20 * T + k * e := by
  classical
  have := (w.core P).dense
  have hk0Impl : 0 < k := by omega
  have hij : ((none, lab) : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr j), lab) := by simp
  set x' : ℤ → (w.core P).W'.M.F := coneSubmoduleZMod (w.sys P h7) n b E (none, lab) (some (.inr j), lab) with hx'
  set N : Finset (OnePoint (ZMod P)) := Finset.univ.image fun v => ((c v : ZMod P) : OnePoint (ZMod P)) with hN
  have hNcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ (fun a b h => hc (OnePoint.coe_injective h))]
    simp
  have hOnePointNotMemN : OnePoint.infty ∉ N := by
    simp [hN]
  have hMatrixNonneg_2 : 0 < matrixInProof_20 := by linarith
  have hw := zMODCard (w.sys P h7) b N w.fueterPolyaConjectureStatement hT hn hij hcard hb hMatrixBound_2 hsupp hint hOnePointNotMemN (hNcard ▸ hk)
    (fun m μ hd => ⟨(hMatrixBound m μ hd).1, by rw [hNcard]; exact (hMatrixBound m μ hd).2.1, (hMatrixBound m μ hd).2.2⟩) hMatrixNonneg_2 E hE
  dsimp only at hw
  obtain ⟨hcong, -, -, hHcong⟩ := hw
  have hInjectiveEqAlgebraMap : Function.Injective fun i => (c i : AlgebraicClosure (ZMod P)) := by
    intro a a' h
    apply hc
    apply (algebraMap (ZMod P) (AlgebraicClosure (ZMod P))).injective
    simpa [map_intCast] using h
  have mkRep : ∀ t : ℤ, w.derivationInProof.lNeCard P n b (submoduleZMod_3 E (none, lab) (some (.inr j), lab) (t : ZMod ((P : ℕ) ^ n))) =
      (w.core P).evalEqZero_2 (x' t) := by
    intro t
    rw [ZeroFreeHalfPlane.PairMemDomUpperData.coreIdentity_2 w.derivationInProof P h7]
    rfl
  have he₁ : 0 ≤ e₁ := le_trans dist_nonneg (hlab ⟨0, hk0Impl⟩)
  have e1 : dist (hZImpl (P : ℕ) c (fun v => w.polynomialIdentity P (z v)) s)
      (hZImpl (P : ℕ) c (fun v => (w.core P).evalEqZero_2 (x' (c v))) s) ≤ k * e₁ := by
    unfold hZImpl
    refine (distBound_8 _ _ _ _ _).trans ?_
    calc _ ≤ ∑ _v ∈ Finset.univ.image (fun i => ((c i : AlgebraicClosure (ZMod P)) :
            OnePoint (AlgebraicClosure (ZMod P)))), e₁ := by
          apply Finset.sum_le_sum
          intro v hvImpl
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hvImpl
          have hex : ∃ i', ((c i' : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))) =
              ((c i : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))) := ⟨i, rfl⟩
          rw [dite_cond_eq_true (eq_true hex), dite_cond_eq_true (eq_true hex)]
          dsimp only
          rw [← mkRep]
          exact hlab _
      _ = (Finset.univ.image (fun i => ((c i : AlgebraicClosure (ZMod P)) :
            OnePoint (AlgebraicClosure (ZMod P))))).card * e₁ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * e₁ := by
          apply mul_le_mul_of_nonneg_right _ he₁
          exact_mod_cast (Finset.card_image_le.trans (by simp))
  have e2 : dist (hZImpl (P : ℕ) c (fun v => (w.core P).evalEqZero_2 (x' (c v))) s)
      ((w.core P).evalEqZero_2 ((k : ℝ≥0) • x' s)) ≤ 2 * matrixInProof_20 * T := by
    rw [← appIncGt (w.core P) c hInjectiveEqAlgebraMap, (w.core P).isometryInProof.dist_eq,
      univIdentity_3 c hc (fun v => x' (c v)) x' hcong (fun v => rfl) s]
    have h := hHcong s
    rwa [hNcard] at h
  have e3Impl : dist ((w.core P).evalEqZero_2 ((k : ℝ≥0) • x' s)) (w.polynomialIdentity P ((k : ℝ≥0) • x)) ≤ k * e := by
    have hi : (w.core P).evalEqZero_2 ((k : ℝ≥0) • x' s) = (k : ℝ≥0) • (w.core P).evalEqZero_2 (x' s) := by
      simp only [Core.evalEqZero_2]
      exact FiniteMassSubmoduleSystem.coneIdentity_2 _ _ _ _
    rw [hi, PairMemDomUpperData.polynomialIdentityEqResidue, RadialMetricAction.distIdentity, dist_comm, ← mkRep]
    push_cast
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  calc _ ≤ dist (hZImpl (P : ℕ) c (fun v => w.polynomialIdentity P (z v)) s) (hZImpl (P : ℕ) c (fun v => (w.core P).evalEqZero_2 (x' (c v))) s) +
        dist (hZImpl (P : ℕ) c (fun v => (w.core P).evalEqZero_2 (x' (c v))) s) ((w.core P).evalEqZero_2 ((k : ℝ≥0) • x' s)) +
        dist ((w.core P).evalEqZero_2 ((k : ℝ≥0) • x' s)) (w.polynomialIdentity P ((k : ℝ≥0) • x)) := dist_triangle4 _ _ _ _
    _ ≤ k * e₁ + 2 * matrixInProof_20 * T + k * e := by linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
