module

public import P.ResidueConePoints.CoordinateUpdates.RealUpdateOfNe
public import P.ResidueConePoints.ProjectiveLinePoints.InrZMOD
public import P.RationalPointApproximation.FamilyOperations.NNRealMatrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

open Classical in
theorem univIdentity_3 {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {k : ℕ} (c : Fin k → ℤ)
    (hc : Function.Injective fun v => (c v : ZMod p)) (z : Fin k → W.M.F) (x : ℤ → W.M.F)
    (hx : ∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') (hz : ∀ v, z v = x (c v)) (u : ℤ) :
    hZImpl p c z u = fibZMod p (Finset.univ.image fun v => ((c v : ZMod p) : OnePoint (ZMod p))) (onePoint_5 x)
      ((u : ZMod p) : OnePoint (ZMod p)) := by
  have hInjectiveEqAlgebraMap : Function.Injective (algebraMap (ZMod p) (PrimeFieldClosure p)) := (algebraMap (ZMod p) (PrimeFieldClosure p)).injective
  have hcast : ∀ n : ℤ, onePointEmbedding (K := PrimeFieldClosure p) p ((n : ZMod p) : OnePoint (ZMod p)) = ((n : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
    intro n
    simp [onePointEmbedding, map_intCast]
  unfold hZImpl fibZMod
  rw [hcast u]
  have hN : (Finset.univ.image fun v => ((c v : ZMod p) : OnePoint (ZMod p))).map (onePointEmbedding (K := PrimeFieldClosure p) p) =
      Finset.univ.image fun v => ((c v : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := by
    rw [Finset.map_eq_image, Finset.image_image]
    congr 1
  rw [hN]
  apply rangeConditionOnePointEq
  intro v hvImpl
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hvImpl
  have hex : ∃ i', ((c i' : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = ((c i : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) := ⟨i, rfl⟩
  rw [dite_cond_eq_true (eq_true hex)]
  have hi : hex.choose = i := by
    apply hc
    have h2 : ((c hex.choose : PrimeFieldClosure p)) = (c i : PrimeFieldClosure p) := OnePoint.coe_injective hex.choose_spec
    apply hInjectiveEqAlgebraMap
    simpa [map_intCast] using h2
  rw [hi, hz i]
  have hinv : Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) ((c i : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) =
      ((c i : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hcast (c i)]
    exact Function.leftInverse_invFun (onePointEmbedding (K := PrimeFieldClosure p) p).injective _
  simp only [hinv, onePoint_5, OnePoint.elim_some]
  apply hx
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]

theorem distLeMatrix_6 (w : PairMemDomUpperData) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {T matrixInProof_20 e₁ e : ℝ} (hT : 1 ≤ T)
    (hn : n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
    (j : σ₁) (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0)
    (hb : ∀ α, MeasurableCondition n (b α)) (hOneLeMatrix : 1 ≤ matrixInProof_20) (hMatrixBound_2 : ∀ α m μ, (b α m μ : ℝ) ≤ matrixInProof_20)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < (P : ℕ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) {k : ℕ}
    (hk : 3 ≤ k) (hMatrixBound : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → μ ≤ matrixInProof_20 ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : IsUniformLocal fun ω α => E α ω) (c : Fin k → ℤ)
    (hc : Function.Injective fun v => (c v : ZMod P)) (z : Fin k → w.A.M.F)
    (hlab : ∀ v, dist (w.A.reduceFiltration P (z v)) (w.lNeCard P n b (submoduleZMod_3 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (u : ℤ) (x : w.A.M.F)
    (hx : dist (w.A.reduceFiltration P x) (w.lNeCard P n b (submoduleZMod_3 E none (some (.inr j)) (u : ZMod ((P : ℕ) ^ n)))) ≤ e) :
    dist (hZImpl (P : ℕ) c (fun v => w.A.reduceFiltration P (z v)) u) (w.A.reduceFiltration P ((k : ℝ≥0) • x)) ≤ k * e₁ + 2 * matrixInProof_20 * T + k * e := by
  classical
  have := (w.core P).dense
  have hk0Impl : 0 < k := by omega
  set x' : ℤ → (w.core P).W'.M.F := coneSubmoduleZMod (w.sys P h7) n b E none (some (.inr j)) with hx'
  set N : Finset (OnePoint (ZMod P)) := Finset.univ.image fun v => ((c v : ZMod P) : OnePoint (ZMod P)) with hN
  have hNcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ (fun a b h => hc (OnePoint.coe_injective h))]
    simp
  have hOnePointNotMemN : OnePoint.infty ∉ N := by
    simp [hN]
  have hR1Bound : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → 1 ≤ μ := by
    intro m μ hd
    by_cases h0 : b none m μ = 0
    · have h1 : b (some (.inr j)) m μ ≠ 0 := by
        intro h1
        apply hd
        simp [h0, h1]
      exact (hsupp _ m μ h1).1.le
    · exact (hsupp _ m μ h0).1.le
  have hw := inrZMOD (w.sys P h7) j b N w.fueterPolyaConjectureStatement hT hn hcard hb hMatrixBound_2 hsupp hint hOnePointNotMemN (hNcard ▸ hk)
    (lo := 1) (hi := matrixInProof_20) (fun m μ hd => ⟨⟨hR1Bound m μ hd, (hMatrixBound m μ hd).1⟩, by rw [hNcard]; exact (hMatrixBound m μ hd).2.1,
      (hMatrixBound m μ hd).2.2⟩) one_pos hOneLeMatrix le_rfl E hE
  dsimp only at hw
  obtain ⟨hcong, -, -, hHcong⟩ := hw
  have hInjectiveEqAlgebraMap : Function.Injective fun i => (c i : AlgebraicClosure (ZMod P)) := by
    intro a a' h
    apply hc
    apply (algebraMap (ZMod P) (AlgebraicClosure (ZMod P))).injective
    simpa [map_intCast] using h
  have mkRep : ∀ s : ℤ, w.lNeCard P n b (submoduleZMod_3 E none (some (.inr j)) (s : ZMod ((P : ℕ) ^ n))) =
      (w.core P).evalEqZero_2 (x' s) := by
    intro s
    rw [PairMemDomUpperData.coreIdentity_2 w P h7]
    rfl
  have he₁ : 0 ≤ e₁ := le_trans dist_nonneg (hlab ⟨0, hk0Impl⟩)
  have e1 : dist (hZImpl (P : ℕ) c (fun v => w.A.reduceFiltration P (z v)) u)
      (hZImpl (P : ℕ) c (fun v => (w.core P).evalEqZero_2 (x' (c v))) u) ≤ k * e₁ := by
    unfold hZImpl
    refine (distBound_8 _ _ _ _ _).trans ?_
    calc _ ≤ ∑ _v ∈ Finset.univ.image (fun i => ((c i : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P)))), e₁ := by
          apply Finset.sum_le_sum
          intro v hvImpl
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hvImpl
          have hex : ∃ i', ((c i' : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))) =
              ((c i : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))) := ⟨i, rfl⟩
          rw [dite_cond_eq_true (eq_true hex), dite_cond_eq_true (eq_true hex)]
          dsimp only
          rw [← mkRep]
          exact hlab _
      _ = (Finset.univ.image (fun i => ((c i : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))))).card * e₁ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * e₁ := by
          apply mul_le_mul_of_nonneg_right _ he₁
          exact_mod_cast (Finset.card_image_le.trans (by simp))
  have e2 : dist (hZImpl (P : ℕ) c (fun v => (w.core P).evalEqZero_2 (x' (c v))) u)
      ((w.core P).evalEqZero_2 ((k : ℝ≥0) • x' u)) ≤ 2 * matrixInProof_20 * T := by
    rw [← appIncGt (w.core P) c hInjectiveEqAlgebraMap, (w.core P).isometryInProof.dist_eq,
      univIdentity_3 c hc (fun v => x' (c v)) x' hcong (fun v => rfl) u]
    have h := hHcong u
    rwa [hNcard] at h
  have e3Impl : dist ((w.core P).evalEqZero_2 ((k : ℝ≥0) • x' u)) (w.A.reduceFiltration P ((k : ℝ≥0) • x)) ≤ k * e := by
    have hi : (w.core P).evalEqZero_2 ((k : ℝ≥0) • x' u) = (k : ℝ≥0) • (w.core P).evalEqZero_2 (x' u) := by
      simp only [Core.evalEqZero_2]
      exact FiniteMassSubmoduleSystem.coneIdentity_2 _ _ _ _
    rw [hi, ArithmeticGaussianGeometry.resIdentity, RadialMetricAction.distIdentity, dist_comm, ← mkRep]
    push_cast
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  calc _ ≤ dist (hZImpl (P : ℕ) c (fun v => w.A.reduceFiltration P (z v)) u) (hZImpl (P : ℕ) c (fun v => (w.core P).evalEqZero_2 (x' (c v))) u) +
        dist (hZImpl (P : ℕ) c (fun v => (w.core P).evalEqZero_2 (x' (c v))) u) ((w.core P).evalEqZero_2 ((k : ℝ≥0) • x' u)) +
        dist ((w.core P).evalEqZero_2 ((k : ℝ≥0) • x' u)) (w.A.reduceFiltration P ((k : ℝ≥0) • x)) := dist_triangle4 _ _ _ _
    _ ≤ k * e₁ + 2 * matrixInProof_20 * T + k * e := by linarith

end ZeroFreeHalfPlane
