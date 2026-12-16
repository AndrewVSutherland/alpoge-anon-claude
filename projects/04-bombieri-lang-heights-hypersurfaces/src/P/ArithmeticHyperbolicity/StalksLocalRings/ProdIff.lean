import P.ArithmeticHyperbolicity.StalksLocalRings.XNeRegular
import P.ArithmeticHyperbolicity.StalksLocalRings.LinearIndependentCons

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic.Log.XNePrimeSpectrumTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} {Y : Model k K}
  {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.chartImpl b)} (ψ : subringInProof_109 Y b q →+* ℂ)
  {TrdegOverCondition : Fin n → Derivation k K K} {z : Fin n → K}

theorem sumIdentity_488 (hMem_2 : ∀ m, ∀ w ∈ Y.localRingImpl b q, TrdegOverCondition m w ∈ Y.localRingImpl b q) (c : Fin n → ℂ)
    {u w : K} (hu : u ∈ Y.localRingImpl b q) (hw : w ∈ Y.localRingImpl b q) :
    ∑ m, c m * localRingInProof ψ (TrdegOverCondition m (u * w)) =
      localRingInProof ψ u * ∑ m, c m * localRingInProof ψ (TrdegOverCondition m w) +
        localRingInProof ψ w * ∑ m, c m * localRingInProof ψ (TrdegOverCondition m u) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    localRingIdentity_6 ψ (mulMemLocalRing hu (hMem_2 m w hw)) (mulMemLocalRing hw (hMem_2 m u hu)),
    localRingIdentity ψ hu (hMem_2 m w hw), localRingIdentity ψ hw (hMem_2 m u hu)]
  ring

theorem linearIndependentGtAdd
    (hunit : ∀ t : Y.chartImpl b, t ∉ q.asIdeal → localRingInProof ψ t ≠ 0)
    (hDz : ∀ m i, TrdegOverCondition m (z i) = if i = m then 1 else 0)
    (hMem_2 : ∀ m, ∀ w ∈ Y.localRingImpl b q, TrdegOverCondition m w ∈ Y.localRingImpl b q)
    (hz : ∀ i, z i ∈ Y.localRingImpl b q) :
    LinearIndependent ℂ (fun m : Fin n => fun l : Fin (Y.M + 1) =>
      localRingInProof ψ (TrdegOverCondition m (Y.x l / Y.x b))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hgen : ∀ l, ∑ m, c m * localRingInProof ψ (TrdegOverCondition m (Y.x l / Y.x b)) = 0 := by
    intro l
    have := congrFun hc l
    simpa [Finset.sum_apply] using this
  have hchart : ∀ w ∈ Y.chartImpl b, ∑ m, c m * localRingInProof ψ (TrdegOverCondition m w) = 0 := by
    intro w hw
    change w ∈ Algebra.adjoin k _ at hw
    induction hw using Algebra.adjoin_induction with
    | mem w hw =>
      obtain ⟨l, rfl⟩ := hw
      exact hgen l
    | algebraMap r => simp [Derivation.map_algebraMap, localRingEqZero]
    | add u w hu hw ihuImpl ihwImpl =>
      have hu' := wMemLocalRing Y b q hu
      have hw' := wMemLocalRing Y b q hw
      simp only [map_add, localRingIdentity_6 ψ (hMem_2 _ u hu') (hMem_2 _ w hw'), mul_add,
        Finset.sum_add_distrib, ihuImpl, ihwImpl, add_zero]
    | mul u w hu hw ihuImpl ihwImpl =>
      rw [sumIdentity_488 ψ hMem_2 c (wMemLocalRing Y b q hu)
        (wMemLocalRing Y b q hw), ihuImpl, ihwImpl, mul_zero, mul_zero, add_zero]
  have hloc : ∀ w ∈ Y.localRingImpl b q, ∑ m, c m * localRingInProof ψ (TrdegOverCondition m w) = 0 := by
    intro w hw
    obtain ⟨t, cardLeOfAddLeRight, htwImpl⟩ := id hw
    have h1 := hchart _ htwImpl
    have h2 := hchart _ t.2
    rw [sumIdentity_488 ψ hMem_2 c (wMemLocalRing Y b q t.2) hw, h2, mul_zero,
      add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (hunit t cardLeOfAddLeRight)
  have := hloc _ (hz i)
  simp only [hDz, apply_ite (localRingInProof ψ), localRingEqOne, localRingEqZero, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at this
  exact this

theorem prodIff_4 {a : Fin n → ℕ} (hz : ∀ i, z i ∈ Y.localRingImpl b q) :
    (∀ m, localRingInProof ψ (smoothTransitionLog z a m) ≠ 0) ↔ localRingInProof ψ (∏ i, z i ^ a i) ≠ 0 := by
  rw [localRingIdentity_3 ψ _ fun i _ => powMemLocalRing (hz i) (a i), Finset.prod_ne_zero_iff]
  refine forall_congr' fun m => ?_
  rw [localRingIdentity_2 ψ (hz m)]
  simp only [Finset.mem_univ, true_implies, smoothTransitionLog]
  by_cases h : a m = 0
  · simp [h, localRingEqOne]
  · simp only [Nat.pos_of_ne_zero h, ite_true]
    exact (pow_ne_zero_iff h).symm

end Arithmetic.Hyperbolic.Log.XNePrimeSpectrumTheory
