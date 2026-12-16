module
public import P.DiophantineApplications.LocalHeightEstimates.LiftConditionCondition

@[expose] public section

noncomputable section
namespace Corollaries.Curves

private lemma powMemMul_17 {R M : Type} [CommRing R] [Algebra ℚ R] {L : ℕ} (S : ProjectiveVarietiesCondition_2 R M L)
    {a : R} {ρ : ℝ} {l : ℕ} (ha : a ∈ S.V 0 ρ l) (p : ℕ) : a ^ p ∈ S.V 0 (p * ρ) (p * l) := by
  induction p with
  | zero => simpa using S.one_mem
  | succ p ih =>
    have h := S.mul_mem 0 0 (p * ρ) ρ (p * l) l (a ^ p) a ih ha
    rw [add_zero] at h
    rw [pow_succ]
    convert h using 2 <;> push_cast <;> ring

theorem hcardHcoeff : CharZeroMvPolynomialCondition_32 := by
  intro _ hc F M J A _ _ _ L S wt u H ρ l n p hcard hcoeff β
  obtain ⟨S', -, -, hinImpl, hout⟩ := hc F M L S n J wt
  have hmem : filterInProof_3 u H ∈ S'.V 0 ρ (l + n) :=
    hinImpl 0 ρ l (filterInProof_3 u H) (fun β => by simpa using hcoeff β) hcard
  have hpowImpl : filterInProof_3 u (H ^ p) ∈ S'.V 0 (p * ρ) (p * (l + n)) := by
    simpa [filterInProof_3, map_pow] using powMemMul_17 S' hmem p
  simpa using hout 0 (p * ρ) (p * (l + n)) (filterInProof_3 u (H ^ p)) hpowImpl β

end Corollaries.Curves
