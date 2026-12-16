module
public import P.SzpiroConjecture.FixedLocusForms.UInclusion
public import P.SzpiroConjecture.FixedLocusForms.MulIdentityExistsSubsetEncardEq
public import P.SzpiroConjecture.FixedLocusForms.MulLePow

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

theorem aemeasurableConstKey : CorollariesCondition_119 := by
  intro hE hO hC hA hL hT M f a c L hM hc ha hf hP
  obtain ⟨B, hBc, hB⟩ := hC M f a c L hM hc ha hf hP
  set K : ℝ := 4 * π ^ 2 * (c : ℝ) ^ 2 * modularGroupOut f with hK
  have hUopenInProof : 0 < starRingEndInProof L := (hL L (fun _ => 0) 0 aemeasurable_const).2.2
  have key : ∀ (k : ℕ) (w₀ : ℂ), LatticeCondition_2 M a c L k w₀ → (k : ℝ) * starRingEndInProof L ≤ K := by
    intro k w₀ h₀
    have hsub : Bᶜ ⊆ {w | LatticeCondition_2 M a c L k w} :=
      uInclusion_2 (hO M f a c L k hM hc ha hf) ⟨w₀, h₀⟩ hBc
        (hB k)
    exact mulLePow_55 hE hA hL hT f hM hc ha hf hP hBc fun w hw => hsub hw
  have hK0 : 0 ≤ K / starRingEndInProof L := by
    have h0 : LatticeCondition_2 M a c L 0 0 := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    have := key 0 0 h0
    simp only [Nat.cast_zero, zero_mul] at this
    positivity
  set N : ℕ := ⌊K / starRingEndInProof L⌋₊ with hN
  have hle : ∀ w : ℂ, {x : MulAction.orbitRel.Quotient (Gamma0 M) ℍ |
      ∃ τ : ℍ, Quotient.mk'' τ = x ∧ c * periodicQParam a τ - w ∈ L.lattice}.encard ≤ N := by
    intro w
    by_contra hlt
    rw [not_le] at hlt
    have h1 : ((N + 1 : ℕ) : ℕ∞) ≤ {x : MulAction.orbitRel.Quotient (Gamma0 M) ℍ |
        ∃ τ : ℍ, Quotient.mk'' τ = x ∧ c * periodicQParam a τ - w ∈ L.lattice}.encard := by
      rw [Nat.cast_add, Nat.cast_one]
      exact Order.add_one_le_of_lt hlt
    have h2 := key (N + 1) w (mulIdentityExistsSubsetEncardEq h1)
    have h3 : ((N + 1 : ℕ) : ℝ) ≤ K / starRingEndInProof L := by
      rw [le_div_iff₀ hUopenInProof]
      exact h2
    have h4 := Nat.lt_floor_add_one (K / starRingEndInProof L)
    push_cast at h3 h4
    linarith
  have hD : mulActionOrbitRel (Gamma0 M) a c L ≤ N := iSup_le hle
  have htop : mulActionOrbitRel (Gamma0 M) a c L ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top N) hD
  refine ⟨(mulActionOrbitRel (Gamma0 M) a c L).toNat, (ENat.natCast_toNat htop).symm, ?_⟩
  have hDN : (mulActionOrbitRel (Gamma0 M) a c L).toNat ≤ N := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_toNat htop]
    exact hD
  calc ((mulActionOrbitRel (Gamma0 M) a c L).toNat : ℝ) * starRingEndInProof L
      ≤ (N : ℝ) * starRingEndInProof L := by gcongr
    _ ≤ K / starRingEndInProof L * starRingEndInProof L := by
      gcongr
      exact Nat.floor_le hK0
    _ = K := div_mul_cancel₀ K hUopenInProof.ne'

end Corollaries
