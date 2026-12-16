module
public import P.EllipticGaloisImages.LatticeIsogenies.DerivWeierstrassPIdentity
public import P.EllipticGaloisImages.LatticeIsogenies.LatticeEqWeierstrassP

@[expose] public section

namespace Corollaries

private lemma weierstrassPIdentity_29 {P Q : PeriodPair} (h : P.lattice = Q.lattice)
    (z : ℂ) : P.weierstrassP z = Q.weierstrassP z := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP,
    ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

private lemma derivWeierstrassPIdentity_7 {P Q : PeriodPair} (h : P.lattice = Q.lattice)
    (z : ℂ) : P.derivWeierstrassP z = Q.derivWeierstrassP z := by
  rw [PeriodPair.derivWeierstrassP, PeriodPair.derivWeierstrassP,
    ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

theorem weierstrassPIdentity_4 {L₁ L₂ L' : PeriodPair} {a : ℂ} (ha : a ≠ 0)
    (hL' : ∀ z, z ∈ L'.lattice ↔ a * z ∈ L₂.lattice) {s : Finset ℂ} (hs : LatticeCondition L₁ L' s)
    (z : ℂ) :
    L₂.weierstrassP (a * z) = a⁻¹ ^ 2 *
        (L₁.weierstrassP z + ∑ t ∈ s, (L₁.weierstrassP (z - t) - L₁.weierstrassP t)) ∧
      L₂.derivWeierstrassP (a * z) =
        a⁻¹ ^ 3 * (L₁.derivWeierstrassP z + ∑ t ∈ s, L₁.derivWeierstrassP (z - t)) := by
  obtain ⟨L₀, hnGe, -, -, hP⟩ := latticeEqWeierstrassP L₂ ha
  have submoduleSpanInProof_52 : L₀.lattice = L'.lattice := by
    ext w
    rw [hnGe, hL']
  obtain ⟨h₁, h₂⟩ := hP z
  constructor
  · rw [← weierstrassPIdentity_5 hs z, ← weierstrassPIdentity_29 submoduleSpanInProof_52, h₁, ← mul_assoc,
      ← mul_pow, inv_mul_cancel₀ ha, one_pow, one_mul]
  · rw [← derivWeierstrassPIdentity_2 hs z, ← derivWeierstrassPIdentity_7 submoduleSpanInProof_52, h₂,
      ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha, one_pow, one_mul]

end Corollaries
