import Mathlib

noncomputable section

namespace Arithmetic.FunctionFieldCurves.FieldOfModuli.AsIdealLtAsIdealAsIdealLeAsIdealTheory

open MvPolynomial

variable {ι k : Type*} [Field k]

open scoped Classical in
def mvPolynomialInProof_742 (p : ι → k) (S : Set ι) :
    MvPolynomial ι k →ₐ[k] MvPolynomial ι k :=
  aeval fun i => if i ∈ S then C (p i) else X i

theorem mvPolynomialIdentity_505 (p : ι → k) {S T : Set ι}
    (h : S ⊆ T) : (mvPolynomialInProof_742 p T).comp (mvPolynomialInProof_742 p S) = mvPolynomialInProof_742 p T := by
  apply MvPolynomial.algHom_ext
  intro i
  by_cases hi : i ∈ S
  · simp [mvPolynomialInProof_742, hi, h hi, MvPolynomial.algebraMap_eq]
  · simp [mvPolynomialInProof_742, hi]

theorem ringHomBound_8 (p : ι → k) {S T : Set ι} (h : S ⊆ T) :
    RingHom.ker (mvPolynomialInProof_742 p S) ≤ RingHom.ker (mvPolynomialInProof_742 p T) := by
  intro f hf
  rw [RingHom.mem_ker] at hf ⊢
  rw [← mvPolynomialIdentity_505 p h, AlgHom.comp_apply, hf, map_zero]

open scoped Classical in
theorem mvPolynomialEqSub (p : ι → k) (S : Set ι) (i : ι) :
    mvPolynomialInProof_742 p S (X i - C (p i)) = if i ∈ S then 0 else X i - C (p i) := by
  by_cases hi : i ∈ S <;> simp [mvPolynomialInProof_742, hi, MvPolynomial.algebraMap_eq]

theorem mvPolynomialNeZero_13 (c : k) (i : ι) : (X i - C c : MvPolynomial ι k) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval fun _ => c + 1) h
  simp at this

theorem mvPolynomialIdentity_439 (p : ι → k) (f : MvPolynomial ι k) :
    mvPolynomialInProof_742 p Set.univ f = C (MvPolynomial.eval p f) := by
  have : mvPolynomialInProof_742 p Set.univ = (Algebra.ofId k (MvPolynomial ι k)).comp (aeval p) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [mvPolynomialInProof_742, MvPolynomial.algebraMap_eq]
  rw [this, AlgHom.comp_apply]
  simp [Algebra.ofId_apply, MvPolynomial.algebraMap_eq]

theorem cardLeRingHom [Fintype ι] (p : ι → k) :
    (Fintype.card ι : ℕ∞) ≤ (RingHom.ker (MvPolynomial.eval p)).height := by
  classical
  set e := Fintype.equivFin ι
  let S : ℕ → Set ι := fun j => {i | (e i : ℕ) < j}
  let Q : ℕ → PrimeSpectrum (MvPolynomial ι k) := fun j =>
    ⟨RingHom.ker (mvPolynomialInProof_742 p (S j)), RingHom.ker_isPrime _⟩
  have hS : ∀ j, S j ⊆ S (j + 1) := fun j i hi => by
    simp only [S, Set.mem_ofPred_eq] at hi ⊢; omega
  have hstepImpl : ∀ j : Fin (Fintype.card ι), Q j < Q (j + 1) := by
    intro j
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
    refine lt_of_le_of_ne (ringHomBound_8 p (hS j)) fun heq => ?_
    have hinImpl : X (e.symm j) - C (p (e.symm j)) ∈ RingHom.ker (mvPolynomialInProof_742 p (S (j + 1))) := by
      rw [RingHom.mem_ker, mvPolynomialEqSub]
      simp [S]
    have hout : X (e.symm j) - C (p (e.symm j)) ∉ RingHom.ker (mvPolynomialInProof_742 p (S j)) := by
      rw [RingHom.mem_ker, mvPolynomialEqSub]
      simpa [S] using mvPolynomialNeZero_13 (p (e.symm j)) (e.symm j)
    exact hout (heq.ge hinImpl)
  let c : LTSeries (PrimeSpectrum (MvPolynomial ι k)) :=
    LTSeries.mk (Fintype.card ι) (fun j => Q j) (Fin.strictMono_iff_lt_succ.2 fun j => by
      simpa using hstepImpl j)
  have hprime : (RingHom.ker (MvPolynomial.eval p)).IsPrime := RingHom.ker_isPrime _
  have hlast : c.last ≤ ⟨RingHom.ker (MvPolynomial.eval p), hprime⟩ := by
    rw [← PrimeSpectrum.asIdeal_le_asIdeal]
    intro f hf
    have factInProof_2 : S (Fintype.card ι) = Set.univ := Set.eq_univ_of_forall fun i => (e i).2
    have hf' : mvPolynomialInProof_742 p (S (Fintype.card ι)) f = 0 := hf
    rw [factInProof_2, mvPolynomialIdentity_439] at hf'
    rw [RingHom.mem_ker]
    simpa using hf'
  have := Order.length_le_height hlast
  rw [← PrimeSpectrum.height_eq_orderHeight] at this
  simpa [c] using this

end Arithmetic.FunctionFieldCurves.FieldOfModuli.AsIdealLtAsIdealAsIdealLeAsIdealTheory
