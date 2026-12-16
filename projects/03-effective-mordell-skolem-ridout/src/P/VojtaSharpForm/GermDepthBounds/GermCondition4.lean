module
public import P.VojtaSharpForm.GermDepthBounds.ArithmeticCondition
import P.VojtaSharpForm.GermDepthBounds.GermCoeProp

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition supportCoeff)

private def updateInProof_14 {σ : Type} (N : ℕ) (m : Option σ →₀ ℕ) : Option σ →₀ ℕ :=
  m.update none (N - m none)

private def mvPolynomialInProof_847 {σ : Type} (N : ℕ) (P : MvPolynomial (Option σ) ℤ) :
    MvPolynomial (Option σ) ℤ :=
  ∑ m ∈ P.support, monomial (updateInProof_14 N m) (P.coeff m)

private theorem updateEqSub {σ : Type} (N : ℕ) (m : Option σ →₀ ℕ) :
    updateInProof_14 N m none = N - m none := by
  classical
  simp [updateInProof_14, Finsupp.update_apply]

private theorem mIdentity_51 {σ : Type} {N : ℕ} {m m' : Option σ →₀ ℕ}
    (hm : m none ≤ N) (hm' : m' none ≤ N) (h : updateInProof_14 N m = updateInProof_14 N m') :
    m = m' := by
  classical
  ext o
  cases o with
  | none =>
    have := congrArg (· none) h
    simp only [updateEqSub] at this
    omega
  | some i =>
    have := congrArg (· (some i)) h
    simpa [updateInProof_14, Finsupp.update_apply] using this

private theorem updateLeSum {σ : Type} (N : ℕ) (m : Option σ →₀ ℕ) :
    ((updateInProof_14 N m).sum fun _ e => e) ≤ N + m.sum fun _ e => e := by
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl)]
  rw [updateEqSub]
  simp only [updateInProof_14, Finsupp.some_update_none]
  omega

private theorem updateEqProd {K σ : Type} [Field K] {N : ℕ} (f : K) (hf : f ≠ 0)
    (y : σ → K) (m : Option σ →₀ ℕ) (hm : m none ≤ N) :
    ((updateInProof_14 N m).prod fun o e => o.elim f⁻¹ y ^ e) * f ^ N =
      m.prod fun o e => o.elim f y ^ e := by
  rw [Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  rw [updateEqSub]
  simp only [updateInProof_14, Finsupp.some_update_none, Option.elim]
  obtain ⟨k, rfl⟩ : ∃ k, N = m none + k := ⟨N - m none, by omega⟩
  rw [Nat.add_sub_cancel_left, pow_add, inv_pow]
  field_simp

private theorem aevalIdentity_830 {K σ : Type} [Field K] {N : ℕ} (f : K) (hf : f ≠ 0) (y : σ → K)
    (P : MvPolynomial (Option σ) ℤ) (hP : P.totalDegree ≤ N) :
    aeval (fun o : Option σ => o.elim f⁻¹ y) (mvPolynomialInProof_847 N P) * f ^ N =
      aeval (fun o : Option σ => o.elim f y) P := by
  conv_rhs => rw [P.as_sum]
  rw [mvPolynomialInProof_847, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [aeval_monomial, aeval_monomial, mul_assoc,
    updateEqProd f hf y m ((Arithmetic.WittVectorMethod.NumberFieldSide.SupportTsubTsubApplyTheory.totalDegreeBound P hm none).trans hP)]

private theorem mvPolynomialEqCoeff_51 {σ : Type} {N : ℕ} (P : MvPolynomial (Option σ) ℤ)
    (hP : P.totalDegree ≤ N) {m : Option σ →₀ ℕ} (hm : m ∈ P.support) :
    (mvPolynomialInProof_847 N P).coeff (updateInProof_14 N m) = P.coeff m := by
  classical
  have hN : ∀ m' ∈ P.support, m' none ≤ N := fun m' hm' =>
    (Arithmetic.WittVectorMethod.NumberFieldSide.SupportTsubTsubApplyTheory.totalDegreeBound P hm' none).trans hP
  rw [mvPolynomialInProof_847, coeff_sum, Finset.sum_eq_single m]
  · simp
  · intro m' hm' hNeInProof
    rw [coeff_monomial, ite_eq_right_iff.mpr fun h => absurd h fun h => hNeInProof (mIdentity_51 (hN m' hm') (hN m hm) h)]
  · intro h; exact absurd hm h

private theorem mvPolynomialNeZero_68 {σ : Type} {N : ℕ} {P : MvPolynomial (Option σ) ℤ}
    (hP : P.totalDegree ≤ N) (h0 : P ≠ 0) : mvPolynomialInProof_847 N P ≠ 0 := by
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp h0)
  intro h
  have := mvPolynomialEqCoeff_51 P hP hm
  rw [h] at this
  exact mem_support_iff.mp hm (by simpa using this.symm)

private theorem sizeBound_14 (L : ℕ) : 2 * size L ≤ size (L + 1) := by
  have h2 := sizeBound_4 L
  have : size (L + 1) = size L * size L := by
    rw [size, size, pow_succ, pow_mul, sq]
  rw [this]
  exact Nat.mul_le_mul_right _ h2

private theorem sizeMvPolynomial_2 {σ : Type} {X L : ℕ} (hX : 1 ≤ X) {P : MvPolynomial (Option σ) ℤ}
    (hP : MatrixDerivationCondition X (size L) P) : MatrixDerivationCondition X (size (L + 1)) (mvPolynomialInProof_847 (size L) P) := by
  refine ⟨?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (totalDegree_monomial_le _ _).trans ((updateLeSum _ m).trans ?_)
    have := (le_totalDegree hm).trans hP.1
    have := sizeBound_14 L
    omega
  · refine (Arithmetic.WittVectorMethod.NumberFieldSide.SupportTsubTsubApplyTheory.supportCoeffBound _ _).trans ?_
    simp only [Arithmetic.WittVectorMethod.NumberFieldSide.SupportTsubTsubApplyTheory.supportCoeffLeNatAbs]
    exact hP.2.trans (Nat.pow_le_pow_right hX (sizeBound_2 (Nat.le_succ L)))

theorem germCondition_4 : GermCondition_12 := by
  intro F _ 𝒢 X L f hX hf hvalImpl
  obtain ⟨hA, P, hP0, hPs, hPe⟩ := hf
  by_cases h0 : f = 0
  · subst h0
    rw [inv_zero]
    refine ⟨𝒢.z.A.zero_mem, MvPolynomial.X none, X_ne_zero _,
      sizeInProof_2 hX le_rfl (Nat.one_le_iff_ne_zero.mpr (sizePos _).ne') (mvPolynomialInProof_245 hX none), ?_⟩
    simp
  · refine ⟨𝒢.isLocal f hA (hvalImpl h0), mvPolynomialInProof_847 (size L) P, mvPolynomialNeZero_68 hPs.1 hP0,
      sizeMvPolynomial_2 hX hPs, ?_⟩
    have := aevalIdentity_830 f h0 𝒢.T P hPs.1
    rw [hPe] at this
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ h0)

end Arithmetic.V.SharpForm
