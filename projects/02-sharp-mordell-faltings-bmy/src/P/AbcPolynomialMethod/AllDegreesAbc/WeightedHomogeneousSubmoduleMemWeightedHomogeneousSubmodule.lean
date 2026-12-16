import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticCondition

open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstantHAbcStatementCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

namespace IsWeightedHomogeneousOneWeightedTheory

section
variable {ι φ : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ) (τ : ι → ℝ)

def inlInr_46 (v : elimInr (fun _ : ArithmeticCarrier ι φ s => n)) : ℤ := ((inlInr_14 n k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)

def depInProof_18 : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)) where
  F x := (weightedHomogeneousSubmodule K (inlInr_46 (ι := ι) (φ := φ) (s := s) p n k τ) x).toAddSubgroup
  one := by
    change (1 : idealMvPowerSeries K _) ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_one _ _
  mul := by
    intro x y a b ha hb
    change _ ∈ weightedHomogeneousSubmodule K _ _ at ha hb ⊢
    rw [mem_weightedHomogeneousSubmodule] at ha hb ⊢
    exact ha.mul hb

theorem finsuppEqDep_3 (a : ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι φ s => n)) :
    Finsupp.weight (inlInr_46 p n k τ) a = (depInProof_3 p n k τ a : ℤ) := by
  rw [depInProof_3, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [inlInr_46]

theorem fMemSubmodule {F : idealMvPowerSeries K (fun _ : ArithmeticCarrier ι φ s => n)} {N : ℕ}
    (h : F ∈ (depInProof_18 p K n k τ).F N) : F ∈ submoduleInProof_111 p K n k τ N := by
  change F ∈ weightedHomogeneousSubmodule K _ _ at h
  rw [mem_weightedHomogeneousSubmodule] at h
  rw [submoduleInProof_111, mem_restrictSupport_iff]
  intro a ha
  have h' := h (mem_support_iff.1 ha)
  rw [finsuppEqDep_3] at h'
  exact_mod_cast h'

theorem depAevalIdentity (l : ArithmeticCarrier ι φ s) (m : ℕ) :
    WittVectorDegrees.AnalyticAtCondition (depInProof_18 p K n k τ) (inlInr_14 n k τ l) m (aevalIdentity p (fun _ : ArithmeticCarrier ι φ s => n) K l) := by
  intro j _
  simp only [aevalIdentity, WittVector.coeff_mk]
  split_ifs with h
  · change _ ∈ weightedHomogeneousSubmodule K _ _
    rw [mem_weightedHomogeneousSubmodule]
    convert isWeightedHomogeneous_X K (inlInr_46 p n k τ) (⟨(l, j), h⟩ : elimInr (fun _ : ArithmeticCarrier ι φ s => n)) using 1
    simp [inlInr_46]
  · exact zero_mem _

theorem finsuppWeight_9 (E : ℕ) (a : ι →₀ ℕ) (h : Finsupp.weight (zilberPinkHeightsIdentity n k τ) a ≤ E) :
    Finsupp.weight (inlInr_14 (φ := φ) (s := s) n k τ)
      (Finsupp.mapDomain Sum.inl a + Finsupp.single (aevalIff_5 : ArithmeticCarrier ι φ s) (E - Finsupp.weight (zilberPinkHeightsIdentity n k τ) a)) = E := by
  rw [map_add, Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul]), Finsupp.sum_single_index (by simp)]
  change (a.sum fun l c => c • zilberPinkHeightsIdentity n k τ l) + (E - Finsupp.weight (zilberPinkHeightsIdentity n k τ) a) • 1 = E
  rw [← Finsupp.weight_apply, smul_eq_mul, mul_one]
  omega

theorem supportEqFinsupp_2 (S : ArithmeticCarrier ι φ s →₀ ℕ) :
    ∑ v ∈ S.support, (S v : ℤ) * (inlInr_14 n k τ v : ℤ) = (Finsupp.weight (inlInr_14 n k τ) S : ℤ) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp
end

section
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} {m : ℕ}

theorem wittVector_34 (c : ℤ) : WittVectorDegrees.AnalyticAtCondition Φ 0 m (c : WittVector p S) := by
  refine Int.induction_on c ?_ ?_ ?_
  · rw [Int.cast_zero]; exact WittVectorDegrees.AnalyticAtCondition.aevalIff
  · intro i ih
    rw [Int.cast_add, Int.cast_one]
    exact (ih.add WittVectorDegrees.AnalyticAtCondition.ackMembership)
  · intro i ih
    rw [Int.cast_sub, Int.cast_one, sub_eq_add_neg]
    exact ih.add WittVectorDegrees.AnalyticAtCondition.ackMembership.existsCharZeroIsAlgClosed

theorem finsuppGtPow {σ : Type} (t : Finset σ) (f : σ → WittVector p S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ v ∈ t, WittVectorDegrees.AnalyticAtCondition Φ (γ v) m (f v)) :
    WittVectorDegrees.AnalyticAtCondition Φ (∑ v ∈ t, (e v : ℤ) * γ v) m (∏ v ∈ t, f v ^ e v) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact WittVectorDegrees.AnalyticAtCondition.ackMembership
  | insert v t hvImpl ih =>
    rw [Finset.prod_insert hvImpl, Finset.sum_insert hvImpl]
    exact ((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))
end

end IsWeightedHomogeneousOneWeightedTheory

open IsWeightedHomogeneousOneWeightedTheory in
theorem keyDep : MvPolynomialPrimeCondition_8 := by
  intro ι κ φ _ _ _ n s k τ ρ u p _ i j _
  apply fMemSubmodule
  have key : WittVectorDegrees.AnalyticAtCondition (depInProof_18 (ι := ι) (φ := φ) (s := s) p (ResidueGeometry.PrimeFieldClosure p) n k τ)
      (supportSup (zilberPinkHeightsIdentity n k τ) (ρ i) : ℤ) j (subfieldInProof_16 (s := s) p n k τ ρ u (Sum.inl i)) := by
    simp only [subfieldInProof_16, mvPolynomialInProof_53, hom]
    rw [map_sum]
    refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun a ha => ?_
    have hwt : Finsupp.weight (zilberPinkHeightsIdentity n k τ) a ≤ supportSup (zilberPinkHeightsIdentity n k τ) (ρ i) :=
      Finset.le_sup (f := fun a => Finsupp.weight (zilberPinkHeightsIdentity n k τ) a) ha
    rw [aeval_monomial, eq_intCast, Finsupp.prod]
    refine (wittVector_34 _ |>.mul (finsuppGtPow _ _ _ (fun v => (inlInr_14 n k τ v : ℤ))
      fun v _ => depAevalIdentity p _ n k τ v j)).of_eqImpl ?_
    rw [zero_add, supportEqFinsupp_2, finsuppWeight_9 (φ := φ) (s := s) n k τ _ a hwt]
  have h := key j le_rfl
  rw [Nat.cast_mul, Nat.cast_pow]
  exact h

end Arithmetic.E.ConstantHAbcStatementCondition
