import P.MilnorWoodMethod.LaurentPlaneModels.Isomorphic

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

variable {g k d : ℕ}

def ShiftCondition_2 (C : MvPolynomialPolynomialConstBallData ℂ g) (a : Fin k → ℂ) (a' : Fin (k + 1) → ℂ) (u : ComputableIrreducibleCondition k d) : Prop :=
  ∀ φ f : C.ring, φ.1 = shift C k a → f.1 = shift C (k + 1) a' → CoeffConditionCondition φ f u

theorem shiftEqA {R : Type} [CommRing R] (C : MvPolynomialPolynomialConstBallData R g) (k : ℕ) : shift C k 0 = C.f k := by
  simp [shift]

theorem separableIffDiscr (b : Fin d → ℂ) : (orderEqLeadingCoeff b).Separable ↔ (orderEqLeadingCoeff b).discr ≠ 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h : orderEqLeadingCoeff b = C 1 := by simp [orderEqLeadingCoeff]
    rw [h, discr_C]
    simp [separable_one]
  · have hm := monicInProof_2 b
    have hpos : 0 < (orderEqLeadingCoeff b).degree := natDegree_pos_iff_degree_pos.1 (by rw [natDegreeEqD]; exact hd)
    rw [separable_def, ← isUnit_resultant_iff_isCoprime hm, isUnit_iff_ne_zero, natDegree_derivative,
      resultant_deriv hpos, hm.leadingCoeff]
    simp

theorem CardInjectiveSupportMonomialPrimes.logBound_8 (cl : CardInjectiveSupportMonomialPrimes) {R : Type} [CommRing R] {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) (hk : 2 * g ≤ k)
    (a : Fin k → R) : ∃ φ : C.ring, φ.1 = shift C k a ∧ CoeffCondition_2 k φ.1 := by
  obtain ⟨h₁, h₂⟩ := ((cl g R C hC).2.2.2.1 k hk (shift C k a)).2 ⟨a, rfl⟩
  exact ⟨⟨_, h₁⟩, rfl, h₂⟩

theorem SubalgebraIsAdmissibleCondition.existsElimInrSubring (pf : SubalgebraIsAdmissibleCondition) {P : Type} {O : Set P} (hO : O.Nonempty) (S : Subalgebra ℂ (P → ℂ))
    (hS : ∀ F ∈ S, ∀ F', EqOn F F' O → F' ∈ S) {G : Finset ℕ} {C : P → MvPolynomialPolynomialConstBallData ℂ g} {a : P → Fin k → ℂ}
    {a' : P → Fin (k + 1) → ℂ} (hk : 0 < k) (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k)
    (hC : ∀ p ∈ O, (C p).IsAdmissibleImpl ∧ (C p).cardLeDistBound = G) (hc : ∀ j w, (fun p => (C p).c j w) ∈ S)
    (ha : ∀ j, (fun p => a p j) ∈ S) (ha' : ∀ j, (fun p => a' p j) ∈ S) :
    ∃ u : P → ComputableIrreducibleCondition k d, (∀ i, (fun p => (u p).1 i) ∈ S) ∧ (∀ i, (fun p => (u p).2 i) ∈ S) ∧
      (fun p => (orderEqLeadingCoeff (u p).2).discr) ∈ S ∧ ∀ p ∈ O, ShiftCondition_2 (C p) (a p) (a' p) (u p) := by
  classical
  obtain ⟨p₀, hp₀⟩ := hO
  obtain ⟨u, h₁, h₂, h₃, h₄⟩ := pf g k d P S G (fun p => if p ∈ O then C p else C p₀) a a' hk hg hd
    (fun p => by
      by_cases hp : p ∈ O
      · simpa [hp] using hC p hp
      · simpa [hp] using hC p₀ hp₀)
    (fun j w => hS _ (hc j w) _ fun p hp => by simp [hp]) ha ha'
  refine ⟨u, h₁, h₂, h₃, fun p hp => ?_⟩
  have h : ShiftCondition_2 (if p ∈ O then C p else C p₀) (a p) (a' p) (u p) := fun φ f hφ hf => (h₄ p φ f hφ hf _).2 rfl
  simpa only [hp, ↓reduceIte] using h

theorem ShiftCondition_2.isomorphicImpl (cl : CardInjectiveSupportMonomialPrimes) (pf : SubalgebraIsAdmissibleCondition) {C : MvPolynomialPolynomialConstBallData ℂ g} (hC : C.IsAdmissibleImpl) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) {a : Fin k → ℂ} {a' : Fin (k + 1) → ℂ} {u v : ComputableIrreducibleCondition k d}
    (hu : ShiftCondition_2 C a a' u) (hvImpl : ShiftCondition_2 C a a' v) : u = v := by
  obtain ⟨φ, hφ, -⟩ := cl.logBound_8 hC hg a
  obtain ⟨f, hf, -⟩ := cl.logBound_8 hC (hg.trans k.le_succ) a'
  obtain ⟨w, -, -, -, hw⟩ := pf g k d Unit ⊤ C.cardLeDistBound (fun _ => C) (fun _ => a) (fun _ => a') hk hg hd
    (fun _ => ⟨hC, rfl⟩) (fun _ _ => Algebra.mem_top) (fun _ => Algebra.mem_top) fun _ => Algebra.mem_top
  rw [(hw () φ f hφ hf u).1 (hu φ f hφ hf), (hw () φ f hφ hf v).1 (hvImpl φ f hφ hf)]

def mvPolynomialInProof_789 (k : ℕ) : MvPolynomial (Fin k) ℂ →ₐ[ℂ] (Fin k → ℂ) → ℂ :=
  AlgHom.pi fun a => MvPolynomial.aeval a

theorem ShiftCondition_2.logBoundLeSuccEq (cl : CardInjectiveSupportMonomialPrimes) (pf : SubalgebraIsAdmissibleCondition) {C : MvPolynomialPolynomialConstBallData ℂ g} (hC : C.IsAdmissibleImpl) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) {a : Fin k → ℂ} {a' a'' : Fin (k + 1) → ℂ} {u v : ComputableIrreducibleCondition k d}
    (hu : ShiftCondition_2 C a a' u) (hvImpl : ShiftCondition_2 C a a'' v) : u.2 = v.2 := by
  obtain ⟨f, hf, -⟩ := cl.logBound_8 hC (hg.trans k.le_succ) a'
  have h : ShiftCondition_2 C a a'' (v.1, u.2) := fun φ f' hφ hf' =>
    have h := hvImpl φ f' hφ hf'
    ⟨h.1, h.2.1, h.2.2.1, (hu φ f hφ hf).2.2.2⟩
  exact (Prod.ext_iff.1 (h.isomorphicImpl cl pf hC hk hg hd hvImpl)).2

theorem separableIffMvPolynomial (cl : CardInjectiveSupportMonomialPrimes) (pf : SubalgebraIsAdmissibleCondition) {C : MvPolynomialPolynomialConstBallData ℂ g} (hC : C.IsAdmissibleImpl) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) : ∃ Q : MvPolynomial (Fin k) ℂ, ∀ (a : Fin k → ℂ) (a' : Fin (k + 1) → ℂ)
      (u : ComputableIrreducibleCondition k d), ShiftCondition_2 C a a' u → ((orderEqLeadingCoeff u.2).Separable ↔ MvPolynomial.eval a Q ≠ 0) := by
  have hconst : ∀ c : ℂ, (fun _ => c) ∈ (mvPolynomialInProof_789 k).range := fun c =>
    (mvPolynomialInProof_789 k).range.algebraMap_mem c
  have hX : ∀ j, (fun p : Fin k → ℂ => p j) ∈ (mvPolynomialInProof_789 k).range := fun j =>
    (AlgHom.mem_range _).2 ⟨MvPolynomial.X j, funext fun p => MvPolynomial.aeval_X p j⟩
  obtain ⟨w, -, -, hQ, hw⟩ := pf.existsElimInrSubring (O := univ) ⟨0, trivial⟩ (mvPolynomialInProof_789 k).range
    (fun F hF F' h => (eqOn_univ _ _).1 h ▸ hF) (G := C.cardLeDistBound)
    (C := fun _ => C) (a := fun p => p) (a' := fun _ => 0) hk hg hd (fun _ _ => ⟨hC, rfl⟩)
    (fun j w => hconst (C.c j w)) hX fun _ => hconst 0
  obtain ⟨Q, hQ⟩ := (AlgHom.mem_range _).1 hQ
  refine ⟨Q, fun a a' u hu => ?_⟩
  have h : MvPolynomial.aeval a Q = (orderEqLeadingCoeff (w a).2).discr := congrFun hQ a
  rw [hu.logBoundLeSuccEq cl pf hC hk hg hd (hw a trivial), separableIffDiscr, ← h, MvPolynomial.aeval_eq_eval]

theorem ShiftCondition_2.isIntegrallyClosedIff (cl : CardInjectiveSupportMonomialPrimes) (existsCastSubmatrix : IsAdmissibleSubalgebraCondition) (nm : SubalgebraIsIntegrallyClosed_2) {C : MvPolynomialPolynomialConstBallData ℂ g} (hC : C.IsAdmissibleImpl)
    (hk : 0 < k) (hg : 2 * g ≤ k) {a : Fin k → ℂ} {a' : Fin (k + 1) → ℂ} {u : ComputableIrreducibleCondition k d} (hu : ShiftCondition_2 C a a' u) :
    u.SubMatrixLowRelEqCases ↔ IsIntegrallyClosed C.ring := by
  obtain ⟨φ, hφ, -⟩ := cl.logBound_8 hC hg a
  obtain ⟨f, hf, -⟩ := cl.logBound_8 hC (hg.trans k.le_succ) a'
  exact (nm C.ring g k d φ f u (existsCastSubmatrix.1 g C hC) hk (hu φ f hφ hf)).1

end Arithmetic.MilnorWood.PointedCurveAlgebra
