import P.MilnorWoodMethod.HolomorphicFormNorms.SeparableIffMvPolynomial
import P.MilnorWoodMethod.HolomorphicFormNorms.ExistsExistsRightInvTag

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.FormsL2Norm
open GenusImpl PointedCurveAlgebra
open Hyperbolic (Space)

def derivationInProof_2 {P : Type} (S : Subalgebra ℂ (P → ℂ)) (p : P) : S →+* ℂ :=
  (Pi.evalRingHom (fun _ => ℂ) p).comp S.val.toRingHom

theorem subringMembershipMemForms (isHomogeneousIdentity : SpaceContinuousOnCondition) {g : ℕ} {C : MvPolynomialPolynomialConstBallData ℂ g} (hC : C.IsAdmissibleImpl) (i : Fin g) : subringMembership C i ∈ formsImpl C.ring :=
  ((isHomogeneousIdentity g C hC).2.1 _).2 (by simp [(isHomogeneousIdentity g C hC).1])

theorem latticeLeSubmodule (e : DegreeMvPolynomialCondition) (isHomogeneousIdentity : SpaceContinuousOnCondition) (du : AddSubgroupRangeConditionCondition) {g : ℕ} (hg : 0 < g) {P : Type}
    (S : Subalgebra ℂ (P → ℂ)) {G : Finset ℕ} {C : P → MvPolynomialPolynomialConstBallData ℂ g}
    (hC : ∀ p, (C p).IsAdmissibleImpl ∧ (C p).SubMatrixLowRelEqCases ∧ (C p).cardLeDistBound = G) (hc : ∀ j w, (fun p => (C p).c j w) ∈ S) :
    ∃ (u : P → ComputableIrreducibleCondition (2 * g) (4 * g - 1)) (E : S[X]) (Q : Fin g → S[X]) (N : Fin g → Fin (2 * g) → S[X]),
      (∀ i, (fun p => (u p).1 i) ∈ S) ∧ ∀ p, ∃ (φ f : (C p).ring) (a : Fin g → (C p).ring) (D : ℂ[X]),
        CoeffConditionCondition φ f (u p) ∧ (∀ i, SubmoduleFinrankBoundCondition φ (a i) D (subringMembership (C p) i)) ∧ (∃ T, E.eval₂ (derivationInProof_2 S p) T ≠ 0) ∧
        ∀ T, E.eval₂ (derivationInProof_2 S p) T ≠ 0 → ((u p).F T).Separable ∧ ∀ i, (Q i).eval₂ (derivationInProof_2 S p) T ≠ 0 ∧
          ∀ w ∈ pts φ T, (∑ j, (N i j).eval₂ (derivationInProof_2 S p) T * w f ^ (j : ℕ)) / (Q i).eval₂ (derivationInProof_2 S p) T =
            w (a i) / D.eval T := by
  rcases isEmpty_or_nonempty P with hP | hP
  · have hS : ∀ F : P → ℂ, F ∈ S := fun F => Subsingleton.elim 0 F ▸ S.zero_mem
    exact ⟨isEmptyElim, 0, 0, 0, fun _ => hS _, fun p => isEmptyElim p⟩
  have hk : 0 < 2 * g := by omega
  obtain ⟨u, hu₁, hu₂, -, hu⟩ := e.arithmeticCondition_11 g (2 * g) (4 * g - 1) P S G C 0 0 hk le_rfl (by omega)
    (fun p => ⟨(hC p).1, (hC p).2.2⟩) hc (fun _ => S.zero_mem) fun _ => S.zero_mem
  obtain ⟨C₀, hV, hmapImpl⟩ := e.family g P S G C (fun p => ⟨(hC p).1, (hC p).2.2⟩) hc
  obtain rfl : C = fun p => C₀.map (derivationInProof_2 S p) := funext fun p => (hmapImpl p).symm
  let φ (p : P) : (C₀.map (derivationInProof_2 S p)).ring := ⟨_, subsetAdjoinMem _ (2 * g)⟩
  let f (p : P) : (C₀.map (derivationInProof_2 S p)).ring := ⟨_, subsetAdjoinMem _ (2 * g + 1)⟩
  have hplImpl : ∀ p, CoeffConditionCondition (φ p) (f p) (u p) := fun p =>
    (hu p (φ p) (f p) (by simp [shift, φ]) (by simp [shift, f]) _).2 rfl
  let b : Fin (4 * g - 1) → S := fun i => ⟨_, hu₂ i⟩
  let D : S[X] := X ^ (4 * g - 1) + ∑ i, Polynomial.C (b i) * X ^ (i : ℕ)
  have hD : ∀ p, D.map (derivationInProof_2 S p) = orderEqLeadingCoeff (u p).2 := fun p => by
    simp only [D, orderEqLeadingCoeff, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
    rfl
  have hA := fun p => e.arithmeticCondition_3.1 g _ (hC p).1
  have hrep : ∀ i p, ∃ a, SubmoduleFinrankBoundCondition (φ p) a (D.map (derivationInProof_2 S p)) (subringMembership (C₀.map (derivationInProof_2 S p)) i) := fun i p =>
    ((du _ g _ (φ p) (f p) _ (hA p) hk (hplImpl p).1 (hplImpl p).2.1).1 (subringMembershipMemForms isHomogeneousIdentity (hC p).1 i).2).1 _
      (hD p ▸ (hplImpl p).2.2.2)
  choose a ha using hrep
  have hunit : IsUnit ((2 * g : ℕ) : S) := by
    rw [← map_natCast (algebraMap ℂ S)]
    exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 hk.ne')).map _
  have hinj : ∀ r, (∀ p, derivationInProof_2 S p r = 0) → r = 0 := fun r hr => Subtype.ext (_root_.funext hr)
  choose a₀ hmem hlift using fun i => existsExistsRightInvTag e.leadingInProof hinj hV hunit D i φ (a i) (fun p => (hC p).2.1.1) (ha i)
  obtain ⟨c, -, hF⟩ := e.arithmeticCondition_18 g (2 * g) (4 * g - 1) hk
  choose I Q N hQ using fun i => hF S C₀ _ _ (fun _ => a₀ i) hV (subsetAdjoinMem _ _) (subsetAdjoinMem _ _)
    (coeffCondition_3 e.leadingInProof hV le_rfl) (coeffCondition_3 e.leadingInProof hV (Nat.le_succ _)) fun _ => hmem i
  obtain ⟨E, hE⟩ := separableIffMvPolynomial hk fun i => (⟨_, hu₁ i⟩ : S)
  refine ⟨u, E * D, fun i => Q i * D, fun i => N i ⟨0, hk⟩, hu₁, fun p => ?_⟩
  obtain ⟨hsep, hdegImpl⟩ := (e.leadingInProof_2 _ g _ (φ p) (f p) (hA p) hk (hplImpl p).1 (hplImpl p).2.1).2.2.2 _ (u p) (hplImpl p).2.2.1
  have hEImpl := fun T => hE (derivationInProof_2 S p) _ (u p) T rfl (hdegImpl T).2.1
  refine ⟨φ p, f p, fun i => a i p, _, hplImpl p, fun i => ha i p, ?_, fun T hT => ?_⟩
  · obtain ⟨T, hT, hT'⟩ := (hsep.and
      ((orderEqLeadingCoeff (u p).2).finite_setOfPred_isRoot (monicInProof_2 _).ne_zero).compl_mem_cofinite).exists
    refine ⟨T, ?_⟩
    rw [eval₂_mul, ← eval_map (p := D), hD]
    exact mul_ne_zero ((hEImpl T).2 hT) hT'
  · rw [eval₂_mul, mul_ne_zero_iff, hEImpl] at hT
    refine ⟨hT.1, fun i => ?_⟩
    obtain ⟨-, h0, hw⟩ := hQ i (derivationInProof_2 S p) (φ p) (f p) (fun _ => a i p) (u p) rfl rfl (fun _ => hlift i p) (hplImpl p) T hT.1
    rw [eval₂_mul]
    refine ⟨mul_ne_zero h0 hT.2, fun w hw' => ?_⟩
    rw [← hw w hw', mul_div_mul_left _ _ h0, eval_map]

end Arithmetic.MilnorWood.FormsL2Norm
