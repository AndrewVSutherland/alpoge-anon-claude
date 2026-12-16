import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech
import P.PointedCurveHeights.PointedCurveNormalForms.AddMembership
import P.PointedCurveHeights.PointedCurveNormalForms.SubsetAdjoin
import P.PointedCurveHeights.PointedCurveNormalForms.ToFunAdditive

noncomputable section

open scoped LaurentSeries TensorProduct

namespace Arithmetic.MilnorWood.PlaneCurves.StepProofs.IsDomainIsIntegrallyClosedCondition_2.LiftTmulBaseChangeTheory
open GenusImpl GenusImpl.NormalForms CoeffNsmulSingleZeroMulEqSmulTheory GenusImpl.NormalForms.MetricBallTheory.IsAlgClosedIsAdmissibleCondition.SingleZeroMulEqSmulLiftTmulTheory

private theorem mvPolynomialIdentity_10 {R : Type} [CommRing R] {g : ℕ} {D : MvPolynomialPolynomialConstBallData R g} (hD : D.IsAdmissibleImpl) {L : Type}
    [Field L] (ψ : D.ring →+* L) :
    ∃ χ : (D.map (ψ.comp (algebraMap R D.ring))).ring →ₐ[L] L,
      ∀ x : D.ring, χ (toFunAdditive D (ψ.comp (algebraMap R D.ring)) x) = ψ x := by
  set ρ : R →+* L := ψ.comp (algebraMap R D.ring) with hρ
  let _ : Algebra R L := ρ.toAlgebra
  let _ : Algebra R (D.map ρ).ring := ((algebraMap L (D.map ρ).ring).comp ρ).toAlgebra
  have : IsScalarTower R L (D.map ρ).ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ : D.ring →ₐ[R] (D.map ρ).ring :=
    { toFunAdditive D ρ with
      commutes' := fun r => by
        apply Subtype.ext
        show (algebraMap R R⸨X⸩ r).map ρ = algebraMap L L⸨X⸩ (ρ r)
        rw [algebraMapEqHahnSeries, BaseChange.singleIdentity_28, algebraMapEqHahnSeries] }
  let e₀ : L ⊗[R] D.ring →ₐ[L] (D.map ρ).ring :=
    Algebra.TensorProduct.lift (Algebra.ofId L _) φ fun _ _ => Commute.all _ _
  let traceEnd := Algebra.TensorProduct.basis L (valuationEqOne_4 hD)
  have hvImpl : ∀ i, e₀ (traceEnd i) = ⟨(D.map ρ).f i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ := fun i => by
    rw [Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul, powIdentity_66]
    rfl
  have hli : LinearIndependent L fun i => e₀ (traceEnd i) := by
    have h := linearIndependentSubsetAdjoin (BaseChange.isAdmissibleInProof_2 ρ hD)
    have heq : (fun i : {l : ℕ // l ∉ D.cardLeDistBound} => e₀ (traceEnd i)) = subsetAdjoin_2 (D.map ρ) :=
      funext fun i => by rw [hvImpl]; rfl
    rw [heq]
    exact h
  have hinj : Function.Injective e₀ := by
    have heq : e₀.toLinearMap = (Finsupp.linearCombination L fun i => e₀ (traceEnd i)) ∘ₗ traceEnd.repr.toLinearMap :=
      traceEnd.ext fun i => by simp
    have h2 : Function.Injective ((Finsupp.linearCombination L fun i => e₀ (traceEnd i)) ∘ₗ traceEnd.repr.toLinearMap) :=
      (show Function.Injective (Finsupp.linearCombination L fun i => e₀ (traceEnd i)) from hli).comp
        traceEnd.repr.injective
    rw [← heq] at h2
    exact h2
  have hsurj : Function.Surjective e₀ := by
    intro w
    have hle : (D.map ρ).ring ≤ e₀.range.map (D.map ρ).ring.val := by
      apply Algebra.adjoin_le
      rintro _ ⟨j, rfl⟩
      exact ⟨φ ⟨D.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩,
        ⟨1 ⊗ₜ ⟨D.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩, by simp [e₀]⟩, rfl⟩
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hle w.2
    exact ⟨t, Subtype.ext ht⟩
  let e := AlgEquiv.ofBijective e₀ ⟨hinj, hsurj⟩
  let finiteIndexInProof_55 : D.ring →ₐ[R] L := { ψ with commutes' := fun _ => rfl }
  let μ : L ⊗[R] D.ring →ₐ[L] L := Algebra.TensorProduct.lift (Algebra.ofId L L) finiteIndexInProof_55 fun _ _ => Commute.all _ _
  refine ⟨μ.comp e.symm.toAlgHom, fun x => ?_⟩
  have hx : toFunAdditive D ρ x = e (1 ⊗ₜ x) := by
    show toFunAdditive D ρ x = e₀ (1 ⊗ₜ x)
    simp [e₀, φ]
  rw [AlgHom.comp_apply, hx]
  simp [μ, finiteIndexInProof_55]

private theorem mvPolynomialIdentity_107 {R A L : Type} [CommRing R] [CommRing A] [Algebra R A] [CommRing L]
    (ψ : A →+* L) (v : Fin 2 → A) (Q : MvPolynomial (Fin 2) R) :
    ψ (MvPolynomial.aeval v Q) = MvPolynomial.eval (ψ ∘ v) (MvPolynomial.map (ψ.comp (algebraMap R A)) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem aevalIdentity_40 (hC : TopIntSmulSubData) {R : Type} [CommRing R] {g : ℕ} {D : MvPolynomialPolynomialConstBallData R g}
    (hD : D.IsAdmissibleImpl) (hg : 0 < g) (hs : IsUnit (small g : R)) (hdisc : D.IsAlgClosedCondition fun _ : Unit => (1 : R))
    (F : (Fin (4 * g + 1) → Fin ((4 * g + 2) ^ 4 + 1)) → (Fin (4 * g) → Fin ((4 * g + 2) ^ 4 + 1)) →
      MvPolynomial (Fin 2) R)
    (hF : ∀ t u, MvPolynomialAevalCondition_4 (4 * g + 1) (4 * g) (arithmeticGenus_2 D t) (addMembership_3 D u) (F t u))
    {L : Type} [Field L] [IsAlgClosed L] (ψ : D.ring →+* L) :
    ∃ t u, ψ (MvPolynomial.aeval ![(⟨arithmeticGenus_2 D t, addMemFMembershipMem t⟩ : D.ring), ⟨addMembership_3 D u, addMembershipMembership u⟩]
        (MvPolynomial.pderiv 1 (F t u))) ≠ 0 := by
  have hunit : ∀ k : ℕ, 0 < k → k ≤ (4 * g + 2) ^ 4 → IsUnit (k : R) := by
    intro k hk hkN
    obtain ⟨c, hc⟩ := Nat.dvd_factorial hk hkN
    have h : IsUnit ((small g : ℕ) : R) := hs
    rw [small, hc, Nat.cast_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have hCoeffLeN : 4 * g + 1 ≤ (4 * g + 2) ^ 4 := by
    have : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
    omega
  have hNlt : ∀ i j : Fin ((4 * g + 2) ^ 4 + 1), ((i : ℕ) : L) = ((j : ℕ) : L) → i = j := by
    have key : ∀ i j : Fin ((4 * g + 2) ^ 4 + 1), (i : ℕ) < j → ((i : ℕ) : L) ≠ ((j : ℕ) : L) := by
      intro i j hij heq
      have h2 : IsUnit ((ψ.comp (algebraMap R D.ring)) ((j - i : ℕ) : R)) :=
        (hunit (j - i) (by omega) (by omega)).map _
      rw [map_natCast, Nat.cast_sub hij.le, heq, sub_self] at h2
      exact not_isUnit_zero h2
    intro i j hij
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact absurd hij (key i j h)
    · exact Fin.ext h
    · exact absurd hij.symm (key j i h)
  have hF' : ∀ t u, MvPolynomialAevalCondition_4 (4 * g + 1) (4 * g) (arithmeticGenus_2 (D.map (ψ.comp (algebraMap R D.ring))) t)
      (addMembership_3 (D.map (ψ.comp (algebraMap R D.ring))) u)
      (MvPolynomial.map (ψ.comp (algebraMap R D.ring)) (F t u)) := fun t u => by
    rw [← baseChangeMapAddEq, ← addMembershipIdentity]
    exact mvPolynomialInProof_220 _ (hF t u)
  have hnorm : IsIntegrallyClosed (D.map (ψ.comp (algebraMap R D.ring))).ring :=
    (hdisc L (ψ.comp (algebraMap R D.ring))).1 ⟨(), by simp⟩
  rw [HSRCoeffSingleOfNeTheory.isIntegrallyClosedIffMvPolynomial hC.strictValuation hC.extensionsInProof_3
    (BaseChange.isAdmissibleInProof_2 _ hD) hg hNlt hCoeffLeN _ hF'] at hnorm
  obtain ⟨χ, hχ⟩ := mvPolynomialIdentity_10 hD ψ
  obtain ⟨t, u, htu⟩ := hnorm χ
  refine ⟨t, u, ?_⟩
  have hy : χ ⟨arithmeticGenus_2 (D.map (ψ.comp (algebraMap R D.ring))) t, addMemFMembershipMem t⟩ = ψ ⟨arithmeticGenus_2 D t, addMemFMembershipMem t⟩ := by
    rw [← hχ]
    congr 1
    exact Subtype.ext (baseChangeMapAddEq _ D t).symm
  have hz : χ ⟨addMembership_3 (D.map (ψ.comp (algebraMap R D.ring))) u, addMembershipMembership u⟩ = ψ ⟨addMembership_3 D u, addMembershipMembership u⟩ := by
    rw [← hχ]
    congr 1
    exact Subtype.ext (addMembershipIdentity _ D u).symm
  rw [hy, hz, MvPolynomial.pderiv_map] at htu
  have hvImpl : ![ψ ⟨arithmeticGenus_2 D t, addMemFMembershipMem t⟩, ψ ⟨addMembership_3 D u, addMembershipMembership u⟩] =
      ψ ∘ ![(⟨arithmeticGenus_2 D t, addMemFMembershipMem t⟩ : D.ring), ⟨addMembership_3 D u, addMembershipMembership u⟩] := by
    funext i
    fin_cases i <;> rfl
  rwa [hvImpl, ← mvPolynomialIdentity_107] at htu

theorem mvPolynomialEqTop (hC : TopIntSmulSubData) {R : Type} [CommRing R] {g : ℕ} {D : MvPolynomialPolynomialConstBallData R g}
    (hD : D.IsAdmissibleImpl) (hg : 0 < g) (hs : IsUnit (small g : R)) (hdisc : D.IsAlgClosedCondition fun _ : Unit => (1 : R))
    (F : (Fin (4 * g + 1) → Fin ((4 * g + 2) ^ 4 + 1)) → (Fin (4 * g) → Fin ((4 * g + 2) ^ 4 + 1)) →
      MvPolynomial (Fin 2) R)
    (hF : ∀ t u, MvPolynomialAevalCondition_4 (4 * g + 1) (4 * g) (arithmeticGenus_2 D t) (addMembership_3 D u) (F t u)) :
    Ideal.span (Set.range fun l : (Fin (4 * g + 1) → Fin ((4 * g + 2) ^ 4 + 1)) ×
        (Fin (4 * g) → Fin ((4 * g + 2) ^ 4 + 1)) =>
      MvPolynomial.aeval ![(⟨arithmeticGenus_2 D l.1, addMemFMembershipMem l.1⟩ : D.ring), ⟨addMembership_3 D l.2, addMembershipMembership l.2⟩]
        (MvPolynomial.pderiv 1 (F l.1 l.2))) = ⊤ := by
  by_contra htop
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ htop
  let _ : Field (D.ring ⧸ m) := Ideal.Quotient.field m
  obtain ⟨t, u, htu⟩ := aevalIdentity_40 hC hD hg hs hdisc F hF
    ((algebraMap (D.ring ⧸ m) (AlgebraicClosure (D.ring ⧸ m))).comp (Ideal.Quotient.mk m))
  apply htu
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span ⟨(t, u), rfl⟩)),
    map_zero]

end Arithmetic.MilnorWood.PlaneCurves.StepProofs.IsDomainIsIntegrallyClosedCondition_2.LiftTmulBaseChangeTheory
