module

public import P.AbcPolynomialMethod.WittCellGeometry.CellGeometry
public import P.AbcPolynomialMethod.WittCellGeometry.DepOnFinset

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.InvEqUEqTheory
open FiniteMassSubmoduleSystem SubmoduleSystem MvPolynomial

section depInProof_18
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι : Type} (G : SubalgebraEndIdemSupportIdentityData M ι)

theorem tEqSupport_2 (t : M.toSubmoduleSystem.subalgebraEnd) :
    t = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, G.π h' * t * G.π h := by
  have h1 : ∑ h ∈ G.π.support, G.π h = 1 := G.total
  simp only [← Finset.mul_sum, ← Finset.sum_mul, h1, one_mul, mul_one]

theorem tEqZero_5 {t : M.toSubmoduleSystem.subalgebraEnd} (h : ∀ h' h, G.π h' * t * G.π h = 0) : t = 0 := by
  rw [tEqSupport_2 G t]
  simp [h]

theorem mulDistinct_12 {a b : M.toSubmoduleSystem.subalgebraEnd} {h' h : ι} (hNeInProof : G.π h' * (a * b) * G.π h ≠ 0) :
    ∃ k, G.π h' * a * G.π k ≠ 0 ∧ G.π k * b * G.π h ≠ 0 := by
  have h1 : ∑ k ∈ G.π.support, G.π k = 1 := G.total
  have e : G.π h' * (a * b) * G.π h =
      ∑ k ∈ G.π.support, G.π h' * a * G.π k * (G.π k * b * G.π h) := by
    conv_lhs => rw [← mul_one a, ← h1]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_lhs => rw [← G.idem k]
    simp only [mul_assoc]
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e ▸ hNeInProof)
  exact ⟨k, left_ne_zero_of_mul hk, right_ne_zero_of_mul hk⟩

theorem mulIdentity_182 {t : M.toSubmoduleSystem.subalgebraEnd} {S S' : Set ι}
    (hS : ∀ h' h, G.π h' * t * G.π h ≠ 0 → (h ∈ S ↔ h' ∈ S')) :
    t * G.degreeOfEqMinpoly S = G.degreeOfEqMinpoly S' * t := by
  classical
  have key : ∀ (s : Set ι) i, G.degreeOfEqMinpoly (s ∩ {i}) = if i ∈ s then G.π i else 0 := by
    intro s i
    split_ifs with hi
    · rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hi), G.inlIdentitySumEqSingleEq]
    · rw [Set.inter_singleton_eq_empty.2 hi]
      simp [SubalgebraEndIdemSupportIdentityData.degreeOfEqMinpoly, Finsupp.sum]
  refine sub_eq_zero.1 (tEqZero_5 G fun i' i => ?_)
  have e1 : G.degreeOfEqMinpoly S * G.π i = if i ∈ S then G.π i else 0 := by
    rw [← G.inlIdentitySumEqSingleEq i, G.mulEqInter, key, G.inlIdentitySumEqSingleEq]
  have e2 : G.π i' * G.degreeOfEqMinpoly S' = if i' ∈ S' then G.π i' else 0 := by
    rw [← G.inlIdentitySumEqSingleEq i', G.mulEqInter, Set.inter_comm, key, G.inlIdentitySumEqSingleEq]
  have e : G.π i' * (t * G.degreeOfEqMinpoly S - G.degreeOfEqMinpoly S' * t) * G.π i =
      G.π i' * t * (G.degreeOfEqMinpoly S * G.π i) - G.π i' * G.degreeOfEqMinpoly S' * t * G.π i := by
    simp only [mul_sub, sub_mul, mul_assoc]
  have := hS i' i
  rw [e, e1, e2]
  split_ifs <;> simp_all
end depInProof_18

variable {B : Type} [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {c : ℕ}
  (w : SubReadSurjReadData M j c)

abbrev aevalEqRange (l r : M.toSubmoduleSystem.subalgebraEnd) : M.toSubmoduleSystem.subalgebraEnd →ₗ[intermediateFieldAlgebraicClosure p] M.toSubmoduleSystem.subalgebraEnd :=
  LinearMap.mulRight (intermediateFieldAlgebraicClosure p) r ∘ₗ LinearMap.mulLeft (intermediateFieldAlgebraicClosure p) l

theorem mulIdentity_65 (l r a : M.toSubmoduleSystem.subalgebraEnd) : aevalEqRange l r a = l * a * r := rfl

theorem invEqInrLe {ε : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)} {h h' : B → ℕ}
    (hNeInProof : w.G.π h' * (w.U ε)⁻¹.1 * w.G.π h ≠ 0) (β : B) :
    h β ≤ h' β := by
  by_contra hlt
  refine hNeInProof ?_
  rw [show (w.U ε)⁻¹.1 = polynomialMvPolynomial_3 ε w.optionEquivLeftCoeff from w.inv_eq ε, ← mulIdentity_65, ← Submodule.mem_bot (intermediateFieldAlgebraicClosure p)]
  refine nMembership_3 _ (fun I => ?_) ε
  rw [Submodule.mem_bot, mulIdentity_65]
  by_contra hI
  have := w.hom I h h' (Or.inr hI) β
  have hp : 0 < p ^ j β := pow_pos (Fact.out : p.Prime).pos _
  nlinarith [not_le.1 hlt]

def scalarColumnImage (I : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j)) :
    WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) →₀ WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) →₀ M.toSubmoduleSystem.subalgebraEnd :=
  ∑ a ∈ w.optionEquivLeftCoeff.support, ∑ b ∈ w.co.support,
    shift p a (monomial (b + I) (1 : intermediateFieldAlgebraicClosure p)) (w.optionEquivLeftCoeff a * w.co b)

theorem scalarColumnImageEqAdd (I : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j)) (ξ ε : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) :
    polynomialMvPolynomial_3 ξ (polynomialMvPolynomial_3 ε (scalarColumnImage w I)) = valuationStrictBound (ξ + ε) I • ((w.U ξ)⁻¹ * w.U (ξ + ε)).1 := by
  rw [Units.val_mul, w.inv_eq, w.U_eq]
  simp only [scalarColumnImage, map_sum, shiftEqDep, valuationStrictBound, idealSpan, WittCoordinatePolynomials.val, Finsupp.sum, Finset.sum_mul_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [smul_mul_smul_comm, smul_smul,
    show monomial (b + I) (1 : intermediateFieldAlgebraicClosure p) = monomial b 1 * monomial I 1 by rw [monomial_mul, one_mul],
    map_mul]
  ring_nf

theorem powIdentity_104 {I J I' : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j)} {h h' : B → ℕ}
    (hNeInProof : w.G.π h' * scalarColumnImage w I J I' * w.G.π h ≠ 0) (β : B) :
    h' β * p ^ j β + WittCoordinatePolynomials.mapDomainEqDegree p I β =
      h β * p ^ j β + WittCoordinatePolynomials.mapDomainEqDegree p I' β + WittCoordinatePolynomials.mapDomainEqDegree p J β := by
  simp only [scalarColumnImage, Finsupp.finset_sum_apply, Finset.mul_sum, Finset.sum_mul] at hNeInProof
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hNeInProof
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  have hs : shift p a (monomial (b + I) (1 : intermediateFieldAlgebraicClosure p)) (w.optionEquivLeftCoeff a * w.co b) J I' ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_mul] at hb
    exact hb rfl
  have e := congrFun (addIdentity_200 hs) β
  rw [addIdentity_15] at e
  simp only [Pi.add_apply] at e
  rw [shiftEqMonomial, mul_smul_comm, smul_mul_assoc] at hb
  obtain ⟨k, h1, h2⟩ := mulDistinct_12 w.G (right_ne_zero_of_smul hb)
  have := w.hom a k h' (Or.inr h1) β
  have := w.hom b h k (Or.inl h2) β
  linarith

theorem scalarColumnImageEqZero {I I' : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j)} {β : B}
    (hI : WittCoordinatePolynomials.mapDomainEqDegree p I β + c * p ^ j β < WittCoordinatePolynomials.mapDomainEqDegree p I' β)
    (J : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j)) : scalarColumnImage w I J I' = 0 := by
  have key : ∀ ε, (polynomialMvPolynomial_3 ε (scalarColumnImage w I)) I' = 0 := fun ε => by
    refine (Units.mul_right_eq_zero (w.U ε)⁻¹).1 (tEqZero_5 w.G fun h' h => ?_)
    by_cases hc : h β + c < h' β
    · refine coeffEqZero_2 (p := p)
        (aevalEqRange (w.G.π h') (w.G.π h) ∘ₗ .mulLeft (intermediateFieldAlgebraicClosure p) (w.U ε)⁻¹.1) (fun ξ => ?_) I'
      show w.G.π h' * (_ * polynomialMvPolynomial_3 ξ _) * w.G.π h = 0
      rw [scalarColumnImageEqAdd, mul_smul_comm, mul_smul_comm, smul_mul_assoc, ← Units.val_mul, ← mul_assoc,
        w.castGtDistinct ξ ε h h' β hc, smul_zero]
    · refine (Submodule.mem_bot _).1 (nMembership_3 (aevalEqRange (w.G.π h') (w.G.π h) ∘ₗ
        .mulLeft (intermediateFieldAlgebraicClosure p) (w.U ε)⁻¹.1 ∘ₗ Finsupp.lapply I') (fun J' => ?_) ε)
      refine (Submodule.mem_bot _).2 (by_contra fun hNeInProof => ?_)
      obtain ⟨k, h1, h2⟩ := mulDistinct_12 w.G hNeInProof
      have e1 := Nat.mul_le_mul_right (p ^ j β) (invEqInrLe w h1 β)
      have e2 := Nat.mul_le_mul_right (p ^ j β) (not_lt.1 hc)
      have := powIdentity_104 w h2 β
      rw [add_mul] at e2
      linarith
  exact coeffEqZero_2 (p := p) (Finsupp.lapply (R := intermediateFieldAlgebraicClosure p) I') key J

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry.InvEqUEqTheory
