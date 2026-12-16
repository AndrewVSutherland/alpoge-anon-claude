import P.NumberFieldHouses.WeightedWittVectors.PrimeCharPCondition
import P.NumberFieldHouses.WeightedWittVectors.FinsuppEquivFunOnFinite

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms.WittVectorWeights (supportFilter)
open Arithmetic.BinaryForms.WittVectorWeights.PrimeMvPolynomialCondition_4 (ElimInrCarrier supportSup_2 elimInProof_53 wittVectorMvPolynomial wittVectorMvPolynomial_2 mvPolynomialInProof_244 finsuppEquivFunOnFinite_3 mvPolynomialInProof_255
  weightEqPow finsuppIdentity_29 depBound prodMemSubmoduleDep_6 depMemSubmoduleDep)

namespace PrimeMvPolynomialCondition_4

section special
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ} {ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)}
  {w : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))} {c' : WittVector p K} {j₀ : Fin 5}

variable (p K m) in
def formallySmoothIsLocalRing (r : ℕ) (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) (w : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))) :
    MvPolynomial (ElimInrCarrier m) K →ₐ[K] idealMvPowerSeries K (arithmeticInProof_2 r m) :=
  aeval (Sum.elim (fun v => (aevalAevalIdentity p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)

theorem wittVectorIdentity_54 (l : Fin 2) :
    WittVector.truncate (m + 1)
        (Pt.map (formallySmoothIsLocalRing p K m r ρ w : MvPolynomial (ElimInrCarrier m) K →+* idealMvPowerSeries K (arithmeticInProof_2 r m)) (mvPolynomialInProof_244 p K m c' j₀) l) =
      WittVector.truncate (m + 1)
        ((![0, WittVector.map C c' * aevalAevalIdentity p K r m ρ j₀ * w] : Pt p (Fin 2) (idealMvPowerSeries K (arithmeticInProof_2 r m))) l) := by
  fin_cases l
  · simp [Pt.map, mvPolynomialInProof_244]
  · show WittVector.truncate (m + 1) (WittVector.map _ (WittVector.map C c' * wittVectorMvPolynomial p K m j₀ * wittVectorMvPolynomial_2 p K m)) =
      WittVector.truncate (m + 1) (WittVector.map C c' * aevalAevalIdentity p K r m ρ j₀ * w)
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> refine WittVectorDegrees.wittVectorIffCoeff.2 fun j hj => ?_
    · simp [formallySmoothIsLocalRing]
    · simp only [wittVectorMvPolynomial, formallySmoothIsLocalRing, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [wittVectorMvPolynomial_2, formallySmoothIsLocalRing, hj]

theorem wittVectorEqMonomial (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    ev K (depInProof 2 (m + 1)) (![0, WittVector.map C c' * aevalAevalIdentity p K r m ρ j₀ * w] : Pt p (Fin 2) (idealMvPowerSeries K (arithmeticInProof_2 r m)))
        (monomial I 1) =
      formallySmoothIsLocalRing p K m r ρ w (ev K (depInProof 2 (m + 1)) (mvPolynomialInProof_244 p K m c' j₀) (monomial I 1)) := by
  rw [subfieldIdentity, evalIdentity_5 (fun l => (wittVectorIdentity_54 l).symm)]

theorem monomialIdentity_7 (d : ElimInrCarrier m →₀ ℕ) :
    formallySmoothIsLocalRing p K m r ρ w (monomial d 1) =
      ev K (fun _ : Fin 5 => m + 1) (aevalAevalIdentity p K r m ρ) (monomial (finsuppEquivFunOnFinite_3 d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [formallySmoothIsLocalRing, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [finsuppEquivFunOnFinite_3]

theorem coeffMemFinsupp {Γ : ℝ} (hw : ∀ j ≤ m, w.coeff j ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (Γ * p ^ j / p ^ m))
    (d : ElimInrCarrier m →₀ ℕ) :
    ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) ∈
      submoduleDep p (arithmeticInProof_2 r m) K 1 (Γ * ((Finsupp.weight (elimInProof_53 p m) d : ℝ) / (p : ℝ) ^ m)) := by
  refine depBound (le_of_eq ?_)
    (prodMemSubmoduleDep_6 Finset.univ _ _ fun j _ => powMemDep (hw j (Nat.lt_succ_iff.1 j.2)) (d (Sum.inr j)))
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [elimInProof_53, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end special

section sumNeClosedBall
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m k : ℕ}
  {ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)} {w : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))} {c' : WittVector p K}
  {j₀ : Fin 5}

theorem monomialMembership {d : ElimInrCarrier m →₀ ℕ} (h1 : 1 ≤ asIdealEqP p 1 (finsuppEquivFunOnFinite_3 d)) (hk : asIdealEqP p 1 (finsuppEquivFunOnFinite_3 d) ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (aevalAevalIdentity p K r m ρ) (monomial (finsuppEquivFunOnFinite_3 d) 1) ∈ submoduleInProof_76 p K r m k ρ := by
  refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact h1
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact hk

theorem wittVectorMemAdd {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (Γ * p ^ j / p ^ m)) (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1)))
    (h1 : 1 ≤ asIdealEqP p 1 I) (hID : asIdealEqP p 1 I ≤ D') (hD' : D' ≤ k) {Q : idealMvPowerSeries K (arithmeticInProof_2 r m)}
    (hQ : Q ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (Λ * (D' - asIdealEqP p 1 I))) :
    Q * ev K (depInProof 2 (m + 1))
        (![0, WittVector.map C c' * aevalAevalIdentity p K r m ρ j₀ * w] : Pt p (Fin 2) (idealMvPowerSeries K (arithmeticInProof_2 r m))) (monomial I 1) ∈
      submoduleInProof_76 p K r m k ρ * submoduleDep p (arithmeticInProof_2 r m) K 1 ((Λ + Γ) * D') := by
  have hrel := mvPolynomialInProof_255 (K := K) (w := supportSup_2 p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j) (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero) c' j₀
  have hValuedStrictBound := mvPolynomialInProof_255 (K := K) (w := elimInProof_53 p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero) (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j) c' j₀
  rw [wittVectorEqMonomial, (ev K (depInProof 2 (m + 1)) (mvPolynomialInProof_244 p K m c' j₀) (monomial I 1)).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hm : monomial d ((ev K (depInProof 2 (m + 1)) (mvPolynomialInProof_244 p K m c' j₀) (monomial I 1)).coeff d) =
      (ev K (depInProof 2 (m + 1)) (mvPolynomialInProof_244 p K m c' j₀) (monomial I 1)).coeff d • monomial d (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have hdegImpl : asIdealEqP p 1 (finsuppEquivFunOnFinite_3 d) = asIdealEqP p 1 I := by rw [finsuppIdentity_29, weightEqPow hrel I hd]
  have hWittVector_5 := coeffMemFinsupp hw d
  rw [weightEqPow hValuedStrictBound I hd] at hWittVector_5
  rw [hm, map_smul, monomialIdentity_7, mul_smul_comm,
    show Q * (ev K (fun _ : Fin 5 => m + 1) (aevalAevalIdentity p K r m ρ) (monomial (finsuppEquivFunOnFinite_3 d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) =
      ev K (fun _ : Fin 5 => m + 1) (aevalAevalIdentity p K r m ρ) (monomial (finsuppEquivFunOnFinite_3 d) 1) *
        ((∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) * Q) by ring]
  refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul (monomialMembership (hdegImpl ▸ h1) (hdegImpl ▸ hID.trans hD'))
    (depBound ?_ (mulMemDep hWittVector_5 hQ)))
  nlinarith [degreeNonneg (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) I]

end sumNeClosedBall

end PrimeMvPolynomialCondition_4

open PrimeMvPolynomialCondition_4 in
theorem wittVector_29 : PrimeMvPolynomialCondition_4 := by
  intro p _ K _ r m k ρ j₀ c' P x w D' Λ Γ hP hD' hΛ hΓ hx hw
  rw [aevalIdentity_10 x _ P (subset_refl _), supportFilter,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => asIdealEqP p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  have h1 : 1 ≤ asIdealEqP p 1 I := not_lt.1 (Finset.mem_filter.1 hI).2
  by_cases hID : asIdealEqP p 1 I ≤ D'
  · exact wittVectorMemAdd hΛ hΓ hw I h1 hID hD'
      (depMemSubmoduleDep (fun _ => rfl) hΛ x (fun v => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (depMembership I hP))
  · have hzeroImpl : D p K I P = 0 := by
      refine MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
      have h : asIdealEqP p 1 a ≤ D' - asIdealEqP p 1 I := depMembership I hP ha
      rw [not_le] at hID
      linarith [degreeNonneg (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) a]
    rw [hzeroImpl, map_zero, zero_mul]
    exact zero_mem _

end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
