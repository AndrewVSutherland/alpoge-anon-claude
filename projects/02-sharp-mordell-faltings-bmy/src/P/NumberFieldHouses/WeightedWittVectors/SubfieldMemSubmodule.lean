import P.NumberFieldHouses.WeightedWittVectors.Truncate
import P.NumberFieldHouses.WeightedWittVectors.FinsuppEquivFunOnFinite

noncomputable section
namespace Arithmetic.Flat.One
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField modularFormCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms
open Arithmetic.BinaryForms.WittVectorWeights (supportFilter)
open Arithmetic.BinaryForms.WittVectorWeights.PrimeMvPolynomialCondition_4 (ElimInrCarrier supportSup_2 elimInProof_53 wittVectorMvPolynomial wittVectorMvPolynomial_2 mvPolynomialInProof_244 finsuppEquivFunOnFinite_3 mvPolynomialInProof_255
  weightEqPow finsuppIdentity_29 depBound prodMemSubmoduleDep_6 depMemSubmoduleDep)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

namespace PrimeSubfieldCondition_9

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} {m k : ℕ} {y w : WittVector p (idealMvPowerSeries K (truncateInProof ι m))}

private def formallySmoothIsLocalRing (y w : WittVector p (idealMvPowerSeries K (truncateInProof ι m))) : MvPolynomial (ElimInrCarrier m) K →ₐ[K] idealMvPowerSeries K (truncateInProof ι m) :=
  aeval (Sum.elim (fun v => y.coeff v.1.2) fun j => w.coeff j)

private theorem wittVectorEqMonomial (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    ev K (depInProof 2 (m + 1)) (![0, y * w] : Pt p (Fin 2) (idealMvPowerSeries K (truncateInProof ι m))) (monomial I 1) =
      formallySmoothIsLocalRing y w (ev K (depInProof 2 (m + 1)) (mvPolynomialInProof_244 p K m 1 0) (monomial I 1)) := by
  rw [subfieldIdentity]
  refine DFunLike.congr_fun (evalIdentity_5 fun l => ?_) _
  fin_cases l
  · simp [Pt.map, mvPolynomialInProof_244]
  · show WittVector.truncate (m + 1) (y * w) =
      WittVector.truncate (m + 1) (WittVector.map _ (WittVector.map C 1 * wittVectorMvPolynomial p K m 0 * wittVectorMvPolynomial_2 p K m))
    rw [map_one, one_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) ?_ ?_ <;> refine (WittVectorDegrees.wittVectorIffCoeff.2 fun j hj => ?_).symm
    · simp only [wittVectorMvPolynomial, formallySmoothIsLocalRing, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [wittVectorMvPolynomial_2, formallySmoothIsLocalRing, hj]

private theorem monomialIdentity_7 (d : ElimInrCarrier m →₀ ℕ) :
    formallySmoothIsLocalRing y w (monomial d 1) = ev K (fun _ : Fin 5 => m + 1) (fun _ => y) (monomial (finsuppEquivFunOnFinite_3 d) 1) *
      ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [formallySmoothIsLocalRing, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [finsuppEquivFunOnFinite_3]

private theorem coeffMemFinsupp {Γ : ℝ} (hw : ∀ j ≤ m, w.coeff j ∈ submoduleDep p (truncateInProof ι m) K 1 (Γ * p ^ j / p ^ m))
    (d : ElimInrCarrier m →₀ ℕ) :
    ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) ∈
      submoduleDep p (truncateInProof ι m) K 1 (Γ * ((Finsupp.weight (elimInProof_53 p m) d : ℝ) / (p : ℝ) ^ m)) := by
  refine depBound (le_of_eq ?_)
    (prodMemSubmoduleDep_6 Finset.univ _ _ fun j _ => powMemDep (hw j (Nat.lt_succ_iff.1 j.2)) (d (Sum.inr j)))
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [elimInProof_53, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem depMemFinsupp (ρ : Pt p κ (idealMvPowerSeries K (truncateInProof ι m))) (i₀ : κ) {a : ProjectiveVarietiesCondition fun _ : Fin 5 => m + 1}
    (h1 : 1 ≤ asIdealEqP p 1 a) (hk : asIdealEqP p 1 a ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (fun _ => ρ i₀) (monomial a 1) ∈ submoduleInProof_15 p K (m + 1) k ρ := by
  let f : elimInr (fun _ : Fin 5 => m + 1) → elimInr fun _ : κ => m + 1 := fun v => ⟨(i₀, v.1.2), v.2⟩
  have hdegImpl : asIdealEqP p 1 (a.mapDomain f) = asIdealEqP p 1 a := by
    rw [asIdealEqP, asIdealEqP, Finsupp.weight_apply, Finsupp.weight_apply]
    exact Finsupp.sum_mapDomain_index (h := fun v c => c • ((1 : κ → ℝ) v.1.1 * natDegreeBound p v)) (fun _ => zero_smul _ _)
      fun _ _ _ => add_smul _ _ _
  refine ⟨monomial (a.mapDomain f) 1, Submodule.mem_inf.2 ⟨fun b hb => ?_, fun b hb => ?_⟩, ?_⟩
  · rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    exact h1.trans hdegImpl.ge
  · rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
    exact hdegImpl.le.trans hk
  · rw [AlgHom.toLinearMap_apply, ← rename_monomial, ev, ev, aeval_rename]
    rfl

private theorem wittVectorMemAdd (ρ : Pt p κ (idealMvPowerSeries K (truncateInProof ι m))) (i₀ : κ) {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ submoduleDep p (truncateInProof ι m) K 1 (Γ * p ^ j / p ^ m)) (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1)))
    (h1 : 1 ≤ asIdealEqP p 1 I) (hID : asIdealEqP p 1 I ≤ D') (hD' : D' ≤ k) {Q : idealMvPowerSeries K (truncateInProof ι m)}
    (hQ : Q ∈ submoduleDep p (truncateInProof ι m) K 1 (Λ * (D' - asIdealEqP p 1 I))) :
    Q * ev K (depInProof 2 (m + 1)) (![0, ρ i₀ * w] : Pt p (Fin 2) (idealMvPowerSeries K (truncateInProof ι m))) (monomial I 1) ∈
      submoduleInProof_15 p K (m + 1) k ρ * submoduleDep p (truncateInProof ι m) K 1 ((Λ + Γ) * D') := by
  have hrel := mvPolynomialInProof_255 (K := K) (w := supportSup_2 p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j) (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero)
    (1 : WittVector p K) 0
  have hValuedStrictBound := mvPolynomialInProof_255 (K := K) (w := elimInProof_53 p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero) (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j)
    (1 : WittVector p K) 0
  rw [wittVectorEqMonomial, (ev K (depInProof 2 (m + 1)) (mvPolynomialInProof_244 p K m 1 0) (monomial I 1)).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hm : monomial d ((ev K (depInProof 2 (m + 1)) (mvPolynomialInProof_244 p K m 1 0) (monomial I 1)).coeff d) =
      (ev K (depInProof 2 (m + 1)) (mvPolynomialInProof_244 p K m 1 0) (monomial I 1)).coeff d • monomial d (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have hdegImpl : asIdealEqP p 1 (finsuppEquivFunOnFinite_3 d) = asIdealEqP p 1 I := by rw [finsuppIdentity_29, weightEqPow hrel I hd]
  have hWittVector_5 := coeffMemFinsupp hw d
  rw [weightEqPow hValuedStrictBound I hd] at hWittVector_5
  rw [hm, map_smul, monomialIdentity_7, mul_smul_comm, mul_comm Q, mul_assoc]
  refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul
    (depMemFinsupp ρ i₀ (hdegImpl ▸ h1) (hdegImpl ▸ hID.trans hD')) (depBound ?_ (mulMemDep hWittVector_5 hQ)))
  nlinarith [degreeNonneg (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) I]

end

theorem subfieldMemSubmodule_2 {p : ℕ} [Fact p.Prime] {ι κ : Type} {m k : ℕ} (ρ : κ → MvPolynomial ι ℤ) (i₀ : κ)
    (P : idealMvPowerSeries (PrimeFieldClosure p) (depInProof 2 (m + 1))) (x : Pt p (Fin 2) (ExpSymSubmoduleValuationSubringData p (m + 1) ι)) (w : WittVector p (ExpSymSubmoduleValuationSubringData p (m + 1) ι))
    (D' Λ Γ : ℝ) (hP : P ∈ submoduleDep p _ (PrimeFieldClosure p) 1 D') (hD' : D' ≤ k) (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hx : ∀ i, ∀ j ≤ m, (x i).coeff j ∈ submoduleDep p (truncateInProof ι m) (PrimeFieldClosure p) 1 (Λ * p ^ j / p ^ m))
    (hw : ∀ j ≤ m, w.coeff j ∈ submoduleDep p (truncateInProof ι m) (PrimeFieldClosure p) 1 (Γ * p ^ j / p ^ m)) :
    ev (PrimeFieldClosure p) _ (x + ![0, Flat.symbol p (m + 1) (ρ i₀) * w]) P -
        supportFilter p (PrimeFieldClosure p) m P x ![0, Flat.symbol p (m + 1) (ρ i₀) * w] ∈
      submoduleInProof_15 p (PrimeFieldClosure p) (m + 1) k (fun i => Flat.symbol p (m + 1) (ρ i)) * submoduleDep p (truncateInProof ι m) (PrimeFieldClosure p) 1 ((Λ + Γ) * D') := by
  rw [aevalIdentity_10 x _ P (subset_refl _), supportFilter,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => asIdealEqP p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  have h1 : 1 ≤ asIdealEqP p 1 I := not_lt.1 (Finset.mem_filter.1 hI).2
  by_cases hID : asIdealEqP p 1 I ≤ D'
  · exact wittVectorMemAdd (fun i => Flat.symbol p (m + 1) (ρ i)) i₀ hΛ hΓ hw I h1 hID hD'
      (depMemSubmoduleDep (fun _ => rfl) hΛ x (fun v => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (depMembership I hP))
  · have hzeroImpl : D p (PrimeFieldClosure p) I P = 0 := by
      refine MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
      have h : asIdealEqP p 1 a ≤ D' - asIdealEqP p 1 I := depMembership I hP ha
      rw [not_le] at hID
      linarith [degreeNonneg (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) a]
    rw [hzeroImpl, map_zero, zero_mul]
    exact zero_mem _

end PrimeSubfieldCondition_9
end Arithmetic.Flat.One
