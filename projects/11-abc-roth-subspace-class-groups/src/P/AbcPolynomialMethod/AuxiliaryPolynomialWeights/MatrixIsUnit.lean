import P.AbcPolynomialMethod.AuxiliaryPolynomialWeights.PrimeCharPCondition
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem depEqFinsupp {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing
    S] [Algebra K S]
    (x : S) (z : Pt p ι S) (a : ProjectiveVarietiesCondition dep) :
    ev K dep (fun l => WittVector.teichmuller p x * z l) (monomial a 1) =
      x ^ Finsupp.weight (fun v : elimInr dep => p ^ v.1.2) a * ev K dep z (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, WittVectorDegrees.wittVectorEqCoeff, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]

private theorem finsuppEqPow_6 {ι : Type} {m : ℕ} (a : ProjectiveVarietiesCondition fun _ : ι => m + 1) :
    (Finsupp.weight (fun v : elimInr (fun _ : ι => m + 1) => p ^ v.1.2) a : ℝ) = asIdealEqP p 1 a * (p :
        ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [asIdealEqP]
  | add a b ha hb =>
    have h1 : Finsupp.weight (fun v : elimInr (fun _ : ι => m + 1) => p ^ v.1.2) (a + b) =
        Finsupp.weight (fun v : elimInr (fun _ : ι => m + 1) => p ^ v.1.2) a +
          Finsupp.weight (fun v : elimInr (fun _ : ι => m + 1) => p ^ v.1.2) b := map_add _ _ _
    have h2 : asIdealEqP p 1 (a + b) = asIdealEqP p 1 a + asIdealEqP p 1 b := map_add _ _ _
    rw [h1, h2, Nat.cast_add, ha, hb]
    ring
  | single v k =>
    simp only [asIdealEqP, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, natDegreeBound, Pi.one_apply, one_mul]
    push_cast
    field_simp
    ring

private theorem wittVectorIdentity_19 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (w :
    Pt p ι S)
    (c : WittVector p K) :
    WittVector.map (ev K dep w : idealMvPowerSeries K dep →+* S) (WittVector.map (C : K →+* idealMvPowerSeries K dep) c) =
      WittVector.map (algebraMap K S) c := by
  ext n
  simp only [WittVector.map_coeff]
  exact (ev K dep w).commutes (c.coeff n)

theorem addIdentity_449 {m N : ℕ} (A : Matrix (Fin N) (Fin N) (WittVector p K)) {S :
    Type} [CommRing S]
    [Algebra K S] (w z : Pt p (Fin N) S)
    (hw : ∀ l, ∑ j, WittVector.map (algebraMap K S) (A l j) * w j = z l) (P : idealMvPowerSeries K fun _ : Fin N =>
        m + 1) :
    ev K (fun _ : Fin N => m + 1) w (ev K (fun _ : Fin N => m + 1) (wittVectorAevalIdentity p K m N A) P) =
      ev K (fun _ : Fin N => m + 1) z P := by
  rw [subfieldIdentity (ev K (fun _ : Fin N => m + 1) w)]
  refine DFunLike.congr_fun (evalIdentity_5 fun l => ?_) P
  show WittVector.truncate (m + 1) (WittVector.map (ev K (fun _ : Fin N => m + 1) w : idealMvPowerSeries K _ →+* S)
      (∑ j, WittVector.map (C : K →+* idealMvPowerSeries K fun _ : Fin N => m + 1) (A l j) * aevalIdentity p (fun _ : Fin N
          => m + 1) K j)) =
    WittVector.truncate (m + 1) (z l)
  rw [← hw l, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, map_mul, wittVectorIdentity_19]
  congr 1
  exact wittVectorIdentity_2 (K := K) (dep := fun _ : Fin N => m + 1) w j

private theorem wittVectorIdentity_113 {N : ℕ} {A B : Matrix (Fin N) (Fin N) (WittVector p K)} (hAB :
    A * B = 1)
    {S : Type} [CommRing S] [Algebra K S] (z : Pt p (Fin N) S) (l : Fin N) :
    ∑ j, WittVector.map (algebraMap K S) (A l j) * ∑ k, WittVector.map (algebraMap K S) (B j
        k) * z k = z l := by
  have h1 : ∀ j, WittVector.map (algebraMap K S) (A l j) * ∑ k, WittVector.map (algebraMap K S) (B
      j k) * z k =
      ∑ k, WittVector.map (algebraMap K S) (A l j * B j k) * z k := by
    intro j
    simp only [Finset.mul_sum, map_mul, mul_assoc]
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
  have h2 : ∀ k, ∑ j, WittVector.map (algebraMap K S) (A l j * B j k) * z k =
      WittVector.map (algebraMap K S) ((A * B) l k) * z k := by
    intro k
    rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun k _ => h2 k, hAB]
  simp [Matrix.one_apply, apply_ite (WittVector.map (algebraMap K S)), ite_mul]
end

theorem keySupport_2 : PrimeSubmoduleDepCondition := by
  intro p _ K _ N m P γ hP
  have key : ∀ a ∈ P.support,
      (Finsupp.weight (fun v : elimInr (fun _ : Fin N => m + 1) => p ^ v.1.2) a : ℝ) = γ * (p :
          ℝ) ^ m := by
    intro a ha
    have hd : asIdealEqP p 1 a = γ := by
      rw [submoduleDep_2, mem_restrictSupport_iff] at hP
      exact hP (Finset.mem_coe.2 ha)
    rw [finsuppEqPow_6, hd]
  refine ⟨⌊γ * (p : ℝ) ^ m⌋₊, fun hP0 => ?_, fun S _ _ z x => ?_⟩
  · obtain ⟨a, ha⟩ : P.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1
      hP0)
    rw [← key a ha, Nat.floor_natCast]
  · have hW : ∀ a ∈ P.support,
        Finsupp.weight (fun v : elimInr (fun _ : Fin N => m + 1) => p ^ v.1.2) a = ⌊γ * (p :
            ℝ) ^ m⌋₊ := by
      intro a ha
      rw [← key a ha, Nat.floor_natCast]
    have hz : ∀ a ∈ P.support,
        ev K (fun _ : Fin N => m + 1) (fun i => WittVector.teichmuller p x * z i) (monomial a
            (P.coeff a)) =
          x ^ ⌊γ * (p : ℝ) ^ m⌋₊ * ev K (fun _ : Fin N => m + 1) z (monomial a (P.coeff a)) := by
      intro a ha
      have hm : (monomial a (P.coeff a) : idealMvPowerSeries K fun _ : Fin N => m +
          1) = P.coeff a • monomial a 1 := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [hm, map_smul, map_smul, depEqFinsupp, hW a ha, mul_smul_comm]
    conv_lhs => rw [P.as_sum]
    conv_rhs => rw [P.as_sum]
    rw [map_sum, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl hz

theorem matrixIsUnit : PrimeCharPCondition_30 := by
  intro p _ K _ _ m N matrixInProof_20 hdetImpl S _ _ z P
  have hu : IsUnit matrixInProof_20.det := WittVector.isUnit_of_coeff_zero_ne_zero _ hdetImpl
  exact addIdentity_449 matrixInProof_20⁻¹ _ z (wittVectorIdentity_113 (Matrix.nonsing_inv_mul matrixInProof_20 hu) z) P

end ExplicitBounds.SubspaceTheorem
