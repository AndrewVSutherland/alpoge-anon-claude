import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticAllDegreesFormCondition3

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier aevalIff_5 zilberPinkHeightsIdentity inlInr_3 inlInr_14 supportMonomial_2 supportMonomial aevalIdentityInl_3 submoduleInProof_111 tendstoAtTop)

namespace ArithmeticAllDegreesFormCondition_14

variable {ι : Type} {s n k : ℕ} {p : ℕ} [Fact p.Prime]

theorem powBoundInProof_502 (hn : 0 < n) (τ : ι → ℝ) (E : ℕ) (a : ProjectiveVarietiesCondition (fun _ : ArithmeticCarrier ι Unit s => n))
    (h : asIdealEqP p (inlInr_3 n k τ) a ≤ E) : Arithmetic.E.ConstantHAbcStatementCondition.depInProof_3 p n k τ a ≤ p ^ (n - 1) * E := by
  have hom : ∀ t : ArithmeticCarrier ι Unit s, inlInr_3 n k τ t = (inlInr_14 n k τ t : ℝ) := by
    intro t
    rcases t with l | _ | _ <;> simp [inlInr_3, inlInr_14]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : (Arithmetic.E.ConstantHAbcStatementCondition.depInProof_3 p (m + 1) k τ a : ℝ) = (p : ℝ) ^ m * asIdealEqP p (inlInr_3 (m + 1) k τ) a := by
    simp only [Arithmetic.E.ConstantHAbcStatementCondition.depInProof_3, asIdealEqP, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hom, natDegreeBound]
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    field_simp
    ring
  have h' : (Arithmetic.E.ConstantHAbcStatementCondition.depInProof_3 p (m + 1) k τ a : ℝ) ≤ ((p ^ m * E : ℕ) : ℝ) := by
    rw [key]
    push_cast
    exact mul_le_mul_of_nonneg_left h (by positivity)
  simpa using (by exact_mod_cast h' : Arithmetic.E.ConstantHAbcStatementCondition.depInProof_3 p (m + 1) k τ a ≤ p ^ m * E)

theorem subfieldMembership_2 (hn : 0 < n) (τ : ι → ℝ) (N : ℕ) (F : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ArithmeticCarrier ι Unit s => n))
    (hF : ∀ a ∈ F.support, Arithmetic.E.ConstantHAbcStatementCondition.depInProof_3 p n k τ a ≤ N) :
    supportMonomial p (ResidueGeometry.PrimeFieldClosure p) n k hn τ N F ∈ submoduleInProof_111 p (ResidueGeometry.PrimeFieldClosure p) n k τ N := by
  refine Submodule.sum_mem _ fun a ha => ?_
  refine (MvPolynomial.mem_restrictSupport_iff _).2 fun b hb => ?_
  obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)
  show Arithmetic.E.ConstantHAbcStatementCondition.depInProof_3 p n k τ _ = N
  have h1 : Arithmetic.E.ConstantHAbcStatementCondition.depInProof_3 p n k τ (Finsupp.single (tendstoAtTop (ι := ι) (φ := Unit) (s := s) n hn) (N - Arithmetic.E.ConstantHAbcStatementCondition.depInProof_3 p n k τ a)) =
      N - Arithmetic.E.ConstantHAbcStatementCondition.depInProof_3 p n k τ a := by
    show Finsupp.weight (fun v : elimInr (fun _ : ArithmeticCarrier ι Unit s => n) => inlInr_14 n k τ v.1.1 * p ^ v.1.2)
      (Finsupp.single _ _) = _
    rw [Finsupp.weight_single, smul_eq_mul]
    show _ * (1 * p ^ 0) = _
    rw [pow_zero, mul_one, mul_one]
  have h2 := hF a ha
  rw [show Arithmetic.E.ConstantHAbcStatementCondition.depInProof_3 p n k τ (a + _) = Arithmetic.E.ConstantHAbcStatementCondition.depInProof_3 p n k τ a + Arithmetic.E.ConstantHAbcStatementCondition.depInProof_3 p n k τ _ from map_add _ _ _, h1]
  omega

end ArithmeticAllDegreesFormCondition_14

open ArithmeticAllDegreesFormCondition_14 in
theorem subInProof_92 : ArithmeticAllDegreesFormCondition_14 := by
  intro _ _ rpowNonneg_2 hEval argumentInProof_22 ι s n k hn τ p _ E P hP m z' mulRightInProof hzeroImpl
  set c : ResidueGeometry.PrimeFieldClosure p := (z' aevalIff_5).coeff 0 with hCEqAdd
  have hmcImpl : m.coeff 0 * c = 1 := by
    rw [hCEqAdd, ← WittVector.mul_coeff_zero, mulRightInProof, WittVector.one_coeff_zero]
  have hc : c ≠ 0 := by
    rintro h
    rw [h, mul_zero] at hmcImpl
    exact zero_ne_one hmcImpl
  have hcc : WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  set x : ArithmeticCarrier ι Unit s → WittVectorSubfieldCarrier p := fun l => WittVector.teichmuller p (c⁻¹ ^ inlInr_14 n k τ l) * z' l with hx
  have hxt : (x aevalIff_5).coeff 0 = 1 := by
    simp only [hx, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    rw [show inlInr_14 n k τ (aevalIff_5 : ArithmeticCarrier ι Unit s) = 1 from rfl, pow_one, ← hCEqAdd, inv_mul_cancel₀ hc]
  have hW := subfieldMembership_2 (k := k) hn τ (p ^ (n - 1) * E)
    (aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k τ P)
    fun a ha => powBoundInProof_502 hn τ E a (((Finsupp.mem_supported (ResidueGeometry.PrimeFieldClosure p) _).mp hP) ha)
  have h1 := rpowNonneg_2 ι s n k τ p _ _ hW z' c⁻¹
  have h0 : ev (ResidueGeometry.PrimeFieldClosure p) _ z' (supportMonomial p (ResidueGeometry.PrimeFieldClosure p) n k hn τ (p ^ (n - 1) * E)
      (aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k τ P)) = 0 := hzeroImpl
  rw [h0, mul_zero] at h1
  have h2 : ev (ResidueGeometry.PrimeFieldClosure p) _ x (aevalIdentityInl_3 (s := s) (φ := Unit) p (ResidueGeometry.PrimeFieldClosure p) n k τ P) = 0 := by
    rw [← hEval ι s n k hn τ p E _ x hxt]
    exact h1
  have hvImpl : (WittVector.teichmuller p c * m) * x aevalIff_5 = 1 := by
    simp only [hx]
    rw [show inlInr_14 n k τ (aevalIff_5 : ArithmeticCarrier ι Unit s) = 1 from rfl, pow_one,
      show WittVector.teichmuller p c * m * (WittVector.teichmuller p c⁻¹ * z' aevalIff_5) =
        (WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹) * (m * z' aevalIff_5) by ring, hcc, mulRightInProof, one_mul]
  rw [argumentInProof_22 ι s n k τ p P x _ hn hxt hvImpl] at h2
  refine Eq.trans ?_ h2
  refine congrArg (fun y => ev (ResidueGeometry.PrimeFieldClosure p) _ y P) (funext fun l => ?_)
  simp only [hx]
  rw [show inlInr_14 n k τ (Sum.inl l : ArithmeticCarrier ι Unit s) = zilberPinkHeightsIdentity n k τ l from rfl, map_pow,
    show (WittVector.teichmuller p c * m) ^ zilberPinkHeightsIdentity n k τ l *
        (WittVector.teichmuller p c⁻¹ ^ zilberPinkHeightsIdentity n k τ l * z' (Sum.inl l)) =
      (WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹) ^ zilberPinkHeightsIdentity n k τ l *
        (m ^ zilberPinkHeightsIdentity n k τ l * z' (Sum.inl l)) by ring, hcc, one_pow, one_mul]

end Arithmetic.AllDegreesForm.WeightedHomogenization
