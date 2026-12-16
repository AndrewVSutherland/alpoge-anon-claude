import P.AbcPolynomialMethod.BinaryFormAbc.BetaWittVector2
import P.AbcPolynomialMethod.BinaryFormAbc.DepMulLe
import P.AbcPolynomialMethod.BinaryFormAbc.FinsuppEquivFunOnFinite

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms.WittVectorWeights (depAevalIdentity_2)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem wittVectorMemSubmoduleDep (r m q : ℕ) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K)
    (v : Fin q) : (wittVector_14 p K r m g₀ θ v).coeff 0 ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (q / p ^ m) := by
  have hu : ∀ l, (aevalIdentity p (arithmeticInProof_2 r m) K l).coeff 0 ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (1 / p ^ m) :=
      fun l => by
    simpa using Arithmetic.BinaryForms.WittVectorWeights.PrimeDepCondition.aevalIdentityMemDep (ω := 1) m l rfl 0 (Nat.zero_le m)
  have hf : ∀ u ∈ Finset.univ.erase v, (aevalIdentity p (arithmeticInProof_2 r m) K IhCases.valuationEqSubring).coeff 0 -
      C ((θ u).coeff 0) * (aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4).coeff 0 ∈ submoduleDep p (arithmeticInProof_2 r m) K 1
          (1 / p ^ m) :=
    fun u _ => sub_mem (hu _)
      (by simpa using mulMemDep (Arithmetic.BinaryForms.WittVectorWeights.PrimeDepCondition.depMembership_5 ((θ u).coeff 0)) (hu _))
  have hprodImpl := Arithmetic.BinaryForms.WittVectorWeights.PrimeDepCondition_9.prodMemDep_3 (Finset.univ.erase v) _
      (fun _ => 1) _ hf
  simp only [pow_one, Nat.cast_one, one_mul, Finset.sum_const, nsmul_eq_mul] at hprodImpl
  rw [← WittVector.constantCoeff_apply]
  simp only [wittVector_14, map_mul, map_prod, map_sub, WittVector.constantCoeff_apply,
      WittVector.map_coeff]
  refine Arithmetic.BinaryForms.WittVectorWeights.PrimeDepCondition.depBound ?_
    (mulMemDep (Arithmetic.BinaryForms.WittVectorWeights.PrimeDepCondition.depMembership_5 (g₀.coeff 0)) hprodImpl)
  have hcard : ((Finset.univ.erase v).card : ℝ) ≤ q := by
    exact_mod_cast (Finset.card_erase_le).trans (by simp)
  have hpmImpl : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [zero_add, ← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right hcard hpmImpl.le

theorem wittVectorCoeff (hP : PrimeWittVectorCondition_14) (hH : PrimeMvPolynomialCondition_4) : PrimeWittVectorCondition_3 := by
  intro p _ K _ r m k q g₀ θ v ρ j₀ c' Y w P N₀ D Λ Γ hw hG hMvPolynomialEqZero_2 hN hValueEqZero_19 hΛ hΓ hx0 hx1 hNatDegreeIdentity_11
  set y := wittVector_14 p K r m g₀ θ v with hy
  set c := y.coeff 0 ^ (m + 1) with hc
  set x : Pt p (Fin 2) (idealMvPowerSeries K (arithmeticInProof_2 r m)) :=
    ![WittVector.teichmuller p c * aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4,
      WittVector.map C (θ v) * (WittVector.teichmuller p c * aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4) +
          Y * w] with hx
  set e : Pt p (Fin 2) (idealMvPowerSeries K (arithmeticInProof_2 r m)) :=
      ![0, WittVector.map C c' * aevalAevalIdentity p K r m ρ j₀ * w] with he
  have evalEqNatDegree : c ^ N₀ * ev K _ (aevalIdentity_29 p K r m) P = ev K _ (x + e) P := by
    rw [← depAevalIdentity_2 p K (depInProof 2 (m + 1)) _ (aevalIdentity_29 p K r m) c N₀ P hMvPolynomialEqZero_2]
    refine congrArg (fun f => f P) (evalIdentity_5 (K := K) (dep := depInProof 2 (m + 1))
      (z := fun l => WittVector.teichmuller p c * aevalIdentity_29 p K r m l) (z' := x + e) ?_)
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [x, e, aevalIdentity_29, Pi.add_apply, Matrix.cons_val_zero, add_zero]
    · have hs := hP p K r m q g₀ θ v w hw
      rw [hG, ← hy, ← hc] at hs
      simp only [x, e, aevalIdentity_29, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show depInProof 2 (m + 1) 1 = m + 1 from rfl, hs]
      exact congrArg (WittVector.truncate (m + 1)) (by ring)
  have hpowImpl : y.coeff 0 ^ (p ^ m * ((m + 1) * D)) = c ^ (p ^ m * D - N₀) * c ^ N₀ := by
    rw [← pow_add, Nat.sub_add_cancel hN, hc, ← pow_mul]
    ring_nf
  have hAddBound_17 := hH p K r m k ρ j₀ c' P x w D Λ Γ
    (Arithmetic.BinaryForms.WittVectorWeights.PrimeWittVectorCondition_3.pMemSubmoduleDep_3 hMvPolynomialEqZero_2 hN) hValueEqZero_19 hΛ hΓ
    (by intro i; fin_cases i; exacts [hx0, hx1]) hNatDegreeIdentity_11
  have hFinrankIntermediateField : c ^ (p ^ m * D - N₀) ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 ((m + 1) * q * D) := by
    have h1 := powMemDep (powMemDep (wittVectorMemSubmoduleDep r m q g₀ θ v) (m + 1)) (p ^ m * D - N₀)
    refine Arithmetic.BinaryForms.WittVectorWeights.PrimeDepCondition.depBound ?_ h1
    have hpmImpl : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have hE : ((p ^ m * D - N₀ : ℕ) : ℝ) ≤ (p : ℝ) ^ m * D := by exact_mod_cast Nat.sub_le _ _
    have hEImpl : ((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m ≤ D := by
      rw [div_le_iff₀ hpmImpl]; linarith
    calc ((p ^ m * D - N₀ : ℕ) : ℝ) * ((m + 1 : ℕ) * (q / (p : ℝ) ^ m))
        = (m + 1) * q * (((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m) := by push_cast; ring
      _ ≤ (m + 1) * q * D := mul_le_mul_of_nonneg_left hEImpl (by positivity)
  have hmul := Arithmetic.BinaryForms.WittVectorWeights.PrimeWittVectorCondition_3.mulMemDep_2 hFinrankIntermediateField hAddBound_17
  have heq : ((Λ + Γ + (m + 1) * q) * D : ℝ) = (Λ + Γ) * D + (m + 1) * q * D := by ring
  rw [heq, hpowImpl, mul_assoc (c ^ (p ^ m * D - N₀)), evalEqNatDegree, ← mul_sub]
  exact hmul

end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights

end

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm

namespace PrimeWittVectorCondition_14

theorem prodEqWittVector (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (v : Fin q) :
    wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      (aevalIdentity p (arithmeticInProof_2 r m) K IhCases.valuationEqSubring - WittVector.map C (θ v) * aevalIdentity p
          (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4) *
        wittVector_14 p K r m g₀ θ v := by
  simp only [wittVector_16, wittVector_14, eval₂_mul, eval₂_C, eval₂_prod, eval₂_sub, eval₂_X, aevalIdentity_29,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  ring

end PrimeWittVectorCondition_14

theorem mulAssocMapAdd : PrimeWittVectorCondition_14 := by
  intro p _ K _ r m q g₀ θ v w h
  rw [PrimeWittVectorCondition_14.prodEqWittVector, mul_assoc, map_add, map_mul _ (_ - _), h, ← map_mul, ← map_add]
  generalize (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) :
    WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))) = t
  generalize aevalIdentity p (arithmeticInProof_2 r m) K IhCases.valuationEqSubring = b
  generalize aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4 = a
  generalize WittVector.map C (θ v) = s
  exact congrArg _ (by ring)

end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights

end

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms.WittVectorWeights (supportFilter)
open Arithmetic.BinaryForms.WittVectorWeights.PrimeMvPolynomialCondition_4 (ElimInrCarrier supportSup_2 elimInProof_53 wittVectorMvPolynomial wittVectorMvPolynomial_2 mvPolynomialInProof_244 finsuppEquivFunOnFinite_3
  mvPolynomialInProof_255
  weightEqPow finsuppIdentity_29 depBound prodMemSubmoduleDep_6 depMemSubmoduleDep)

namespace PrimeMvPolynomialCondition_4

section special
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
  {ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)}
  {w : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))} {c' : WittVector p K} {j₀ : Fin 5}

variable (p K m) in
def formallySmoothIsLocalRing (r : ℕ) (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K))
    (w : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))) :
    MvPolynomial (ElimInrCarrier m) K →ₐ[K] idealMvPowerSeries K (arithmeticInProof_2 r m) :=
  aeval (Sum.elim (fun v => (aevalAevalIdentity p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)

theorem wittVectorIdentity_54 (l : Fin 2) :
    WittVector.truncate (m + 1)
        (Pt.map (formallySmoothIsLocalRing p K m r ρ w : MvPolynomial (ElimInrCarrier m) K →+* idealMvPowerSeries K (arithmeticInProof_2 r m))
            (mvPolynomialInProof_244 p K m c' j₀) l) =
      WittVector.truncate (m + 1)
        ((![0, WittVector.map C c' * aevalAevalIdentity p K r m ρ j₀ * w] :
            Pt p (Fin 2) (idealMvPowerSeries K (arithmeticInProof_2 r m))) l) := by
  fin_cases l
  · simp [Pt.map, mvPolynomialInProof_244]
  · show WittVector.truncate (m + 1) (WittVector.map _
        (WittVector.map C c' * wittVectorMvPolynomial p K m j₀ * wittVectorMvPolynomial_2 p K m)) =
      WittVector.truncate (m + 1) (WittVector.map C c' * aevalAevalIdentity p K r m ρ j₀ * w)
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> refine WittVectorDegrees.wittVectorIffCoeff.2 fun j
        hj => ?_
    · simp [formallySmoothIsLocalRing]
    · simp only [wittVectorMvPolynomial, formallySmoothIsLocalRing, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj,
          ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [wittVectorMvPolynomial_2, formallySmoothIsLocalRing, hj]

theorem wittVectorEqMonomial (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) :
    ev K (depInProof 2 (m + 1)) (![0, WittVector.map C c' * aevalAevalIdentity p K r m ρ j₀ * w] :
        Pt p (Fin 2) (idealMvPowerSeries K (arithmeticInProof_2 r m)))
        (monomial I 1) =
      formallySmoothIsLocalRing p K m r ρ w (ev K (depInProof 2 (m + 1)) (mvPolynomialInProof_244 p K m c' j₀) (monomial I 1)) := by
  rw [subfieldIdentity, evalIdentity_5 (fun l => (wittVectorIdentity_54 l).symm)]

theorem monomialIdentity_7 (d : ElimInrCarrier m →₀ ℕ) :
    formallySmoothIsLocalRing p K m r ρ w (monomial d 1) =
      ev K (fun _ : Fin 5 => m + 1) (aevalAevalIdentity p K r m ρ) (monomial (finsuppEquivFunOnFinite_3 d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [formallySmoothIsLocalRing, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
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
  {ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)} {w : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))}
  {c' : WittVector p K}
  {j₀ : Fin 5}

theorem monomialMembership {d : ElimInrCarrier m →₀ ℕ} (h1 : 1 ≤ asIdealEqP p 1 (finsuppEquivFunOnFinite_3 d))
    (hk : asIdealEqP p 1 (finsuppEquivFunOnFinite_3 d) ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (aevalAevalIdentity p K r m ρ)
        (monomial (finsuppEquivFunOnFinite_3 d) 1) ∈ submoduleInProof_76 p K r m k ρ := by
  refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact h1
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact hk

theorem wittVectorMemAdd {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (Γ * p ^ j / p ^ m))
    (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1)))
    (h1 : 1 ≤ asIdealEqP p 1 I) (hID : asIdealEqP p 1 I ≤ D') (hD' : D' ≤ k) {Q : idealMvPowerSeries K (arithmeticInProof_2 r m)}
    (hQ : Q ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (Λ * (D' - asIdealEqP p 1 I))) :
    Q * ev K (depInProof 2 (m + 1))
        (![0, WittVector.map C c' * aevalAevalIdentity p K r m ρ j₀ * w] : Pt p (Fin 2) (idealMvPowerSeries K (arithmeticInProof_2 r m)))
            (monomial I 1) ∈
      submoduleInProof_76 p K r m k ρ * submoduleDep p (arithmeticInProof_2 r m) K 1 ((Λ + Γ) * D') := by
  have hrel := mvPolynomialInProof_255 (K := K) (w := supportSup_2 p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j)
        (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero) c' j₀
  have hValuedStrictBound := mvPolynomialInProof_255 (K := K) (w := elimInProof_53 p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero)
        (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j) c' j₀
  rw [wittVectorEqMonomial, (ev K (depInProof 2 (m + 1)) (mvPolynomialInProof_244 p K m c' j₀) (monomial I 1)).as_sum, map_sum,
      Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hm : monomial d ((ev K (depInProof 2 (m + 1)) (mvPolynomialInProof_244 p K m c' j₀) (monomial I 1)).coeff d) =
      (ev K (depInProof 2 (m + 1)) (mvPolynomialInProof_244 p K m c' j₀) (monomial I 1)).coeff d • monomial d
          (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have hdegImpl : asIdealEqP p 1 (finsuppEquivFunOnFinite_3 d) = asIdealEqP p 1 I := by rw [finsuppIdentity_29, weightEqPow hrel I hd]
  have hWittVector_5 := coeffMemFinsupp hw d
  rw [weightEqPow hValuedStrictBound I hd] at hWittVector_5
  rw [hm, map_smul, monomialIdentity_7, mul_smul_comm,
    show Q * (ev K (fun _ : Fin 5 => m + 1) (aevalAevalIdentity p K r m ρ) (monomial (finsuppEquivFunOnFinite_3 d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) =
      ev K (fun _ : Fin 5 => m + 1) (aevalAevalIdentity p K r m ρ) (monomial (finsuppEquivFunOnFinite_3 d) 1) *
        ((∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) * Q) by ring]
  refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul
      (monomialMembership (hdegImpl ▸ h1) (hdegImpl ▸ hID.trans hD'))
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

end

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms (submoduleInProof_85)
open Arithmetic.BinaryForms.WittVectorWeights (supportFilter residualByPow depInProof_2)

theorem keySupport (hF : PrimeWittVectorCondition_11) : PrimeWittVectorCondition_6 := by
  intro p _ K _ r m θ e g P y L U E' N hP hN hLU
  have key : ∀ I ∈ (isRelPrimeBind p (depInProof 2 (m + 1)) K P).support.filter (fun I => asIdealEqP p 1 I < 1),
      ∃ R : idealMvPowerSeries K (arithmeticInProof_2 r m), ev K (depInProof 2 (m + 1))
        ![L, WittVector.map C θ * L + aevalIdentity p (arithmeticInProof_2 r m) K y ^ e * U] (D p K I P) =
            grpOver_2 p K r m y ^ N * R := by
    intro I hI
    have hlt := (Finset.mem_filter.1 hI).2
    have h0 : 0 ≤ asIdealEqP p 1 I := degreeNonneg (p := p) (fun _ => zero_le_one) I
    refine hF p K r m θ e g P I y L U N hP ?_ hLU
    have : ((e : ℝ) + m + 1) * asIdealEqP p 1 I ≤ (e + m + 1) := by
      have : (0 : ℝ) ≤ e + m + 1 := by positivity
      nlinarith
    linarith
  choose R hR using key
  classical
  refine ⟨∑ I ∈ (isRelPrimeBind p (depInProof 2 (m + 1)) K P).support.filter (fun I => asIdealEqP p 1 I < 1),
    (if hI : I ∈ (isRelPrimeBind p (depInProof 2 (m + 1)) K P).support.filter
        (fun I => asIdealEqP p 1 I < 1) then R I hI else 0) *
      ev K (depInProof 2 (m + 1)) E' (monomial I 1), ?_⟩
  rw [supportFilter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  simp only [hI, ↓reduceDIte]
  rw [hR I hI, mul_assoc]

end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights

end

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm
open Arithmetic.BinaryForms (finrankIdentityDep submoduleInProof_85)

namespace PrimeWittVectorCondition_11

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem addEqWittVector (θ : WittVector p K) (e : ℕ) (y : IhCases r)
    (L U : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m)))
    (Q : idealMvPowerSeries K (depInProof 2 (m + 1))) :
    ev K (depInProof 3 (m + 1)) ![L, aevalIdentity p (arithmeticInProof_2 r m) K y, U]
        (ev K (depInProof 2 (m + 1)) (finrankIdentityDep p K m θ e) Q) =
      ev K (depInProof 2 (m + 1)) ![L, WittVector.map C θ * L + aevalIdentity p (arithmeticInProof_2 r m) K y ^ e * U] Q := by
  set φ := ev K (depInProof 3 (m + 1)) ![L, aevalIdentity p (arithmeticInProof_2 r m) K y, U]
  have h : ∀ l, WittVector.truncate (m + 1)
      (WittVector.map (φ : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* idealMvPowerSeries K (arithmeticInProof_2 r m))
      (aevalIdentity p (depInProof 3 (m + 1)) K l)) = WittVector.truncate (m + 1)
          (![L, aevalIdentity p (arithmeticInProof_2 r m) K y, U] l) :=
    fun l => wittVectorIdentity_2 (dep := depInProof 3 (m + 1)) _ l
  have hC : WittVector.map (φ : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* idealMvPowerSeries K (arithmeticInProof_2 r m)) (WittVector.map C θ) =
      WittVector.map C θ := by
    ext j
    simp [WittVector.map_coeff, φ, ev]
  rw [subfieldIdentity]
  refine DFunLike.congr_fun (evalIdentity_5 fun l => ?_) Q
  fin_cases l
  · simpa [finrankIdentityDep, Pt.map] using h 0
  · have h0 : WittVector.truncate (m + 1)
        (WittVector.map (φ : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* idealMvPowerSeries K (arithmeticInProof_2 r m))
        (aevalIdentity p (depInProof 3 (m + 1)) K 0)) = WittVector.truncate (m + 1) L := h 0
    have h1 : WittVector.truncate (m + 1)
        (WittVector.map (φ : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* idealMvPowerSeries K (arithmeticInProof_2 r m))
        (aevalIdentity p (depInProof 3 (m + 1)) K 1)) = WittVector.truncate (m + 1) (aevalIdentity p (arithmeticInProof_2 r m) K y) := h 1
    have h2 : WittVector.truncate (m + 1)
        (WittVector.map (φ : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* idealMvPowerSeries K (arithmeticInProof_2 r m))
        (aevalIdentity p (depInProof 3 (m + 1)) K 2)) = WittVector.truncate (m + 1) U := h 2
    show WittVector.truncate (m + 1) (WittVector.map (φ : idealMvPowerSeries K (depInProof 3 (m + 1)) →+* idealMvPowerSeries K (arithmeticInProof_2 r m))
        (WittVector.map C θ * aevalIdentity p (depInProof 3 (m + 1)) K 0 +
          aevalIdentity p (depInProof 3 (m + 1)) K 1 ^ e * aevalIdentity p (depInProof 3 (m + 1)) K 2)) =
      WittVector.truncate (m + 1) (WittVector.map C θ * L + aevalIdentity p (arithmeticInProof_2 r m) K y ^ e * U)
    simp only [map_add, map_mul, map_pow, hC, h0, h1, h2]

theorem powDvdAdd_3 (y : IhCases r) (L U : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))) {N : ℕ} {s : ℝ}
    {Q : idealMvPowerSeries K (depInProof 3 (m + 1))} (hQ : Q ∈ submoduleInProof_101 p K m s) (hs : (N : ℝ) ≤ s) :
    grpOver_2 p K r m y ^ N ∣ ev K (depInProof 3 (m + 1)) ![L, aevalIdentity p (arithmeticInProof_2 r m) K y, U] Q := by
  have hb : grpOver_2 p K r m y ^ N = (aevalIdentity p (arithmeticInProof_2 r m) K y).coeff 0 ^ (p ^ m * N) := by
    rw [grpOver_2, grpOver, aeval_X, pow_mul]
    rfl
  rw [hb, ← Q.support_sum_monomial_coeff, map_sum]
  refine Finset.dvd_sum fun a ha => ?_
  have hN : p ^ m * N ≤ a (succPos m) := by
    have h : s ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m := (mem_restrictSupport_iff K).1 hQ ha
    have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have h' : (N : ℝ) * (p : ℝ) ^ m ≤ a (succPos m) := (le_div_iff₀ hp).1 (hs.trans h)
    rw [mul_comm]
    exact_mod_cast h'
  rw [ev, aeval_monomial]
  refine Dvd.dvd.mul_left ((pow_dvd_pow _ hN).trans ?_) _
  by_cases h0 : a (succPos m) = 0
  · simp [h0]
  · exact Finset.dvd_prod_of_mem (fun v =>
        ((![L, aevalIdentity p (arithmeticInProof_2 r m) K y, U] v.1.1).coeff v.1.2) ^ a v)
      (Finsupp.mem_support_iff.2 h0)

end PrimeWittVectorCondition_11

theorem submoduleSubmodule_5 : PrimeWittVectorCondition_11 := by
  intro p _ K _ r m θ e g P I y L U N hP hN _
  have hQ : ev K _ (finrankIdentityDep p K m θ e) (D p K I P) ∈ submoduleInProof_101 p K m (g - (e + m + 1) * asIdealEqP p 1 I) :=
    (Submodule.mem_iInf _).1 hP I
  obtain ⟨R, hR⟩ := PrimeWittVectorCondition_11.powDvdAdd_3 y L U hQ hN
  exact ⟨R, by rw [← PrimeWittVectorCondition_11.addEqWittVector, hR]⟩

end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights

end

noncomputable section
namespace Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.AllDegreesForm

namespace PrimeInjectiveCondition

theorem monomialIffSupport {σ K : Type} [Field K] (s : σ →₀ ℕ) (Q : MvPolynomial σ K) :
    monomial s (1 : K) ∣ Q ↔ ∀ a ∈ Q.support, s ≤ a := by
  rw [← Ideal.mem_span_singleton, ← Set.image_singleton (f := fun s => monomial s (1 : K)),
    mem_ideal_span_monomial_image_iff_dvd]
  refine forall₂_congr fun a ha => ?_
  simp only [Set.mem_singleton_iff, exists_eq_left, monomial_dvd_monomial, one_dvd, and_true]
  exact or_iff_right (mem_support_iff.1 ha)

def elimInr_30 (r m : ℕ) (y : IhCases r) : elimInr (arithmeticInProof_2 r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem grpOverEqElimInr (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : IhCases r) :
    grpOver_2 p K r m y = X (elimInr_30 r m y) ^ p ^ m := by
  simp only [grpOver_2, grpOver, aeval_X, aevalIdentity, WittVector.coeff_mk, elimInr_30, arithmeticInProof_2, Nat.add_sub_cancel,
    Nat.succ_pos, ↓reduceDIte]

end PrimeInjectiveCondition

open PrimeInjectiveCondition in
theorem injectiveElimInr : PrimeInjectiveCondition := by
  intro p _ K _ r m n y N Q hy hQ
  have hvImpl : Function.Injective fun j => elimInr_30 r m (y j) := fun i j h =>
    hy (congrArg (fun v : elimInr (arithmeticInProof_2 r m) => v.1.1) h)
  have hpowImpl : ∀ j, grpOver_2 p K r m (y j) ^ N j =
      monomial (Finsupp.single (elimInr_30 r m (y j)) (p ^ m * N j)) 1 := by
    intro j
    rw [grpOverEqElimInr, ← pow_mul, X_pow_eq_monomial]
  have hprodImpl : (∏ j, grpOver_2 p K r m (y j) ^ N j) =
      monomial (∑ j, Finsupp.single (elimInr_30 r m (y j)) (p ^ m * N j)) 1 := by
    simp only [hpowImpl, monomial_sum_one]
  rw [← dvd_iff_exists_eq_mul_right, hprodImpl, monomialIffSupport]
  intro a ha u
  rw [Finsupp.finsetSum_apply]
  by_cases hu : ∃ j, elimInr_30 r m (y j) = u
  · obtain ⟨j, rfl⟩ := hu
    rw [Finset.sum_eq_single j (fun i _ hij => Finsupp.single_eq_of_ne (fun h => hij (hvImpl h.symm)))
      (fun h => absurd (Finset.mem_univ j) h), Finsupp.single_eq_same]
    have hj := hQ j
    rw [← dvd_iff_exists_eq_mul_right, hpowImpl, monomialIffSupport] at hj
    simpa using hj a ha (elimInr_30 r m (y j))
  · simp only [not_exists] at hu
    rw [Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (Ne.symm (hu i))]
    exact Nat.zero_le _

end Arithmetic.AllDegreesForm.BinaryForms.WittVectorWeights

end
