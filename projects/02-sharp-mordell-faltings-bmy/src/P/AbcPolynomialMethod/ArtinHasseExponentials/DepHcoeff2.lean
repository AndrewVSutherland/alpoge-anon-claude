import P.AbcPolynomialMethod.ArtinHasseExponentials.PrimeDepCondition

noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepWittVectorTheory_2
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.ProdEqOneDepTheory MvPolynomial

namespace PrimeDepCondition_31

variable {p : ℕ} [Fact p.Prime]

theorem wittVectorIdentity_134 {S : Type} [CommRing S] (i : ℕ) (z : ℤ) :
    wittVector_28 p i (z : WittVector p S) = z :=
  Function.iterate_fixed (map_intCast _ z) i

theorem wittVectorEqRange_4 {ι : Type} [Fintype ι] {dep : ι → ℕ} {c : ℕ → ℕ} {K A E : Type} [Field K] [CommRing A]
    [Algebra K A] [Ring E] [Algebra K E] {t : ProjectiveVarietiesCondition (elimInrDep dep) →₀ E} {f : A →ₐ[K] E} {n : elimInr dep → ℕ → A} {M : ℕ}
    (h : ∀ x : Pt p (elimInr dep) K, val t x =
      f (∏ β, ∏ i ∈ Finset.range M, rangeCoeff_3 c (β.1.2 + 1) (WittVector.map (algebraMap K A) (wittVector_28 p i (x β))) (n β i)))
    (z : elimInr dep → ℤ) :
    val t (wittVector_2 p K z) = f (∏ β, ∏ i ∈ Finset.range M, rangeCoeff_3 c (β.1.2 + 1) (z β : WittVector p A) (n β i)) := by
  rw [h]
  refine congrArg f (Finset.prod_congr rfl fun β _ => Finset.prod_congr rfl fun i _ => ?_)
  rw [wittVector_2, wittVectorIdentity_134, map_intCast]

theorem aevalEqElimInr_2 {ι : Type} [Fintype ι] {dep : ι → ℕ} {c : ℕ → ℕ} {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (ν : ι → ℕ → A) (y : Pt p ι K) :
    aeval (fun β : elimInr dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)) (depInProof_26 dep c K y) =
      ∏ β : elimInr dep, rangeCoeff_3 c (dep β.1.1)
        (WittVector.map (algebraMap K A) (wittVector_28 p (dep β.1.1 - 1 - β.1.2) (y β.1.1)))
        (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) := by
  rw [depInProof_26, map_prod]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← RingHom.coe_coe, rangeCoeffIdentity, RingHom.coe_coe, aeval_X]
  congr 1
  ext k
  simp [WittVector.map_coeff]

end PrimeDepCondition_31

open PrimeDepCondition_31 in
theorem depHcoeff (h1 : PrimeDepCondition_26) (h2 : PrimeDepCondition_29) (h3 : PrimeDepCondition_20) (h4 : PrimeDepCondition_17) (h5 : PrimeDepCondition_6) :
    PrimeDepCondition_31 := by
  intro p _ ι _ _ dep K _ _ _ _ c hc E _ _ D t ht hCutEqMin
  obtain ⟨A, _, _, f, T, hf, hT, hcoeff, hvalImpl⟩ := ht.injectiveIdentity_3
  obtain ⟨n, M, h, hM, hNatDegreeIdentity_22⟩ := h1 p dep c K A E D t ht f T hc hCutEqMin hf hT hcoeff hvalImpl
  obtain ⟨M', ν, g⟩ := h.existsSubalgebraCarrier hc
  refine ⟨_, _, liftGt_3 hc h g hM (wittVectorEqRange_4 hNatDegreeIdentity_22), fun x y hxy => ?_⟩
  have hR : AddCommMonoidData fun u w : elimInr dep → ℕ => ∀ β, w β ≤ u β :=
    ⟨fun _ => le_rfl, fun _ _ _ _ h h' β => add_le_add (h β) (h' β)⟩
  refine ⟨f (∏ β, rangeWittVector_2 c D n β (x β)), (iteratedPreimageIff ht).1 ?_, ?_⟩
  · have := (evalEqZero_3 ht f).prodMemDep_2 hR Finset.univ (a := fun β => Pi.single β (2 * p ^ (D + β.1.2)))
      (x := fun β => rangeWittVector_2 c D n β (x β)) fun β _ => (evalEqZero_3 ht f).mono (fun w hw γ => by
        by_cases e : γ = β
        · simpa [e] using hw.1
        · simp [hw.2 γ e]) (h2 p dep c K A (evalEqZero_3 ht f) D n h hc β (x β))
    rwa [Finset.univ_sum_single fun β : elimInr dep => 2 * p ^ (D + β.1.2)] at this
  · rw [AlgHom.comp_apply, aevalEqElimInr_2, hNatDegreeIdentity_22, ← map_mul, ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun β _ => h3 p dep c K A (evalEqZero_3 ht f) D n h hc β (x β) M (hM β),
      ← h4 p dep c K A (evalEqZero_3 ht f) D n h hc y x hxy, ← map_sub]
    exact (iteratedPreimageIff ht).1 (h5 p dep c K A (evalEqZero_3 ht f) D n M' ν g h hc y)

end Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepWittVectorTheory_2
