import P.ArithmeticMiyaokaYau.FunctionDegrees.GenusLePow

noncomputable section
namespace Arithmetic.EffectiveFormImpl.LeDefFinrankSupAddFinrankInfEqTheory
open FunctionFieldCurves MaxDefFrameTheory OfCompSumPreimageTheory
open scoped Classical

variable {K : Type} [Field K] [Algebra ℂ K]

theorem mvPolynomialEqRange_2 (z : Fin 2 → K) (D : ℕ) (y : ℕ × ℕ → ℂ) :
    MvPolynomial.aeval z (mNePolynomial D y) =
      ∑ m ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1), y m • (z 0 ^ m.1 * z 1 ^ m.2) := by
  unfold mNePolynomial
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Algebra.smul_def, mul_assoc]

theorem mvPolynomialEqSum_5 (z : Fin 2 → K) (D N : ℕ) (c : Fin (D + 1) × Fin N → ℂ)
    (φ : Fin (D + 1) × Fin N → ℕ × ℕ) (hφ : Function.Injective φ)
    (hRangeMembership : ∀ p, φ p ∈ Finset.range (D + 1) ×ˢ Finset.range (D + 1))
    (v : Fin (D + 1) × Fin N → K) (hvImpl : ∀ p, z 0 ^ (φ p).1 * z 1 ^ (φ p).2 = v p) :
    ∃ y : ℕ × ℕ → ℂ, MvPolynomial.aeval z (mNePolynomial D y) = ∑ p, c p • v p := by
  let y : ℕ × ℕ → ℂ := fun m => if h : ∃ p, φ p = m then c h.choose else 0
  have hy : ∀ p, y (φ p) = c p := by
    intro p
    have h : ∃ q, φ q = φ p := ⟨p, rfl⟩
    simp only [y, dif_pos h]
    rw [hφ h.choose_spec]
  refine ⟨y, ?_⟩
  rw [mvPolynomialEqRange_2]
  have e1 : ∑ p, c p • v p = ∑ m ∈ Finset.univ.image φ, y m • (z 0 ^ m.1 * z 1 ^ m.2) := by
    rw [Finset.sum_image (by intro a _ b _ h; exact hφ h)]
    exact Finset.sum_congr rfl fun p _ => by rw [hy, hvImpl]
  rw [e1]
  symm
  apply Finset.sum_subset
  · intro m hm
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hm
    exact hRangeMembership p
  · intro m _ hm
    have : ¬ ∃ p, φ p = m := by
      rintro ⟨p, rfl⟩; exact hm (Finset.mem_image_of_mem φ (Finset.mem_univ p))
    have hy0 : y m = 0 := dif_neg this
    rw [hy0, zero_smul]

variable [IrreducibleSubmoduleCondition ℂ K] (L : CardInjectiveSupportMonomialPrimes)
include L

theorem toNatLeMul (hP : ArithmeticEffectiveFormCondition_2) (z : Fin 2 → K) (n : ℕ) (hz : ∀ j, toNatInProof ℂ (z j) ≤ n)
    (D : ℕ) (y : ℕ × ℕ → ℂ) : toNatInProof ℂ (MvPolynomial.aeval z (mNePolynomial D y)) ≤ 2 * D * n := by
  have hPl := hP ℂ K
  obtain ⟨subalgebraInProof_4, hSqrtNonnegIdentity_2, hSubalgebraToNat, h0⟩ := (hPl.le (z 0) (toNatInProof ℂ (z 0))).mp le_rfl
  obtain ⟨E1Impl, hUnfoldIdentity_9, hToNatLeRfl, h1⟩ := (hPl.le (z 1) (toNatInProof ℂ (z 1))).mp le_rfl
  let E : EqnLocallyOpensToBaseData ℂ K := (D : ℤ) • subalgebraInProof_4 + (D : ℤ) • E1Impl
  have numInProof_6 : ∀ P, E P = (D : ℤ) * subalgebraInProof_4 P + (D : ℤ) * E1Impl P := by intro P; simp [E]
  refine (hPl.le _ (2 * D * n)).mpr ⟨E, ?_, ?_, ?_⟩
  · rw [Finsupp.le_def]; intro P
    have a0 : 0 ≤ subalgebraInProof_4 P := by simpa using Finsupp.le_def.mp hSqrtNonnegIdentity_2 P
    have a1 : 0 ≤ E1Impl P := by simpa using Finsupp.le_def.mp hUnfoldIdentity_9 P
    simp only [Finsupp.coe_zero, Pi.zero_apply]; rw [numInProof_6]; positivity
  · rw [addIdentity_355]
    have b0Impl : subalgebraInProof_4.asIdealEqP ≤ n := by have := hz 0; omega
    have b1Impl : E1Impl.asIdealEqP ≤ n := by have := hz 1; omega
    push_cast; nlinarith
  · rw [mvPolynomialEqRange_2]
    refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
    obtain ⟨hm1, hm2Impl⟩ := Finset.mem_product.mp hm
    rw [Finset.mem_range] at hm1 hm2Impl
    rw [L.placeCondition ℂ K]; intro P
    have g0Impl := succPowSucc_2 L ((L.placeCondition ℂ K subalgebraInProof_4 _).mp h0 P) m.1
    have g1 := succPowSucc_2 L ((L.placeCondition ℂ K E1Impl _).mp h1 P) m.2
    apply leTransInProof L (algebraMapInProof_3 L g0Impl g1)
    have a0 : 0 ≤ subalgebraInProof_4 P := by simpa using Finsupp.le_def.mp hSqrtNonnegIdentity_2 P
    have a1 : 0 ≤ E1Impl P := by simpa using Finsupp.le_def.mp hUnfoldIdentity_9 P
    have c0 : (m.1 : ℤ) ≤ D := by omega
    have c1 : (m.2 : ℤ) ≤ D := by omega
    rw [numInProof_6]; nlinarith

end Arithmetic.EffectiveFormImpl.LeDefFinrankSupAddFinrankInfEqTheory
