module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.RpowNonnegHouse
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.IsPrimeIdealCondition
public import P.GaloisPrimeEstimates.FrobeniusPrimeSums.ValuationConditionZMod

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open Filter
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

theorem algebraMapIdentity_71 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] {A : ℝ} (hA : 0 < A) :
    ∃ B C : ℝ, 0 < C ∧ ∀ w : PairMemDomUpperData L, C ≤ w.algebraMapInProof → ∀ᶠ x : ℝ in atTop, ∀ ζ : ℝ,
      x ^ (-(A / (3 * Module.finrank ℚ L))) ≤ ζ → ζ ≤ 1 →
        ∃ (w' : PairMemDomUpperData L) (ω : TotalDegreeRegularCondition) (Y : ℕ), w'.toSubmoduleMaskElimMaskData = w.toSubmoduleMaskElimMaskData ∧ w'.algebraMapInProof = w.algebraMapInProof ∧ w'.m0 = w.m0 ∧
          x ^ A ≤ Y ∧ (Y : ℝ) ≤ x ^ B ∧ w'.SubalgebraIdealCondition ω Y ζ ∧ ω.LowStepFtopData Y (2 * Y) ∧
          ζ ^ (Module.finrank ℚ L + 1) * Y / C ≤ ω.Λ := by
  classical
  obtain ⟨B, C₀, m₀, hC₀, hm₀, logHeightLeFinrank⟩ := ZeroFreeHalfPlane.idealLeFinrank_2 L hA
  refine ⟨B, max C₀ m₀, lt_of_lt_of_le hC₀ (le_max_left _ _), fun w hw => ?_⟩
  have hAlgebraMapEqLeMaxLeft : C₀ ≤ w.algebraMapInProof := (le_max_left _ _).trans hw
  have hExpIdentity_35 : (m₀ : ℝ) ≤ w.algebraMapInProof := (le_max_right _ _).trans hw
  have hPowIdentity_383 : ∀ᶠ x : ℝ in atTop, (7 : ℝ) ≤ x ^ A :=
    (tendsto_rpow_atTop hA).eventually_ge_atTop 7
  filter_upwards [logHeightLeFinrank, hPowIdentity_383, eventually_gt_atTop 0] with x hx h7 hx0
  intro ζ hζ1 hMatrixEqBy_2
  obtain ⟨Y, S, 𝔞, H, 𝔓, hExpEqTransLe, hStarIdentity_2, hMBound_7, hfam, hENNRealGt⟩ := hx ζ hζ1 hMatrixEqBy_2
  obtain ⟨-, hIfFalse, -, hdvd, hembImpl, hS⟩ := hfam
  have hValueNonneg_2 : 0 < ζ := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hζ1
  have hPowEqPowLtOne : (7 : ℝ) ≤ Y := h7.trans hExpEqTransLe
  have hY0Impl : (0 : ℝ) < Y := by linarith
  set S' : Finset Nat.Primes := S.subtype Nat.Prime with hS'
  have hmem : ∀ P : Nat.Primes, P ∈ S' ↔ (P : ℕ) ∈ S := fun P => Finset.mem_subtype
  set Λ : ℝ := ∑ P ∈ S', Real.log ((P : ℕ) : ℝ) with hΛ
  have hLogIdentity_37 : Λ = ∑ P ∈ S, Real.log (P : ℝ) := by
    rw [hΛ, hS']
    exact Finset.sum_subtype_of_mem (fun p : ℕ => Real.log (p : ℝ)) (fun p hp => (hS p hp).1.1)
  have hCPos : 0 < max C₀ (m₀ : ℝ) := lt_of_lt_of_le hC₀ (le_max_left _ _)
  have hnum : 0 < ζ ^ (Module.finrank ℚ L + 1) * (Y : ℝ) := mul_pos (pow_pos hValueNonneg_2 _) hY0Impl
  have hLtOfLtOfLeIdentity_4 : 0 < Λ := by
    rw [hLogIdentity_37]
    exact lt_of_lt_of_le (div_pos hnum hC₀) hENNRealGt
  have differentiableOnEqExp : ∀ P : Nat.Primes, 0 ≤ Real.log ((P : ℕ) : ℝ) := fun P => Real.log_natCast_nonneg _
  let ω : TotalDegreeRegularCondition :=
    { S := S'
      w := fun P => if P ∈ S' then Real.log ((P : ℕ) : ℝ) / Λ else 0
      Λ := Λ
      hValuePos_5 := hLtOfLtOfLeIdentity_4
      naturalInProof := by
        intro P hP
        have h1 : (Y : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast (hS _ ((hmem P).1 hP)).2.1
        have h2 : (7 : ℝ) < ((P : ℕ) : ℝ) := by linarith
        exact_mod_cast h2.le
      nonneg := by
        intro P
        by_cases hP : P ∈ S'
        · simp only [hP, if_true]
          exact div_nonneg (differentiableOnEqExp P) hLtOfLtOfLeIdentity_4.le
        · simp only [hP, if_false, le_refl]
      supp := by
        intro P hP
        simp only [hP, if_false]
      expLeAdd := by
        rw [Finset.sum_congr rfl (fun P hP => if_pos hP), ← Finset.sum_div, div_self hLtOfLtOfLeIdentity_4.ne']
      addLeCard_3 := by
        intro P hP
        simp only [hP, if_true, le_refl] }
  have hsecImpl : ∀ P ∈ (↑S' : Set Nat.Primes), ValuationCondition L P ∧ (𝔓 (P : ℕ)).IsPrime ∧
      Ideal.absNorm (𝔓 (P : ℕ)) = (P : ℕ) := by
    intro P hP
    have errInProof_14 := hS _ ((hmem P).1 (Finset.mem_coe.1 hP))
    exact ⟨valuationCondition_8 errInProof_14.1, errInProof_14.2.2.2.1.1, idealIdentity_25 errInProof_14.1 errInProof_14.2.2.2.1⟩
  refine ⟨w.valuationConditionZMod (↑S') (fun P => 𝔓 (P : ℕ)) hsecImpl, ω, Y, rfl, rfl, rfl, hExpEqTransLe, hStarIdentity_2, ?_, ?_, ?_⟩
  · have hd : (Fintype.card (w.valuationConditionZMod (↑S') (fun P => 𝔓 (P : ℕ)) hsecImpl).D : ℝ) =
        (Module.finrank ℚ L : ℝ) := by
      rw [Module.finrank_eq_card_basis (w.valuationConditionZMod (↑S') (fun P => 𝔓 (P : ℕ)) hsecImpl).b]
    refine ⟨fun P hP => ⟨(hS _ ((hmem P).1 hP)).2.1, (hS _ ((hmem P).1 hP)).2.2.1⟩, fun P hP => hP,
      m₀, H, 𝔞, hm₀, hExpIdentity_35, hIfFalse, hdvd, ?_, ?_⟩
    · intro φ
      rw [hd]
      obtain ⟨h1, h2⟩ := hembImpl φ
      have hn : 0 ≤ ‖φ (H : L)‖ := norm_nonneg _
      refine ⟨h1.trans (mul_le_mul_of_nonneg_right hAlgebraMapEqLeMaxLeft hn), ?_⟩
      refine h2.trans (mul_le_mul_of_nonneg_right hAlgebraMapEqLeMaxLeft (Real.rpow_nonneg hY0Impl.le _))
    · intro P hP
      have errInProof_14 := hS _ ((hmem P).1 hP)
      have hPrimesEqMemCoe : P ∈ (↑S' : Set Nat.Primes) := Finset.mem_coe.2 hP
      obtain ⟨u, hu, hu1, hu2⟩ := errInProof_14.2.2.2.2.2
      refine ⟨?_, u, ?_, ?_, ?_⟩
      · rw [Ne, w.powIff_4 _ _ hsecImpl hPrimesEqMemCoe, pow_one]
        exact errInProof_14.2.2.2.2.1
      · rw [hd]; exact hu
      · rw [w.powIff_4 _ _ hsecImpl hPrimesEqMemCoe, pow_one]
        exact hu1
      · rw [Ne, w.powIff_4 _ _ hsecImpl hPrimesEqMemCoe]
        exact hu2
  · intro P hP
    have errInProof_14 := hS _ ((hmem P).1 hP)
    have h1 : (Y : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast errInProof_14.2.1
    refine ⟨h1.le, errInProof_14.2.2.1.trans ?_⟩
    nlinarith
  · show ζ ^ (Module.finrank ℚ L + 1) * Y / max C₀ (m₀ : ℝ) ≤ Λ
    rw [hLogIdentity_37]
    exact (div_le_div_of_nonneg_left hnum.le hC₀ (le_max_left _ _)).trans hENNRealGt

end ZeroFreeHalfPlane.Field.QuantitativeImpl
