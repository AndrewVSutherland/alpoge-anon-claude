import P.AbcPolynomialMethod.AllDegreesAbc.ArithmeticAllDegreesFormCondition2

noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier aevalIff_5 zilberPinkHeightsIdentity traceEqMul inrAevalIff_2 inlInr_3 supportMonomial_2 aevalIdentityInl_3 arithmeticInProof_15)

namespace ArithmeticAllDegreesFormCondition_13

theorem nullBound_4 {ι κ φ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ)
    (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → idealMvPowerSeries K fun _ : ι => n)
    {j m : ℕ} (hjm : j ≤ m) : null p K n k r τ γ U j ≤ null p K n k r τ γ U m := by
  induction hjm with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_sup_left : _ ≤ null p K n k r τ γ U _ ⊔ _)

end ArithmeticAllDegreesFormCondition_13

theorem hkillKey : ArithmeticAllDegreesFormCondition_13 := by
  intro hkill_3 schemeInProof_22 ι κ _ _ n s k _ _ hn hnk hs τ γ u g p _ ρ E hτ hg hρ m z' mulRightInProof hkill
  have key : ∀ j ≤ s, ∀ F ∈ submoduleSubfield_6 p n k ρ u g τ γ j,
      ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) (fun l => m ^ zilberPinkHeightsIdentity n k τ l * z' (Sum.inl l)) F = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ F hF
      rw [(Submodule.mem_bot _).1 hF, map_zero]
    | succ j ih =>
      intro hj F hF
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
      rw [map_add, ih (by omega) a ha, zero_add]
      obtain ⟨hle, mvPolynomialInProof_1019⟩ := hkill_3 ι κ n s k hn hnk hs τ γ u g p ρ E hτ hg hρ j (by omega) b hb
      exact schemeInProof_22 ι s n k hn τ p (arithmeticInProof_15 n k γ j) b hle m z' mulRightInProof
        (hkill _ (ArithmeticAllDegreesFormCondition_13.nullBound_4 p _ n (traceEqMul k) _ _ _ _ (by omega : j + 1 ≤ s) mvPolynomialInProof_1019))
  exact key s le_rfl

end Arithmetic.AllDegreesForm.WeightedHomogenization
