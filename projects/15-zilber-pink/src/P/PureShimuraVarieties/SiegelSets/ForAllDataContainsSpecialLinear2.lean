import P.PureShimuraVarieties.SiegelSets.SeminormedAddGroupFrequently
import P.PureShimuraVarieties.SiegelSets.UpMax

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.SiegelSetBounds
open PureShimura PureShimura.Dt K K.P Filter Matrix
open AutomorphicForms (StarCastGtCondition cardEqT)

theorem addIdentity_1249 {R : ℕ} (j : ℕ) : A 1 (A j R) = A (j + 1) R := by
  unfold A; rw [← Function.iterate_add_apply, Nat.add_comm]

theorem forAllDataContainsSpecialLinear {F : ℕ → ℕ} (cn : AutomorphicForms.BasisAevalIdentityCondition) (g : submoduleCompletion F) : BasisAevalIdentityCondition (casesZero F) := by
  intro D R b h l
  have := SubringEqvCondition.sAImpl ForAllDataInProof.intermediateFieldSubalgebraGt h.1
  have : Dd (sAImpl h.1) D 0 := ⟨h⟩
  obtain ⟨-, -, -, -, C, c, hC, hg⟩ := cn D
  have B : ContainsSpecialLinearImpl (A 200 R) := (sAImpl h.1).factorialBoundIdentity 200
  have submoduleSubfield_3 : A 1 (A 200 R) ≤ b := (addIdentity_1249 200).trans_le ((powBoundInProof_22 g R (j := 201) (i := 0) (k := 99)).trans (powBoundInProof_31 g l))
  have d1 : elimCard (A 200 R) fun u : ℝ => (∀ y ∈ D.X, ‖y‖ * cardEqT D y ≤ u ∧ ‖D.co D.y₀ y‖ ≤ u) ∧
      ∀ g, StarCastGtCondition D g → ∀ i j, |g i j| ≤ u * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ u * (1 + ‖g *ᵥ D.y₀‖) := mvPolynomialValuationSubring (sAImpl h.1) 200
  have d2 : elimCard (A 200 R) fun p : ℝ × ℝ => ∀ y ∈ D.X, ‖y‖ ≤ p.1 → 1 ≤ p.2 * cardEqT D y := mvPolynomialValuationSubring (sAImpl h.1) 200
  have e1 : ∀ᶠ u in atTop, (∀ y ∈ D.X, ‖y‖ * cardEqT D y ≤ u ∧ ‖D.co D.y₀ y‖ ≤ u) ∧
      ∀ g, StarCastGtCondition D g → ∀ i j, |g i j| ≤ u * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ u * (1 + ‖g *ᵥ D.y₀‖) := by
    filter_upwards [eventually_ge_atTop C] with u hu
    refine ⟨fun y hy => ⟨(hC y hy).2.2.1.trans hu, (hC y hy).2.2.2.2.trans hu⟩, fun g' hg' i j => ?_⟩
    have p : (0 : ℝ) ≤ 1 + ‖g' *ᵥ D.y₀‖ := by positivity
    exact ⟨(hg g' hg' i j).1.trans (mul_le_mul_of_nonneg_right hu p), (hg g' hg' i j).2.trans (mul_le_mul_of_nonneg_right hu p)⟩
  have e2 : ∀ t : ℝ, ∀ᶠ u in atTop, ∀ y ∈ D.X, ‖y‖ ≤ t → 1 ≤ u * cardEqT D y := by
    intro t
    filter_upwards [eventually_ge_atTop (max C 1 * (1 + t) ^ c)] with u hu y hy hytImpl
    obtain ⟨g0Impl, -, -, h1, -⟩ := hC y hy
    have q : (1 + ‖y‖) ^ c ≤ (1 + t) ^ c := pow_le_pow_left₀ (by positivity) (by linarith) c
    have q' : (0 : ℝ) ≤ (1 + ‖y‖) ^ c := by positivity
    calc (1 : ℝ) ≤ C * (1 + ‖y‖) ^ c * cardEqT D y := h1
      _ ≤ max C 1 * (1 + ‖y‖) ^ c * cardEqT D y := by gcongr; exact le_max_left _ _
      _ ≤ max C 1 * (1 + t) ^ c * cardEqT D y := by gcongr
      _ ≤ u * cardEqT D y := by gcongr
  have r1 := asIdealIdentity_2 B d1 e1 submoduleSubfield_3 (u := (b : ℝ))
  refine ⟨fun y hy => ⟨(r1.1 y hy).1, ?_, (r1.1 y hy).2⟩, r1.2⟩
  exact oneLeCastForAllData B d2 e2 (fun _ _ _ _ tt s y hy hytImpl => s y hy (hytImpl.trans tt)) submoduleSubfield_3 (norm_nonneg y) le_rfl y hy le_rfl

end PureShimuraBounds.SiegelSetBounds
