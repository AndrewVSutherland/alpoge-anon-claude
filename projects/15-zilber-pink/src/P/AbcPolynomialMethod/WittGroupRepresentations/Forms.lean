module
public import P.AbcPolynomialMethod.DerivativeIdealElimination.Submodule
import P.AbcPolynomialMethod.AllDegreesAbcConstants.MvPolynomial
import P.AbcPolynomialMethod.WittGroupRepresentations.SubringMembership

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

variable (K) in
def natDegreeNeEval (v : Fin 3) : MvPolynomial (Fin 2) K := ![X 0, X 1, X 0 + X 1] v

private theorem isHomogeneousInProof_9 (v : Fin 3) : (natDegreeNeEval K v).IsHomogeneous 1 := by
  fin_cases v
  · exact isHomogeneous_X K 0
  · exact isHomogeneous_X K 1
  · exact (isHomogeneous_X K 0).add (isHomogeneous_X K 1)

private theorem isHomogeneousInProof_88 (G' : ℕ) : ((natDegreeNeEval K 1 * natDegreeNeEval K 2) ^ G').IsHomogeneous (2 * G') := by
  have h := ((isHomogeneousInProof_9 (K := K) 1).mul (isHomogeneousInProof_9 2)).pow G'
  rwa [one_add_one_eq_two] at h

theorem formsImpl {h : MvPolynomial (Fin 2) K} {δ G G' : ℕ} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) {v : Fin 3}
    (hvImpl : v ≠ 0) (h1 : δ ≤ G') (h2 : δ + G ≤ 2 * G') :
    ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous (2 * G' - δ) ∧ q₂.IsHomogeneous (2 * G' - G) ∧
      (natDegreeNeEval K 1 * natDegreeNeEval K 2) ^ G' = h * q₁ + natDegreeNeEval K v ^ G * q₂ := by
  fin_cases v
  · exact absurd rfl hvImpl
  · exact SupportMonomialSubsetWeightTheory.isHomogeneousEqPow_2 h0 hh h1 h2
  · exact SupportMonomialSubsetWeightTheory.isHomogeneousEqPow_3 h0 hh h1 h2

variable (p K m) in
def hcoordEachInl (G' : ℕ) : idealMvPowerSeries K (depInProof_17 (m + 1)) := supIdentity p K m (grpOver p _ K ((natDegreeNeEval K 1 * natDegreeNeEval K 2) ^ G'))

theorem submoduleDepMembership_13 (G' : ℕ) {ω : Fin 7 → ℝ} {τ : ℝ} (h0 : ω 0 ≤ τ) (h1 : ω 1 ≤ τ) :
    hcoordEachInl p K m G' ∈ submoduleDep p _ K ω (τ * (2 * G')) := by
  have h := SupportMonomialSubsetWeightTheory.supIdentityMemSubmoduleDep (p := p) (m := m) (isHomogeneousInProof_88 (K := K) G') h0 h1
  rwa [show ((2 * G' : ℕ) : ℝ) = 2 * G' by push_cast; ring] at h

theorem wittVectorNeZero [CharP K p] (G' : ℕ) {z : Fin 7 → ℤ} (h1 : ¬ (p : ℤ) ∣ z 1) (h2 : ¬ (p : ℤ) ∣ z 0 + z 1) :
    ev K _ (wittVector_2 p K z) (hcoordEachInl p K m G') ≠ 0 := by
  have hpmImpl : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have key : (ev K _ (0 : Pt p (Fin 7) K)).comp ((algebraicIndependentEqZero _ K (wittVector_2 p K z)).comp ((supIdentity p K m).comp (grpOver p _ K))) =
      aeval fun i : Fin 2 => ((z (i.castLE (by norm_num)) : ℤ) : K) := by
    refine algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, SupportMonomialSubsetWeightTheory.supIdentityEqCastLE,
      SupportMonomialSubsetWeightTheory.wittVectorEqPow, depEqConstantCoeff, map_add, map_pow, constantCoeff_X, aeval_X, map_intCast,
      zero_pow hpmImpl, add_zero]
  have logHeightLeFinrank : ev K _ (wittVector_2 p K z) (hcoordEachInl p K m G') =
      aeval (fun i : Fin 2 => ((z (i.castLE (by norm_num)) : ℤ) : K)) ((natDegreeNeEval K 1 * natDegreeNeEval K 2) ^ G') := by
    rw [← key, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, depIdentity_13, Pt.wittVectorIdentity_4, add_zero]
    rfl
  rw [logHeightLeFinrank]
  have hz1Impl : ((z 1 : ℤ) : K) ≠ 0 := fun h => h1 ((CharP.intCast_eq_zero_iff K p _).1 h)
  have hz2 : ((z 0 : ℤ) : K) + ((z 1 : ℤ) : K) ≠ 0 := fun h =>
    h2 ((CharP.intCast_eq_zero_iff K p _).1 (by push_cast; exact h))
  change aeval _ ((X 1 * (X 0 + X 1)) ^ G') ≠ 0
  simp only [map_pow, map_mul, map_add, aeval_X]
  exact pow_ne_zero _ (mul_ne_zero hz1Impl hz2)

theorem mulMemSubmodule_21 [CharP K p] {v : Fin 3} (hvImpl : v ≠ 0) {h : MvPolynomial (Fin 2) K} {δ G G' : ℕ} (h0 : h ≠ 0)
    (hh : h.IsHomogeneous δ) (h1 : δ ≤ G') (h2 : δ + G ≤ 2 * G') {𝒬 : Submodule K (idealMvPowerSeries K (depInProof 2 (m + 1)))}
    {μ θ g N : ℝ} (hθ : 0 ≤ θ) (hμ0 : 0 ≤ μ) (hμ : 𝒬 ≤ submoduleDep p _ K 1 μ)
    (hc : grpOver p _ K h ∈ Submodule.span K {x | ∃ P ∈ 𝒬, ∃ A ∈ submoduleDep p _ K 1 (δ : ℝ), x = P * A})
    {𝒦 : Submodule K (idealMvPowerSeries K (depInProof_17 (m + 1)))}
    (hK : ∀ P ∈ 𝒬, ∀ R, R ∈ submoduleDep p _ K 1 (2 * G' + θ) → R ∈ submoduleDep_6 p _ K (valuationLtOne_2 {4, 5, 6}) θ →
      R ∈ submoduleDep p _ K (valuationLtOne_2 {0, 1}) (4 * θ) → supIdentity p K m P * R ∈ 𝒦)
    (hg : g + 3 * θ < G) (hN : μ + 2 * G' + θ ≤ N) {Q : idealMvPowerSeries K (depInProof_17 (m + 1))} (hQ : Q ∈ submoduleDep_6 p _ K 1 θ) :
    hcoordEachInl p K m G' * Q ∈ 𝒦 ⊔ (submoduleInProof_210 p K m v (3 * θ) ⊓ submoduleDep_5 p _ K N) ⊔ (submoduleDep_7 p _ K (valuationLtOne_2 {6}) g ⊓ submoduleDep_5 p _ K N) := by
  obtain ⟨q₁, q₂, hq₁, hq₂, hf⟩ := formsImpl h0 hh hvImpl h1 h2
  have hsplit : hcoordEachInl p K m G' * Q =
      supIdentity p K m (grpOver p _ K h * grpOver p _ K q₁) * Q + supIdentity p K m (grpOver p _ K (natDegreeNeEval K v)) ^ G * (supIdentity p K m (grpOver p _ K q₂) * Q) := by
    rw [hcoordEachInl, hf, map_add, map_mul, map_mul, map_pow, map_add, map_mul, map_mul, map_pow]
    ring
  rw [hsplit]
  refine Submodule.add_mem _ ?_ ?_
  ·
    have hGrpOverEqBy : grpOver p _ K q₁ ∈ submoduleDep p (depInProof 2 (m + 1)) K 1 ((2 * G' - δ : ℕ) : ℝ) := by
      intro a ha
      exact le_of_eq (grpOverMemSubmoduleDep (fun _ => Nat.succ_pos m) hq₁ ha)
    have hcast : (δ : ℝ) + ((2 * G' - δ : ℕ) : ℝ) = 2 * G' := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hgen : ∀ x ∈ Submodule.span K {x | ∃ P ∈ 𝒬, ∃ A ∈ submoduleDep p _ K 1 (δ : ℝ), x = P * A},
        supIdentity p K m (x * grpOver p _ K q₁) * Q ∈ 𝒦 ⊔ (submoduleInProof_210 p K m v (3 * θ) ⊓ submoduleDep_5 p _ K N) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨P, hP, A, hA, rfl⟩ := hx
        have hA' : A * grpOver p _ K q₁ ∈ submoduleDep p (depInProof 2 (m + 1)) K 1 (2 * G' : ℝ) := hcast ▸ mulMemDep hA hGrpOverEqBy
        rw [mul_assoc]
        exact SupportMonomialSubsetWeightTheory.supIdentityMemSubmodule_3 v (hμ hP) hA' (fun R hR₁ hR₂ hMonoIdentity_6 => hK P hP R hR₁ hR₂ hMonoIdentity_6) hN hQ
      | zero => simp
      | add x y _ _ hx hy =>
        rw [add_mul, map_add, add_mul]
        exact Submodule.add_mem _ hx hy
      | smul c x _ hx =>
        rw [smul_mul_assoc, map_smul, smul_mul_assoc]
        exact Submodule.smul_mem _ c hx
    exact Submodule.mem_sup_left (hgen _ hc)
  ·
    have hSupIdentityIdentity_2 : supIdentity p K m (grpOver p _ K q₂) ∈ submoduleDep p _ K 1 ((1 : ℝ) * ((2 * G' - G : ℕ) : ℝ)) :=
      SupportMonomialSubsetWeightTheory.supIdentityMemSubmoduleDep hq₂ le_rfl le_rfl
    have hW := mulMemDep_9 hSupIdentityIdentity_2 hQ
    have encodeInProof_9 : (G : ℝ) + (1 * ((2 * G' - G : ℕ) : ℝ) + θ) ≤ N := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      linarith
    have h3 := SupportMonomialSubsetWeightTheory.supIdentityMemSubmodule_2 (m := m) v hg encodeInProof_9 hW
    exact SetLike.le_def.1 (sup_le_sup_right le_sup_right _) h3

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
