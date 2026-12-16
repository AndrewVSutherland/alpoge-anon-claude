import P.TranscendenceValuations.CurveOrbitPoints.AnalyticAtAlgebraicIndependent
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ProjectiveDynamics.CurveOrbitUltraproduct
open MvPolynomial IntermediateField FunctionFieldHeights
open ValuationHeightToolkit (totalDegreeEqAeval)
variable {κ : Type} [Field κ]

theorem addSubmonoidAeval (Ω : Type) [Field Ω] [Algebra κ Ω] [IsAlgClosed Ω] [Algebra (frameInProof κ) Ω] [IsScalarTower κ (frameInProof κ) Ω]
    [Algebra.IsAlgebraic (frameInProof κ) Ω] [IsAlgClosed κ] [CharZero κ] (isRelPrimeBind : IsAlgClosedPrimeCondition_6) (evalIff_7 : NumberFieldSubringCondition_3) {f : EncPrimrecCondition κ 2} (d2 : 2 ≤ f.d)
    {A B : addSubmonoidInProof κ 2} {m : ℕ} (hA : A.IsHomogeneous m) (hB : B.IsHomogeneous m) (submoduleInProof_36 : Transcendental κ (finrankIdentity A B))
    (al : IsAlgebraic κ⟮algebraMap (frameInProof κ) Ω (finrankIdentity A B)⟯ (algebraMap (frameInProof κ) Ω (finrankIdentity (f.pull A) (f.pull B)))) : AddSubmonoidIsHomogeneousCondition_2 f := by
  obtain ⟨x, hx⟩ : ∃ x : Fin (2 + 1) → Ω, ∀ P : addSubmonoidInProof κ 2, aeval x P = algebraMap (frameInProof κ) Ω (algebraMap (addSubmonoidInProof κ 2) (frameInProof κ) P) :=
    ⟨_, fun P => (AlgHom.congr_fun (aeval_unique ((IsScalarTower.toAlgHom κ (frameInProof κ) Ω).comp
      (IsScalarTower.toAlgHom κ (addSubmonoidInProof κ 2) (frameInProof κ)))) P).symm⟩
  have ind : AlgebraicIndependent κ x := algebraicIndependent_iff_injective_aeval.2 fun a b h =>
    IsFractionRing.injective (addSubmonoidInProof κ 2) (frameInProof κ) ((algebraMap (frameInProof κ) Ω).injective ((hx a).symm.trans (h.trans (hx b))))
  have valuationBound : ∀ P : addSubmonoidInProof κ 2, aeval x P ∈ adjoin κ (Set.range x) := fun P => algebra_adjoin_le_adjoin κ _ (by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
  have submoduleInProof_8 : ∀ b : frameInProof κ, algebraMap (frameInProof κ) Ω b ∈ adjoin κ (Set.range x) := fun b => by
    obtain ⟨P, Q, -, rfl⟩ := IsFractionRing.div_surjective (A := addSubmonoidInProof κ 2) b
    rw [map_div₀, ← hx, ← hx]; exact div_mem (valuationBound P) (valuationBound Q)
  have alg : ∀ a : Ω, IsAlgebraic (adjoin κ (Set.range x)) a := fun a =>
    (Algebra.IsAlgebraic.isAlgebraic (R := frameInProof κ) a).ringHom_of_comp_eq
      ((algebraMap (frameInProof κ) Ω).codRestrict (adjoin κ (Set.range x)) submoduleInProof_8) (RingHom.id Ω) (RingHom.injective _) (RingHom.ext fun _ => rfl)
  obtain ⟨φ, -, hφ⟩ := isRelPrimeBind.2 κ Ω f d2 x ind alg
  have eg : ∀ A B : addSubmonoidInProof κ 2, algebraMap (frameInProof κ) Ω (finrankIdentity A B) = aeval x A / aeval x B := fun A B => by
    rw [hx, hx]; exact map_div₀ _ _ _
  have mu : algebraMap (frameInProof κ) Ω (finrankIdentity A B) ∈ adjoin κ (totalDegreeEqAeval x) := by rw [eg]; exact aevalMemAdjoin_6 hA hB (ind.ne_zero 0)
  have h1 := (hφ 1).app
  rw [f.fIdentity_7] at h1
  have hp : ∀ A : addSubmonoidInProof κ 2, (φ ^ 1) (aeval x A) = aeval x (f.pull A) := fun A => by
    rw [comp_aeval_apply, EncPrimrecCondition.aevalIdentity_22]; exact congrArg (aeval · A) (funext h1)
  refine evalIff_7 κ Ω f d2 1 x (φ ^ 1) (algebraMap (frameInProof κ) Ω (finrankIdentity A B)) one_pos ⟨hφ 1, isAlgebraic_algebraMap (⟨_, mu⟩ : adjoin κ (totalDegreeEqAeval x)),
    (transcendental_algebraMap_iff (algebraMap (frameInProof κ) Ω).injective).2 submoduleInProof_36, ?_⟩ mu
  have e : (φ ^ 1) (algebraMap (frameInProof κ) Ω (finrankIdentity A B)) = algebraMap (frameInProof κ) Ω (finrankIdentity (f.pull A) (f.pull B)) := by
    rw [eg, eg, map_div₀, hp, hp]
  rw [e]; exact al

end ProjectiveDynamics.CurveOrbitUltraproduct
