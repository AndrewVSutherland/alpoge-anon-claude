module

public import P.GaloisResidueFamilies.DepthFamilyConstruction.Depth
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.InfinitePlaceLeCard
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.PrimePowerFiltrations.EquivariantRules.TacticTraceDivisibilityY

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.FunUniqueModAddDivTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem expIdentityLeCard_12 (w : PairMemDomUpperData L) {κ : Type} [Fintype κ] [DecidableEq κ] {q q' N : ℕ} [NeZero q] [NeZero q']
    [NeZero (N * (q / N))] (hLogBound_45 : N ≤ q) (X : MixedSampleSpace → expIdentity w.D q') (submoduleExpIdentity_31 : κ → MixedSampleSpace → expIdentity w.D q)
    (hU : IsUniformLocal (pairVariables X fun o k => submoduleExpIdentity_31 k o)) :
    ∃ submoduleExpIdentity_34 : κ → MixedSampleSpace → expIdentity w.D (N * (q / N)), IsUniformLocal (pairVariables X fun o k => submoduleExpIdentity_34 k o) ∧
      eventProbability (fun o => ∃ k j, ((submoduleExpIdentity_34 k o j).val : ℕ) ≠ (submoduleExpIdentity_31 k o j).val) ≤
        Fintype.card κ * Fintype.card w.D * (N : ℝ) / q := by
  classical
  have inlInr : N ≠ 0 := fun h => NeZero.ne (N * (q / N)) (by simp [h])
  have hq1Impl : N * (q / N) ≤ q := Nat.mul_div_le q N
  obtain ⟨Θ, hΘ, hNeInProof, f, hf⟩ := QuantitativeNeZeroSubmoduleDepthData.cardBound_120 (D := κ × w.D) hq1Impl
  let Y : MixedSampleSpace → expIdentity (κ × w.D) q := fun o p => submoduleExpIdentity_31 p.1 o p.2
  let SubalgebraAddBoundMatrixIdentityData : MixedSampleSpace → expIdentity w.D q' × expIdentity (κ × w.D) q := fun o => (X o, Y o)
  have hZ0 : IsUniformLocal SubalgebraAddBoundMatrixIdentityData :=
    ExportDependsOnTheory.submoduleIndep hU (Equiv.prodCongr (Equiv.refl _) (Equiv.curry κ w.D (ZMod q)).symm)
  obtain ⟨W, hW, coeffReverse⟩ := QuantitativeNeZeroSubmoduleDepthData.indepGt_9 (σ := Unit) (fun _ => SubalgebraAddBoundMatrixIdentityData) (fun _ => hZ0.1) Θ
  have hE : IsUniformLocal (fun o (_ : Unit) => SubalgebraAddBoundMatrixIdentityData o) :=
    ExportDependsOnTheory.submoduleIndep hZ0 (Equiv.funUnique Unit (expIdentity w.D q' × expIdentity (κ × w.D) q)).symm
  have hIndepGt_3 := ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory.finTwoArrowEquivLinearIndependent hE hW coeffReverse
  let e2 : (Unit → expIdentity w.D q' × expIdentity (κ × w.D) q) × Θ ≃ (expIdentity (κ × w.D) q × Θ) × expIdentity w.D q' :=
    { toFun := fun a => (((a.1 ()).2, a.2), (a.1 ()).1)
      invFun := fun b => (fun _ => (b.2, b.1.1), b.1.2)
      left_inv := fun a => Prod.ext (funext fun u => by cases u; rfl) rfl
      right_inv := fun b => rfl }
  have hYW : IsUniformLocal (pairVariables (pairVariables Y W) X) := ExportDependsOnTheory.submoduleIndep hIndepGt_3 e2
  obtain ⟨hu, hpr⟩ := hf Y W X hYW
  refine ⟨fun k o j => f (Y o) (W o) (k, j), ?_, ?_⟩
  · exact ExportDependsOnTheory.submoduleIndep hu ((Equiv.prodComm _ _).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.curry κ w.D (ZMod (N * (q / N))))))
  · have logHeightLeFinrank : (fun o => ∃ k j, ((f (Y o) (W o) (k, j)).val : ℕ) ≠ (submoduleExpIdentity_31 k o j).val) =
        (fun o => ∃ p : κ × w.D, (f (Y o) (W o) p).val ≠ (Y o p).val) := by
      funext o
      exact propext ⟨fun ⟨k, j, h⟩ => ⟨(k, j), h⟩, fun ⟨p, h⟩ => ⟨p.1, p.2, h⟩⟩
    rw [logHeightLeFinrank]
    refine hpr.trans ?_
    rw [Fintype.card_prod]
    have hCastPosIdentity : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have hmodImpl : (q : ℝ) - (N : ℝ) * ((q / N : ℕ) : ℝ) ≤ N := by
      have h1 : q % N + N * (q / N) = q := Nat.mod_add_div q N
      have h2 : q % N < N := Nat.mod_lt q (Nat.pos_of_ne_zero inlInr)
      have h3 : ((q % N : ℕ) : ℝ) + (N : ℝ) * ((q / N : ℕ) : ℝ) = q := by exact_mod_cast h1
      have h4 : ((q % N : ℕ) : ℝ) ≤ N := by exact_mod_cast h2.le
      linarith
    push_cast
    refine div_le_div_of_nonneg_right ?_ hCastPosIdentity.le
    exact mul_le_mul_of_nonneg_left hmodImpl (by positivity)

end ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.FunUniqueModAddDivTheory
