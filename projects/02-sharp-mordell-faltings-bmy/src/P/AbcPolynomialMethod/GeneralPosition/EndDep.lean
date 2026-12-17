import P.AbcPolynomialMethod.GeneralPosition.ArithmeticAllDegreesFormCondition

open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFrobeniusTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (ResidueGaussianGeometry)

namespace DepPrimeCondition

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

abbrev endDep (V : Type) [Zero V] : G.DepTightData dep Unit → G.DepTightData dep V := G.DepTightData.map fun _ => (0 : V)

theorem submoduleIdentity_71 {α β : Type} (f : α → β) (x : submoduleInProof_6 α) (l : List (submoduleInProof_6 α)) :
    (submoduleInProof_6.submoduleInProof_118 x l).map f = submoduleInProof_6.submoduleInProof_118 (x.map f) (l.map (submoduleInProof_6.map f)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (submoduleInProof_6.inf (y.map f)) ih

theorem submoduleIdentity_66 {α β : Type} (f : α → β) (x : submoduleInProof_6 α) (l : List (submoduleInProof_6 α)) :
    (submoduleInProof_6.submoduleInProof_45 x l).map f = submoduleInProof_6.submoduleInProof_45 (x.map f) (l.map (submoduleInProof_6.map f)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (submoduleInProof_6.sup (y.map f)) ih

variable (dep) (s : UltrafilterTendstoAtTopRepData) (V : Type) [Zero V]

theorem depInProof_66 : (G.UltrafilterTendstoAtTopRepData.M dep s (V := Unit)).map (endDep V) = G.UltrafilterTendstoAtTopRepData.M dep s (V := V) := by
  unfold G.UltrafilterTendstoAtTopRepData.M
  split
  · rfl
  · rw [submoduleIdentity_71, List.map_map]
    rfl

theorem depInProof_71 : (G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s (V := Unit)).map (endDep V) = G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s (V := V) := by
  show submoduleInProof_6.inf (submoduleInProof_6.map _ _) (submoduleInProof_6.map _ _) = _
  rw [depInProof_66, submoduleIdentity_66, List.map_map]
  rfl

theorem depInProof_107 (ω : ι → ℝ≥0) (γ : ℝ) :
    (G.UltrafilterTendstoAtTopRepData.S dep s (V := Unit) (.c ω γ)).map (endDep V) = G.UltrafilterTendstoAtTopRepData.S dep s (V := V) (.c ω γ) := by
  show submoduleInProof_6.sup (submoduleInProof_6.inf (submoduleInProof_6.map _ _) _) (submoduleInProof_6.map _ _) = _
  rw [depInProof_66, depInProof_71]
  rfl

variable {dep} {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} {n : ℕ} {ζ : BotStepLinesCases W n} {ξ : SubmoduleZModCarrier W n}
  {κ : ℝ} {l : ℝ≥0} {E : G.matrixInProof_2 dep → MixedSampleSpace → ZMod (p ^ n)}

omit [Fintype ι] [DecidableEq ι] in
theorem zIdentity_14 {A M : Type} [Zero A] [AddZeroClass M] [SMulWithZero A M] (w : G.matrixInProof_2 dep → M) :
    G.finrankIdentity dep (0 : ι → A) w = w := by
  funext ⟨β, b⟩
  cases b <;> simp [G.finrankIdentity]

omit [Fintype ι] [NeZero p] in
theorem matrixEqOne_46 : Matrix.of (valuationDistinct_6 dep p) = 1 := by
  ext α γ
  simp [valuationDistinct_6, Matrix.one_apply, Pi.single_apply, eq_comm]

theorem valuationDistinctDep (hc : ModFibreTransportBotData ζ ξ κ l) (hE : IsUniformLocal fun ω α => E α ω) (σ : ℝ) :
    subInProof_29 ξ E (valuationDistinct_6 dep p) σ ∘ endDep (ι → WittVectorSubfieldCarrier p) = G.prodGt_2 ζ E σ ∘ endDep (ι → ZMod (p ^ n)) := by
  funext x
  simp only [Function.comp_apply, subInProof_29, G.prodGt_2, G.DepTightData.map]
  rw [zIdentity_14, zIdentity_14, matrixEqOne_46, hc.matrixNeZero.base E _ hE]

end DepPrimeCondition
open DepPrimeCondition in
theorem depKey : DepPrimeCondition := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E hc hE σ s
  have key := valuationDistinctDep hc hE σ
  have hM : (G.UltrafilterTendstoAtTopRepData.M dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subInProof_29 ξ E (valuationDistinct_6 dep p) σ) =
      (G.UltrafilterTendstoAtTopRepData.M dep s (V := ι → ZMod (p ^ n))).eval (G.prodGt_2 ζ E σ) := by
    rw [← depInProof_66 dep s (ι → WittVectorSubfieldCarrier p), ← depInProof_66 dep s (ι → ZMod (p ^ n)), submoduleInProof_6.evalIdentity_17, submoduleInProof_6.evalIdentity_17, key]
  have hO : (G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s (V := ι → WittVectorSubfieldCarrier p)).eval (subInProof_29 ξ E (valuationDistinct_6 dep p) σ) =
      (G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries dep s (V := ι → ZMod (p ^ n))).eval (G.prodGt_2 ζ E σ) := by
    rw [← depInProof_71 dep s (ι → WittVectorSubfieldCarrier p), ← depInProof_71 dep s (ι → ZMod (p ^ n)), submoduleInProof_6.evalIdentity_17, submoduleInProof_6.evalIdentity_17, key]
  refine ⟨hM, hO, ?_, fun ω γ => ?_⟩
  · simp only [relDep_2, G.relDep, hM, hO]
  · rw [← depInProof_107 dep s (ι → WittVectorSubfieldCarrier p), ← depInProof_107 dep s (ι → ZMod (p ^ n)), submoduleInProof_6.evalIdentity_17, submoduleInProof_6.evalIdentity_17, key]

end Arithmetic.AllDegreesForm.MixedDepthWittComparison.DepFrobeniusTheory
