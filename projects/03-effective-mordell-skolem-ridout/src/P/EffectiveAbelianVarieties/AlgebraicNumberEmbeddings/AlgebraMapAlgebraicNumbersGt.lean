import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.ExistsHeightOneSpectrumAsIdeal
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ComapIffValuation
import P.EffectiveAbelianVarieties.AnalyticCones.PadicAlgClIso

open AlgebraicNumberSetting AllData ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix Module
noncomputable section
namespace ThetaConstants.repEqZero

variable {K M L : snocLast} [NumberField K] [NumberField M] [NumberField L] {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ}
  {ε : ℚ → AlgebraicNumbers} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : ZmultiplesCarrier (Fin g) →+ AllData.MatrixMvPolynomialMatrixZeroLocus A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier (Fin g)}

theorem yIdentity_45 {G C : Type} [Group G] [AddCommGroup C] (w : G →* AddMonoid.End C) {N c : ℕ}
    (f : {y : C | N • y = 0}.Finite) (h : {y : C | N • y = 0}.ncard ≤ c) : ∃ H : Subgroup G,
      H.Normal ∧ H.index ≠ 0 ∧ H.index ≤ c.factorial ∧ ∀ γ, γ ∈ H ↔ ∀ y, N • y = 0 → w γ y = y := by
  let S := {y : C | N • y = 0}
  have := f.fintype
  let a : G →* Function.End S :=
    { toFun γ y := ⟨w γ y, show N • _ = 0 by rw [← map_nsmul, show N • y.1 = 0 from y.2, map_zero]⟩
      map_one' := funext fun y => Subtype.ext (DFunLike.congr_fun w.map_one y.1)
      map_mul' γ δ := funext fun y => Subtype.ext (DFunLike.congr_fun (w.map_mul γ δ) y.1) }
  have k := Subgroup.index_ker a.toHomPerm
  refine ⟨a.toHomPerm.ker, inferInstance, k ▸ Nat.card_pos.ne', k ▸ (Subgroup.card_le_card_group _).trans
    (Nat.card_perm.trans_le (Nat.factorial_le h)), fun γ => ⟨fun q y o =>
      (congrArg Subtype.val (DFunLike.congr_fun (MonoidHom.mem_ker.1 q) (⟨y, o⟩ : S)) :), fun q => Equiv.ext fun y =>
        Subtype.ext (q _ y.2)⟩⟩

theorem algebraMapAlgebraicNumbersGt_2 {A : GaloisIsCommMonObjOfIsProperOfTheory.OverSpecGrpGaloisData K} {m : ℕ}
    (h : ∀ (w : GaloisIsCommMonObjOfIsProperOfTheory.MatrixSubmoduleArithmeticAction K) (E : GaloisIsCommMonObjOfIsProperOfTheory.RankMatrixCondition w), m < E.p → GaloisIsCommMonObjOfIsProperOfTheory.MvPolynomialSubtypeCondition A w) :
    PrimeAlgebraicNumbersCondition (fun (γ : DualCondition K) (P : AllData.MatrixMvPolynomialMatrixZeroLocus (comapIffValuation A)) => γ • P) m := by
  intro p _ i γ lt f N y n z
  let E : RankMatrixCondition (PadicAlgClNormedFieldTheory.isPrimeIffEval (i.comp (algebraMap K AlgebraicNumbers))) := ⟨p, i, fun _ => Iff.rfl⟩
  exact h _ ⟨p, i, E.above⟩ lt γ ⟨⟨p, i, E.above⟩, f⟩ N y
    (fun c => n (Int.natCast_dvd_natCast.1 ((E.valuationIff_4 N).1 c))) z

end ThetaConstants.repEqZero

end
