module

public import P.ResidueConePoints.GaloisConjugateShifts.ContainsSpecialLinear
public import P.ResidueConePoints.PrimewiseSpans.UnivEqAevalIdentity
import P.ResidueConePoints.PrimewiseSpans.AevalIdentityEqCore
import P.ResidueConePoints.GaloisConjugateShifts.AevalIdentityEqUniv
import P.ResidueConePoints.TransvectionCones.Reindex
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ArtinLSeries.GaloisConjugateShifts.MeasureTheoryBigOperatorsTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ArtinLSeries.GaloisConjugateShifts

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem univEqRes (w : PairMemDomUpperData L) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} (hn : 1 ≤ n)
    (hrp : r < (P : ℕ)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : IsUniformLocal (fun o i => E i o))
    {a : ℝ≥0} (ha : 0 < a) (b c : κ → ℕ → ℝ → ℝ≥0) (hb : ∀ β, MeasurableCondition n (b β)) (hc : ∀ β, MeasurableCondition n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange (P : ℕ) ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (z : OnePoint (AlgebraicClosureZMod P) → (w.A.res P).M.F)
    (hz : ∀ v : Fin 3, z ((((v.val + 1 : ℕ) : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) =
      resInProof_7 w P n (fun β i => (a • artinLSeries_2 r (b β) (c β)) i)
        (fun _ => (((v.val + 1 : ℕ) : ℤ) : ZMod ((P : ℕ) ^ n))) E)
    (u : ZMod ((P : ℕ) ^ n)) :
    frobeniusLimit (P : ℕ) (Finset.univ.image fun v : Fin 3 => ((((v.val + 1 : ℕ) : ℤ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P))) z
        (((u.val : ℕ) : AlgebraicClosureZMod P) : OnePoint (AlgebraicClosureZMod P)) =
      resInProof_7 w P n (fun β i => ((3 * a) • matrixZModToNNReal r a (b β) (c β)) i) (fun _ => u) E := by
  classical
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have powLePowIffRightOfLtOne : ∀ (s : ZMod ((P : ℕ) ^ n)) (V : Fin (r + 1) → ZMod ((P : ℕ) ^ n)),
      ArtinLSeries.ProjectiveLineCones.aevalIdentity_6 (-s) (ArtinLSeries.ProjectiveLineCones.aevalIdentity_6 s V) = V := by
    intro s V
    simp only [ArtinLSeries.ProjectiveLineCones.aevalIdentity_6]
    rw [Matrix.mulVec_mulVec, ArtinLSeries.ProjectiveLineCones.matrixIdentity_46, neg_add_cancel, ArtinLSeries.ProjectiveLineCones.matrixEqOne_7, Matrix.one_mulVec]
  have hZMod_18 : ∀ (s : ZMod ((P : ℕ) ^ n)) (V : Fin (r + 1) → ZMod ((P : ℕ) ^ n)),
      ArtinLSeries.ProjectiveLineCones.aevalIdentity_6 s (ArtinLSeries.ProjectiveLineCones.aevalIdentity_6 (-s) V) = V := by
    intro s V
    have := powLePowIffRightOfLtOne (-s) V
    rwa [neg_neg] at this
  let eT : ZMod ((P : ℕ) ^ n) → (((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃
      ((κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1) → ZMod ((P : ℕ) ^ n))) := fun s =>
    { toFun := fun f x => ArtinLSeries.ProjectiveLineCones.aevalIdentity_6 s (fun i => f ((x.1.1, i), x.1.2)) x.2
      invFun := fun g ν => ArtinLSeries.ProjectiveLineCones.aevalIdentity_6 (-s) (fun i => g ((ν.1.1, ν.2), i)) ν.1.2
      left_inv := fun f => funext fun ν => congrFun (powLePowIffRightOfLtOne s (fun i => f ((ν.1.1, i), ν.2))) ν.1.2
      right_inv := fun g => funext fun x => congrFun (hZMod_18 s (fun i => g ((x.1.1, x.1.2), i))) x.2 }
  let eZ : ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃
      (κ × (L ≃ₐ[ℚ] L) → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f β i => f ((β.1, i), β.2)
      invFun := fun g ν => g (ν.1.1, ν.2) ν.1.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let hEquiv_2 : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) ≃ (κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1) :=
    { toFun := fun ν => ((ν.1.1, ν.2), ν.1.2)
      invFun := fun x => ((x.1.1, x.2), x.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hZImpl : IsUniformLocal (fun ω (β : κ × (L ≃ₐ[ℚ] L)) (i : Fin (r + 1)) => E ((β.1, i), β.2) ω) :=
    ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hE eZ
  have hreImpl : ∀ (T : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (_ : ∀ β i, MeasurableCondition n (T β i)) (s : ZMod ((P : ℕ) ^ n)),
      resInProof_7 w P n T (fun _ => s) E =
        w.derivationInProof.lNeCard P n (fun x : (κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1) => T x.1.1 x.2)
          (fun x ω => ArtinLSeries.ProjectiveLineCones.aevalIdentity_6 s (fun i => E ((x.1.1, i), x.1.2) ω) x.2) := by
    intro T hT s
    have hU : IsUniformLocal fun ω (x : (κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1)) =>
        ArtinLSeries.ProjectiveLineCones.aevalIdentity_6 s (fun i => E ((x.1.1, i), x.1.2) ω) x.2 := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hE (eT s)
    rw [← ZeroFreeHalfPlane.PairMemDomUpperData.coneIdentity_12 w.derivationInProof P n hEquiv_2 (a := fun x : (κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1) => T x.1.1 x.2)
      (fun x => hT _ _) (E := fun x ω => ArtinLSeries.ProjectiveLineCones.aevalIdentity_6 s (fun i => E ((x.1.1, i), x.1.2) ω) x.2) hU]
    rfl
  have hK1 : ∀ β i, MeasurableCondition n ((a • artinLSeries_2 r (b β) (c β)) i) := fun β i =>
    ArtinLSeries.GaloisConjugateShifts.UnivProductUnivToNNRealLeToNNRealTheory.measurableInProof_8 a (hb β) (hc β) i
  have hK2 : ∀ β i, MeasurableCondition n (((3 * a) • matrixZModToNNReal r a (b β) (c β)) i) := fun β i =>
    ArtinLSeries.GaloisConjugateShifts.UnivProductUnivToNNRealLeToNNRealTheory.matrixZModToNNReal_2 ha (hb β) (hc β) (hb01 β) (fun j μ h => (hbs β j μ h).2) i
  have key := univEqAevalIdentity w.derivationInProof P h7 hn hrp hZImpl ha (fun β => b β.1) (fun β => c β.1) (fun β => hb β.1)
    (fun β => hc β.1) (fun β => hb01 β.1) (fun β => hbs β.1) (fun β => hcb β.1) z
    (fun v => (hz v).trans (hreImpl _ hK1 _)) ((u.val : ℕ) : ℤ)
  have e1 : ((((u.val : ℕ) : ℤ) : AlgebraicClosureZMod P)) = ((u.val : ℕ) : AlgebraicClosureZMod P) := Int.cast_natCast _
  have e2 : ((((u.val : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n)) = u := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [e1, e2] at key
  rw [hreImpl _ hK2 u]
  exact key

end ArtinLSeries.GaloisConjugateShifts.MeasureTheoryBigOperatorsTheory
