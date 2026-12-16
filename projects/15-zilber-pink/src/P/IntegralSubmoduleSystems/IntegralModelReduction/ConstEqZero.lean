module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.RelGrpOver
public import P.IntegralSubmoduleSystems.IntegralModelReduction.ComapMatrixEq
public import P.IntegralSubmoduleSystems.IntegralModelReduction.AddBound
import P.Framework.SubmoduleSystems.MeasuredSystems.RelIdentity
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.RelLeENNReal

@[expose] public section

noncomputable section
open scoped ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction BinaryForms

namespace PairCondition
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PairCondition 𝔽 O M P 𝔓)

theorem valueNonneg_109 (𝔟 : SaturatedFamily M) (s : O) (E : ℝ) : 0 ≤ B.relGrpOver_3 𝔟 s E :=
  Real.iInf_nonneg fun _ => ENNReal.toReal_nonneg

theorem mulBoundInProof_47 (𝔟 : SaturatedFamily M) (s : O) {E : ℝ} (hE : 0 ≤ E) : B.relGrpOver_3 𝔟 s E ≤ E * 𝔟.rank := by
  set T := B.T
  set I := B.grpOver (𝔟.fiber (algebraMap O 𝔽 s, 1))
  have hp : (algebraMap O 𝔽 s, (1 : 𝔽)) ≠ 0 := by simp [Prod.ext_iff]
  have hpure := B.hGrpOverIdentity (𝔟.fiber (algebraMap O 𝔽 s, 1))
  have hrk : T.localRank I = 𝔟.rank := by rw [hpure.2, SaturatedFamily.tendstoNhdsUniqueEq 𝔟 hp]
  have hIcoInclusion : T.rel I (T.scale E I) = ENNReal.ofReal (E * 𝔟.rank) := by
    have h := PadicValIntPureTheory.relEqENNReal_5 (T := T) hpure.1 (bot_le : (⊥ : T.Sub Unit) ≤ I) hE
    rw [bot_sup_eq, T.rel_eq_zero_of_le bot_le, add_zero, hrk] at h
    exact h
  have hbdd : BddBelow (Set.range fun e : ℕ => (T.rel I
      (B.optionEquivLeftEqAeval_3 (monomialRow (s, 1) e) (B.grpOver (𝔟.b e)) ⊔ T.scale E I)).toReal) :=
    ⟨0, by rintro _ ⟨e, rfl⟩; exact ENNReal.toReal_nonneg⟩
  refine (ciInf_le hbdd 0).trans ?_
  have hle : T.rel I (B.optionEquivLeftEqAeval_3 (monomialRow (s, 1) 0) (B.grpOver (𝔟.b 0)) ⊔ T.scale E I) ≤ T.rel I (T.scale E I) :=
    RelAddEdistTheory.relBound _ _ le_sup_right
  have hnn : 0 ≤ E * 𝔟.rank := mul_nonneg hE (by rw [← hrk]; exact ENNReal.toReal_nonneg)
  calc _ ≤ (T.rel I (T.scale E I)).toReal := ENNReal.toReal_mono (by rw [hIcoInclusion]; exact ENNReal.ofReal_ne_top) hle
    _ = E * 𝔟.rank := by rw [hIcoInclusion, ENNReal.toReal_ofReal hnn]

theorem constEqZero_3 (s : O) (E : ℝ) : B.relGrpOver_3 (SaturatedFamily.const (⊤ : M.Sub Unit)) s E = 0 := by
  classical
  refine le_antisymm ?_ (B.valueNonneg_109 _ s E)
  have hbdd : BddBelow (Set.range fun e : ℕ =>
      (B.T.rel (B.grpOver ((SaturatedFamily.const (⊤ : M.Sub Unit)).fiber (algebraMap O 𝔽 s, 1)))
        (B.optionEquivLeftEqAeval_3 (monomialRow (s, 1) e) (B.grpOver ((SaturatedFamily.const (⊤ : M.Sub Unit)).b e)) ⊔
          B.T.scale E (B.grpOver ((SaturatedFamily.const (⊤ : M.Sub Unit)).fiber (algebraMap O 𝔽 s, 1))))).toReal) :=
    ⟨0, by rintro _ ⟨e, rfl⟩; exact ENNReal.toReal_nonneg⟩
  refine (ciInf_le hbdd 1).trans (le_of_eq ?_)
  rw [SaturatedFamily.constEqS, SaturatedFamily.constEqTop]
  set t : Matrix Unit (Fin 1) O := monomialRow (s, 1) 1 with ht
  set r : Matrix (Fin 1) Unit O := Matrix.of fun _ _ => 1 with hr
  have htrImpl : t * r = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp [ht, hr, monomialRow]
  have hmono : ∀ {X Y : B.T.Sub (Fin 1)}, X ≤ Y → B.optionEquivLeftEqAeval_3 t X ≤ B.optionEquivLeftEqAeval_3 t Y := fun h =>
    (B.iso Unit).monotone (SubmoduleSystem.Sub.monoIdentity _ ((B.iso (Fin 1)).symm.monotone h))
  have hr' : B.optionEquivLeftEqAeval_3 r (B.grpOver (⊤ : M.Sub Unit)) ≤ B.grpOver (⊤ : M.Sub (Fin 1)) :=
    le_trans (B.toLinearMapIdentity r ⊤) (B.grpOver.monotone le_top)
  have hle : B.grpOver (⊤ : M.Sub Unit) ≤ B.optionEquivLeftEqAeval_3 t (B.grpOver (⊤ : M.Sub (Fin 1))) := by
    calc B.grpOver (⊤ : M.Sub Unit) = B.optionEquivLeftEqAeval_3 (t * r) (B.grpOver (⊤ : M.Sub Unit)) := by rw [htrImpl, B.matrixEqX]
      _ = B.optionEquivLeftEqAeval_3 t (B.optionEquivLeftEqAeval_3 r (B.grpOver (⊤ : M.Sub Unit))) := (B.xIdentity_19 t r _).symm
      _ ≤ B.optionEquivLeftEqAeval_3 t (B.grpOver (⊤ : M.Sub (Fin 1))) := hmono hr'
  rw [B.T.rel_eq_zero_of_le (le_sup_of_le_left hle)]
  simp

theorem constEqZero_2 (s : O) (E : ℝ) : B.relGrpOver_3 (SaturatedFamily.const (⊥ : M.Sub Unit)) s E = 0 := by
  unfold relGrpOver_3
  simp only [SaturatedFamily.constEqS, B.subEqBot]
  simp [B.T.rel_eq_zero_of_le bot_le]

end PairCondition
end ZeroFreeHalfPlane.Field
