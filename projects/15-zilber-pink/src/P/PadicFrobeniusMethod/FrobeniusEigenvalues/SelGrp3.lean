import P.PadicFrobeniusMethod.FrobeniusEigenvalues.CoeUnitsInvGrp
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.FrobeniusProofAssembly.TopConditionCondition
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.hMap_11
open Matrix Dt
open SubgroupZModCondition (subringInProof Eqv isAlgebraicIff MvPolynomialIsHomogeneousCondition_2)
variable {p n m N N' M : ℕ} {a b : FlipCondition n (expAevalIdentity p)} {q : primesSubringMonomial p} {r : ℝ}
variable {g u x y : U n p}
theorem selGrp_5 (grp : MvPolynomialTopCondition_7) (red : MvPolynomialTopCondition_5) (rat : MvPolynomialTopCondition_20) (elimBound : SubringCountableCondition) : MvPolynomialTopCondition_173 := fun D C g selImpl => by
  obtain ⟨c1, -, grp⟩ := grp D C g selImpl
  obtain ⟨c2, -, red⟩ := red D C g selImpl
  obtain ⟨c3Impl, -, rat⟩ := rat D C g selImpl
  refine ⟨c1 + c2 + c3Impl + g.s.N * g.s.N + 2, by omega, fun p hp e eg hc P b γ S N bs h => ?_⟩
  have ga := (grp p e eg (by omega)).2.1
  have fr := (red p e eg (by omega)).1
  obtain ⟨-, r1, r2⟩ := rat p e eg (by omega) P b γ bs
  subst eg
  obtain ⟨-, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
  choose J hJImpl using fun η : S => r2 η (h η η.2).1 (h η η.2).2.1
  have j1Impl := fun η η' => (r1 _ _ (hJImpl η)).1 _ _ (hJImpl η')
  have j2Impl := fun η : S => (r1 _ _ (hJImpl η)).2 (h η η.2).2.2.1
  have hValuationSubringGtPowerSeries : ∀ η η', J (η * η') = J η * J η' := fun η η' => ((r1 _ _ (hJImpl _)).1 _ _ (j1Impl η η').1).2.1 rfl
  let φ : S →* FlipCondition e.s.N e.K := ⟨⟨J, by
    have := (emptyMembership e.hH.1 (j2Impl 1).1).2.1
    rw [← Matrix.mul_one (J 1), ← this, ← Matrix.mul_assoc, ← hValuationSubringGtPowerSeries, one_mul]⟩, hValuationSubringGtPowerSeries⟩
  have o : ∀ η : S, ∃ m, η ^ (m + 1) = 1 := fun η => by
    obtain ⟨u, hu⟩ := (h η η.2).2.2.2.2.1
    have k := fun j => h _ (S.pow_mem η.2 j)
    simp only [← hu, ← Units.val_pow_eq_pow_val] at k
    obtain ⟨m, a, b⟩ := exp hp.out (fun j => (k j).2.2.2) three_pos
    refine ⟨m, Subtype.ext ?_⟩
    rw [SubmonoidClass.coe_pow, ← hu, ← Units.val_pow_eq_pow_val]
    exact (fr P ok).2.2.2 _ ⟨ga (k _).1, a, iffMatrixMatrix.2 fun q => coe_units_inv (u ^ (m + 1)) ▸ (normIff_2.1 b q).subAddCancelMono (normLeHouse q 3) outEqF⟩ (k _).2.1
  have i : ∀ η, e.I (φ η) := fun η => ChevalleyGroups.aMembership_3 (e.starIdentity (by omega)) (j2Impl η).1
  obtain ⟨f, hf⟩ := e.idealInclusion e.s.N
  refine (Function.Embedding.encard_le (t := Set.univ) ⟨fun η => ⟨f (φ η), trivial⟩, fun η η' k => ?_⟩).trans ?_
  · obtain ⟨m, hm⟩ := o η
    obtain ⟨m', hm'⟩ := o (η ^ m * η')
    have := zEqOne_2 elimBound e.toLoc (by omega) (i (η ^ m * η')) (by
      rw [← map_one φ, ← hm, pow_succ, map_mul, map_mul, ← Matrix.mul_sub]
      exact .mul (i _) (hf _ _ (i _) (i _) (j2Impl _).2.1 (j2Impl _).2.1 (congrArg Subtype.val k).symm)) m'.succ_ne_zero
      (by rw [← map_pow, hm', map_one])
    replace this : η ^ m * η' = 1 := Subtype.ext ((j1Impl _ 1).2.2 (this.trans (map_one φ).symm))
    exact (show η = η' by rw [← mul_one η, ← this, ← mul_assoc, ← pow_succ', hm, one_mul])
  · rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, ← Nat.cast_pow, Nat.cast_le]
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod]
    exact Nat.pow_le_pow_right hp.out.pos (by omega)
end PureShimura.PadicFrobenius.hMap_11
