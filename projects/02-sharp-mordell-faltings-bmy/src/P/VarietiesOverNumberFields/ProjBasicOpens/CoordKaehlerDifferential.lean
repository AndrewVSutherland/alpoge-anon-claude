module
public import P.VarietiesOverNumberFields.ProjBasicOpens.NumberFieldAbcStatementCondition
public import P.VarietiesOverNumberFields.ProjBasicOpens.UnfoldFunctionField
public import P.VarietiesOverNumberFields.ProjBasicOpens.FunctionFieldToAlgebra

@[expose] public section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry SchemeToBaseSpecToBaseData

attribute [-instance] SchemeToBaseSpecToBaseData.instCharZeroAdjoinRoot

private lemma exteriorPowerIdentity_14 {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (hn : n = 1) (c : R) (u : M) :
    c • exteriorPower.ιMulti R n (fun _ : Fin n => u) =
      exteriorPower.ιMulti R n (fun _ : Fin n => c • u) := by
  subst hn
  apply (exteriorPower.oneEquiv R M).injective
  simp [exteriorPower.oneEquiv_ιMulti]

private lemma exteriorPowerNeZero_2 {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (hn : n = 1) {u : M} (hu : u ≠ 0) :
    exteriorPower.ιMulti R n (fun _ : Fin n => u) ≠ 0 := by
  subst hn
  intro h
  apply hu
  simpa [exteriorPower.oneEquiv_ιMulti] using congrArg (exteriorPower.oneEquiv R M) h

theorem coordKaehlerDifferential : PointPresheafCondition_2 := by
  intro F _ _ P s x hs hx
  have ht0Impl : (coordInProof_5 : toBaseDim.K) ≠ 0 := unfoldFunctionField
  have hD : KaehlerDifferential.D ℚ toBaseDim.K coordInProof_5 ≠ 0 :=
    functionFieldToAlgebra
  have ht1Impl : (coordInProof_5 : toBaseDim.K) - 1 ≠ 0 := by
    intro h
    apply hD
    rw [sub_eq_zero.mp h]
    exact Derivation.map_one_eq_zero _
  have hvalImpl : ∀ i, (![1, x] : Fin 2 → F) i =
      P.iso ((toBaseDim.X.residue P.pt).hom
        ((![1, s] : Fin 2 → toBaseDim.X.presheaf.stalk P.pt) i)) := by
    intro i
    fin_cases i
    · simp
    · simp [hx]
  have hunit : ∃ i, IsUnit ((![1, s] : Fin 2 → toBaseDim.X.presheaf.stalk P.pt) i) :=
    ⟨0, by simp⟩
  constructor
  · have hc : ∀ i : Fin 2, functionFieldInProof_5 i =
        algebraMap (toBaseDim.X.presheaf.stalk P.pt) toBaseDim.K
          ((![1, s] : Fin 2 → toBaseDim.X.presheaf.stalk P.pt) i) •
            (1 : toBaseDim.K) := by
      intro i
      fin_cases i
      · simp only [functionFieldInProof_5, Fin.zero_eta, Matrix.cons_val_zero, map_one, one_smul]
        rfl
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
          mul_one]
        rw [hs]
        rfl
    exact ⟨1, ![1, s], one_ne_zero, hc, hunit, hvalImpl⟩
  · have hw : dimInProof_11 0 ≠ 0 := by
      simp only [dimInProof_11, Matrix.cons_val_zero]
      exact exteriorPowerNeZero_2 rfl (smul_ne_zero (inv_ne_zero (mul_ne_zero ht0Impl ht1Impl)) hD)
    refine ⟨dimInProof_11 0, ![1, s], hw, ?_, hunit, hvalImpl⟩
    intro i
    fin_cases i
    · simp
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hs]
      simp only [dimInProof_11, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [exteriorPowerIdentity_14 (n := toBaseDim.dim) rfl, smul_smul]
      congr 3
      field_simp

end Arithmetic.V.SchemeSetting
