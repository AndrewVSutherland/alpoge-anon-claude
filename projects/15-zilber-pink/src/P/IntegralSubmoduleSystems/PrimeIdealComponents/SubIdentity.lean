module
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.SubFib

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroFreeHalfPlane.Field.BigOperatorsLamTheory
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms

variable {𝔽 : Type} [Field 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽} {T : ClosedSubmoduleSystem} (b : ClosedGrpOverSubData M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrixIdentity_1227 (R : Type) [CommRing R] {μ κ' ι' : Type} [Fintype κ'] (s : Matrix μ κ' ℤ)
    (t : Matrix κ' ι' ℤ) : intMatrixCast R (s * t) = intMatrixCast R s * intMatrixCast R t := by
  ext i j
  simp [intMatrixCast, Matrix.mul_apply]

theorem matrixEqOne_118 (R : Type) [CommRing R] {ι' : Type} [DecidableEq ι'] :
    intMatrixCast R (1 : Matrix ι' ι' ℤ) = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [intMatrixCast, Matrix.one_apply, hij]

theorem submoduleSystemSubLe_15 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ' ι' ℤ) (U : T.Sub Unit) :
    (U.pow ι').map t ≤ U.pow κ' := by
  rw [SubmoduleSystem.Sub.iffIffConst]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.mp hy
  rw [SubmoduleSystem.Sub.aevalMemSubmodule_3] at hx ⊢
  intro k
  have hmem := Submodule.sum_mem U.1 (t := (Finset.univ : Finset ι'))
    (fun i _ => Submodule.smul_mem U.1 (t k i) (hx i))
  convert hmem using 1
  funext u
  simp [arithmeticActionEqSum, Finset.sum_apply]

theorem matrixBound_118 (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    (aevalEqRange b n E S).map t ≤ aevalEqRange b n E (S.map (intMatrixCast 𝔽 t)) := by
  have hB := (b.pure S).1.1
  have hB' := (b.pure (S.map (intMatrixCast 𝔽 t))).1.1
  refine (le_inf (SubmoduleSystem.Sub.monoIdentity t inf_le_left) (SubmoduleSystem.Sub.monoIdentity t inf_le_right)).trans
    (inf_le_inf (submoduleSystemSubLe_15 t n) ?_)
  rw [← ClosedSubmoduleSystem.mapMatrixEqUnits (-E) t hB, ClosedSubmoduleSystem.monotoneInProof (-E) (T.map_mem_C t _ hB) hB']
  exact b.map t S

theorem matrixIdentity_565 [DecidableEq ι] (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    (hNLtE : n ≤ T.scale (-E) T.o) (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : s * t = 1) (S : M.Sub ι) :
    (aevalEqRange b n E S).map t = aevalEqRange b n E (S.map (intMatrixCast 𝔽 t)) := by
  classical
  have hst : intMatrixCast 𝔽 s * intMatrixCast 𝔽 t = 1 := by rw [← matrixIdentity_1227, h, matrixEqOne_118]
  have hback : (S.map (intMatrixCast 𝔽 t)).map (intMatrixCast 𝔽 s) = S := by
    rw [SubmoduleSystem.Sub.hIdentity, hst, SubmoduleSystem.Sub.matrixEqS]
  have hz : (1 - t * s) * t = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h, Matrix.mul_one, sub_self]
  have hMatrixEqBy_10 : S.map (intMatrixCast 𝔽 t) ≤ (⊥ : M.Sub κ).comap (intMatrixCast 𝔽 (1 - t * s)) := by
    rw [← SubmoduleSystem.Sub.comapSubmoduleIff, SubmoduleSystem.Sub.hIdentity, ← matrixIdentity_1227, hz]
    simp [intMatrixCast]
  have hEqInProof_34 : b.grpOver (S.map (intMatrixCast 𝔽 t)) ≤ (⊥ : T.Sub κ).comap (1 - t * s) := by
    have e := b.comap (1 - t * s) (S.map (intMatrixCast 𝔽 t)) (⊥ : M.Sub κ)
    rw [inf_eq_left.mpr hMatrixEqBy_10, b.bot] at e
    rw [e]
    exact inf_le_right
  have hB' := (b.pure (S.map (intMatrixCast 𝔽 t))).1.1
  have hAevalEqPow : T.scale (-E) (b.grpOver (S.map (intMatrixCast 𝔽 t))) ≤ (⊥ : T.Sub κ).comap (1 - t * s) := by
    have e := ClosedSubmoduleSystem.comapSubmoduleIdentity_8 (-E) (1 - t * s) hB' (T.bot_mem' κ)
    rw [inf_eq_left.mpr hEqInProof_34, ClosedSubmoduleSystem.subEqBot_4] at e
    rw [e]
    exact inf_le_right
  apply le_antisymm (matrixBound_118 b hE hn t S)
  have hY : aevalEqRange b n E (S.map (intMatrixCast 𝔽 t)) ≤ (⊤ : T.Sub ι).map t := by
    rw [SubmoduleSystem.Sub.iffIffConst]
    intro y hy
    let _ : Module ℤ T.W := T.mod
    have h0 := SubmoduleSystem.Sub.iffIffConst.mp (inf_le_right.trans hAevalEqPow) hy
    rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, SubmoduleSystem.Sub.subEqBot_3, Submodule.mem_bot, arithmeticActionIdentity_8, arithmeticActionEqEval, arithmeticActionIdentity,
      sub_eq_zero] at h0
    exact SubmoduleSystem.Sub.specIffTop.mpr ⟨_, by simp, h0.symm⟩
  calc aevalEqRange b n E (S.map (intMatrixCast 𝔽 t))
      = ((aevalEqRange b n E (S.map (intMatrixCast 𝔽 t))).comap t).map t := by
        rw [SubmoduleSystem.Sub.comapSubmoduleEqSub, inf_eq_right.mpr hY]
    _ ≤ (aevalEqRange b n E S).map t := by
        apply SubmoduleSystem.Sub.monoIdentity t
        calc (aevalEqRange b n E (S.map (intMatrixCast 𝔽 t))).comap t
            = (((aevalEqRange b n E (S.map (intMatrixCast 𝔽 t))).comap t).map t).map s := by
              rw [SubmoduleSystem.Sub.hIdentity, h, SubmoduleSystem.Sub.matrixEqS]
          _ ≤ (aevalEqRange b n E (S.map (intMatrixCast 𝔽 t))).map s :=
              SubmoduleSystem.Sub.monoIdentity s (SubmoduleSystem.Sub.comapSubmoduleIff.mpr le_rfl)
          _ ≤ aevalEqRange b n E ((S.map (intMatrixCast 𝔽 t)).map (intMatrixCast 𝔽 s)) := matrixBound_118 b hE hn s _
          _ = aevalEqRange b n E S := by rw [hback]

theorem subIdentity_156 (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    aevalEqRange b n E S ⊓ (⊥ : T.Sub κ).comap t = aevalEqRange b n E (S ⊓ (⊥ : M.Sub κ).comap (intMatrixCast 𝔽 t)) := by
  have hB := (b.pure S).1.1
  unfold aevalEqRange
  rw [b.comap, b.bot, ClosedSubmoduleSystem.comapSubmoduleIdentity_8 (-E) t hB (T.bot_mem' κ), ClosedSubmoduleSystem.subEqBot_4, inf_assoc]

end ZeroFreeHalfPlane.Field.BigOperatorsLamTheory
