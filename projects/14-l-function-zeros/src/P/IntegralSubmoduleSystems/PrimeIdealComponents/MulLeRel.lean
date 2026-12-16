module
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.RelNeGrpOver
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.SubIdentity
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.RelIdentity2
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.MatrixIdentity
import P.Framework.SubmoduleSystems.MeasuredSystems.RelIdentity

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroFreeHalfPlane.Field.BigOperatorsLamTheory
open ArithmeticProofFramework ArithmeticProofFramework.BinaryForms

variable {𝔽 : Type} [Field 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽} {T : ClosedSubmoduleSystem} (b : ClosedGrpOverSubData M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]


theorem oneIdentity_322 (J : ℕ) : matrixInProof_442 J J = 1 := by
  ext r i
  simp [matrixInProof_442, Matrix.one_apply, Fin.ext_iff]

theorem addIdentity_941 {J N : ℕ} (h : J ≤ N) : matrixInProof_442 J (N + 1) = matrixInProof_442 N (N + 1) * matrixInProof_442 J N := by
  ext r i
  simp only [matrixInProof_442, Matrix.mul_apply]
  rw [Finset.sum_eq_single (⟨i, by omega⟩ : Fin N)]
  · simp
  · intro j _ hj
    have hji : (j : ℕ) ≠ i := fun e => hj (Fin.ext e)
    simp [hji]
  · simp

theorem addEqMatrix_6 (N : ℕ) : matrixInProof_442 N (N + 1) = linearMulMatrix (1 : ℤ) 1 N - linearMulMatrix (1 : ℤ) 0 N := by
  ext r i
  simp [matrixInProof_442, linearMulMatrix]

theorem mulIdentity_45 {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    intMatrixCast 𝔽 (s * t) = intMatrixCast 𝔽 s * intMatrixCast 𝔽 t :=
  Matrix.map_mul (f := Int.castRingHom 𝔽)

theorem matrixLeAdd_4 (G : IsLocalRingIdealCondition M) (N : ℕ) :
    (G.S N).map (intMatrixCast 𝔽 (matrixInProof_442 N (N + 1))) ≤ G.S (N + 1) := by
  have h0 : (G.S N).map (intMatrixCast 𝔽 (linearMulMatrix (1 : ℤ) 0 N)) ≤ G.S (N + 1) := by
    have e := G.valueEqZero_177 N 0
    simp only [neg_zero] at e
    rw [← e]
    exact inf_le_left
  have h1 : (G.S N).map (intMatrixCast 𝔽 (linearMulMatrix (1 : ℤ) 1 N)) ≤ G.S (N + 1) := by
    have e := G.valueEqZero_177 N (-1)
    simp only [neg_neg] at e
    rw [← e]
    exact inf_le_left
  have hc : intMatrixCast 𝔽 (matrixInProof_442 N (N + 1)) = intMatrixCast 𝔽 (linearMulMatrix (1 : ℤ) 1 N) - intMatrixCast 𝔽 (linearMulMatrix (1 : ℤ) 0 N) := by
    rw [addEqMatrix_6]
    ext r i
    simp [intMatrixCast]
  rw [hc]
  rw [SubmoduleSystem.Sub.iffIffConst] at h0 h1 ⊢
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleSystem.Sub.specIffTop.1 hy
  rw [arithmeticActionIdentity_8]
  exact (G.S (N + 1)).1.sub_mem (h1 (SubmoduleSystem.Sub.specIffTop.2 ⟨x, hx, rfl⟩)) (h0 (SubmoduleSystem.Sub.specIffTop.2 ⟨x, hx, rfl⟩))

theorem matrixBound_281 (G : IsLocalRingIdealCondition M) (J : ℕ) :
    ∀ N, J ≤ N → (G.S J).map (intMatrixCast 𝔽 (matrixInProof_442 J N)) ≤ G.S N := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    have h1 : intMatrixCast 𝔽 (matrixInProof_442 J J) = 1 := by
      rw [oneIdentity_322]
      ext r i
      simp [intMatrixCast, Matrix.one_apply]
    rw [h1, SubmoduleSystem.Sub.matrixEqS]
  | succ N hJEqVolume ih =>
    rw [addIdentity_941 hJEqVolume, mulIdentity_45, ← SubmoduleSystem.Sub.hIdentity]
    exact (SubmoduleSystem.Sub.monoIdentity _ ih).trans (matrixLeAdd_4 G N)

theorem infLeInfLeftClosedLe_2 {S S' : M.Sub ι} (h : S ≤ S') : aevalEqRange b n E S ≤ aevalEqRange b n E S' :=
  inf_le_inf_left _ ((ClosedSubmoduleSystem.monotoneInProof (-E) (b.pure S).1.1 (b.pure S').1.1).2 (b.grpOver.monotone h))

theorem mulLeRel (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hNLtE : n ≤ T.scale (-E) T.o) (G : IsLocalRingIdealCondition M) (v : ℤ) {P : ℕ} (hP : 0 < P) (J k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    s * (J * G.rk - G.dg) ≤
      (T.rel ((aevalEqRange b n E (G.S (k + J))).map (matrixInProof_330 (elimSplit v P J) J (k + J)))
        (T.scale s (n.pow (Fin J)))).toReal := by
  obtain ⟨-, hRI, -, -⟩ := matrixIdentity_478 v P J k
  have hle : aevalEqRange b n E (G.S J) ≤ (aevalEqRange b n E (G.S (k + J))).map (matrixInProof_330 (elimSplit v P J) J (k + J)) := by
    calc aevalEqRange b n E (G.S J)
        = ((aevalEqRange b n E (G.S J)).map (matrixInProof_442 J (k + J))).map (matrixInProof_330 (elimSplit v P J) J (k + J)) := by
          rw [SubmoduleSystem.Sub.hIdentity, hRI, SubmoduleSystem.Sub.matrixEqS]
      _ ≤ (aevalEqRange b n E ((G.S J).map (intMatrixCast 𝔽 (matrixInProof_442 J (k + J))))).map
            (matrixInProof_330 (elimSplit v P J) J (k + J)) :=
          SubmoduleSystem.Sub.monoIdentity _ (matrixBound_118 b hE hn _ _)
      _ ≤ (aevalEqRange b n E (G.S (k + J))).map (matrixInProof_330 (elimSplit v P J) J (k + J)) :=
          SubmoduleSystem.Sub.monoIdentity _ (infLeInfLeftClosedLe_2 b (matrixBound_281 G J (k + J) (by omega)))
  have hlowImpl : ENNReal.ofReal (s * FiniteMassSubmoduleSystem.rank (G.S J)) ≤
      T.rel ((aevalEqRange b n E (G.S (k + J))).map (matrixInProof_330 (elimSplit v P J) J (k + J))) (T.scale s (n.pow (Fin J))) := by
    rw [← relEqENNReal_31 b hE hn hon hNLtE (G.S J) hs]
    exact ArithmeticProofFramework.RelAddEdistTheory.relBound_3 _ hle _
  have hupImpl : T.rel ((aevalEqRange b n E (G.S (k + J))).map (matrixInProof_330 (elimSplit v P J) J (k + J)))
      (T.scale s (n.pow (Fin J))) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := T.rel (aevalEqRange b n E ((G.S (k + J)).map
      (intMatrixCast 𝔽 (matrixInProof_330 (elimSplit v P J) J (k + J))))) (T.scale s (n.pow (Fin J)))) ?_ ?_
    · rw [relEqENNReal_31 b hE hn hon hNLtE _ hs]
      exact ENNReal.ofReal_ne_top
    · exact ArithmeticProofFramework.RelAddEdistTheory.relBound_3 _ (matrixBound_118 b hE hn _ _) _
  calc s * (J * G.rk - G.dg) ≤ s * FiniteMassSubmoduleSystem.rank (G.S J) := mul_le_mul_of_nonneg_left (G.hLiftBound J) hs
    _ ≤ (ENNReal.ofReal (s * FiniteMassSubmoduleSystem.rank (G.S J))).toReal := by
        rw [ENNReal.toReal_ofReal']
        exact le_max_left _ _
    _ ≤ _ := ENNReal.toReal_mono hupImpl hlowImpl

end ZeroFreeHalfPlane.Field.BigOperatorsLamTheory
