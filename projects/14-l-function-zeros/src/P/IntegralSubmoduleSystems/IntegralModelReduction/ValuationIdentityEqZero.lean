module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.FilterGt

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction BinaryForms

namespace DepSubalgebraEndDegreeDepData
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}
  (Z : DepSubalgebraEndDegreeDepData B ι R)

theorem subEq_5 (Z : DepSubalgebraEndDegreeDepData B ι R) : R.mass = M.mass := by
  have h := Z.finrankBoundPolynomialIdentity (⊤ : M.Sub Unit)
  rw [Z.redEqTop] at h
  exact h

theorem redEqTop_5 (e : ℕ) : Z.red (⊤ : M.Sub (Fin e)) = ⊤ := by
  refine eq_of_le_of_not_lt le_top fun hlt => ?_
  have h := FiniteMassSubmoduleSystem.strictMono_rank hlt
  rw [Z.finrankBoundPolynomialIdentity, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, subEq_5 Z] at h
  exact lt_irrefl _ h

theorem redEqBot_3 (e : ℕ) : Z.red (⊥ : M.Sub (Fin e)) = ⊥ := by
  refine (eq_of_le_of_not_lt bot_le fun hlt => ?_).symm
  have h := FiniteMassSubmoduleSystem.strictMono_rank hlt
  rw [Z.finrankBoundPolynomialIdentity, FiniteMassSubmoduleSystem.rank_bot, FiniteMassSubmoduleSystem.rank_bot] at h
  exact lt_irrefl _ h

theorem truncIdentity_13 (𝔟 : SaturatedFamily M) (x : OnePoint (AlgebraicClosureZMod P)) (q : ℕ) :
    (Z.resSub_2 𝔟 x (q + 1)).map (trunc (AlgebraicClosureZMod P) q (q + 1)) = Z.resSub_2 𝔟 x q := by
  have httImpl : ∀ e, trunc (AlgebraicClosureZMod P) q (q + 1) * trunc (AlgebraicClosureZMod P) (q + 1) e = trunc (AlgebraicClosureZMod P) q e := by
    intro e
    ext i j
    simp only [Matrix.mul_apply, trunc]
    by_cases hij : (i : ℕ) = j
    · have hn : (i : ℕ) < q + 1 := by omega
      rw [Finset.sum_eq_single ⟨i, hn⟩]
      · simp [hij]
      · intro k _ hk
        have : (i : ℕ) ≠ k := fun h' => hk (Fin.ext h'.symm)
        simp [this]
      · simp
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : (i : ℕ) = k
      · have : (k : ℕ) ≠ j := fun h' => hij (hk.trans h')
        simp [this]
      · simp [hk]
  unfold resSub_2
  rw [FiniteMassSubmoduleSystem.submoduleSystemEqSub]
  refine iSup_congr fun e => ?_
  rw [SubmoduleSystem.Sub.hIdentity]
  unfold matrixInProof_66
  rw [← Matrix.mul_assoc, httImpl]

theorem vAddIffValuation {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (x : OnePoint (AlgebraicClosureZMod P)) (q : ℕ) : 0 ≤ Z.valuationIdentity 𝔟 x q := by
  have hg : (toZeroMatrix x).det ≠ 0 := by rw [matrixEqOne_2]; exact one_ne_zero
  have h1 := FiniteMassSubmoduleSystem.strictMono_rank.monotone (Z.resSubLeRes h x q)
  rw [(Z.resInProof_4 𝔟).mulIdentity_17 hg q, (Z.resIdentity_11 h).2.1] at h1
  unfold valuationIdentity
  linarith

theorem monotoneGtValuationIdentity {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (x : OnePoint (AlgebraicClosureZMod P)) : Monotone fun q => Z.valuationIdentity 𝔟 x q := by
  have hg : (toZeroMatrix x).det ≠ 0 := by rw [matrixEqOne_2]; exact one_ne_zero
  refine monotone_nat_of_le_succ fun q => ?_
  have hsplit := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (trunc (AlgebraicClosureZMod P) q (q + 1)) (Z.resSub_2 𝔟 x (q + 1))
  rw [Z.truncIdentity_13] at hsplit
  have hJImpl := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (trunc (AlgebraicClosureZMod P) q (q + 1)) ((Z.resInProof_4 𝔟).supportMemIdeal (toZeroMatrix x) (q + 1))
  rw [(Z.resInProof_4 𝔟).truncIdentity hg (Nat.le_succ q), (Z.resInProof_4 𝔟).mulIdentity_17 hg, (Z.resInProof_4 𝔟).mulIdentity_17 hg,
    (Z.resIdentity_11 h).2.1] at hJImpl
  have hk := FiniteMassSubmoduleSystem.strictMono_rank.monotone
    (inf_le_inf_right (SubmoduleSystem.Sub.comap (trunc (AlgebraicClosureZMod P) q (q + 1)) ⊥) (Z.resSubLeRes h x (q + 1)))
  push_cast at hJImpl
  show Z.valuationIdentity 𝔟 x q ≤ Z.valuationIdentity 𝔟 x (q + 1)
  unfold valuationIdentity
  push_cast
  linarith

theorem valuationIdentityEqZero_9 (x : OnePoint (AlgebraicClosureZMod P)) (q : ℕ) : Z.valuationIdentity (SaturatedFamily.const (⊤ : M.Sub Unit)) x q = 0 := by
  have hu := isUnit_iff_ne_zero.2
    (matrixNeZero_2 (by rw [matrixEqOne_2]; exact one_ne_zero : (toZeroMatrix x).det ≠ 0) q)
  have hF : Z.famRes (SaturatedFamily.const (⊤ : M.Sub Unit)) q = ⊤ := by
    simp only [famRes, SaturatedFamily.constEqTop, redEqTop_5]
  have htsImpl : trunc (AlgebraicClosureZMod P) q q = 1 := by
    ext i j
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have hJImpl : Z.resSub_2 (SaturatedFamily.const (⊤ : M.Sub Unit)) x q = ⊤ := by
    refine top_unique (le_iSup_of_le q ?_)
    rw [hF]
    unfold matrixInProof_66
    rw [← SubmoduleSystem.Sub.hIdentity, SubmoduleSystem.Sub.comapSubmoduleIdentity (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu),
      SubmoduleSystem.Sub.subEqTop_2, htsImpl, SubmoduleSystem.Sub.matrixEqS]
  unfold valuationIdentity
  rw [hJImpl, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, SaturatedFamily.constIdentity_3, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, subEq_5 Z]
  simp

theorem valuationIdentityEqZero_6 (x : OnePoint (AlgebraicClosureZMod P)) (q : ℕ) : Z.valuationIdentity (SaturatedFamily.const (⊥ : M.Sub Unit)) x q = 0 := by
  have hJImpl : Z.resSub_2 (SaturatedFamily.const (⊥ : M.Sub Unit)) x q = ⊥ :=
    iSup_eq_bot.2 fun e => by simp only [famRes, SaturatedFamily.constEqBot_2, redEqBot_3, SubmoduleSystem.Sub.subEqBot_2]
  unfold valuationIdentity
  rw [hJImpl, SaturatedFamily.constIdentity_3]
  simp [FiniteMassSubmoduleSystem.rank_bot]

end DepSubalgebraEndDegreeDepData

end ZeroFreeHalfPlane.Field
