module

public import P.RationalPointApproximation.FamilyResidueBounds.RedRes

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction BinaryForms

variable {A : ArithmeticGaussianGeometry} (P : Nat.Primes)

section SubgroupCoreConditionCondition
open Polynomial
variable {K : Type} [Field K]

theorem truncIdentity_3 {q n e : ℕ} (h : q ≤ n ∨ e ≤ n) : trunc K q n * trunc K n e = trunc K q e := by
  ext i j
  simp only [Matrix.mul_apply, trunc]
  by_cases hij : (i : ℕ) = j
  · have hn : (i : ℕ) < n := by omega
    rw [Finset.sum_eq_single ⟨i, hn⟩]
    · simp [hij]
    · intro k _ hk
      have : (i : ℕ) ≠ k := fun h' => hk (Fin.ext h'.symm)
      simp [this]
    · simp
  · rw [if_neg hij]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : (i : ℕ) = k
    · have : (k : ℕ) ≠ j := fun h' => hij (hk.trans h')
      simp [this]
    · simp [hk]

theorem onePointIdentity_5 (a : K) : toZeroMatrix (a : OnePoint K) = !![1, -a; 0, 1] := rfl

theorem matrixEqCoeff_5 (a : K) (e : ℕ) (i j : Fin e) :
    symPowMatrix (toZeroMatrix (a : OnePoint K)) e i j = ((X - C a) ^ (j : ℕ)).coeff i := by
  rw [onePointIdentity_5]
  simp [symPowMatrix, rowPolynomial, sub_eq_add_neg]

theorem matrixEqTrunc_4 (a : K) (e : ℕ) :
    symPowMatrix (toZeroMatrix (a : OnePoint K)) (e + 1) * trunc K (e + 1) e =
      trunc K (e + 1) e * symPowMatrix (toZeroMatrix (a : OnePoint K)) e := by
  ext i j
  simp only [Matrix.mul_apply, trunc]
  rw [Finset.sum_eq_single (Fin.castSucc j)]
  · rw [matrixEqCoeff_5]
    by_cases hi : (i : ℕ) < e
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp [matrixEqCoeff_5]
      · intro k _ hk
        have : (i : ℕ) ≠ k := fun h' => hk (Fin.ext h'.symm)
        simp [this]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp only [Fin.coe_castSucc, if_true, mul_one]
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        calc ((X - C a) ^ (j : ℕ)).natDegree ≤ (j : ℕ) := by
              simpa using Polynomial.natDegree_pow_le_of_le (j : ℕ) (Polynomial.natDegree_X_sub_C_le a)
          _ < i := by omega
      · intro k _
        have : (i : ℕ) ≠ k := by omega
        simp [this]
  · intro k _ hk
    have : (k : ℕ) ≠ j := fun h' => hk (Fin.ext h')
    simp [this]
  · simp

theorem isUnitMatrix_8 (s : OnePoint K) (e : ℕ) : IsUnit (symPowMatrix (toZeroMatrix s) e).det :=
  isUnit_iff_ne_zero.2 (matrixNeZero_2 (by rw [matrixEqOne_2]; exact one_ne_zero) e)

theorem matrixIdentity_612 (a : K) (q e : ℕ) :
    matrixInProof_66 (toZeroMatrix (a : OnePoint K)) q (e + 1) * trunc K (e + 1) e = matrixInProof_66 (toZeroMatrix (a : OnePoint K)) q e := by
  have h1 := isUnitMatrix_8 (a : OnePoint K) (e + 1)
  have h0 := isUnitMatrix_8 (a : OnePoint K) e
  have key : (symPowMatrix (toZeroMatrix (a : OnePoint K)) (e + 1))⁻¹ * trunc K (e + 1) e =
      trunc K (e + 1) e * (symPowMatrix (toZeroMatrix (a : OnePoint K)) e)⁻¹ := by
    calc (symPowMatrix (toZeroMatrix (a : OnePoint K)) (e + 1))⁻¹ * trunc K (e + 1) e
        = (symPowMatrix (toZeroMatrix (a : OnePoint K)) (e + 1))⁻¹ * trunc K (e + 1) e *
            (symPowMatrix (toZeroMatrix (a : OnePoint K)) e * (symPowMatrix (toZeroMatrix (a : OnePoint K)) e)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ h0, Matrix.mul_one]
      _ = (symPowMatrix (toZeroMatrix (a : OnePoint K)) (e + 1))⁻¹ *
            (symPowMatrix (toZeroMatrix (a : OnePoint K)) (e + 1) * trunc K (e + 1) e) *
            (symPowMatrix (toZeroMatrix (a : OnePoint K)) e)⁻¹ := by
          rw [matrixEqTrunc_4]; simp only [Matrix.mul_assoc]
      _ = trunc K (e + 1) e * (symPowMatrix (toZeroMatrix (a : OnePoint K)) e)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h1, Matrix.one_mul]
  unfold matrixInProof_66
  rw [Matrix.mul_assoc, key, ← Matrix.mul_assoc, truncIdentity_3 (Or.inr (Nat.le_succ e))]

end SubgroupCoreConditionCondition

def submatrixEqMul (v : ZMod P) : AlgebraicClosureZMod P := ((v.val : ℕ) : AlgebraicClosureZMod P)

def onePoint_9 (v : ZMod P) : OnePoint (AlgebraicClosureZMod P) := (submatrixEqMul P v : OnePoint (AlgebraicClosureZMod P))

def resSub_2 (𝔟 : SaturatedFamily A.M) (v : ZMod P) (q : ℕ) : (A.res P).M.Sub (Fin q) :=
  ⨆ e, (famRes P 𝔟 e).map (matrixInProof_66 (toZeroMatrix (onePoint_9 P v)) q e)

def valuationIdentity (𝔟 : SaturatedFamily A.M) (v : ZMod P) (q : ℕ) : ℝ := q * 𝔟.rank - FiniteMassSubmoduleSystem.rank (resSub_2 P 𝔟 v q)

theorem matrixEqTrunc_3 {K : Type} [Field K] (e : ℕ) : linearMulMatrix (0 : K) 1 e = trunc K (e + 1) e := by
  ext i j
  simp [linearMulMatrix, trunc]

theorem monotoneGtFamRes (𝔟 : SaturatedFamily A.M) (v : ZMod P) (q : ℕ) :
    Monotone fun e => (famRes P 𝔟 e).map (matrixInProof_66 (toZeroMatrix (onePoint_9 P v)) q e) := by
  refine monotone_nat_of_le_succ fun e => ?_
  have hmul := famRes_2 P 𝔟 0 1 e
  rw [matrixEqTrunc_3] at hmul
  calc (famRes P 𝔟 e).map (matrixInProof_66 (toZeroMatrix (onePoint_9 P v)) q e)
      = ((famRes P 𝔟 e).map (trunc (AlgebraicClosureZMod P) (e + 1) e)).map (matrixInProof_66 (toZeroMatrix (onePoint_9 P v)) q (e + 1)) := by
        rw [SubmoduleSystem.Sub.hIdentity, onePoint_9, matrixIdentity_612]
    _ ≤ (famRes P 𝔟 (e + 1)).map (matrixInProof_66 (toZeroMatrix (onePoint_9 P v)) q (e + 1)) := SubmoduleSystem.Sub.monoIdentity _ hmul

theorem matrixEqComapSubmodule_3 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (s : OnePoint K) (q e : ℕ) (S : M.Sub (Fin e)) :
    S.map (matrixInProof_66 (toZeroMatrix s) q e) = (S.comap (symPowMatrix (toZeroMatrix s) e)).map (trunc K q e) := by
  have hu := isUnitMatrix_8 s e
  unfold matrixInProof_66
  rw [← SubmoduleSystem.Sub.hIdentity, SubmoduleSystem.Sub.comapSubmoduleIdentity (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu)]

theorem resSubLeRes {𝔟 : SaturatedFamily A.M} (h : 𝔟.HasFiniteDegree) (v : ZMod P) (q : ℕ) :
    resSub_2 P 𝔟 v q ≤ (resInProof_4 P 𝔟).supportMemIdeal (toZeroMatrix (onePoint_9 P v)) q := by
  refine iSup_le fun e => ?_
  rw [matrixEqComapSubmodule_3]
  unfold SaturatedFamily.supportMemIdeal
  exact le_iSup_of_le e (SubmoduleSystem.Sub.monoIdentity _ (SubmoduleSystem.Sub.monotoneSetoid _ ((resIdentity_11 P h).2.2.2 e)))

theorem monotoneLe_4 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι : Type} [Fintype ι] {S T : M.Sub ι} (h : S ≤ T) :
    FiniteMassSubmoduleSystem.rank S ≤ FiniteMassSubmoduleSystem.rank T :=
  FiniteMassSubmoduleSystem.strictMono_rank.monotone h

theorem filterGt (𝔟 : SaturatedFamily A.M) (v : ZMod P) (q : ℕ) :
    Filter.Tendsto (fun e => FiniteMassSubmoduleSystem.rank (M := (A.res P).M) ((famRes P 𝔟 e).map (matrixInProof_66 (toZeroMatrix (onePoint_9 P v)) q e)))
      Filter.atTop (nhds (FiniteMassSubmoduleSystem.rank (resSub_2 P 𝔟 v q))) := by
  have hmono := monotoneGtFamRes P 𝔟 v q
  have hle : ∀ e, (famRes P 𝔟 e).map (matrixInProof_66 (toZeroMatrix (onePoint_9 P v)) q e) ≤ resSub_2 P 𝔟 v q :=
    fun e => le_iSup (fun e => (famRes P 𝔟 e).map (matrixInProof_66 (toZeroMatrix (onePoint_9 P v)) q e)) e
  obtain ⟨b, hb, ht⟩ := FiniteMassSubmoduleSystem.tendstoBound_6 _ hmono ⟨FiniteMassSubmoduleSystem.rank (resSub_2 P 𝔟 v q), by
    rintro _ ⟨e, rfl⟩; exact monotoneLe_4 (hle e)⟩
  have h1 : FiniteMassSubmoduleSystem.rank (resSub_2 P 𝔟 v q) ≤ FiniteMassSubmoduleSystem.rank b := monotoneLe_4 (iSup_le hb)
  have h2 : FiniteMassSubmoduleSystem.rank b ≤ FiniteMassSubmoduleSystem.rank (resSub_2 P 𝔟 v q) :=
    le_of_tendsto' ht fun e => monotoneLe_4 (hle e)
  rwa [le_antisymm h2 h1] at ht

theorem vAddIffValuation {𝔟 : SaturatedFamily A.M} (h : 𝔟.HasFiniteDegree) (v : ZMod P) (q : ℕ) : 0 ≤ valuationIdentity P 𝔟 v q := by
  have hg : (toZeroMatrix (onePoint_9 P v)).det ≠ 0 := by rw [matrixEqOne_2]; exact one_ne_zero
  have h1 := monotoneLe_4 (resSubLeRes P h v q)
  rw [(resInProof_4 P 𝔟).mulIdentity_17 hg q, (resIdentity_11 P h).2.1] at h1
  unfold valuationIdentity
  linarith

theorem resSubIdentity_2 (𝔟 : SaturatedFamily A.M) (v : ZMod P) (q : ℕ) :
    (resSub_2 P 𝔟 v (q + 1)).map (trunc (AlgebraicClosureZMod P) q (q + 1)) = resSub_2 P 𝔟 v q := by
  unfold resSub_2
  rw [FiniteMassSubmoduleSystem.submoduleSystemEqSub]
  refine iSup_congr fun e => ?_
  rw [SubmoduleSystem.Sub.hIdentity]
  unfold matrixInProof_66
  rw [← Matrix.mul_assoc, truncIdentity_3 (Or.inl (Nat.le_succ q))]

theorem monotoneGtValuationIdentity {𝔟 : SaturatedFamily A.M} (h : 𝔟.HasFiniteDegree) (v : ZMod P) : Monotone fun q => valuationIdentity P 𝔟 v q := by
  have hg : (toZeroMatrix (onePoint_9 P v)).det ≠ 0 := by rw [matrixEqOne_2]; exact one_ne_zero
  refine monotone_nat_of_le_succ fun q => ?_
  have hsplit := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (trunc (AlgebraicClosureZMod P) q (q + 1)) (resSub_2 P 𝔟 v (q + 1))
  rw [resSubIdentity_2] at hsplit
  have hJImpl := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (trunc (AlgebraicClosureZMod P) q (q + 1)) ((resInProof_4 P 𝔟).supportMemIdeal (toZeroMatrix (onePoint_9 P v)) (q + 1))
  rw [(resInProof_4 P 𝔟).truncIdentity hg (Nat.le_succ q), (resInProof_4 P 𝔟).mulIdentity_17 hg, (resInProof_4 P 𝔟).mulIdentity_17 hg,
    (resIdentity_11 P h).2.1] at hJImpl
  have hk := monotoneLe_4 (inf_le_inf_right (SubmoduleSystem.Sub.comap (trunc (AlgebraicClosureZMod P) q (q + 1)) ⊥) (resSubLeRes P h v (q + 1)))
  push_cast at hJImpl
  show valuationIdentity P 𝔟 v q ≤ valuationIdentity P 𝔟 v (q + 1)
  unfold valuationIdentity
  push_cast
  linarith

theorem resEqOne : (A.res P).M.mass = 1 := by
  have h1 : A.M.mass = 1 := by rw [← FiniteMassSubmoduleSystem.matrixEqRange]; exact ResidueGeometry.subEqOne A
  show FiniteMassSubmoduleSystem.rank (⊤ : (A.res P).M.Sub Unit) = 1
  rw [← A.redEqTop_2 P, A.rank_red P]
  exact h1

theorem redEqTop (e : ℕ) : A.red P (⊤ : A.M.Sub (Fin e)) = ⊤ := by
  have h1 : A.M.mass = 1 := by rw [← FiniteMassSubmoduleSystem.matrixEqRange]; exact ResidueGeometry.subEqOne A
  refine eq_of_le_of_not_lt le_top fun hlt => ?_
  have h := FiniteMassSubmoduleSystem.strictMono_rank hlt
  rw [A.rank_red P, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, resEqOne P, h1] at h
  exact lt_irrefl _ h

theorem redEqBot (e : ℕ) : A.red P (⊥ : A.M.Sub (Fin e)) = ⊥ := by
  refine (eq_of_le_of_not_lt bot_le fun hlt => ?_).symm
  have h := FiniteMassSubmoduleSystem.strictMono_rank hlt
  rw [A.rank_red P, FiniteMassSubmoduleSystem.rank_bot, FiniteMassSubmoduleSystem.rank_bot] at h
  exact lt_irrefl _ h

theorem truncEqOne {K : Type} [Field K] (q : ℕ) : trunc K q q = 1 := by
  ext i j
  simp [trunc, Matrix.one_apply, Fin.ext_iff]

theorem valuationIdentityEqZero_9 (v : ZMod P) (q : ℕ) : valuationIdentity P (SaturatedFamily.const (⊤ : A.M.Sub Unit)) v q = 0 := by
  have h1 : A.M.mass = 1 := by rw [← FiniteMassSubmoduleSystem.matrixEqRange]; exact ResidueGeometry.subEqOne A
  have hF : famRes P (SaturatedFamily.const (⊤ : A.M.Sub Unit)) q = ⊤ := by
    simp only [famRes, SaturatedFamily.constEqTop, redEqTop]
  have hJImpl : resSub_2 P (SaturatedFamily.const (⊤ : A.M.Sub Unit)) v q = ⊤ := by
    refine top_unique (le_iSup_of_le q ?_)
    rw [hF, matrixEqComapSubmodule_3, SubmoduleSystem.Sub.subEqTop_2, truncEqOne, SubmoduleSystem.Sub.matrixEqS]
  unfold valuationIdentity
  rw [hJImpl, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, resEqOne P, SaturatedFamily.constIdentity_3, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, h1]
  simp

theorem valuationIdentityEqZero_6 (v : ZMod P) (q : ℕ) : valuationIdentity P (SaturatedFamily.const (⊥ : A.M.Sub Unit)) v q = 0 := by
  have hJImpl : resSub_2 P (SaturatedFamily.const (⊥ : A.M.Sub Unit)) v q = ⊥ :=
    iSup_eq_bot.2 fun e => by simp only [famRes, SaturatedFamily.constEqBot_2, redEqBot, SubmoduleSystem.Sub.subEqBot_2]
  unfold valuationIdentity
  rw [hJImpl, SaturatedFamily.constIdentity_3]
  simp [FiniteMassSubmoduleSystem.rank_bot]

theorem integrableGtStep_13 (c : SaturatedFiltration A.M) (f : SaturatedFamily A.M → ℝ) (htop : f (SaturatedFamily.const ⊤) = 0)
    (hbot : f (SaturatedFamily.const ⊥) = 0) : MeasureTheory.Integrable fun a => f (c.step a) := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have hTopEqBy_2 : ∀ 𝔟 : SaturatedFamily A.M, 𝔟 ≤ SaturatedFamily.const ⊤ := fun 𝔟 =>
    SaturatedFamily.iffIffConst.2 fun e => by rw [SaturatedFamily.constEqTop]; exact le_top
  have hConstIdentity_2 : ∀ 𝔟 : SaturatedFamily A.M, SaturatedFamily.const ⊥ ≤ 𝔟 := fun 𝔟 =>
    SaturatedFamily.iffIffConst.2 fun e => by rw [SaturatedFamily.constEqBot_2]; exact bot_le
  have hzeroImpl : ∀ a, a ∉ Set.Icc lo hi → f (c.step a) = 0 := by
    intro a ha
    rcases not_and_or.1 ha with h | h
    · have : c.step a = SaturatedFamily.const ⊤ :=
        le_antisymm (hTopEqBy_2 _) (hlo ▸ c.anti (le_of_lt (not_le.1 h)))
      rw [this, htop]
    · have : c.step a = SaturatedFamily.const ⊥ :=
        le_antisymm (hhi ▸ c.anti (le_of_lt (not_le.1 h))) (hConstIdentity_2 _)
      rw [this, hbot]
  have hmeas : Measurable fun a => f (c.step a) := by
    intro s _
    have hpre : (fun a => f (c.step a)) ⁻¹' s =
        ⋃ 𝔟 ∈ Set.range c.step ∩ f ⁻¹' s, c.step ⁻¹' {𝔟} := by
      ext a
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff,
        exists_prop]
      exact ⟨fun h => ⟨c.step a, ⟨⟨a, rfl⟩, h⟩, rfl⟩, fun ⟨_, ⟨_, h⟩, rfl⟩ => h⟩
    rw [hpre]
    refine Set.Finite.measurableSet_biUnion (c.fin.subset Set.inter_subset_left) fun 𝔟 _ => ?_
    refine Set.OrdConnected.measurableSet ⟨fun x hx y hy z hz => ?_⟩
    exact le_antisymm (hx ▸ c.anti hz.1) (hy ▸ c.anti hz.2)
  obtain ⟨C, hC⟩ := ((c.fin.image fun 𝔟 => |f 𝔟|).bddAbove)
  have hbound : ∀ a, |f (c.step a)| ≤ C := fun a => hC ⟨c.step a, ⟨a, rfl⟩, rfl⟩
  have hg : MeasureTheory.Integrable ((Set.Icc lo hi).indicator fun _ => C) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  refine hg.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun a => ?_)
  by_cases ha : a ∈ Set.Icc lo hi
  · rw [Set.indicator_of_mem ha, Real.norm_eq_abs]
    exact hbound a
  · rw [Set.indicator_of_notMem ha, hzeroImpl a ha, norm_zero]

def ValuationLamCondition (c : SaturatedFiltration A.M) (v : ZMod P) (q : ℕ) : ℝ := ∫ a, valuationIdentity P (c.step a) v q

theorem integrableGtValuationIdentity (c : SaturatedFiltration A.M) (v : ZMod P) (q : ℕ) :
    MeasureTheory.Integrable fun a => valuationIdentity P (c.step a) v q :=
  integrableGtStep_13 c (fun 𝔟 => valuationIdentity P 𝔟 v q) (valuationIdentityEqZero_9 P v q) (valuationIdentityEqZero_6 P v q)

theorem valueNonneg_38 (c : SaturatedFiltration A.M) (v : ZMod P) (q : ℕ) : 0 ≤ ValuationLamCondition P c v q :=
  MeasureTheory.integral_nonneg fun a => vAddIffValuation P (c.deg a) v q

theorem monotoneGt (c : SaturatedFiltration A.M) (v : ZMod P) : Monotone fun q => ValuationLamCondition P c v q := fun _ _ hMulEqLinearCombination =>
  MeasureTheory.integral_mono (integrableGtValuationIdentity P c v _) (integrableGtValuationIdentity P c v _)
    fun a => monotoneGtValuationIdentity P (c.deg a) v hMulEqLinearCombination

end ZeroFreeHalfPlane
