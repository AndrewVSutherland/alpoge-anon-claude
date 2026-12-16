module
public import P.BinaryFormInterpolation.RationalMapPullbacks.IsDomainPrimes
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SatTendstoAtTopCiSup
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.DirectedE
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.TendstoCofinite
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.TruncComapEq
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.AppSub

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction BinaryForms

section General
open Polynomial

theorem valueNeZero_596 {K : Type} [Field K] (s : OnePoint K) : homogeneousCoords s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [homogeneousCoords]
  | coe a => simp [homogeneousCoords]

theorem matrixIdentity_1283 {K : Type} [Field K] (α β : K) (n : ℕ) :
    polyMulMatrix (C α * X + C β) n (n + 1) = linearMulMatrix α β n := by
  ext i j
  simp only [polyMulMatrix, linearMulMatrix, add_mul, mul_assoc, ← pow_succ', coeff_add, coeff_C_mul, coeff_X_pow,
    mul_ite, mul_one, mul_zero]

theorem IsSaturatedImpl.comapSubmoduleIdentity_109 {K : Type} [Field K] {N : FiniteMassSubmoduleSystem.{0} K} {a : GradedFamily N} (h : a.IsSaturated) :
    ∀ (m : ℕ) (l : Fin m → K × K), (∀ i, l i ≠ 0) → ∀ e : ℕ,
      (a (e + m)).comap (polyMulMatrix (∏ i, (C (l i).1 * X + C (l i).2)) e (e + m)) = a e := by
  intro m
  induction m with
  | zero =>
    intro l _ e
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    show (a e).comap (polyMulMatrix (1 : K[X]) e e) = a e
    rw [ComapEqTruncTheory.oneIdentity_11, SubmoduleSystem.Sub.comapIffValuation_4]
  | succ m ih =>
    intro l hl e
    have hdegImpl : (∏ i : Fin m, (C (l i.succ).1 * X + C (l i.succ).2)).natDegree + e ≤ e + m := by
      have := (ValCastSuccValSuccTheory.succProdUnivSucc (fun i : Fin m => l i.succ) fun i => hl _).minpolyBound
      omega
    rw [Fin.prod_univ_succ, ← ComapEqTruncTheory.eIdentity_2 _ hdegImpl, ← SubmoduleSystem.Sub.comapEqV]
    show ((a (e + m + 1)).comap (polyMulMatrix (C (l 0).1 * X + C (l 0).2) (e + m) (e + m + 1))).comap _ = a e
    rw [matrixIdentity_1283, h _ _ _ (hl 0)]
    exact ih _ (fun i => hl _) e

theorem IsSaturatedImpl.famEqA {K : Type} [Field K] {N : FiniteMassSubmoduleSystem.{0} K} {a : GradedFamily N} (h : a.IsSaturated) : a.famInProof_9 = a := by
  funext e
  refine le_antisymm ?_ (ValCastSuccValSuccTheory.famBound_2 a e)
  exact iSup_le fun m => iSup_le fun l => iSup_le fun hl => (IsSaturatedImpl.comapSubmoduleIdentity_109 h m l hl e).le


theorem matrixStep_3 {K : Type} [Field K] {N : FiniteMassSubmoduleSystem.{0} K} {a : GradedFamily N} (h : a.FamIsSaturatedCondition) {ρ : ℝ}
    (hlg : ∀ e : ℕ, FiniteMassSubmoduleSystem.rank (a e) ≤ e * ρ) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    FiniteMassSubmoduleSystem.rank (M := N) ((a e).map (monomialRow p e)) ≤ ρ := by
  set L := FiniteMassSubmoduleSystem.rank (M := N) ((a e).map (monomialRow p e))
  have step : ∀ j : ℕ, FiniteMassSubmoduleSystem.rank (a (e + j)) + L ≤ FiniteMassSubmoduleSystem.rank (a (e + j + 1)) := by
    intro j
    have h1 := ValCastSuccValSuccTheory.comapSubmoduleEq (M := N) hp (a (e + j + 1))
    have h2 : a (e + j) ≤ (a (e + j + 1)).comap (linearMulMatrix p.2 (-p.1) (e + j)) :=
      SubmoduleSystem.Sub.comapSubmoduleIff.1 (h _ _ _)
    have h3 : (a e).map (monomialRow p e) ≤ (a (e + j + 1)).map (monomialRow p (e + j + 1)) :=
      ValCastSuccValSuccTheory.depMemFinsupp_2 h hp (by omega)
    have h4 := FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe h2
    have h5 := FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe h3
    linarith
  have ind : ∀ j : ℕ, j * L + FiniteMassSubmoduleSystem.rank (a e) ≤ FiniteMassSubmoduleSystem.rank (a (e + j)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := step j
      have h' : FiniteMassSubmoduleSystem.rank (a (e + (j + 1))) = FiniteMassSubmoduleSystem.rank (a (e + j + 1)) := rfl
      push_cast
      linarith
  have hj : ∀ j : ℕ, (j : ℝ) * L ≤ (e + j) * ρ := by
    intro j
    have := ind j
    have := hlg (e + j)
    have := FiniteMassSubmoduleSystem.valueNonneg_5 (a e)
    push_cast at *
    linarith
  by_contra hc
  rw [not_le] at hc
  obtain ⟨j, hj'⟩ := exists_nat_gt ((e * ρ) / (L - ρ))
  have hpos : 0 < L - ρ := by linarith
  have := hj j
  rw [div_lt_iff₀ hpos] at hj'
  nlinarith

end General


namespace DepSubalgebraEndDegreeDepData
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}
  (Z : DepSubalgebraEndDegreeDepData B ι R)

theorem redEqBot {κ : Type} [Fintype κ] : Z.red (⊥ : M.Sub κ) = ⊥ := by
  refine (eq_of_le_of_not_lt bot_le fun hlt => ?_).symm
  have h := FiniteMassSubmoduleSystem.strictMono_rank hlt
  rw [Z.finrankBoundPolynomialIdentity, FiniteMassSubmoduleSystem.rank_bot, FiniteMassSubmoduleSystem.rank_bot] at h
  exact lt_irrefl _ h

theorem redBound_9 {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ') :
    Z.red (S.comap (toF t)) ≤ (Z.red S).comap (t.map ι) :=
  SubmoduleSystem.Sub.comapSubmoduleIff.1 ((Z.polynomialIdentityBound t _).trans (Z.red.monotone (SubmoduleSystem.Sub.comapSubmoduleIff.2 le_rfl)))

theorem redIdentity_23 {J : Type} [Fintype J] (U : J → M.Sub Unit) :
    Z.red (piSubspace U) = piSubspace fun j => Z.red (U j) := by
  classical
  have hle : Z.red (piSubspace U) ≤ piSubspace fun j => Z.red (U j) := by
    refine le_iInf fun j => ?_
    let t : Matrix Unit J O := Matrix.of fun _ i => if i = j then 1 else 0
    have ht : toF t = (fun (_ : Unit) i => if i = j then (1 : 𝔽) else 0) := by
      ext _ i; simp only [t, toF, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp
    have ht' : t.map ι = (fun (_ : Unit) i => if i = j then (1 : AlgebraicClosureZMod P) else 0) := by
      ext _ i; simp only [t, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp
    refine (Z.red.monotone (iInf_le _ j)).trans ?_
    have := Z.redBound_9 t (U j)
    rw [ht, ht'] at this
    exact this
  refine ComapEqTruncTheory.aEqB_9 hle (le_of_eq ?_)
  rw [Z.finrankBoundPolynomialIdentity, sumIdentity_7, sumIdentity_7]
  exact Finset.sum_congr rfl fun j _ => Z.finrankBoundPolynomialIdentity _

theorem resIdentity_11 {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) :
    (Z.resInProof_4 𝔟).HasFiniteDegree ∧ (Z.resInProof_4 𝔟).rank = 𝔟.rank ∧ (Z.resInProof_4 𝔟).degree ≤ 𝔟.degree ∧
      ∀ e, Z.famRes 𝔟 e ≤ (Z.resInProof_4 𝔟).b e := by
  have h0 : FiniteMassSubmoduleSystem.rank (𝔟.b 0) = 0 := ValCastSuccValSuccTheory.valueEqZero_77 _
  have hle : ∀ e : ℕ, FiniteMassSubmoduleSystem.rank (Z.famRes 𝔟 e) ≤ e * 𝔟.rank := by
    intro e
    have := 𝔟.monotoneGtMul (Nat.zero_le e)
    simp only [famRes, Z.finrankBoundPolynomialIdentity]
    simp only [Nat.cast_zero, zero_mul, h0] at this
    linarith
  have logHeightLeFinrank : ∀ s e, FiniteMassSubmoduleSystem.rank (M := R) ((Z.famRes 𝔟 e).map (monomialRow (homogeneousCoords s) e)) ≤ 𝔟.rank :=
    fun s e => matrixStep_3 (Z.famRes_2 𝔟) hle (valueNeZero_596 s) e
  have hlg : ∀ e : ℕ, e * 𝔟.rank - 𝔟.degree ≤ FiniteMassSubmoduleSystem.rank (Z.famRes 𝔟 e) := by
    intro e
    simp only [famRes, Z.finrankBoundPolynomialIdentity]
    have := le_ciSup h e
    unfold SaturatedFamily.degree
    linarith
  obtain ⟨h1, h2, h3, h4, -⟩ := SaturatedFamily.genBound_3 (Z.famRes_2 𝔟) 𝔟.rank 𝔟.degree logHeightLeFinrank hlg
  exact ⟨h1, h2, h3, h4⟩

theorem resBound_2 {𝔟 limInProof_3 : SaturatedFamily M} (h : 𝔟 ≤ limInProof_3) : Z.resInProof_4 𝔟 ≤ Z.resInProof_4 limInProof_3 := by
  rw [SaturatedFamily.iffIffConst]
  intro e
  show (Z.famRes 𝔟).famInProof_9 e ≤ (Z.famRes limInProof_3).famInProof_9 e
  rw [ValCastSuccValSuccTheory.rootIffIdentity, ValCastSuccValSuccTheory.rootIffIdentity]
  refine iSup_mono fun x => ?_
  exact SubmoduleSystem.Sub.monotoneSetoid _ (Z.red.monotone (SaturatedFamily.iffIffConst.1 h _))

theorem resEqConst (S : M.Sub Unit) : Z.resInProof_4 (SaturatedFamily.const S) = SaturatedFamily.const (Z.red S) := by
  have hfam : Z.famRes (SaturatedFamily.const S) = (SaturatedFamily.const (Z.red S)).b := by
    funext e
    exact Z.redIdentity_23 _
  apply SaturatedFamily.ext
  show (Z.famRes (SaturatedFamily.const S)).famInProof_9 = _
  rw [hfam]
  exact IsSaturatedImpl.famEqA (SaturatedFamily.const (Z.red S)).sat

end DepSubalgebraEndDegreeDepData

end ZeroFreeHalfPlane.Field
