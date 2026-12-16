module

public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore
public import P.RationalPointApproximation.FamilyOperations.NNRealMatrix
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SumIdentity
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.PullEqMul
public import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.ValuationBound
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.MatrixIdentity
public import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.RedBound
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Shift
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.RelLeENNReal
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.PadicValIntBound
public import P.BinaryFormInterpolation.RationalMapPullbacks.FilterTendstoConstNhdsEq

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction BinaryForms

variable {A : ArithmeticGaussianGeometry} (P : Nat.Primes)

def famRes (𝔟 : SaturatedFamily A.M) : GradedFamily (A.res P).M := fun e => A.red P (𝔟.b e)

theorem famRes_2 (𝔟 : SaturatedFamily A.M) : (famRes P 𝔟).FamIsSaturatedCondition := by
  intro α β e
  have hcast : ∀ (R : Type) [CommRing R] (a b : ℤ), intMatrixCast R (linearMulMatrix a b e) = linearMulMatrix (a : R) (b : R) e := by
    intro R _ a b
    ext i j
    simp only [intMatrixCast, Matrix.map_apply, linearMulMatrix]
    split_ifs <;> simp
  have key : ∀ a b : ℤ,
      (A.red P (𝔟.b e)).map (linearMulMatrix (a : AlgebraicClosureZMod P) (b : AlgebraicClosureZMod P) e) ≤ A.red P (𝔟.b (e + 1)) := by
    intro a b
    have h1 := (A.map_red_le_and_rel_le P (linearMulMatrix a b e) (𝔟.b e)).1
    rw [hcast] at h1
    refine h1.trans ((A.red P).monotone ?_)
    rw [hcast]
    exact 𝔟.sat.mul _ _ e
  have hsplit : linearMulMatrix α β e = α • linearMulMatrix (1 : AlgebraicClosureZMod P) 0 e + β • linearMulMatrix (0 : AlgebraicClosureZMod P) 1 e := by
    ext i j
    simp only [linearMulMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  show (A.red P (𝔟.b e)).map (linearMulMatrix α β e) ≤ A.red P (𝔟.b (e + 1))
  rw [hsplit]
  refine (PadicValIntPureTheory.addBound_21 _ _ _).trans (sup_le ?_ ?_)
  · refine (SubmoduleSystem.Sub.matrixLeS _ _ _).trans ?_
    simpa using key 1 0
  · refine (SubmoduleSystem.Sub.matrixLeS _ _ _).trans ?_
    simpa using key 0 1

def resInProof_4 (𝔟 : SaturatedFamily A.M) : SaturatedFamily (A.res P).M := SaturatedFamily.gen (famRes P 𝔟) (famRes_2 P 𝔟)

theorem matrixStep_2 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {a : GradedFamily M} (h : a.FamIsSaturatedCondition) {ρ : ℝ}
    (hlg : ∀ e : ℕ, FiniteMassSubmoduleSystem.rank (a e) ≤ e * ρ) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    FiniteMassSubmoduleSystem.rank (M := M) ((a e).map (monomialRow p e)) ≤ ρ := by
  set L := FiniteMassSubmoduleSystem.rank (M := M) ((a e).map (monomialRow p e))
  have step : ∀ j : ℕ, FiniteMassSubmoduleSystem.rank (a (e + j)) + L ≤ FiniteMassSubmoduleSystem.rank (a (e + j + 1)) := by
    intro j
    have h1 := ValCastSuccValSuccTheory.comapSubmoduleEq (M := M) hp (a (e + j + 1))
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
  push_neg at hc
  obtain ⟨j, hj'⟩ := exists_nat_gt ((e * ρ) / (L - ρ))
  have hpos : 0 < L - ρ := by linarith
  have := hj j
  rw [div_lt_iff₀ hpos] at hj'
  nlinarith

theorem resIdentity_11 {𝔟 : SaturatedFamily A.M} (h : 𝔟.HasFiniteDegree) :
    (resInProof_4 P 𝔟).HasFiniteDegree ∧ (resInProof_4 P 𝔟).rank = 𝔟.rank ∧ (resInProof_4 P 𝔟).degree ≤ 𝔟.degree ∧
      ∀ e, famRes P 𝔟 e ≤ (resInProof_4 P 𝔟).b e := by
  have h0 : FiniteMassSubmoduleSystem.rank (𝔟.b 0) = 0 := ValCastSuccValSuccTheory.valueEqZero_77 _
  have hle : ∀ e : ℕ, FiniteMassSubmoduleSystem.rank (famRes P 𝔟 e) ≤ e * 𝔟.rank := by
    intro e
    have := 𝔟.monotoneGtMul (Nat.zero_le e)
    simp only [famRes, A.rank_red]
    simp only [Nat.cast_zero, zero_mul, h0] at this
    linarith
  have logHeightLeFinrank : ∀ s e, FiniteMassSubmoduleSystem.rank (M := (A.res P).M) ((famRes P 𝔟 e).map (monomialRow (homogeneousCoords s) e)) ≤ 𝔟.rank :=
    fun s e => matrixStep_2 (famRes_2 P 𝔟) hle (valueNeZero_4 s) e
  have hlg : ∀ e : ℕ, e * 𝔟.rank - 𝔟.degree ≤ FiniteMassSubmoduleSystem.rank (famRes P 𝔟 e) := by
    intro e
    simp only [famRes, A.rank_red]
    have := le_ciSup h e
    unfold SaturatedFamily.degree
    linarith
  obtain ⟨h1, h2, h3, h4, -⟩ := SaturatedFamily.genBound_3 (famRes_2 P 𝔟) 𝔟.rank 𝔟.degree logHeightLeFinrank hlg
  exact ⟨h1, h2, h3, h4⟩

theorem resBound_2 {𝔟 limInProof_3 : SaturatedFamily A.M} (h : 𝔟 ≤ limInProof_3) : resInProof_4 P 𝔟 ≤ resInProof_4 P limInProof_3 := by
  rw [SaturatedFamily.iffIffConst]
  intro e
  show (famRes P 𝔟).famInProof_9 e ≤ (famRes P limInProof_3).famInProof_9 e
  rw [ValCastSuccValSuccTheory.rootIffIdentity, ValCastSuccValSuccTheory.rootIffIdentity]
  refine iSup_mono fun x => ?_
  exact SubmoduleSystem.Sub.monotoneSetoid _ ((A.red P).monotone (SaturatedFamily.iffIffConst.1 h _))

theorem monotoneGtRes (p : AlgebraicClosureZMod P × AlgebraicClosureZMod P) : Monotone fun 𝔟 : SaturatedFamily A.M => (resInProof_4 P 𝔟).fiber p :=
  fun _ _ h => SaturatedFamily.iSupMonoSubmoduleSystemLe (resBound_2 P h) p

theorem resEqTop_3 {p : AlgebraicClosureZMod P × AlgebraicClosureZMod P} (hp : p ≠ 0) :
    (resInProof_4 P (SaturatedFamily.const (⊤ : A.M.Sub Unit))).fiber p = ⊤ := by
  obtain ⟨-, hrk, -, -⟩ := resIdentity_11 P (SaturatedFamily.constEqZero (⊤ : A.M.Sub Unit)).1
  apply ComapEqTruncTheory.aEqB_9 le_top
  rw [(resInProof_4 P _).tendstoNhdsUniqueEq hp, hrk, SaturatedFamily.constIdentity_3, ← A.rank_red P (⊤ : A.M.Sub Unit), ArithmeticGaussianGeometry.redEqTop]

theorem resEqBot (p : AlgebraicClosureZMod P × AlgebraicClosureZMod P) : (resInProof_4 P (SaturatedFamily.const (⊥ : A.M.Sub Unit))).fiber p = ⊥ := by
  obtain ⟨-, hrk, -, -⟩ := resIdentity_11 P (SaturatedFamily.constEqZero (⊥ : A.M.Sub Unit)).1
  rw [SaturatedFamily.constIdentity_3, FiniteMassSubmoduleSystem.rank_bot] at hrk
  have hb : ∀ e, (resInProof_4 P (SaturatedFamily.const (⊥ : A.M.Sub Unit))).b e = ⊥ := by
    intro e
    have := (resInProof_4 P (SaturatedFamily.const (⊥ : A.M.Sub Unit))).monotoneGtMul (Nat.zero_le e)
    have h0 := ValCastSuccValSuccTheory.valueEqZero_77 (M := (A.res P).M) ((resInProof_4 P (SaturatedFamily.const (⊥ : A.M.Sub Unit))).b 0)
    simp only [Nat.cast_zero, zero_mul, h0, hrk, mul_zero] at this
    exact (ComapEqTruncTheory.aEqB_9 bot_le (by rw [FiniteMassSubmoduleSystem.rank_bot]; linarith)).symm
  simp [SaturatedFamily.fiber, hb]

open Classical in
def resInProof_2 (c : SaturatedFiltration A.M) (p : AlgebraicClosureZMod P × AlgebraicClosureZMod P) : (A.res P).M.F :=
  if hp : p ≠ 0 then (c.stepGt _ (monotoneGtRes P p) (resEqTop_3 P hp) (resEqBot P p)).toL2Filtration else 0

theorem resIdentity_22 (c : SaturatedFiltration A.M) {p : AlgebraicClosureZMod P × AlgebraicClosureZMod P} (hp : p ≠ 0) (a : ℝ) :
    (resInProof_2 P c p).step a = (resInProof_4 P (c.step a)).fiber p := by
  simp [resInProof_2, hp]

theorem resIdentity_16 (c : SaturatedFiltration A.M) {p : AlgebraicClosureZMod P × AlgebraicClosureZMod P} (hp : p ≠ 0) {p' : ℚ × ℚ} (hp' : p' ≠ 0) :
    (resInProof_2 P c p).rankMeasure = (c.fiber p').rankMeasure := by
  apply filterTendstoConstNhdsEq
  intro a
  rw [resIdentity_22 P c hp a, FiniteMassSubmoduleSystem.subCardEq, FiniteMassSubmoduleSystem.subCardEq, (resInProof_4 P _).tendstoNhdsUniqueEq hp,
    (resIdentity_11 P (c.deg a)).2.1, show (c.fiber p').step a = (c.step a).fiber p' from IsL2Filtration.stepEqApp _ a,
    (c.step a).tendstoNhdsUniqueEq hp']

end ZeroFreeHalfPlane
