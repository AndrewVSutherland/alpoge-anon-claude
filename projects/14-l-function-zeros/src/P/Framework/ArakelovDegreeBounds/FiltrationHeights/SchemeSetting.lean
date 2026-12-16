module

public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.StepBound
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.HasSumLogMulPadicValInt
import P.GaloisGaussianGeometry.RelativeSizeBounds.FoundationsLemmas2

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework
namespace FromColsSubTheory
open RadialMetricAction ArithmeticGaussianGeometry

theorem iocEqRange (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j : Fin (2 * R), f (R - j) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => f (R - j))]
  refine Finset.sum_nbij' (fun i => ((R : ℤ) - i).toNat) (fun j => R - j) ?_ ?_ ?_ ?_ ?_ <;>
    intro i hi <;> simp only [Finset.mem_Ioc, Finset.mem_range] at hi ⊢
  all_goals try omega
  rw [← Int.cast_natCast (R := ℝ) ((R : ℤ) - i).toNat, Int.toNat_of_nonneg (by omega)]
  push_cast; ring_nf

def idealNeZero (u : ℕ) : Finset Nat.Primes := u.primeFactors.subtype Nat.Prime

theorem asIdealIff {u : ℕ} (hu : u ≠ 0) {ℓ : Nat.Primes} : ℓ ∈ idealNeZero u ↔ (ℓ : ℕ) ∣ u :=
  Finset.mem_subtype.trans (by simp [ℓ.2, hu])

theorem filterDisjoint {u v : ℕ} (hu : u ≠ 0) (hvImpl : v ≠ 0) (h : u.Coprime v) :
    Disjoint (idealNeZero u) (idealNeZero v) :=
  Finset.disjoint_left.2 fun ℓ hu' hv' => ℓ.2.ne_one
    (Nat.eq_one_of_dvd_coprimes h ((asIdealIff hu).1 hu') ((asIdealIff hvImpl).1 hv'))

theorem logIdentity_18 {u : ℕ} (hu : u ≠ 0) :
    ∑ ℓ ∈ idealNeZero u, Real.log ℓ * padicValInt ℓ u = Real.log u := by
  refine ((hasSum_sum_of_ne_finset_zero fun ℓ hℓ => ?_).unique (hasSum_log_mul_padicValInt u)).trans
    (by simp)
  rw [padicValInt.eq_zero_of_not_dvd fun d => hℓ ((asIdealIff hu).2 (Int.natCast_dvd_natCast.1 d))]
  simp

variable {A : ArithmeticGaussianGeometry}

theorem mvPolynomialEqIco {u : ℕ} (hu : u ≠ 0) (y z : A.M.F) :
    A.mvPolynomialInProof_4 u y z = ∑ ℓ ∈ idealNeZero u, A.logPadicValInt ℓ u y z :=
  mvPolynomialEqSum_2 (by exact_mod_cast hu) y z _ fun _ h =>
    (asIdealIff hu).2 (Int.natCast_dvd_natCast.1 h)

variable {z : A.M.F} {R : ℕ}

theorem filterLeB (hz : BinaryForms.IsIntegerStepWithin z R) : radius z ≤ R :=
  (supportMonomialIff.2 hz).existsComputableEffectiveCase.filterLeB R.cast_nonneg A.mass.le

theorem rBound_2 (hz : BinaryForms.IsIntegerStepWithin z R) : radius z.shiftByNegFirstMoment ≤ R :=
  (L2Filtration.rBound_2 (L := A.M.Sub Unit) A.mass z).trans (filterLeB hz)

theorem rBound_5 (hz : BinaryForms.IsIntegerStepWithin z R) : |z.firstMoment| ≤ R :=
  (L2Filtration.sqEqSqValueNonnegLe (L := A.M.Sub Unit) A.mass z).trans (filterLeB hz)

def subInProof_50 (z : A.M.F) (R : ℕ) (j : Fin (2 * R)) : ℝ := 1 - FiniteMassSubmoduleSystem.rank (z.step (R - j))

theorem iccMembership_11 (j : Fin (2 * R)) : subInProof_50 z R j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 ((FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe le_top).trans_eq A.mass), sub_le_self _ (FiniteMassSubmoduleSystem.valueNonneg_5 _)⟩

theorem rangeIdentity_61 (hz : BinaryForms.IsIntegerStepWithin z R) : ∑ j, subInProof_50 z R j = R - z.firstMoment := by
  have hm : ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 := A.mass
  have W := (supportMonomialIff.2 hz).existsComputableEffectiveCase
  have hc : (Finset.Ioc (-(R : ℤ)) R).filter (· ≤ 0) = Finset.Ioc (-(R : ℤ)) 0 := by
    ext; simp; omega
  rw [L2Filtration.stepIdentity_16, integralEqIoc one_pos (r := R) (fun a => ?_) (fun a ha => ?_)
    (fun a ha => ?_)]
  · simp [subInProof_50, ← iocEqRange R fun a => FiniteMassSubmoduleSystem.rank (z.step a), hc, hm, FiniteMassSubmoduleSystem.subCardEq,
      Finset.sum_sub_distrib]; ring
  · simp only [one_mul, div_one, ← hz.1 a, Int.cast_nonpos, Int.ceil_le, Int.cast_zero]
  · simp [W.low a (by simpa using ha), (ha.trans (by simp) : a ≤ 0), totalRank]
  · simp [W.high a (by simpa using ha), CompleteRankLattice.val_bot, (by simpa using ha : (R : ℝ) < a).trans_le']

def schemeSetting (z : A.M.F) (R : ℕ) : ℝ := ∑ j : Fin (2 * R), subInProof_50 z R j * j

theorem schemeSettingNonneg : 0 ≤ schemeSetting z R :=
  Finset.sum_nonneg fun j _ => mul_nonneg (iccMembership_11 j).1 (Nat.cast_nonneg _)

theorem schemeSettingLePow : schemeSetting z R ≤ 2 * R ^ 2 := by
  refine (Finset.sum_le_sum fun j _ =>
    mul_le_of_le_one_left (Nat.cast_nonneg _) (iccMembership_11 j).2).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)), ← Nat.cast_sum]
  exact_mod_cast (by nlinarith [Finset.sum_range_id_mul_two (2 * R),
    Nat.mul_le_mul_left (2 * R) (Nat.sub_le (2 * R) 1)] : ∑ i ∈ Finset.range (2 * R), i ≤ 2 * R ^ 2)

theorem sumEqSchemeSetting (hz : BinaryForms.IsIntegerStepWithin z R) {f : Fin (2 * R) → ℝ} (α β : ℝ)
    (hf : ∀ j, f j = α - β * j) :
    ∑ j, subInProof_50 z R j * f j = α * (R - z.firstMoment) - β * schemeSetting z R := by
  rw [← rangeIdentity_61 hz, schemeSetting, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [hf]; ring

theorem logBound_25 {m n : ℕ} (hn : 1 ≤ n) (h : m ≤ 8 * n ^ 2) :
    lamBinEntropy m ≤ 32 * n ^ 2 * Real.log (2 * n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : (m : ℝ) ≤ 8 * n ^ 2 := by exact_mod_cast h
  have hL := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * n)
  obtain rfl | h0 := m.eq_zero_or_pos
  · simp [lamBinEntropy]; nlinarith [sq_nonneg (n : ℝ)]
  have := Real.log_le_log (by positivity)
    (by nlinarith [pow_le_pow_right₀ hn' (by norm_num : 2 ≤ 4)] : 2 * (m : ℝ) ≤ (2 * n) ^ 4)
  push_cast [Real.log_pow] at this
  unfold lamBinEntropy; nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg m)]

end FromColsSubTheory
end ArithmeticProofFramework
