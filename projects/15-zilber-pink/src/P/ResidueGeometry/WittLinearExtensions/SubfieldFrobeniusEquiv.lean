import P.ResidueGeometry.WittLinearExtensions.LamGamCondition
import Mathlib.RingTheory.WittVector.TeichmullerSeries

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ArithmeticProofFramework.PrimePowerModules Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

namespace PrimeNeZeroCondition_60

variable {p : ℕ} [Fact p.Prime]

theorem frobeniusEquivEqS (j : ℕ) (s : PrimeFieldClosure p) : (frobeniusEquiv (PrimeFieldClosure p) p).symm^[j] (s ^ p ^ j) = s := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ', pow_mul, ih, ← frobenius_def, frobeniusEquiv_symm_apply_frobenius]

theorem wittVectorEqCoeff_13 (k j : ℕ) (x : WittVectorSubfieldCarrier p) :
    ((WittVector.frobenius : WittVectorSubfieldCarrier p →+* WittVectorSubfieldCarrier p)^[k] x).coeff j = x.coeff j ^ p ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, ← pow_succ]

theorem frobeniusEquivEqCoeff {m D j : ℕ} (hj : j ≤ m) {x z : WittVectorSubfieldCarrier p}
    (hx : (WittVector.frobenius : WittVectorSubfieldCarrier p →+* WittVectorSubfieldCarrier p)^[D + m] x = z) :
    subfieldInProof_7 D ((frobeniusEquiv (PrimeFieldClosure p) p).symm^[j] (z.coeff j)) = x.coeff j ^ p ^ (m - j) := by
  rw [subfieldInProof_7, RingEquiv.symm_apply_eq, iterateFrobeniusEquiv_apply, iterateFrobenius_def, ← hx,
    wittVectorEqCoeff_13, ← pow_mul, ← pow_add,
    show D + m = m - j + D + j by omega, pow_add, pow_mul, frobeniusEquivEqS]

theorem zModEqPow_10 {n j : ℕ} (hj : j < n) : (((p : ZMod (p ^ n)) ^ j).val : WittVectorSubfieldCarrier p) = (p : WittVectorSubfieldCarrier p) ^ j := by
  rw [← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hj),
    Nat.cast_pow]

theorem matrixFinrank_2 [NeZero p] (y : WittVectorSubfieldCarrier p) : OrthonormalCondition (matrixFinrank y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have h0 := congrFun h false
  simp [matrixFinrank] at h0

variable [NeZero p] {W : ResidueGeometry.ResidueGaussianGeometry p} {n : ℕ} {ξ : SubmoduleZModCarrier W n} {V : Bool → MixedSampleSpace → ZMod (p ^ n)}
  {L : ZMod (p ^ n) → MatrixZModCondition W.M}

theorem atTopGtProd (hU : ZModMatrixFinrankCondition ξ V L) (a : Unit × Fin n → ℝ≥0) (l : List (ZMod (p ^ n) × PrimeFieldClosure p)) (y : WittVectorSubfieldCarrier p) :
    ∃ c : ℝ, ∀ᶠ D in atTop, CondSuccCondition (subgroupSub (l.map fun q => torUnits L D q.1 (subfieldInProof_7 D q.2)).prod • ξ V (matrixFinrank y) a)
      (ξ V (matrixFinrank (y + (l.map fun q => WittVector.teichmuller p q.2 * (q.1.val : WittVectorSubfieldCarrier p)).sum)) a) (c / (p : ℝ) ^ D) := by
  induction l generalizing y with
  | nil => exact ⟨0, .of_forall fun D => by simpa using CondSuccCondition.reflImpl _ le_rfl⟩
  | cons q l ih =>
    obtain ⟨c₁, h₁⟩ := ih y
    obtain ⟨c₂, h₂⟩ := hU q.1 q.2 (y + (l.map fun q => WittVector.teichmuller p q.2 * (q.1.val : WittVectorSubfieldCarrier p)).sum) a
    refine ⟨c₁ + c₂, ?_⟩
    filter_upwards [h₁, h₂] with D hPowBound_73 hPowBound_75
    rw [List.map_cons, List.prod_cons, map_mul, mul_smul, List.map_cons, List.sum_cons, add_div,
      show ∀ u v : WittVectorSubfieldCarrier p, y + (u + v) = y + v + u from fun u v => by ring]
    exact (hPowBound_73.smul _).trans hPowBound_75

end PrimeNeZeroCondition_60

open PrimeNeZeroCondition_60 in
theorem subfieldFrobeniusEquiv : PrimeNeZeroCondition_60 := by
  intro p _ _ W m ζ ξ V L hT hV hU z y a
  set t : ℕ → PrimeFieldClosure p := fun j => (frobeniusEquiv (PrimeFieldClosure p) p).symm^[j] (z.coeff j) with ht
  obtain ⟨c, hc⟩ := atTopGtProd hU a (List.ofFn fun j : Fin (m + 1) => ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)) y
  have sum_eq : ((List.ofFn fun j : Fin (m + 1) => ((p : ZMod (p ^ (m + 1))) ^ (j : ℕ), t j)).map
      fun q => WittVector.teichmuller p q.2 * (q.1.val : WittVectorSubfieldCarrier p)).sum =
      ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : WittVectorSubfieldCarrier p) ^ i := by
    rw [List.map_ofFn, List.sum_ofFn]
    simp only [Function.comp_def]
    rw [Finset.sum_congr rfl fun (j : Fin (m + 1)) _ => by rw [zModEqPow_10 j.2],
      Fin.sum_univ_eq_sum_range (fun i => WittVector.teichmuller p (t i) * (p : WittVectorSubfieldCarrier p) ^ i)]
    exact Finset.sum_congr (by ext i; simp) fun _ _ => rfl
  have sumEqMatrix_2 : ξ V (matrixFinrank (y + z)) a = ξ V (matrixFinrank (y + ∑ i ≤ m, WittVector.teichmuller p (t i) * (p : WittVectorSubfieldCarrier p) ^ i)) a := by
    refine hT.congr V _ _ a hV (matrixFinrank_2 _) fun _ b => ?_
    cases b
    · simp [matrixFinrank]
    · simpa [matrixFinrank, ht] using WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff z m
  refine ⟨c, hc.mono fun D hD x hx => ?_⟩
  rw [sumEqMatrix_2, ← sum_eq]
  convert hD using 3
  rw [ofFnTorUnits, List.map_ofFn]
  congr 2
  funext j
  simp only [Function.comp_apply, ht, frobeniusEquivEqCoeff (Nat.lt_succ_iff.1 j.2) hx, Nat.add_sub_cancel]

end Arithmetic.AllDegreesForm.ModFibreTransportBotData
