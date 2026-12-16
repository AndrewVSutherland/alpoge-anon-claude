module

public import P.CellFunctionalCalculus.CellStabilisers.PolynomialIdentity
public import P.Framework.PointHyperplaneModels.SL2Representations.StabSpecialLinearGroup
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.PowIdentity

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.GenerateFromOneDivMulCancelTheory
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {K : Type} [Field K]

theorem rangeIdentity_71 (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) {g : ℤ → K}
    (hg : Function.Periodic g (p ^ k : ℕ)) :
    ∃ co : ℕ → K, ∀ H, g H = ∑ i ∈ Finset.range (p ^ k), co i * stabInProof_2 K (-1) (-1) i H := by
  have hq : (0 : ℤ) < (p ^ k : ℕ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos k
  refine ⟨fun i => (fwdDiff 1)^[i] (fun r : ℕ => g (-(r : ℤ) - 1)) 0, fun H => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = (-H - 1) % (p ^ k : ℕ) :=
    ⟨_, Int.toNat_of_nonneg (Int.emod_nonneg _ hq.ne')⟩
  have e := Int.emod_add_mul_ediv (-H - 1) (p ^ k : ℕ)
  have hrk : r < p ^ k := by have := Int.emod_lt_of_pos (-H - 1) hq; rw [← hr] at this; omega
  have h1 := hg.int_mul (-((-H - 1) / (p ^ k : ℕ))) (-(r : ℤ) - 1)
  rw [Int.cast_id, show -(r : ℤ) - 1 + _ = H by rw [hr]; linear_combination -e] at h1
  have h2 := shift_eq_sum_fwdDiff_iter (1 : ℕ) (fun r : ℕ => g (-(r : ℤ) - 1)) r 0
  simp only [zero_add, smul_eq_mul, mul_one] at h2
  rw [h1, h2, Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ p ^ k))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have := Function.Periodic.int_mul (f := fun m : ℤ => ((Ring.choose m i : ℤ) : K))
      (fun m => SubAddChooseEqTheory.powIdentity_88 K p m (Finset.mem_range.1 hi))
      ((-H - 1) / (p ^ k : ℕ)) r
    simp only [stabInProof_2, nsmul_eq_mul, zero_add, smul_eq_mul, mul_one, Int.cast_id] at this ⊢
    rw [show -1 * H + -1 = r + (-H - 1) / (p ^ k : ℕ) * (p ^ k : ℕ) by
      rw [hr]; linear_combination -e, this, Ring.choose_natCast, Int.cast_natCast, mul_comm]
  · intro i _ hi
    rw [Nat.choose_eq_zero_of_lt (by simp at hi; omega), zero_smul]

variable {p : ℕ}

theorem powIdentity_355 (hp : p ≠ 0) (j l : ℕ) (a : ℝ) : coeffFinsuppMeasurableId p j a = coeffFinsuppMeasurableId p (j + l) a / (p ^ l : ℕ) := by
  rw [coeffFinsuppMeasurableId, coeffFinsuppMeasurableId, ← Int.floor_div_natCast]
  congr 1
  field_simp
  push_cast
  ring

def periodicInProof_2 (K : Type) (p D : ℕ) : Set (ℝ → K) :=
  {f | ∃ (k : ℕ) (g : ℤ → K), Function.Periodic g (p ^ k : ℕ) ∧ f = g ∘ coeffFinsuppMeasurableId p (D + k)}

theorem periodicGtPow {β : Type} (hp : p ≠ 0) {k : ℕ} (l : ℕ) {g : ℤ → β}
    (hg : Function.Periodic g (p ^ k : ℕ)) :
    Function.Periodic (fun n : ℤ => g (n / (p ^ l : ℕ))) (p ^ (k + l) : ℕ) := fun n => by
  dsimp only
  rw [pow_add, Nat.cast_mul, Int.add_mul_ediv_right _ _ (by exact_mod_cast pow_ne_zero l hp), hg]

theorem periodicMembership (hp : p ≠ 0) (D : ℕ) :
    ∀ f ∈ periodicInProof_2 K p D, ∀ f' ∈ periodicInProof_2 K p D, f * f' ∈ periodicInProof_2 K p D := by
  rintro _ ⟨k, g, hg, rfl⟩ _ ⟨l, g', hg', rfl⟩
  refine ⟨k + l, _, (periodicGtPow hp l hg).mul (add_comm l k ▸ periodicGtPow hp k hg'), ?_⟩
  ext a
  simp only [Pi.mul_apply, Function.comp, powIdentity_355 hp (D + k) l, powIdentity_355 hp (D + l) k]
  ring_nf

theorem polynomialIdentityEqPow (hp : p ≠ 0) (D k : ℕ) (a : ℝ) :
    coeffFinsuppMeasurableId p (D + k) (polynomialIdentity p D a) = coeffFinsuppMeasurableId p (D + k) a % (p ^ k : ℕ) := by
  rw [Int.emod_def, ← powIdentity_355 hp D k, polynomialIdentity, coeffFinsuppMeasurableId, coeffFinsuppMeasurableId, coeffFinsuppMeasurableId, ← Int.floor_sub_intCast]
  congr 1
  field_simp [pow_add]
  push_cast
  ring

theorem tendstoGtAtTop_67 (hp : 1 < p) (D : ℕ) (a : ℝ) :
    Tendsto (fun k => (coeffFinsuppMeasurableId p (D + k) a : ℝ) / (p : ℝ) ^ (D + k)) atTop (𝓝 a) := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp
  refine (tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => a - ((p : ℝ) ^ n)⁻¹)
    (f := fun n => (coeffFinsuppMeasurableId p n a : ℝ) / (p : ℝ) ^ n)
    (by simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt h1)).const_sub a) tendsto_const_nhds
    (fun n => ?_) fun n => ?_).comp (tendsto_atTop_mono (fun k => Nat.le_add_left k D) tendsto_id)
  all_goals
    dsimp only [coeffFinsuppMeasurableId]
    have := pow_pos (by positivity : (0 : ℝ) < p) n
  · rw [le_div_iff₀ this, sub_mul, inv_mul_cancel₀ this.ne']
    linarith [Int.sub_one_lt_floor (a * (p : ℝ) ^ n)]
  · exact (div_le_iff₀ this).2 (Int.floor_le _)

theorem measurableGenerateFrom_2 (hp : 1 < p) (D : ℕ) :
    Measurable[.generateFrom (indicatorSubmodule (periodicInProof_2 K p D))] (polynomialIdentity p D) := by
  refine @measurable_of_tendsto_metrizable _ _ (.generateFrom _) _ _ _ _
    (fun k a => (coeffFinsuppMeasurableId p (D + k) (polynomialIdentity p D a) : ℝ) / (p : ℝ) ^ (D + k)) _ (fun k => ?_)
    (tendsto_pi_nhds.2 fun a => tendstoGtAtTop_67 hp D _)
  refine measurableGenerateFrom fun T _ => ⟨k, fun n => T.indicator 1
    (((n % (p ^ k : ℕ) : ℤ) : ℝ) / (p : ℝ) ^ (D + k)), fun n => by simp, ?_⟩
  ext a
  simp only [Set.indicator, Function.comp, Pi.one_apply]
  rw [← polynomialIdentityEqPow (by omega : p ≠ 0)]
  rfl

end ArithmeticProofFramework.PrimePowerModules.GenerateFromOneDivMulCancelTheory
