module
public import P.VarietiesOverNumberFields.PlacesAndVarieties.ElimGtPow
public import P.VarietiesOverNumberFields.PlacesAndVarieties.LinearIndependentGtPow
public import P.VarietiesOverNumberFields.PlacesAndVarieties.IntermediateFieldGen

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.ArithmeticCondition_34
open Arithmetic.CompleteVarieties Arithmetic.CompleteVarieties.Variety Arithmetic.V Module

variable {k : Type} [Field k] {V : Variety k}

variable [NumberField k]

theorem notDimElim (hP : CharZeroIsTranscendenceBasis_5) (hE : NumberFieldEqnConditionCondition) (hD : NumberFieldDimCondition) (hC : ValuationSubringAlgebraMapCondition_7)
    (A : V.Divisor) {y : V.K} (hy : Transcendental (intermediateFieldInProof_29 A) y) : ¬ A.AtTopDimCondition := by
  rintro ⟨c, hc, evalIdentity_510⟩
  obtain ⟨q, s, 𝒜, -, hEqImpl⟩ := hE k V Unit fun _ => A
  choose a ha using hEqImpl ()
  obtain ⟨C, sizesInProof_6⟩ := hP k V.K (Fin (q + 1) ⊕ Unit) V.dim 𝒜.τ
    (Sum.elim (fun i => (a i)⁻¹) fun _ : Unit => y)
    (isTranscendenceBasisInProof_13 hD 𝒜) (intermediateFieldGen 𝒜)
  set n := V.dim
  obtain ⟨m, houseInProof_8, hmM⟩ :=
    (evalIdentity_510.and_eventually (Filter.eventually_ge_atTop (⌈(C : ℝ) * 3 ^ n / c⌉₊ + 1))).exists
  rw [submoduleIdentity_155] at houseInProof_8
  have hm : 0 < m := by omega
  have hMultiplicityEqBy : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : (0 : ℝ) < c * (m : ℝ) ^ n := by positivity
  have hfin : 0 < finrank k (specialisesLeLogHeight A m) := by exact_mod_cast hpos.trans_le houseInProof_8
  have := Module.finite_of_finrank_pos hfin
  set h := finrank k (specialisesLeLogHeight A m)
  let f : Fin h → V.K := fun i => (Module.finBasis k (specialisesLeLogHeight A m) i : V.K)
  have hf : LinearIndependent k f :=
    (Module.finBasis k (specialisesLeLogHeight A m)).linearIndependent.map' (specialisesLeLogHeight A m).subtype
      (Submodule.ker_subtype _)
  have hs : ∀ i, A.WittVectorMvPolynomialCondition m (f i) := fun i => (Module.finBasis k (specialisesLeLogHeight A m) i).2
  have hind := linearIndependentGtPow_5 A hm f hf hs hy
  have hbound := sizesInProof_6 (2 * m) ((m + 1) * h)
    ((fun p : Fin (m + 1) × Fin h => y ^ (p.1 : ℕ) * f p.2) ∘ finProdFinEquiv.symm)
    (hind.comp _ finProdFinEquiv.symm.injective)
    fun j => elimGtPow A hC 𝒜.U 𝒜.covers a ha y
      (Nat.lt_succ_iff.mp (finProdFinEquiv.symm j).1.2) (hs _)
  have hPowEqHbound : ((m : ℝ) + 1) * h ≤ C * (2 * m + 1) ^ n := by exact_mod_cast hbound
  have h3 : ((2 : ℝ) * m + 1) ^ n ≤ 3 ^ n * (m : ℝ) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) n
  have hmn : (0 : ℝ) < (m : ℝ) ^ n := by positivity
  have key : c * ((m : ℝ) + 1) ≤ C * 3 ^ n := by
    have h1 : c * (m : ℝ) ^ n * ((m : ℝ) + 1) ≤ (C * 3 ^ n) * (m : ℝ) ^ n := by
      calc c * (m : ℝ) ^ n * ((m : ℝ) + 1) ≤ (h : ℝ) * ((m : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right houseInProof_8 (by positivity)
        _ = ((m : ℝ) + 1) * h := mul_comm _ _
        _ ≤ C * (2 * m + 1) ^ n := hPowEqHbound
        _ ≤ C * (3 ^ n * (m : ℝ) ^ n) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (C * 3 ^ n) * (m : ℝ) ^ n := by ring
    nlinarith
  have hceil : (C : ℝ) * 3 ^ n / c < m := by
    have := Nat.le_ceil ((C : ℝ) * 3 ^ n / c)
    have hM : ((⌈(C : ℝ) * 3 ^ n / c⌉₊ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hmM
    push_cast at hM
    linarith
  rw [div_lt_iff₀ hc] at hceil
  nlinarith

end Arithmetic.CompleteVarieties.ArithmeticCondition_34
