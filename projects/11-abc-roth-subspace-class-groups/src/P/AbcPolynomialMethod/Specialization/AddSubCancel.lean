import P.AbcPolynomialMethod.Specialization.InductionLinearSupportSum
import P.AbcPolynomialMethod.Specialization.ClsPadicValRat

noncomputable section

namespace ExplicitBounds.CosSinDistCondition

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

theorem grpOverEqAeval_5 [CharP K p] (n : ℕ) (F : MvPolynomial ι ℤ) :
    grpOver p (fun _ : ι => n) K (map (Int.castRingHom K) F) =
      (aeval (aevalIdentity p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1) := by
  have : CharP (idealMvPowerSeries K fun _ : ι => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (idealMvPowerSeries K fun _ : ι => n) p := ExpChar.prime Fact.out
  have h : (grpOver p (fun _ : ι => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (idealMvPowerSeries K fun _ : ι => n) p (n - 1)).comp
        (WittVector.constantCoeff.comp (aeval (aevalIdentity p (fun _ : ι => n) K)).toRingHom) :=
    MvPolynomial.ringHom_ext (fun _ => by simp) fun _ => by simp [iterateFrobenius_def, grpOver]
  exact RingHom.congr_fun h F

private def elimInrDep_8 (m : ℕ) (l : ι) : elimInr fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

omit [Fact p.Prime] in
private theorem aevalIdentityEqSuccPos (m : ℕ) (l : ι) :
    (aevalIdentity p (fun _ : ι => m + 1) K l).coeff 0 = X (elimInrDep_8 m l) := by
  simp only [aevalIdentity, WittVector.coeff_mk, Nat.succ_pos, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
private theorem grpOverEqSuccPos (m : ℕ) (l : ι) :
    grpOver p (fun _ : ι => m + 1) K (X l) = X (elimInrDep_8 m l) ^ p ^ m := by
  rw [grpOver, aeval_X, aevalIdentityEqSuccPos, Nat.add_sub_cancel]

private theorem powIdentity_1132 (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * natDegreeBound p (elimInrDep_8 m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [natDegreeBound, elimInrDep_8, Nat.cast_pow, zero_add, pow_succ]
  field_simp

theorem coeffMemAdd (m : ℕ) {κ : Type} (r : Pt p κ (idealMvPowerSeries K fun _ : ι => m + 1)) (k : ℕ)
    (i : κ) (hk : 1 ≤ k) : (r i).coeff 0 ^ p ^ m ∈ Arithmetic.submoduleInProof_15 p K (m + 1) k r := by
  have hd : asIdealEqP p (1 : κ → ℝ) (Finsupp.single (elimInrDep_8 m i) (p ^ m)) = 1 := by
    rw [asIdealEqP, Finsupp.weight_single, nsmul_eq_mul]
    exact powIdentity_1132 m 1 i
  have hs : ∀ a ∈ (X (elimInrDep_8 m i) ^ p ^ m : idealMvPowerSeries K fun _ : κ => m + 1).support,
      a = Finsupp.single (elimInrDep_8 m i) (p ^ m) := fun a ha => by
    rw [X_pow_eq_monomial] at ha
    exact Finset.mem_singleton.1 (support_monomial_subset ha)
  refine Submodule.mem_map.2 ⟨X (elimInrDep_8 m i) ^ p ^ m,
    Submodule.mem_inf.2 ⟨depIffSupport_3.2 fun a ha => ?_, depIffSupport.2 fun a ha => ?_⟩, ?_⟩
  · rw [hs a ha, hd]
  · rw [hs a ha, hd]
    exact_mod_cast hk
  · change ev K (fun _ : κ => m + 1) r (X (elimInrDep_8 m i) ^ p ^ m) = _
    rw [map_pow, ev, aeval_X]
    rfl

theorem grpOverMemSubmoduleDep_2 (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ)
    (ht : 0 ≤ t₀) (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    grpOver p (fun _ : ι => m + 1) K F ∈ submoduleDep p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine depIffSupport.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := FinsuppWeightTheory.bMemMonomial (f := elimInrDep_8 m)
    (e := fun _ => p ^ m) (fun l => grpOverEqSuccPos m l) hb
  have hw : asIdealEqP p τ (FinsuppWeightTheory.up (elimInrDep_8 m) (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    FinsuppWeightTheory.finsuppIdentity_9 (fun l => powIdentity_1132 m τ l) a
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by exact_mod_cast le_totalDegree ha
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, t₀ * a l :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (hτ l ((mem_vars_iff_mem_support l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ ≤ t₀ * F.totalDegree := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hle ht

theorem wittVectorEqAeval_2 [CharP K p] (m : ℕ) (F : MvPolynomial ι K) (z : ι → ℤ) :
    ev K (fun _ : ι => m + 1) (wittVector_2 p K z) (grpOver p (fun _ : ι => m + 1) K F) =
      eval (fun l => (z l : K)) F := by
  have : ExpChar K p := ExpChar.prime Fact.out
  rw [← AlgHom.comp_apply, grpOver, comp_aeval]
  refine (congrArg (fun x => aeval x F) (funext fun l => ?_)).trans rfl
  rw [aevalIdentityEqSuccPos, Nat.add_sub_cancel, map_pow, ev, aeval_X]
  change WittVector.constantCoeff (z l : WittVector p K) ^ p ^ m = (z l : K)
  rw [map_intCast, ← iterateFrobenius_def, map_intCast]

theorem addSubCancel : SharpInequalityReduction.PrimeCharPCondition_176 := by
  intro p hp K hK hc ι hι n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨fun F => grpOverEqAeval_5 (m + 1) F, fun κ r k i hk => ?_,
    fun F τ t₀ ht hτ => grpOverMemSubmoduleDep_2 m F τ t₀ ht hτ, fun F z => wittVectorEqAeval_2 m F z⟩
  rw [Nat.add_sub_cancel]
  exact coeffMemAdd m r k i hk

end ExplicitBounds.CosSinDistCondition
