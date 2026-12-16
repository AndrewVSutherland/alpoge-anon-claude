module
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.SqrtCondition2
public import P.AbcPolynomialMethod.DerivativeIdealElimination.SubfieldMemSubmodule
public import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep
import P.AbcPolynomialMethod.DerivativeIdealElimination.NumberFieldEqOne

@[expose] public section

noncomputable section
namespace Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

private theorem submoduleBound_19 {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)) (h : k ≤ k') : submoduleInProof_15 p K n k r ≤ submoduleInProof_15 p K n k' r := by
  unfold submoduleInProof_15
  refine Submodule.map_mono (inf_le_inf_left _ fun Q hQ => depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans ?_)
  exact_mod_cast h

private theorem depBound_12 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ}
    {γ γ' : ℝ} (h : γ ≤ γ') : submoduleDep p dep K ω γ ≤ submoduleDep p dep K ω γ' :=
  fun _ hQ => depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

private theorem xMemMul {A : Type} [CommSemiring A] {R : Type} [Semiring R] [Algebra A R]
    {M M' N N' : Submodule A R} (hM : M ≤ M') (hN : N ≤ N') {x : R} (hx : x ∈ M * N) : x ∈ M' * N' :=
  have h : M * N ≤ M' * N' := mul_le_mul' hM hN
  h hx

private theorem evalEqZero_54 (hMin : MvPolynomialIsHomogeneousCondition_33) (hRootInProof_3 : PrimeNatAbsCondition) (stepsInProof : MinCondition_2) (cardCondition_61 : MinConditionNatAbsCondition)
    {d r : ℕ} {F : MvPolynomial (Fin 2) ℤ} {x y : ℤ} (hF : F.IsHomogeneous d) (hr : 2 ≤ r) (hy : 0 < y)
    (hxy : IsCoprime x y) (hm : optionEquivLeftEqAeval_2 F x y ≠ 0) (ha₀ : optionEquivLeftEqAeval_2 F 1 0 ≠ 0) (j : ArithmeticRothCarrier_2 (r ^ 2 + 1)) :
    eval (elimElimInr r F x y) (mvPolynomialInProof_121 F (r ^ 2 + 1) j) = 0 := by
  rcases j with j | j
  · fin_cases j
    · show eval (elimElimInr r F x y) (X (Sum.inl 2) - rename (inlCastSucc (r ^ 2 + 1)) F) = 0
      rw [map_sub, eval_X, eval_rename]
      have hz : elimElimInr r F x y ∘ inlCastSucc (r ^ 2 + 1) = ![x, y] := by
        funext i
        fin_cases i <;> rfl
      rw [hz]
      exact sub_self (optionEquivLeftEqAeval_2 F x y)
    · show eval (elimElimInr r F x y) (X (Sum.inl 1) - X (Sum.inl 3) * X (Sum.inl 4)) = 0
      rw [map_sub, map_mul, eval_X, eval_X, eval_X]
      have hs := (hRootInProof_3 (optionEquivLeftEqAeval_2 F 1 0) y (optionEquivLeftEqAeval_2 F x y) ha₀ hy.ne' hm
        fun l k hl h1 h2 => hMin d F x y l k hF hxy hl h1 h2).1
      show y - (elimInr_12 (optionEquivLeftEqAeval_2 F 1 0) y (optionEquivLeftEqAeval_2 F x y) : ℤ) * (natAbsPrimeFactors_5 (optionEquivLeftEqAeval_2 F 1 0) y (optionEquivLeftEqAeval_2 F x y) : ℤ) = 0
      rw [← Nat.cast_mul, hs, Int.natAbs_of_nonneg hy.le, sub_self]
  · show eval (elimElimInr r F x y) (X (Sum.inl 2) - X (Sum.inr (j, 0)) ^ (j : ℕ) * X (Sum.inr (j, 1))) = 0
    rw [map_sub, map_mul, map_pow, eval_X, eval_X, eval_X]
    have hd := (cardCondition_61 stepsInProof r (optionEquivLeftEqAeval_2 F 1 0) y (optionEquivLeftEqAeval_2 F x y) hr hm).1 j
    have hd' : ((primeFactorsFilter_2 r j (optionEquivLeftEqAeval_2 F 1 0) y (optionEquivLeftEqAeval_2 F x y) : ℤ) ^ (j : ℕ)) ∣ optionEquivLeftEqAeval_2 F x y := by
      rw [← Nat.cast_pow]
      exact Int.natCast_dvd.2 hd
    show optionEquivLeftEqAeval_2 F x y - (primeFactorsFilter_2 r j (optionEquivLeftEqAeval_2 F 1 0) y (optionEquivLeftEqAeval_2 F x y) : ℤ) ^ (j : ℕ) *
      (optionEquivLeftEqAeval_2 F x y / (primeFactorsFilter_2 r j (optionEquivLeftEqAeval_2 F 1 0) y (optionEquivLeftEqAeval_2 F x y) : ℤ) ^ (j : ℕ)) = 0
    rw [Int.mul_ediv_cancel' hd', sub_self]

private theorem oneBound_28 {F : MvPolynomial (Fin 2) ℤ} (hF : F ≠ 0) : 1 ≤ IsOpenIsConnectedCondition F := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 hF
  have h1 : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm
  exact h1.trans (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _)
    (mem_support_iff.2 hm))

theorem hbasisInrRoth : AlgMinConditionCondition := by
  intro hBad hbasisInr hS hY hE hZImpl supportRenameOfInjective stepsInProof hRootInProof_3 cardCondition_61 hMin d k r ν e h hd hν h5 h8Impl hr aevalCoeff_5 he F hF ha₀
  have hW : Roth.wt 1 1 = 1 := by
    funext i
    fin_cases i <;> rfl
  have dataLam : DataImpl 1 1 d F := ⟨one_pos, le_rfl, Nat.coprime_one_left 1, by omega, hW ▸ hF.1, hF.2, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨D, hD0, hDl, hCastSuccIdentity⟩ := hBad 1 1 d F dataLam
  refine ⟨D, hD0, ?_, ?_⟩
  · have hF0 : F ≠ 0 := by
      rintro rfl
      exact ha₀ (by simp [optionEquivLeftEqAeval_2])
    have hL1Impl := oneBound_28 hF0
    have hL0Impl : 0 ≤ Real.log (IsOpenIsConnectedCondition F) := Real.log_nonneg hL1Impl
    rw [max_eq_right hL1Impl] at hDl
    have hKBound_2 : ((8 * d * (d + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast h8Impl
    push_cast at hKBound_2
    have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    refine hDl.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hKBound_2 (by linarith : (0 : ℝ) ≤ 1 + Real.log (IsOpenIsConnectedCondition F)), mul_nonneg hd0Impl hL0Impl,
      mul_nonneg (mul_nonneg hd0Impl hd0Impl) hL0Impl]
  intro x y hx hy hxy hm p hpf hkp hpd lam s M τ hlam hs hM hMdImpl hτ inlInProof_57 hτ1 hτ2
  have hzeroZMOD : (d + ν + 2) ^ 3 + e ≤ k := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) aevalCoeff_5
  have hKBound_3 : (d + ν + 2) ^ 3 ≤ k := by omega
  have hAddEqHzeroZMOD : (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) ≤ k := by exact_mod_cast hzeroZMOD
  have hPBound : (d + ν + 2) ^ 5 < p := lt_of_le_of_lt h5 hkp
  have hdpImpl : d < p := by nlinarith
  have hpD : ¬ (p : ℤ) ∣ D := fun h' => hpd (dvd_mul_of_dvd_right h' _)
  have hpmImpl : ¬ (p : ℤ) ∣ x * y * optionEquivLeftEqAeval_2 F x y := fun h' => hpd (dvd_mul_of_dvd_left h' _)
  obtain ⟨E, B, hE0, hB, hMvPolynomialIdentity_6, hFinrankIdentity_5, hEvalIdentity_10⟩ :=
    hbasisInr p d ν F x y hF (by omega) (by omega) hPBound (hCastSuccIdentity p hpf hpD hdpImpl) hpmImpl
  have hBoundedDegreeMemUniv : E ≤ (((d + ν + 2) ^ 3 : ℕ) : ℝ) + e := by
    push_cast
    linarith
  have naturalInProof_42 : E ≤ (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) := by
    push_cast at hBoundedDegreeMemUniv ⊢
    linarith
  obtain ⟨P, hP, hR⟩ := hS p 2 d ((d + ν + 2) ^ 3 + e) ν (r ^ 2 + 1) F _ E lam s M τ (by norm_num) (by omega) hF.1 hMvPolynomialIdentity_6
    naturalInProof_42 hFinrankIdentity_5 hlam hs hM hMdImpl hτ inlInProof_57 hτ1 hτ2
  obtain ⟨hP', hSubringGtMvPolynomial⟩ := Submodule.mem_inf.1 hP
  obtain ⟨hP1, hSubmoduleMemInf⟩ := Submodule.mem_inf.1 hP'
  have coneInProof_46 : P ∈ submoduleDep p (fun _ : ArithmeticRothCarrier (r ^ 2 + 1) => 2) (ResidueGeometry.PrimeFieldClosure p) 1 (k : ℝ) := depBound_12 hAddEqHzeroZMOD hP1
  have hPMemSubmoduleDep : P ∈ submoduleDep p (fun _ : ArithmeticRothCarrier (r ^ 2 + 1) => 2) (ResidueGeometry.PrimeFieldClosure p) τ
      (lam * ((1 + s) * ((((d + ν + 2) ^ 3 : ℕ) : ℝ) + e) - ((ν : ℝ) - 1) * ((1 + s) * d - M))) :=
    depBound_12 (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hBoundedDegreeMemUniv (by linarith)) _) hlam) hSubmoduleMemInf
  have hPowIdentity_400 : subfieldInProof_27 p 2 (r ^ 2 + 1) (grpOver p (arithmeticRoth_2 2) (ResidueGeometry.PrimeFieldClosure p) (X 1) ^ ((d + ν + 2) ^ 3) * B) - P ∈
      submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) 2 k (subfieldInProof_19 p 2 (r ^ 2 + 1) F) *
        submoduleDep p (fun _ : ArithmeticRothCarrier (r ^ 2 + 1) => 2) (ResidueGeometry.PrimeFieldClosure p) 1 k :=
    xMemMul (submoduleBound_19 _ hzeroZMOD) (depBound_12 hAddEqHzeroZMOD) hR
  have topInProof_63 : subfieldInProof_27 p 2 (r ^ 2 + 1) B ∈
      submoduleDep p (fun _ : ArithmeticRothCarrier (r ^ 2 + 1) => 2) (ResidueGeometry.PrimeFieldClosure p) 1 ((k - (d + ν + 2) ^ 3 : ℕ) : ℝ) := by
    have hle : E - (((d + ν + 2) ^ 3 : ℕ) : ℝ) ≤ ((k - (d + ν + 2) ^ 3 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hKBound_3]
      push_cast at hBoundedDegreeMemUniv hAddEqHzeroZMOD ⊢
      linarith
    exact SigDepTheory.renameMemSubmoduleDep (φ := inlCastSucc (r ^ 2 + 1)) (fun _ => rfl) (depBound_12 hle hB)
  have minimalPeriodInProof : P ∈ (Submodule.span (ResidueGeometry.PrimeFieldClosure p)
      {grpOver p _ _ (MvPolynomial.map (Int.castRingHom _)
        (X (Sum.inl 3) : MvPolynomial (ArithmeticRothCarrier (r ^ 2 + 1)) ℤ)) ^ ((d + ν + 2) ^ 3)} ⊔
        submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) 2 k (subfieldInProof_19 p 2 (r ^ 2 + 1) F)) *
          submoduleDep p (fun _ : ArithmeticRothCarrier (r ^ 2 + 1) => 2) (ResidueGeometry.PrimeFieldClosure p) 1 k := by
    have h1 := hY p 2 k (r ^ 2 + 1) ((d + ν + 2) ^ 3) F _ (by norm_num) hKBound_3 topInProof_63
    rw [← subfieldEqGrpOver (by norm_num : 1 ≤ 2)] at h1
    have h2 := sub_mem h1 (xMemMul le_sup_right le_rfl hPowIdentity_400)
    rwa [sub_sub_cancel] at h2
  have hg : ((ν - 2 : ℕ) : ℝ) + 1 = (ν : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have boundedDegree_141 : P ∈ submoduleDep p (fun _ : ArithmeticRothCarrier (r ^ 2 + 1) => 2) (ResidueGeometry.PrimeFieldClosure p) 1
        (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) ⊓
      submoduleDep_3 p (fun _ : ArithmeticRothCarrier (r ^ 2 + 1) => 2) (ResidueGeometry.PrimeFieldClosure p) (inlInProof_24 (r ^ 2 + 1)) (((ν - 2 : ℕ) : ℝ) + 1) := by
    rw [hg]
    exact Submodule.mem_inf.2 ⟨hP1, hSubringGtMvPolynomial⟩
  have maxInProof_112 : ∀ j : Fin (r ^ 2 + 1), ((j : ℕ) + 1 : ℝ) * (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) ≤ k := by
    intro j
    have : ((j : ℕ) + 1) * ((d + ν + 2) ^ 3 + e) ≤ k := le_trans (Nat.mul_le_mul_right _ j.isLt) aevalCoeff_5
    exact_mod_cast this
  have hrel := evalEqZero_54 hMin hRootInProof_3 stepsInProof cardCondition_61 hF.1 hr hy hxy hm ha₀
  have hz := hZImpl p 2 k (r ^ 2 + 1) F (elimElimInr r F x y) _ (by norm_num) hrel hPowIdentity_400
  rw [map_sub, supportRenameOfInjective p 2 r F x y, sub_eq_zero] at hz
  refine ⟨P, Submodule.mem_sup_left ?_, hz ▸ hEvalIdentity_10⟩
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨coneInProof_46, hPMemSubmoduleDep⟩,
    (Submodule.mem_iInf _).2 (Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun j => ?_⟩)⟩)
  · exact xMemMul le_sup_left le_rfl minimalPeriodInProof
  · have hU : grpOver p (fun _ : ArithmeticRothCarrier (r ^ 2 + 1) => 2) (ResidueGeometry.PrimeFieldClosure p)
        (MvPolynomial.map (Int.castRingHom _) (mvPolynomialInProof_185 (r ^ 2 + 1) 0 (Sum.inl 1))) ^
          elimInProof_48 (r ^ 2 + 1) (2 - 1) ((d + ν + 2) ^ 3) (3 * h) ν 0 (Sum.inl 1) = 1 := pow_zero _
    have h1 := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self
      (1 : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ArithmeticRothCarrier (r ^ 2 + 1) => 2)) coneInProof_46
    rw [one_mul] at h1
    simp only [hU]
    exact xMemMul (le_sup_left.trans le_sup_left) le_rfl h1
  · exact xMemMul le_sup_left le_rfl (hE p 2 k (r ^ 2 + 1) F (ν - 2) j _ P (by norm_num) (maxInProof_112 j) boundedDegree_141)

end Arithmetic.Roth
