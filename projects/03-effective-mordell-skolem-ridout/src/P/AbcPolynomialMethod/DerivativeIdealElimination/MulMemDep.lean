module
public import P.AbcPolynomialMethod.DerivativeIdealElimination.FactorialConditionCondition
public import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep

@[expose] public section

noncomputable section
namespace Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem depIdentity_73 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {n : ℕ}
    {f g : WittVector p (idealMvPowerSeries K dep)} (h : ∀ j < n, f.coeff j = g.coeff j) (t : ℝ) :
    idealDep_2 p K dep n f t = idealDep_2 p K dep n g t := by
  have he : ev K (fun _ : Unit => n) (fun _ => f) = ev K (fun _ : Unit => n) (fun _ => g) := by
    refine MvPolynomial.algHom_ext fun v => ?_
    simp only [ev, aeval_X]
    exact h _ v.2
  unfold idealDep_2
  rw [he]

private theorem depBound_17 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {n : ℕ}
    (f : WittVector p (idealMvPowerSeries K dep)) {t t' : ℝ} (h : t ≤ t') : idealDep_2 p K dep n f t' ≤ idealDep_2 p K dep n f t := by
  unfold idealDep_2
  exact Ideal.span_mono (SetLike.coe_subset_coe.2 (Submodule.map_mono fun Q hQ =>
    depIffSupport_3.2 fun a ha => h.trans (depIffSupport_3.1 hQ a ha)))

theorem grpOverIdentity_33 {p : ℕ} [Fact p.Prime] (n : ℕ) (f : MvPolynomial (Fin 2) (ResidueGeometry.PrimeFieldClosure p)) :
    subfieldInProof_59 p n (grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) f) =
      grpOver p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) (rename Fin.castSucc f) := by
  have he : (subfieldInProof_59 p n).comp (grpOver p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p)) =
      (grpOver p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p)).comp (rename Fin.castSucc) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    by_cases hn : 0 < n
    · simp only [AlgHom.comp_apply, grpOver, aeval_X, rename_X, aevalIdentity, WittVector.coeff_mk, arithmeticRoth_2, dif_pos hn, map_pow, subfieldInProof_59]
      exact congrArg (· ^ p ^ (n - 1)) (rename_X _ _)
    · simp [grpOver, aevalIdentity, WittVector.coeff_mk, arithmeticRoth_2, hn]
  exact DFunLike.congr_fun he f

theorem submoduleDepMembership_30 {p : ℕ} [Fact p.Prime] {n : ℕ} {ω : Fin 3 → ℝ} {γ : ℝ} {P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticRoth_2 n)}
    (h : P ∈ submoduleDep p (arithmeticRoth_2 n) (ResidueGeometry.PrimeFieldClosure p) (fun i => ω (Fin.castSucc i)) γ) :
    subfieldInProof_59 p n P ∈ submoduleDep p (fun _ : Fin 3 => n) (ResidueGeometry.PrimeFieldClosure p) ω γ := by
  exact SigDepTheory.renameMemSubmoduleDep (φ := Fin.castSucc) (fun _ => rfl) h

theorem grpOverMemSubmoduleDep_17 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} (ω : ι → ℝ) {l : ι}
    (hl : 1 ≤ dep l) : grpOver p dep K (X l) ∈ submoduleDep_2 p dep K ω (ω l) := by
  have hvImpl : 0 < dep l := hl
  have hb : grpOver p dep K (X l) = X (⟨(l, 0), hvImpl⟩ : elimInr dep) ^ p ^ (dep l - 1) := by
    rw [grpOver, aeval_X]
    simp only [aevalIdentity, WittVector.coeff_mk, dif_pos hvImpl]
    rfl
  have hX := SigDepTheory.depMemSubmoduleDep_2 (p := p) (K := K) (ω := ω) (⟨(l, 0), hvImpl⟩ : elimInr dep) (p ^ (dep l - 1))
  have e : ((p ^ (dep l - 1) : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ dep l)) = ω l := by
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    obtain ⟨m, hm⟩ : ∃ m, dep l = m + 1 := ⟨dep l - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  rw [hb, ← e]
  exact hX

theorem grpOverMemSubmoduleDep_3 {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} (h0 : ∀ l, 1 ≤ dep l)
    {f : MvPolynomial ι K} {m : ℕ} (hf : f.totalDegree ≤ m) : grpOver p dep K f ∈ submoduleDep p dep K 1 m := by
  rw [← f.sum_homogeneousComponent, map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : (i : ℝ) ≤ m := by
    have := Finset.mem_range.1 hi
    exact_mod_cast (by omega : i ≤ m)
  exact depIffSupport.2 fun a ha =>
    (depIffSupport_2.1 (grpOverMemSubmoduleDep h0 (homogeneousComponent_isHomogeneous i f)) a ha).le.trans hi'

theorem unfoldSubmoduleLe {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)) (h : k ≤ k') : submoduleInProof_15 p K n k r ≤ submoduleInProof_15 p K n k' r := by
  unfold submoduleInProof_15
  refine Submodule.map_mono (inf_le_inf_left _ fun Q hQ => depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans ?_)
  exact_mod_cast h

theorem mulMemDep_2 {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ}
    {M : Submodule K (idealMvPowerSeries K dep)} {a b : ℝ} {N c : idealMvPowerSeries K dep} (hN : N ∈ M * submoduleDep p dep K 1 a) (hc : c ∈ submoduleDep p dep K 1 b) :
    N * c ∈ M * submoduleDep p dep K 1 (a + b) := by
  refine Submodule.mul_induction_on (C := fun N => N * c ∈ M * submoduleDep p dep K 1 (a + b)) hN
    (fun x hx y hy => ?_) (fun x y hx hy => ?_)
  · rw [mul_assoc]
    exact Submodule.mul_mem_mul hx (mulMemDep hy hc)
  · rw [add_mul]
    exact add_mem hx hy

end Arithmetic.Roth
