import P.NumberFieldHouses.SlopeTwoReduction.SymbolMemSubmodule

open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction.NumberFieldFinrankCondition_27
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

variable {p : ℕ} [Fact p.Prime] {ι σ 𝒲 : Type} [Fintype σ] {w : ι → ℕ} {g : σ → MvPolynomial ι ℤ} {m : σ → ℕ}
  {o : 𝒲 → σ → ℝ} {D D' E E' : ℝ} {V V' : 𝒲 → ℝ} {x y : ExpSymSubmoduleValuationSubringData p 2 ι}

theorem qMemDep_5 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    submoduleDep p (fun _ : ι => 2) (PrimeFieldClosure p) ω γ ≤ submoduleDep p (fun _ : ι => 2) (PrimeFieldClosure p) ω γ' :=
  fun _ hQ a ha => (depIffSupport.1 hQ a ha).trans h

theorem aevalMemPow {N : Submodule (PrimeFieldClosure p) (ExpSymSubmoduleValuationSubringData p 2 ι)} {F : MvPolynomial (Fin 2) (PrimeFieldClosure p)} {δ : ℕ}
    (hF : F.IsHomogeneous δ) (hx : x ∈ N) (hy : y ∈ N) : aeval ![x, y] F ∈ N ^ δ := by
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hδ : d 0 + d 1 = δ := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using hF (mem_support_iff.1 hd)
  rw [aeval_monomial, ← Algebra.smul_def, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, ← hδ, pow_add]
  exact Submodule.smul_mem _ _ (Submodule.mul_mem_mul (Submodule.pow_mem_pow N hx _) (Submodule.pow_mem_pow N hy _))

theorem depMembership_8 (ω : ι → ℝ) : (1 : ExpSymSubmoduleValuationSubringData p 2 ι) ∈ submoduleDep p _ (PrimeFieldClosure p) ω 0 := by
  simpa using powMemDep (zero_mem (submoduleDep p (fun _ : ι => 2) (PrimeFieldClosure p) ω 0)) 0

theorem submoduleDepBound_5 (ω : ι → ℝ) (c : ℝ) (δ : ℕ) :
    submoduleDep p (fun _ : ι => 2) (PrimeFieldClosure p) ω c ^ δ ≤ submoduleDep p (fun _ : ι => 2) (PrimeFieldClosure p) ω (δ * c) := by
  induction δ with
  | zero => simpa using Submodule.one_le.2 (depMembership_8 ω)
  | succ δ ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact Submodule.mul_le.2 fun _ h _ h' => mulMemDep (ih h) h'

variable (p w g m o) in
def submoduleSubfield_42 (D E : ℝ) (V : 𝒲 → ℝ) : Submodule (PrimeFieldClosure p) (ExpSymSubmoduleValuationSubringData p 2 ι) :=
  ⨆ (a : σ → ℕ) (_ : ((∑ s, a s : ℕ) : ℝ) ≤ p * D) (_ : ∀ v, V v * p ≤ ∑ s, a s * o v s),
    Submodule.span (PrimeFieldClosure p) {∏ s, (symbol p 2 (g s)).coeff 0 ^ a s} *
      (submoduleDep p _ _ 1 D ⊓ submoduleDep p _ _ (fun l => (w l : ℝ)) (E - (∑ s, a s * m s : ℕ) / p))

variable (p w g m o) in
def submoduleSubfield_43 (D E : ℝ) (V : 𝒲 → ℝ) : Submodule (PrimeFieldClosure p) (ExpSymSubmoduleValuationSubringData p 2 ι) :=
  submoduleSubfield_42 p w g m o (D / p) (E / p) fun v => V v / p

theorem submoduleSubfieldBound_6 (k : ℕ) : submoduleSubfield_42 p w g m o k E V ≤ submoduleSubfield_25 p w g m o k E V :=
  iSup_le fun a => iSup_le fun ha => iSup_le fun hvImpl =>
    le_iSup_of_le a (le_iSup_of_le (by exact_mod_cast ha) (le_iSup_of_le hvImpl le_rfl))

theorem xMemSubmoduleSubfield (hx : x ∈ submoduleSubfield_42 p w g m o D E V) (hD : D ≤ D') (hE : E ≤ E') (hV : ∀ v, V' v ≤ V v) :
    x ∈ submoduleSubfield_42 p w g m o D' E' V' := by
  refine (show submoduleSubfield_42 p w g m o D E V ≤ _ from iSup_le fun a => iSup_le fun ha => iSup_le fun hvImpl => ?_) hx
  refine le_iSup_of_le a (le_iSup_of_le (ha.trans (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg p))) (le_iSup_of_le
    (fun v => (mul_le_mul_of_nonneg_right (hV v) (Nat.cast_nonneg p)).trans (hvImpl v)) ?_))
  exact Submodule.mul_le.2 fun x hx y hy => Submodule.mul_mem_mul hx
    (inf_le_inf (qMemDep_5 hD) (qMemDep_5 (by linarith)) hy)

theorem submoduleSubfieldGtAdd (hx : x ∈ submoduleSubfield_42 p w g m o D E V) (hy : y ∈ submoduleSubfield_42 p w g m o D' E' V') :
    x * y ∈ submoduleSubfield_42 p w g m o (D + D') (E + E') fun v => V v + V' v := by
  refine (show submoduleSubfield_42 p w g m o D E V * submoduleSubfield_42 p w g m o D' E' V' ≤ _ from ?_) (Submodule.mul_mem_mul hx hy)
  simp only [submoduleSubfield_42, Submodule.iSup_mul, Submodule.mul_iSup]
  refine iSup_le fun a => iSup_le fun ha => iSup_le fun hvImpl => iSup_le fun a' => iSup_le fun ha' => iSup_le fun hv' => ?_
  refine le_iSup_of_le (a + a') (le_iSup_of_le ?_ (le_iSup_of_le ?_ ?_))
  · simp only [Pi.add_apply, Finset.sum_add_distrib, Nat.cast_add]
    linarith
  · intro v
    simp only [Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    linarith [hvImpl v, hv' v]
  · rw [mul_mul_mul_comm, Submodule.span_mul_span, Set.singleton_mul_singleton]
    rw [show (∏ s, (symbol p 2 (g s)).coeff 0 ^ a' s) * (∏ s, (symbol p 2 (g s)).coeff 0 ^ a s) =
      ∏ s, (symbol p 2 (g s)).coeff 0 ^ (a + a') s by
        simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, mul_comm]]
    refine Submodule.mul_le.2 fun x hx y hy => Submodule.mul_mem_mul hx ?_
    refine Submodule.mul_induction_on hy (fun q hq q' hq' => Submodule.mem_inf.2 ⟨mulMemDep hq.1 hq'.1, ?_⟩)
      (fun _ _ => Submodule.add_mem _)
    refine qMemDep_5 (le_of_eq ?_) (mulMemDep hq.2 hq'.2)
    push_cast [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring

theorem submoduleSubfieldGtZero (hD : 0 ≤ D) (h : x ∈ submoduleDep p _ (PrimeFieldClosure p) 1 D) (h' : x ∈ submoduleDep p _ (PrimeFieldClosure p) (fun l => (w l : ℝ)) E) :
    x ∈ submoduleSubfield_42 p w g m o D E fun _ => 0 := by
  refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by simpa using mul_nonneg (Nat.cast_nonneg p) hD)
    (Submodule.mem_iSup_of_mem (by simp) ?_))
  rw [← one_mul x]
  exact Submodule.mul_mem_mul (Submodule.subset_span (by simp)) ⟨h, by simpa using h'⟩

theorem submoduleSubfieldBound_9 (δ : ℕ) : submoduleSubfield_42 p w g m o D E V ^ δ ≤ submoduleSubfield_42 p w g m o (δ * D) (δ * E) fun v => δ * V v := by
  induction δ with
  | zero => simpa using Submodule.one_le.2 (submoduleSubfieldGtZero le_rfl (depMembership_8 _) (depMembership_8 _))
  | succ δ ih =>
    simp only [pow_succ, Nat.cast_succ, add_one_mul]
    exact Submodule.mul_le.2 fun _ h _ h' => submoduleSubfieldGtAdd (ih h) h'

theorem submoduleSubfieldGtMul (hx : x ∈ submoduleSubfield_42 p w g m o D E V) (δ : ℕ) :
    x ^ δ ∈ submoduleSubfield_42 p w g m o (δ * D) (δ * E) fun v => δ * V v :=
  submoduleSubfieldBound_9 δ (Submodule.pow_mem_pow _ hx δ)

theorem xMemSubmoduleSubfield_2 (hx : x ∈ submoduleSubfield_43 p w g m o D E V) (hD : D ≤ D') (hE : E ≤ E') (hV : ∀ v, V' v ≤ V v) :
    x ∈ submoduleSubfield_43 p w g m o D' E' V' :=
  xMemSubmoduleSubfield hx (div_le_div_of_nonneg_right hD (Nat.cast_nonneg p)) (div_le_div_of_nonneg_right hE (Nat.cast_nonneg p))
    fun v => div_le_div_of_nonneg_right (hV v) (Nat.cast_nonneg p)

theorem mulGt_2 (hx : x ∈ submoduleSubfield_43 p w g m o D E V) (hy : y ∈ submoduleSubfield_43 p w g m o D' E' V') :
    x * y ∈ submoduleSubfield_43 p w g m o (D + D') (E + E') fun v => V v + V' v := by
  simpa only [submoduleSubfield_43, add_div] using submoduleSubfieldGtAdd hx hy

theorem adjoinRootEqAlgebraMap (hx : x ∈ submoduleSubfield_43 p w g m o D E V) (δ : ℕ) :
    x ^ δ ∈ submoduleSubfield_43 p w g m o (δ * D) (δ * E) fun v => δ * V v := by
  simpa only [submoduleSubfield_43, mul_div_assoc] using submoduleSubfieldGtMul hx δ

theorem submoduleSubfieldBound_7 : submoduleSubfield_43 p w g m o D E V ^ p ≤ submoduleSubfield_42 p w g m o D E V := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simpa only [submoduleSubfield_43, mul_div_cancel₀ _ hp] using
    submoduleSubfieldBound_9 (p := p) (w := w) (g := g) (m := m) (o := o) (D := D / p) (E := E / p) (V := fun v => V v / p) p

theorem mvPolynomialNeIsHomogeneous (hx : x ∈ submoduleSubfield_43 p w g m o D E V) : x ^ p ∈ submoduleSubfield_42 p w g m o D E V :=
  submoduleSubfieldBound_7 (Submodule.pow_mem_pow _ hx p)

theorem symbolGt (s : σ) : (symbol p 2 (g s)).coeff 0 ∈ submoduleSubfield_43 p w g m o 1 (m s) fun v => o v s := by
  classical
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine Submodule.mem_iSup_of_mem (Pi.single s 1) (Submodule.mem_iSup_of_mem (by simp [hp])
    (Submodule.mem_iSup_of_mem (fun v => by simp [hp, Pi.single_apply]) ?_))
  rw [← mul_one ((symbol p 2 (g s)).coeff 0)]
  refine Submodule.mul_mem_mul (Submodule.subset_span ?_)
    ⟨qMemDep_5 (by positivity) (depMembership_8 _), qMemDep_5 (by simp [Pi.single_apply]) (depMembership_8 _)⟩
  simp [Pi.single_apply, pow_ite]

theorem symbolMemSubmoduleDep (ω : ι → ℝ) (l : ι) : (symbol p 2 (X l)).coeff 0 ∈ submoduleDep p _ (PrimeFieldClosure p) ω (ω l / p) ∧
    (symbol p 2 (X l)).coeff 1 ∈ submoduleDep p _ (PrimeFieldClosure p) ω (ω l) := by
  have hX : ∀ (v : elimInr fun _ : ι => 2) {c : ℝ}, natDegreeBound p v = c → (X v : ExpSymSubmoduleValuationSubringData p 2 ι) ∈ submoduleDep p _ (PrimeFieldClosure p) ω (ω v.1.1 * c) :=
    fun v c h => by simpa using mvPolynomialMembership_6 (p := p) (ω := ω) (γ := ω v.1.1 * c) v 1 (by rw [h, Nat.cast_one, one_mul])
  have h₀ := hX ⟨(l, 0), by norm_num⟩ (valueEqZero_133 _ rfl)
  have h₁ := hX ⟨(l, 1), by norm_num⟩ (idealLeOne_2 _ rfl)
  rw [mul_one_div] at h₀
  rw [mul_one] at h₁
  rw [symbolEqElimInr_2, symbolEqElimInr]
  exact ⟨h₀, h₁⟩

theorem symbolGtZero (l : ι) : ((symbol p 2 (X l)).coeff 0 ∈ submoduleSubfield_43 p w g m o 1 (w l) fun _ => 0) ∧
    (symbol p 2 (X l)).coeff 1 ∈ submoduleSubfield_42 p w g m o 1 (w l) fun _ => 0 :=
  ⟨xMemSubmoduleSubfield (submoduleSubfieldGtZero (D := 1 / p) (by positivity) (symbolMemSubmoduleDep 1 l).1 (symbolMemSubmoduleDep (fun l => (w l : ℝ)) l).1)
      le_rfl le_rfl fun _ => (zero_div _).le,
    submoduleSubfieldGtZero zero_le_one (symbolMemSubmoduleDep 1 l).2 (symbolMemSubmoduleDep (fun l => (w l : ℝ)) l).2⟩

theorem coeffGtMul (hs : PrimeDepCondition_10) (hp : p ≠ 2) {z : WittVector p (ExpSymSubmoduleValuationSubringData p 2 ι)}
    (h₀ : z.coeff 0 ∈ submoduleSubfield_43 p w g m o 1 E V) (h₁ : z.coeff 1 ∈ submoduleSubfield_42 p w g m o 1 E fun _ => 0) (k : ℕ) :
    (z ^ k).coeff 1 ∈ submoduleSubfield_42 p w g m o k (k * E) fun v => k * V v - V v := by
  cases k with
  | zero =>
    rw [pow_zero, WittVector.one_coeff_eq_of_pos _ _ _ one_pos]
    exact zero_mem _
  | succ k =>
    rw [powerSeriesIdentity_10 hs hp, mul_assoc, ← nsmul_eq_mul (k + 1) ((z.coeff 0 ^ p) ^ k * z.coeff 1)]
    refine nsmul_mem (xMemSubmoduleSubfield (submoduleSubfieldGtAdd (submoduleSubfieldGtMul (mvPolynomialNeIsHomogeneous h₀) k) h₁) ?_ ?_ fun v => ?_) _ <;> push_cast <;> linarith

end Arithmetic.Flat.SlopeTwoReduction.NumberFieldFinrankCondition_27
