module
public import P.NumberFieldHouses.WeightedWittVectors.ArithmeticConditionCondition
public import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep

@[expose] public section

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.BinaryForms

namespace ArithmeticConditionCondition_3

section general
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem qMemDep {x y : ℝ} {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K ω x) (h : x ≤ y) : Q ∈ submoduleDep p dep K ω y :=
  depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

theorem depMembership_2 : (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω 0 := by
  simpa using powMemDep (Submodule.zero_mem (submoduleDep p dep K ω 0)) 0

theorem depBound_8 (x y : ℝ) : submoduleDep p dep K ω x * submoduleDep p dep K ω y ≤ submoduleDep p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => mulMemDep ha hb

theorem xMemMul {M M' N N' : Submodule K (idealMvPowerSeries K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : idealMvPowerSeries K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem depBound {x y : ℝ} (h : x ≤ y) : submoduleDep p dep K ω x ≤ submoduleDep p dep K ω y := fun _ hQ => qMemDep hQ h

theorem mulMemDep_10 (M : Submodule K (idealMvPowerSeries K dep)) {x y : ℝ} {P Q : idealMvPowerSeries K dep}
    (hP : P ∈ M * submoduleDep p dep K ω x) (hQ : Q ∈ submoduleDep p dep K ω y) : P * Q ∈ M * submoduleDep p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * submoduleDep p dep K ω x * submoduleDep p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact xMemMul le_rfl (depBound_8 x y) h1

theorem mulMemDep_7 (M : Submodule K (idealMvPowerSeries K dep)) {x y : ℝ} {P Q : idealMvPowerSeries K dep}
    (hP : P ∈ submoduleDep p dep K ω x) (hQ : Q ∈ M * submoduleDep p dep K ω y) : P * Q ∈ M * submoduleDep p dep K ω (y + x) := by
  rw [mul_comm P Q]; exact mulMemDep_10 M hQ hP

theorem mulMemDep_8 (A B : Submodule K (idealMvPowerSeries K dep)) {x y : ℝ} {P Q : idealMvPowerSeries K dep}
    (hP : P ∈ A * submoduleDep p dep K ω x) (hQ : Q ∈ B * submoduleDep p dep K ω y) : P * Q ∈ (A * B) * submoduleDep p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * submoduleDep p dep K ω x * (B * submoduleDep p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact xMemMul le_rfl (depBound_8 x y) h1

theorem pMemDep (M : Submodule K (idealMvPowerSeries K dep)) {x y : ℝ} {P : idealMvPowerSeries K dep} (hP : P ∈ M * submoduleDep p dep K ω x)
    (h : x ≤ y) : P ∈ M * submoduleDep p dep K ω y :=
  xMemMul le_rfl (depBound h) hP

theorem prodMemDep {α : Type} (S : Finset α) (f : α → idealMvPowerSeries K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ submoduleDep p dep K ω (c i)) : ∏ i ∈ S, f i ∈ submoduleDep p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using depMembership_2
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mulMemDep (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem depMembership_23 {α : Type} [DecidableEq α] (M : Submodule K (idealMvPowerSeries K dep)) (A : α → Submodule K (idealMvPowerSeries K dep))
    (y : α → idealMvPowerSeries K dep) {a b c e β : ℝ} (hAddBound_15 : e + a ≤ β) (hBBound_7 : b ≤ β) (hCBound_5 : c ≤ β)
    (hA : ∀ i, A i ≤ submoduleDep p dep K ω e)
    (hy : ∀ i, y i ∈ A i * submoduleDep p dep K ω a ⊔ M * submoduleDep p dep K ω b) (hc : ∀ i, y i ∈ submoduleDep p dep K ω c)
    (S : Finset α) :
    (∏ i ∈ S, A i ≤ submoduleDep p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * submoduleDep p dep K ω (S.card * a) ⊔ M * submoduleDep p dep K ω (S.card * β) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨?_, Submodule.mem_sup_left ?_⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact depMembership_2
    · have h1 : (1 : idealMvPowerSeries K dep) ∈ (1 : Submodule K (idealMvPowerSeries K dep)) := Submodule.one_le.mp le_rfl
      simpa using Submodule.mul_mem_mul h1 (depMembership_2 (p := p) (ω := ω))
  | insert j S hj ih =>
    obtain ⟨hIhy, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨Submodule.mul_le.2 fun x hx z hz => qMemDep (mulMemDep (hA j hx) (hIhy hz)) (by push_cast; linarith),
      ?_⟩
    obtain ⟨x1, hx1, x2Impl, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨y1Impl, hy1, y2, hy2, hyyImpl⟩ := Submodule.mem_sup.1 (hy j)
    have hDepIdentity_7 : x1 ∈ submoduleDep p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v hvImpl => mulMemDep (hIhy hu) hvImpl) hx1
    have e1 : y j * (x1 + x2Impl) = y1Impl * x1 + y2 * x1 + y j * x2Impl := by rw [← hyyImpl]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)) (Submodule.mem_sup_right ?_)
    · exact pMemDep _ (mulMemDep_8 _ _ hy1 hx1) (by push_cast; linarith)
    · exact pMemDep _ (mulMemDep_10 M hy2 hDepIdentity_7)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left hAddBound_15 hn])
    · exact pMemDep _ (mulMemDep_7 M (hc j) hx2) (by push_cast; nlinarith)

theorem aevalEqPow_4 (U : Fin 2 → idealMvPowerSeries K dep) (s : Fin 2 →₀ ℕ) (c : K) :
    aeval U (monomial s c) = c • (U 0 ^ s 0 * U 1 ^ s 1) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two, Algebra.smul_def]

theorem addBound_46 {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.totalDegree ≤ δ) {s : Fin 2 →₀ ℕ}
    (hs : s ∈ h.support) : s 0 + s 1 ≤ δ := by
  have := le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at this
  omega

theorem aevalMemDep {e : ℝ} (he : 0 ≤ e) (U : Fin 2 → idealMvPowerSeries K dep) (hU : ∀ i, U i ∈ submoduleDep p dep K ω e)
    (h : MvPolynomial (Fin 2) K) (δ : ℕ) (hh : h.totalDegree ≤ δ) :
    aeval U h ∈ submoduleDep p dep K ω (δ * e) := by
  rw [h.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aevalEqPow_4]
  refine Submodule.smul_mem _ _ (qMemDep (mulMemDep (powMemDep (hU 0) _) (powMemDep (hU 1) _)) ?_)
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast addBound_46 hh hs
  nlinarith [mul_le_mul_of_nonneg_right h2 he]

end general

theorem polynomialIdentity_10 {K σ τ B : Type} [Field K] [CommRing B] [Algebra K B] (φ : MvPolynomial σ K →ₐ[K] B)
    (x : τ → MvPolynomial σ K) (h : MvPolynomial τ K) : φ (aeval x h) = aeval (fun i => φ (x i)) h := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]

theorem toLinearMapMembership_2 {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) {M N : Submodule K A} {x : A} (hx : x ∈ M * N) :
    f x ∈ M.map f.toLinearMap * N.map f.toLinearMap := by
  rw [← Submodule.map_mul]; exact Submodule.mem_map_of_mem hx

section existsMatrixDiagonal
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem depMembership_4 {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (y : ι) :
    grpOver p (fun _ : ι => m + 1) K (X y) ∈ submoduleDep p (fun _ : ι => m + 1) K 1 1 := by
  simpa using SigDepTheory.qMemSubmoduleDep (grpOverMemSubmoduleDep (p := p) (dep := fun _ : ι => m + 1) (K := K)
    (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X K y))

variable (p K) in
def submoduleSpanInProof_7 (r m k G : ℕ) (c γ : ℝ) (τ : IhCases r → ℝ) (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) :
    Set (idealMvPowerSeries K (arithmeticInProof_2 r m)) :=
  {Q | Q ∈ (Submodule.span K {grpOver_2 p K r m IhCases.lead ^ G} ⊔ submoduleInProof_76 p K r m k ρ) *
      submoduleDep p (arithmeticInProof_2 r m) K 1 c ∧ Q ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 c ∧ Q ∈ submoduleDep p (arithmeticInProof_2 r m) K τ γ}

theorem yMemSubmodule_15 {r m k G g : ℕ} {c γ κ : ℝ} {τ : IhCases r → ℝ}
    {ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)} {y β : idealMvPowerSeries K (arithmeticInProof_2 r m)}
    (hβ : β ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 1) {n : ℕ} (Pt A : Fin n → idealMvPowerSeries K (arithmeticInProof_2 r m))
    (h1 : y - ∑ j, β ^ g * Pt j * A j ∈ submoduleInProof_76 p K r m k ρ * submoduleDep p (arithmeticInProof_2 r m) K 1 c)
    (h2 : ∀ j, A j ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 κ ∧ Pt j ∈ submoduleSpanInProof_7 p K r m k G c γ τ ρ) :
    y ∈ Submodule.span K (submoduleSpanInProof_7 p K r m k G c γ τ ρ) * submoduleDep p (arithmeticInProof_2 r m) K 1 (g + κ) ⊔
      submoduleInProof_76 p K r m k ρ * submoduleDep p (arithmeticInProof_2 r m) K 1 c := by
  rw [← sub_add_cancel y (∑ j, β ^ g * Pt j * A j)]
  refine add_mem (Submodule.mem_sup_right h1) (Submodule.mem_sup_left (Submodule.sum_mem _ fun j _ => ?_))
  rw [show β ^ g * Pt j * A j = Pt j * (β ^ g * A j) by ring]
  exact Submodule.mul_mem_mul (Submodule.subset_span (h2 j).2)
    (qMemDep (mulMemDep (powMemDep hβ g) (h2 j).1) (by simp))

theorem aevalMemMul_2 {r m δ : ℕ} (f : MvPolynomial (Fin 2) K) (hf : f.totalDegree ≤ δ) :
    grpOver p (arithmeticInProof_2 r m) K (aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] f) ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 ((δ : ℝ) * 1) := by
  rw [polynomialIdentity_10]
  refine aevalMemDep zero_le_one _ (fun j => ?_) f δ hf
  fin_cases j
  · exact depMembership_4 m IhCases.polynomialMvPolynomial_4
  · exact depMembership_4 m IhCases.valuationEqSubring

theorem aevalIdentity_458 (depInProof_139 : PrimeSubmoduleCondition_2) (d r m A : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    boxInProof_3 p K d r m i (grpOver_2 p K r m IhCases.polynomialMvPolynomial_4 ^ A *
        grpOver p (arithmeticInProof_2 r m) K (aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] (h i))) =
      grpOver p (arithmeticInProof_34 d r m) K (mvPolynomialInProof_361 K d r A h i) := by
  have e1 : grpOver_2 p K r m IhCases.polynomialMvPolynomial_4 ^ A * grpOver p (arithmeticInProof_2 r m) K (aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] (h i)) =
      grpOver p (arithmeticInProof_2 r m) K (X IhCases.polynomialMvPolynomial_4 ^ A * aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] (h i)) := by
    rw [map_mul, map_pow]; rfl
  rw [e1, (depInProof_139 p K d r m 0 (fun _ _ => 0) i).2.1, mvPolynomialInProof_361, mvPolynomialInProof_63, map_mul, map_pow, rename_X,
    polynomialIdentity_10]
  congr 3
  congr 1
  funext j
  fin_cases j <;> simp

end existsMatrixDiagonal

section existsMatrixBlockDiagonal
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem toLinearMapBound_3 (depInProof_139 : PrimeSubmoduleCondition_2) (d r m : ℕ) (i : Fin d) (x : ℝ) :
    (submoduleDep p (arithmeticInProof_2 r m) K 1 x).map (boxInProof_3 p K d r m i).toLinearMap ≤ submoduleDep p (arithmeticInProof_34 d r m) K 1 x :=
  Submodule.map_le_iff_le_comap.2 fun Q hQ => (depInProof_139 p K d r m 0 (fun _ _ => 0) i).2.2 1 x Q hQ

theorem submoduleMembership_176 (depInProof_139 : PrimeSubmoduleCondition_2) (d r m k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (IhCases r) (WittVector p K))
    (i : Fin d) (S : Set (idealMvPowerSeries K (arithmeticInProof_2 r m))) (a b : ℝ) {x : idealMvPowerSeries K (arithmeticInProof_2 r m)}
    (hx : x ∈ Submodule.span K S * submoduleDep p (arithmeticInProof_2 r m) K 1 a ⊔ submoduleInProof_76 p K r m k (ρ i) * submoduleDep p (arithmeticInProof_2 r m) K 1 b) :
    boxInProof_3 p K d r m i x ∈ Submodule.span K ((boxInProof_3 p K d r m i).toLinearMap '' S) * submoduleDep p (arithmeticInProof_34 d r m) K 1 a ⊔
      submoduleInProof_128 p K d r m k ρ * submoduleDep p (arithmeticInProof_34 d r m) K 1 b := by
  obtain ⟨u, hu, v, hvImpl, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add]
  refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · have := toLinearMapMembership_2 (boxInProof_3 p K d r m i) hu
    rw [Submodule.map_span] at this
    exact xMemMul le_rfl (toLinearMapBound_3 depInProof_139 d r m i a) this
  · exact xMemMul (depInProof_139 p K d r m k ρ i).1 (toLinearMapBound_3 depInProof_139 d r m i b) (toLinearMapMembership_2 _ hvImpl)

theorem submoduleMembership_135 (depInProof_139 : PrimeSubmoduleCondition_2) (d r m k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (IhCases r) (WittVector p K))
    (i : Fin d) (G : ℕ) (x : ℝ) {Q : idealMvPowerSeries K (arithmeticInProof_2 r m)}
    (hQ : Q ∈ (Submodule.span K {grpOver_2 p K r m IhCases.lead ^ G} ⊔ submoduleInProof_76 p K r m k (ρ i)) *
      submoduleDep p (arithmeticInProof_2 r m) K 1 x) :
    boxInProof_3 p K d r m i Q ∈ (Submodule.span K {grpOver p (arithmeticInProof_34 d r m) K (X (IhCases.lead, i)) ^ G} ⊔
      submoduleInProof_128 p K d r m k ρ) * submoduleDep p (arithmeticInProof_34 d r m) K 1 x := by
  refine xMemMul ?_ (toLinearMapBound_3 depInProof_139 d r m i x) (toLinearMapMembership_2 (boxInProof_3 p K d r m i) hQ)
  rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  refine sup_le_sup (le_of_eq ?_) (depInProof_139 p K d r m k ρ i).1
  rw [AlgHom.toLinearMap_apply, map_pow, grpOver_2, (depInProof_139 p K d r m k ρ i).2.1, rename_X]

omit [Fact p.Prime] in
theorem xMemArithmetic {ι κ φ : Type} {n k : ℕ} {rr : Pt p κ (idealMvPowerSeries K fun _ : ι => n)}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → idealMvPowerSeries K fun _ : ι => n} {j : ℕ} {x : idealMvPowerSeries K fun _ : ι => n}
    (h1 : x ∈ submoduleDep p (fun _ : ι => n) K 1 k) (h2 : x ∈ submoduleDep p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ submoduleInProof_15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U j) *
      submoduleDep p (fun _ : ι => n) K 1 k) :
    x ∈ Arithmetic.null p K n k rr τ γ U (j + 1) := by
  rw [Arithmetic.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem prodMembership_23 {d r m k : ℕ} (ρ : Fin d → Fin 5 → MvPolynomial (IhCases r) (WittVector p K))
    (τ : IhCases r → ℝ) (γ : ℕ → ℝ) (E : ℕ → ℕ) {c γ₀ : ℝ} (hk : d * (E 0 + c) ≤ (k : ℝ))
    (hγ : d * γ₀ ≤ γ 0) (g : Fin d → idealMvPowerSeries K (arithmeticInProof_34 d r m))
    (hg : ∀ i, g i ∈ submoduleDep p (arithmeticInProof_34 d r m) K 1 c ∧ g i ∈ submoduleDep p (arithmeticInProof_34 d r m) K (fun x => τ x.1) γ₀ ∧
      g i ∈ (Submodule.span K {grpOver p (arithmeticInProof_34 d r m) K (X (IhCases.lead, i)) ^ E 0} ⊔ submoduleInProof_128 p K d r m k ρ) *
        submoduleDep p (arithmeticInProof_34 d r m) K 1 c) :
    ∏ i, g i ∈ submoduleInProof_225 p K d r m k ρ τ γ E 1 := by
  classical
  have hG : (0 : ℝ) ≤ E 0 := Nat.cast_nonneg _
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hA : ∀ i : Fin d, Submodule.span K {grpOver p (arithmeticInProof_34 d r m) K (X (IhCases.lead, i)) ^ E 0} ≤
      submoduleDep p (arithmeticInProof_34 d r m) K 1 (E 0 : ℝ) := fun i =>
    (Submodule.span_singleton_le_iff_mem _ _).2 (qMemDep (powMemDep (depMembership_4 m (IhCases.lead, i)) _) (by simp))
  have hy : ∀ i, g i ∈ Submodule.span K {grpOver p (arithmeticInProof_34 d r m) K (X (IhCases.lead, i)) ^ E 0} *
        submoduleDep p (arithmeticInProof_34 d r m) K 1 c ⊔ submoduleInProof_128 p K d r m k ρ * submoduleDep p (arithmeticInProof_34 d r m) K 1 c := fun i => by
    rw [← Submodule.sup_mul]; exact (hg i).2.2
  have hP := (depMembership_23 (submoduleInProof_128 p K d r m k ρ) _ g (β := (E 0 : ℝ) + c)
    le_rfl (by linarith) (by linarith) hA hy (fun i => (hg i).1) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have hU : ∏ i : Fin d, grpOver p (arithmeticInProof_34 d r m) K (X (IhCases.lead, i)) ^ E 0 =
      (∏ i, grpOver p (arithmeticInProof_34 d r m) K (X (surjectiveIffValuation r 0, i))) ^ E 0 := by
    rw [Finset.prod_pow]; rfl
  refine xMemArithmetic (j := 0) ?_ ?_ fun f => ?_
  · refine qMemDep (prodMemDep _ g _ fun i _ => (hg i).1) ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [mul_nonneg hd0Impl hG]
  · refine qMemDep (prodMemDep _ g _ fun i _ => (hg i).2.1) ?_
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hγ
  · obtain ⟨u, hu, v, hvImpl, huv⟩ := Submodule.mem_sup.1 hP
    rw [← huv]
    refine add_mem (xMemMul ?_ (depBound (by nlinarith [mul_nonneg hd0Impl hG])) hu)
      (xMemMul (le_sup_right.trans le_sup_left) (depBound (by linarith)) hvImpl)
    rw [Submodule.prod_span_singleton, hU]
    exact le_sup_left.trans le_sup_left

end existsMatrixBlockDiagonal

theorem finrankBound_10 {q s l m κ d r : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) (hr : 2 ≤ r) :
    d * cardInProof 1 q r s l m κ ≤ cardInProof d q r s l m κ ∧
    2 * cardInProof_10 q r s l m κ + submoduleInProof_99 r s l m + κ + submoduleMaxBeta q s l m ≤ cardInProof 1 q r s l m κ / 2 ∧
    submoduleInProof_77 s l m + 2 * cardInProof_10 q r s l m κ ≤ cardInProof 1 q r s l m κ := by
  have hB : submoduleMaxBeta_3 1 q s l m κ (1 + 1) ≤ submoduleMaxBeta_3 d q s l m κ (d + 1) := by
    simp only [submoduleMaxBeta_3]
    refine Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (by norm_num) (by omega : 1 + 1 ≤ d + 1)).trans
      (Nat.pow_le_pow_left (by omega) _))
  have hκ : κ ≤ submoduleMaxBeta_3 1 q s l m κ (1 + 1) := by
    simp only [submoduleMaxBeta_3, submoduleMaxBeta_5]
    rw [show (8 * 1) ^ (1 + 1) = 64 by norm_num]; omega
  have hlead : submoduleInProof_77 s l m ≤ submoduleMaxBeta q s l m := by
    unfold submoduleMaxBeta submoduleMaxBeta_2; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hbeta : submoduleInProof_99 r s l m ≤ r * submoduleMaxBeta_4 s l m := by
    have h1 : submoduleInProof_99 r s l m ≤ r * (submoduleInProof_26 m * l) := by
      unfold submoduleInProof_99
      calc submoduleInProof_26 m * ((r - 1) * l - (s + 1) * r) ≤ submoduleInProof_26 m * (r * l) :=
            Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right l (Nat.sub_le r 1)))
        _ = r * (submoduleInProof_26 m * l) := by ring
    have h2 : submoduleInProof_26 m * l ≤ submoduleMaxBeta_4 s l m := by
      unfold submoduleMaxBeta_4 totalDegreeNatDegree
      have e : 2 * submoduleInProof_26 m * (l + s) = submoduleInProof_26 m * l + (submoduleInProof_26 m * l + 2 * submoduleInProof_26 m * s) := by ring
      calc submoduleInProof_26 m * l ≤ 2 * submoduleInProof_26 m * (l + s) := by rw [e]; exact Nat.le_add_right _ _
        _ ≤ (m + 1) * (2 * submoduleInProof_26 m * (l + s)) := Nat.le_mul_of_pos_left _ (by omega)
    exact h1.trans (Nat.mul_le_mul_left _ h2)
  set X₁ := submoduleMaxBeta_2 q m + submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m + submoduleMaxBeta_3 1 q s l m κ (1 + 1) with hX₁
  have hr4 : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
  have hBNotMemRoots : submoduleInProof_99 r s l m ≤ r ^ 4 * X₁ := hbeta.trans (Nat.mul_le_mul hr4 (by omega))
  have polynomialInProof_119 : X₁ ≤ r ^ 4 * X₁ := Nat.le_mul_of_pos_left _ (by positivity)
  have realInProof_31 : r ^ 4 * X₁ ≤ q * (r ^ 4 * X₁) := Nat.le_mul_of_pos_left _ (by omega)
  have hS1 : cardInProof 1 q r s l m κ = 100 * (q * (r ^ 4 * X₁)) := by
    simp only [cardInProof, hX₁]; ring
  have hSd : cardInProof d q r s l m κ = 100 * d * q * r ^ 4 *
      (submoduleMaxBeta_2 q m + submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m + submoduleMaxBeta_3 d q s l m κ (d + 1)) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hS1, hSd]
    have : X₁ ≤ submoduleMaxBeta_2 q m + submoduleMaxBeta_4 s l m + submoduleMaxBeta q s l m + submoduleMaxBeta_3 d q s l m κ (d + 1) := by omega
    calc d * (100 * (q * (r ^ 4 * X₁))) = 100 * d * q * r ^ 4 * X₁ := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  · unfold cardInProof_10; rw [hS1]; omega
  · unfold cardInProof_10; rw [hS1]; omega

end ArithmeticConditionCondition_3

open ArithmeticConditionCondition_3 in
theorem finrankBoundLeMulOfPosLeft : ArithmeticConditionCondition_3 := by
  intro _ _ _ _ _ _ _ _ hOne hIso mulPos_21 mulPos_20 inverseInProof_4 depInProof_139 q s l m κ d r k hd hq hr hl hk p _ _ L h δ hh τ hτ
  classical
  obtain ⟨hS, hS2, frameInProof_2⟩ := finrankBound_10 (s := s) (l := l) (m := m) (κ := κ) hd hq hr
  have hk1Impl : cardInProof 1 q r s l m κ ≤ k := (Nat.le_mul_of_pos_left _ hd).trans (hS.trans hk)
  set ρ := L.evalEqZero_4 r (submoduleMaxBeta_2 q m)
  set c : ℝ := 2 * (cardInProof_10 q r s l m κ : ℝ) with hc
  set γ₀ : ℝ := (submoduleMaxBeta q s l m + totalDegreeNatDegree s l m) * maxBeta q r τ - submoduleInProof_99 r s l m * τ IhCases.beta
  let y : Fin d → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticInProof_2 r m) := fun i => grpOver_2 p _ r m IhCases.polynomialMvPolynomial_4 ^ submoduleMaxBeta q s l m *
    grpOver p (arithmeticInProof_2 r m) _ (aeval ![X IhCases.polynomialMvPolynomial_4, X IhCases.valuationEqSubring] (h i))
  let S : Fin d → Set (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (arithmeticInProof_2 r m)) := fun i =>
    submoduleSpanInProof_7 p (ResidueGeometry.PrimeFieldClosure p) r m k (submoduleInProof_77 s l m) c γ₀ τ (ρ i)
  have honeImpl : ∀ i, y i ∈ Submodule.span _ (S i) * submoduleDep p (arithmeticInProof_2 r m) _ 1 (submoduleInProof_99 r s l m + (κ : ℝ)) ⊔
      submoduleInProof_76 p _ r m k (ρ i) * submoduleDep p (arithmeticInProof_2 r m) _ 1 c := by
    intro i
    obtain ⟨n, Pt, A, h1, h2⟩ := hOne hIso mulPos_21 mulPos_20 inverseInProof_4 q s l m κ r k hq hr hl hk1Impl p (ResidueGeometry.PrimeFieldClosure p) (L.lead i)
      (L.root i) (L.wittVector_61 i 0) (L.wittVector_61 i 1) (L.wittVector_61 i 2) (L.isUnitLead_2 i) (L.hInjectiveGtRoot i)
      (L.valuationEqOne_40 i 0) (L.valuationEqOne_40 i 1) (L.valuationEqOne_40 i 2) (h i) (δ i) (hh i).1 (hh i).2.1 (hh i).2.2
    exact yMemSubmodule_15 (depMembership_4 m IhCases.beta) Pt A h1
      fun j => ⟨(h2 j).1, (h2 j).2.2.2, (h2 j).2.1, (h2 j).2.2.1 τ hτ⟩
  have hdegImpl : ∀ i, y i ∈ submoduleDep p (arithmeticInProof_2 r m) (ResidueGeometry.PrimeFieldClosure p) 1 (submoduleMaxBeta q s l m + (κ : ℝ)) := by
    intro i
    refine qMemDep (mulMemDep (powMemDep (depMembership_4 m IhCases.polynomialMvPolynomial_4) _)
      (aevalMemMul_2 (h i) (hh i).1.totalDegree_le)) ?_
    · have : ((δ i : ℕ) : ℝ) ≤ κ := by exact_mod_cast (hh i).2.1
      linarith
  have hElimIdentity_3 : ∀ i, boxInProof_3 p _ d r m i (y i) ∈
      Submodule.span _ ((boxInProof_3 p _ d r m i).toLinearMap '' S i) *
        submoduleDep p (arithmeticInProof_34 d r m) _ 1 (submoduleInProof_99 r s l m + (κ : ℝ)) ⊔
      submoduleInProof_128 p _ d r m k ρ * submoduleDep p (arithmeticInProof_34 d r m) _ 1 c := fun i =>
    submoduleMembership_176 depInProof_139 d r m k ρ i (S i) _ _ (honeImpl i)
  have hF : grpOver p (arithmeticInProof_34 d r m) _ (mvPolynomialInProof_43 (ResidueGeometry.PrimeFieldClosure p) d r (submoduleMaxBeta q s l m) (submoduleMaxBeta_3 d q s l m κ) h δ 0) =
      ∏ i, boxInProof_3 p _ d r m i (y i) := by
    rw [Finset.prod_congr rfl fun i _ => aevalIdentity_458 depInProof_139 d r m (submoduleMaxBeta q s l m) h i, ← map_prod]
    congr 1
    simp [mvPolynomialInProof_43]
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hg0 : (0 : ℝ) ≤ submoduleInProof_99 r s l m := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ submoduleMaxBeta q s l m := Nat.cast_nonneg _
  have hValueNonneg_22 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have coeffInProof_62 : ∀ i, Submodule.span (ResidueGeometry.PrimeFieldClosure p) ((boxInProof_3 p _ d r m i).toLinearMap '' S i) ≤
      submoduleDep p (arithmeticInProof_34 d r m) _ 1 c := fun i =>
    Submodule.span_le.2 (by rintro _ ⟨Q, hQ, rfl⟩; exact (depInProof_139 p _ d r m k ρ i).2.2 1 c Q hQ.2.1)
  have hP := (depMembership_23 (submoduleInProof_128 p _ d r m k ρ)
    (fun i => Submodule.span (ResidueGeometry.PrimeFieldClosure p) ((boxInProof_3 p _ d r m i).toLinearMap '' S i))
    (fun i => boxInProof_3 p _ d r m i (y i)) (β := c + submoduleInProof_99 r s l m + κ + submoduleMaxBeta q s l m)
    (by linarith) (by linarith) (by linarith) coeffInProof_62 hElimIdentity_3
    (fun i => (depInProof_139 p _ d r m k ρ i).2.2 1 _ _ (hdegImpl i)) Finset.univ).2
  simp only [Finset.card_univ, Fintype.card_fin] at hP
  have univInvFun : ∏ i, Submodule.span (ResidueGeometry.PrimeFieldClosure p) ((boxInProof_3 p _ d r m i).toLinearMap '' S i) ≤
      submoduleInProof_225 p (ResidueGeometry.PrimeFieldClosure p) d r m k ρ τ (inlInProof_4 d q r s l m κ τ) (submoduleMaxBeta_3 d q s l m κ) 1 := by
    rw [Submodule.prod_span]
    refine Submodule.span_le.2 fun z hz => ?_
    rw [Set.mem_finsetProd] at hz
    obtain ⟨g, hg, rfl⟩ := hz
    have hN : d * (submoduleInProof_77 s l m + 2 * cardInProof_10 q r s l m κ) ≤ k := (Nat.mul_le_mul_left d frameInProof_2).trans (hS.trans hk)
    refine prodMembership_23 ρ τ _ _ (c := c) (γ₀ := γ₀) ?_ le_rfl g fun i => ?_
    · show (d : ℝ) * ((submoduleInProof_77 s l m : ℕ) + c) ≤ k
      rw [hc]; exact_mod_cast hN
    · obtain ⟨Q, hQ, hEuclideanDomainIdentity_2⟩ := hg (Finset.mem_univ i)
      rw [← hEuclideanDomainIdentity_2]
      exact ⟨(depInProof_139 p _ d r m k ρ i).2.2 1 c Q hQ.2.1, (depInProof_139 p _ d r m k ρ i).2.2 τ γ₀ Q hQ.2.2,
        submoduleMembership_135 depInProof_139 d r m k ρ i _ _ hQ.1⟩
  have hN : d * (2 * cardInProof_10 q r s l m κ + submoduleInProof_99 r s l m + κ + submoduleMaxBeta q s l m) ≤ cardInProof d q r s l m κ / 2 :=
    (Nat.mul_le_mul_left d hS2).trans ((Nat.mul_div_le_mul_div_assoc d _ 2).trans (Nat.div_le_div_right hS))
  have hR : (d : ℝ) * (c + submoduleInProof_99 r s l m + κ + submoduleMaxBeta q s l m) ≤ ((cardInProof d q r s l m κ / 2 : ℕ) : ℝ) := by
    rw [hc]; exact_mod_cast hN
  obtain ⟨u, hu, v, hvImpl, huv⟩ := Submodule.mem_sup.1 hP
  rw [hF, ← huv]
  refine add_mem (xMemMul (univInvFun.trans le_sup_left) (depBound ?_) hu)
    (xMemMul le_sup_right (depBound hR) hvImpl)
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hd0Impl) hR

end Arithmetic.BinaryForms.WittVectorWeights
