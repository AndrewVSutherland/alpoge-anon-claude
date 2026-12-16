import P.EffectiveFunctionFields.BirationalPresentations.Shift
import P.NumberFieldHouses.HomogeneousProjections.WittStructureIntWittAdd

noncomputable section
namespace Arithmetic.CurveReduction.EffectiveFormImpl
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)

section Clear
variable {R : Type} [CommRing R]

private def clear (n : ℕ) (d : R) : Polynomial R →ₗ[R] R where
  toFun f := Polynomial.eval d (Polynomial.reflect n f)
  map_add' f g := by rw [Polynomial.reflect_add, Polynomial.eval_add]
  map_smul' a f := by
    rw [Polynomial.smul_eq_C_mul, Polynomial.reflect_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
    rfl

private theorem clearIdentity (n : ℕ) (d a : R) (f : Polynomial R) :
    clear n d (Polynomial.C a * f) = a * clear n d f := by
  rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

private theorem clearEqZero [IsDomain R] {n : ℕ} {d : R} (hd : d ≠ 0) (h : Polynomial R)
    (hn : (h * (Polynomial.X * Polynomial.C d - 1)).natDegree ≤ n) :
    clear n d (h * (Polynomial.X * Polynomial.C d - 1)) = 0 := by
  rcases eq_or_ne h 0 with rfl | h0
  · simp
  have e : (Polynomial.X * Polynomial.C d - 1 : Polynomial R) =
      Polynomial.C d * Polynomial.X ^ 1 + Polynomial.C (-1) * Polynomial.X ^ 0 := by
    simp only [map_neg, map_one]
    ring
  have h1 : (Polynomial.X * Polynomial.C d - 1 : Polynomial R).natDegree = 1 := by
    rw [e, pow_one, pow_zero, mul_one]
    exact Polynomial.natDegree_linear hd
  have hNeInProof : (Polynomial.X * Polynomial.C d - 1 : Polynomial R) ≠ 0 := fun h2 => by
    rw [h2, Polynomial.natDegree_zero] at h1
    exact zero_ne_one h1
  rw [Polynomial.natDegree_mul h0 hNeInProof, h1] at hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  change Polynomial.eval d (Polynomial.reflect (m + 1) _) = 0
  rw [Polynomial.reflect_mul _ _ (by omega : h.natDegree ≤ m) h1.le, Polynomial.eval_mul, e, Polynomial.reflect_add,
    Polynomial.reflect_C_mul_X_pow, Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le le_rfl,
    Polynomial.revAt_le zero_le_one]
  simp

private theorem evalIdentity_174 (p : ℕ) [Fact p.Prime] (g a : R) :
    eval₂Hom (Int.castRingHom R) ![g, g * a] (D.mvPolynomialInProof_182 p) =
      g ^ p * eval₂Hom (Int.castRingHom R) ![1, a] (D.mvPolynomialInProof_182 p) := by
  have key : ∀ u v : MvPolynomial (Fin 2) ℤ,
      (p : MvPolynomial (Fin 2) ℤ) * eval₂Hom (Int.castRingHom _) ![u, v] (D.mvPolynomialInProof_182 p) =
        u ^ p + v ^ p - (u + v) ^ p := fun u v => by
    simpa using congrArg (eval₂Hom (Int.castRingHom (MvPolynomial (Fin 2) ℤ)) ![u, v]) (D.mvPolynomialIdentity_97 p)
  have h : eval₂Hom (Int.castRingHom (MvPolynomial (Fin 2) ℤ)) ![X 0, X 0 * X 1] (D.mvPolynomialInProof_182 p) =
      X 0 ^ p * eval₂Hom (Int.castRingHom _) ![1, X 1] (D.mvPolynomialInProof_182 p) := by
    refine mul_left_cancel₀ (D.mvPolynomialNeZero_7 p _) ?_
    rw [key, mul_left_comm, key, ← mul_one_add, mul_pow, mul_pow]
    ring
  have h' := congrArg (eval₂Hom (Int.castRingHom R) ![g, a]) h
  rw [map_mul, D.evalIdentity_89, D.evalIdentity_89] at h'
  simpa using h'
end Clear

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {α : Type} {dep : α → ℕ} {ω : α → ℝ} {γ γ' : ℝ}

private theorem depBound_11 (h : γ ≤ γ') : submoduleDep p dep K ω γ ≤ submoduleDep p dep K ω γ' :=
  fun _ hQ => depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

private theorem depBound_7 : submoduleDep p dep K ω γ * submoduleDep p dep K ω γ' ≤ submoduleDep p dep K ω (γ + γ') :=
  Submodule.mul_le.2 fun _ h _ h' => mulMemDep h h'

private theorem depMembership_2 : (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω 0 := by
  simpa using powMemDep (Q := 0) (Submodule.zero_mem (submoduleDep p dep K ω 0)) 0

omit [Fact p.Prime] in
private theorem finsuppEqDep (ω : α → ℝ) (v : elimInr dep) : asIdealEqP p ω (Finsupp.single v 1) = ω v.1.1 * natDegreeBound p v := by
  simp [asIdealEqP, Finsupp.weight_single]

private theorem depMemSubmoduleDep_22 (v : elimInr dep) : (X v : idealMvPowerSeries K dep) ∈ submoduleDep_2 p dep K 1 (natDegreeBound p v) :=
  depIffSupport_2.2 fun a ha => by
    unfold X at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), finsuppEqDep, Pi.one_apply, one_mul]
end Degrees

namespace NormedAddCommGroupInnerProduct_4
variable {ι κ : Type} [Fintype ι] [Fintype κ] {c p : ℕ} [Fact p.Prime] (S : NormedAddCommGroupInnerProduct_4 ι κ c p) (K : Type) [Field K]

private def submoduleInProof_645 : Submodule K (MatrixCoeffCarrier K 2 ι) :=
  Submodule.span K (Set.range fun i => (wittVector_20 p K (S.ρ i)).coeff 0)

private def DepTauCardDepData (F : Polynomial (Polynomial (MatrixCoeffCarrier K 2 ι))) (m : ProjectiveVarietiesCondition fun _ : ι ⊕ Option κ => 2) : Prop :=
  F = 0 ∨ ∃ (e i : ℕ) (q : MatrixCoeffCarrier K 2 ι) (w : ℝ),
    F = Polynomial.C (Polynomial.C q * Polynomial.X ^ i) * Polynomial.X ^ e ∧
    q ∈ S.submoduleInProof_645 K ^ e * submoduleDep p _ K 1 w ∧
    asIdealEqP p (Sum.elim (1 : ι → ℝ) fun o : Option κ => o.elim 0 fun _ => -(2 * 0 + c * 1)) m = w - c * e / p ∧
    asIdealEqP p (Sum.elim (0 : ι → ℝ) fun o : Option κ => o.elim 1 fun _ => -(2 * 1 + c * 0)) m = (i - 2 * e) / p

private theorem inrPowZero : S.DepTauCardDepData K 1 0 :=
  Or.inr ⟨0, 0, 1, 0, by simp, by rw [pow_zero, one_mul]; exact depMembership_2, by simp [asIdealEqP], by simp [asIdealEqP]⟩

private theorem DepTauCardDepData.mul {F F' m m'} (h : S.DepTauCardDepData K F m) (h' : S.DepTauCardDepData K F' m') : S.DepTauCardDepData K (F * F') (m + m') := by
  rcases h with rfl | ⟨e, i, q, w, rfl, hq, h1, h2⟩
  · exact Or.inl (zero_mul _)
  rcases h' with rfl | ⟨e', i', q', w', rfl, hq', h1Impl, h2'⟩
  · exact Or.inl (mul_zero _)
  refine Or.inr ⟨e + e', i + i', q * q', w + w', ?_, ?_, ?_, ?_⟩
  · simp only [pow_add, map_mul]
    ring
  · have := Submodule.mul_mem_mul hq hq'
    rw [mul_mul_mul_comm, ← pow_add] at this
    exact mul_le_mul' le_rfl depBound_7 this
  · rw [mLeAdd, h1, h1Impl]
    push_cast
    ring
  · rw [mLeAdd, h2, h2']
    push_cast
    ring

private theorem finsuppSingle_35 (v : elimInr fun _ : ι ⊕ Option κ => 2) :
    S.DepTauCardDepData K (ev K _ (S.polynomialInProof_22 K) (X v)) (Finsupp.single v 1) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hj : v.1.2 < 2 := v.2
  rw [ev, aeval_X]
  rcases hl : v.1.1 with l | _ | b
  · refine Or.inr ⟨0, 0, X ⟨(l, v.1.2), hj⟩, natDegreeBound p v, ?_, ?_, ?_, ?_⟩
    · simp [polynomialInProof_22, aevalIdentity, WittVector.map_coeff, Nat.le_of_lt_succ hj]
    · rw [pow_zero, one_mul]
      exact depIffSupport.2 fun a ha => (depIffSupport_2.1 (depMemSubmoduleDep_22 (dep := fun _ : ι => 2) ⟨(l, v.1.2), hj⟩) a ha).le
    · simp [finsuppEqDep, hl]
    · simp [finsuppEqDep, hl]
  · rcases hj' : v.1.2 with _ | _ | j
    · refine Or.inr ⟨0, 1, 1, 0, ?_, by rw [pow_zero, one_mul]; exact depMembership_2, ?_, ?_⟩
      · simp [polynomialInProof_22, WittVector.teichmuller_coeff_zero]
      · simp [finsuppEqDep, hl]
      · simp only [finsuppEqDep, natDegreeBound, hl, hj']
        field_simp
        simp
    · refine Or.inl ?_
      simp only [polynomialInProof_22]
      exact WittVector.teichmuller_coeff_pos _ _ _ (by omega)
    · omega
  · rcases hj' : v.1.2 with _ | _ | j
    · refine Or.inr ⟨1, 0, (wittVector_20 p K (S.ρ b)).coeff 0, 0, ?_, ?_, ?_, ?_⟩
      · simp only [polynomialInProof_22, WittVector.teichmuller_coeff_zero, pow_zero, pow_one, mul_one]
        ring
      · rw [pow_one, ← mul_one ((wittVector_20 p K (S.ρ b)).coeff 0)]
        exact Submodule.mul_mem_mul (Submodule.subset_span ⟨b, rfl⟩) depMembership_2
      · simp only [finsuppEqDep, natDegreeBound, hl, hj', Sum.elim_inr, Option.elim_some]
        push_cast
        field_simp
        ring
      · simp only [finsuppEqDep, natDegreeBound, hl, hj', Sum.elim_inr, Option.elim_some]
        push_cast
        field_simp
        ring
    · refine Or.inl ?_
      simp only [polynomialInProof_22]
      exact WittVector.teichmuller_coeff_pos _ _ _ (by omega)
    · omega

private theorem monomialInProof_18 (m : ProjectiveVarietiesCondition fun _ : ι ⊕ Option κ => 2) :
    S.DepTauCardDepData K (ev K _ (S.polynomialInProof_22 K) (monomial m 1)) m := by
  induction m using Finsupp.induction_linear with
  | zero => simpa using inrPowZero S K
  | add f g hf hg =>
    rw [← mul_one (1 : K), ← monomial_mul_monomial, map_mul]
    exact hf.mul S K hg
  | single v k =>
    rw [← X_pow_eq_monomial, map_pow]
    induction k with
    | zero => simpa using inrPowZero S K
    | succ k ih =>
      rw [pow_succ, Finsupp.single_add]
      exact ih.mul S K (finsuppSingle_35 S K v)

private theorem mvPolynomialEqCoeff_2 [CharP K p] (facts : PrimeCharPCondition_42) (weight : SubmoduleDepShiftCondition) {b : ℝ} {A : MatrixCoeffCarrier K 2 ι}
    (hA : A ∈ submoduleDep p _ K 1 b) {j : ℕ} (hj : j < p) :
    ((ev K _ (S.polynomialInProof_22 K) (S.shift K A)).coeff j).natDegree ≤ 2 * p ∧
      clear (2 * p) ((wittVector_20 p K S.Δ).coeff 0) ((ev K _ (S.polynomialInProof_22 K) (S.shift K A)).coeff j) ∈
        S.submoduleInProof_645 K ^ j * submoduleDep p _ K 1 (b + 3 * c) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hΔ := ((facts p K ι S.Δ).1 c 1 1 S.hTotalDegreeLeC_2 zero_le_one fun _ => le_rfl).1
  have h₁ := weight ι κ c p S K 1 1 0 b zero_le_one le_rfl (fun _ => ⟨zero_le_one, le_rfl⟩) A hA
  have h₂ := weight ι κ c p S K 0 0 1 0 le_rfl zero_le_one (fun _ => ⟨le_rfl, le_rfl⟩) A
    (depIffSupport.2 fun a _ => by simp [asIdealEqP, Finsupp.weight_apply])
  rw [← support_sum_monomial_coeff (S.shift K A), map_sum]
  refine Finset.sum_induction _ (fun F : Polynomial (Polynomial (MatrixCoeffCarrier K 2 ι)) => (F.coeff j).natDegree ≤ 2 * p ∧
    clear (2 * p) ((wittVector_20 p K S.Δ).coeff 0) (F.coeff j) ∈ S.submoduleInProof_645 K ^ j * submoduleDep p _ K 1 (b + 3 * c))
    (fun F F' h h' => ?_) (by simp) fun m hm => ?_
  · rw [Polynomial.coeff_add, map_add]
    exact ⟨(Polynomial.natDegree_add_le _ _).trans (max_le h.1 h'.1), add_mem h.2 h'.2⟩
  have hm₁ := depIffSupport.1 h₁ m hm
  have hm₂ := depIffSupport.1 h₂ m hm
  have hmonImpl : monomial m ((S.shift K A).coeff m) = (S.shift K A).coeff m • monomial m 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hmonImpl, map_smul, Polynomial.coeff_smul, LinearMap.map_smul_of_tower]
  refine ⟨(Polynomial.natDegree_smul_le _ _).trans ?_, Submodule.smul_mem _ _ ?_⟩ <;>
    rcases monomialInProof_18 S K m with h | ⟨e, i, q, w, h, hq, h1, h2⟩ <;> rw [h]
  · simp
  · rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with hje
    · rw [h2, div_nonpos_iff] at hm₂
      have : (i : ℝ) ≤ 2 * e := by rcases hm₂ with h3 | h3 <;> linarith [h3.1, h3.2]
      have hi : i ≤ 2 * e := by exact_mod_cast this
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    · simp
  · simp
  · rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with hje
    · subst hje
      rw [h2, div_nonpos_iff] at hm₂
      have : (i : ℝ) ≤ 2 * j := by rcases hm₂ with h3 | h3 <;> linarith [h3.1, h3.2]
      have hi : i ≤ 2 * j := by exact_mod_cast this
      change Polynomial.eval _ (Polynomial.reflect _ _) ∈ _
      rw [Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le (by omega), Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have h4 := Submodule.mul_mem_mul hq (powMemDep hΔ (2 * p - i))
      rw [mul_assoc] at h4
      refine mul_le_mul' le_rfl (depBound_7.trans (depBound_11 ?_)) h4
      have h5 : ((2 * p - i : ℕ) : ℝ) ≤ 2 * p := by exact_mod_cast Nat.sub_le _ _
      have h6Impl : ((2 * p - i : ℕ) : ℝ) * (c * 1 / p) ≤ 2 * c :=
        calc ((2 * p - i : ℕ) : ℝ) * (c * 1 / p) ≤ 2 * p * (c * 1 / p) := by gcongr
          _ = 2 * c := by field_simp
      have h7 : (c : ℝ) * j / p ≤ c := by
        rw [div_le_iff₀ hp]
        gcongr
      have h8Impl : w - c * j / p ≤ b := h1 ▸ hm₁
      exact (add_le_add (sub_le_iff_le_add.1 h8Impl) h6Impl).trans (by linarith only [h7])
    · simp

private theorem submoduleLeSubmoduleDep (e : ℕ) : S.submoduleInProof_645 K ^ e ≤ (submoduleDep_2 p (fun _ : κ => 2) K 1 (e / p)).map
    (ev K (fun _ : κ => 2) fun i => wittVector_20 p K (S.ρ i)).toLinearMap := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction e with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    have h1 := powMemDep_2 (Q := 0) (Submodule.zero_mem (submoduleDep_2 p (fun _ : κ => 2) K 1 (p : ℝ)⁻¹)) 0
    rw [pow_zero, ← div_eq_mul_inv] at h1
    exact ⟨1, h1, map_one (ev K (fun _ : κ => 2) fun i => wittVector_20 p K (S.ρ i))⟩
  | succ e ih =>
    have h1 : S.submoduleInProof_645 K ≤ (submoduleDep_2 p (fun _ : κ => 2) K 1 (1 / p)).map
        (ev K (fun _ : κ => 2) fun i => wittVector_20 p K (S.ρ i)).toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      have h2 := depMemSubmoduleDep_22 (p := p) (K := K) (dep := fun _ : κ => 2) ⟨(i, 0), Nat.two_pos⟩
      have h3 : natDegreeBound (dep := fun _ : κ => 2) p ⟨(i, 0), Nat.two_pos⟩ = 1 / p := by
        change (p : ℝ) ^ 1 / (p : ℝ) ^ 2 = 1 / p
        field_simp
      rw [h3] at h2
      exact ⟨_, h2, aeval_X _ _⟩
    rw [pow_succ]
    refine Submodule.mul_le.2 fun x hx y hy => ?_
    obtain ⟨x', hx', rfl⟩ := ih hx
    obtain ⟨y', hy', rfl⟩ := h1 hy
    have h4 := mulMemDep_3 hx' hy'
    rw [← add_div, ← Nat.cast_succ] at h4
    exact ⟨x' * y', h4, map_mul (ev K (fun _ : κ => 2) fun i => wittVector_20 p K (S.ρ i)) _ _⟩

private theorem aevalEqWittVector_4 (f : MvPolynomial ι ℤ) : aeval (S.polynomialInProof_22 K) (rename Sum.inl f) =
    WittVector.map (Polynomial.C.comp Polynomial.C) (wittVector_20 p K f) := by
  unfold wittVector_20
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f l hf =>
    simp only [map_mul, hf, rename_X, aeval_X]
    rfl

variable [CharP K p] (facts : PrimeCharPCondition_42)
include facts

private theorem inrCoeff (i : κ) : ev K _ (S.polynomialInProof_22 K)
    ((wittVector_20 (ι := ι ⊕ Option κ) p K (X (.inr (some i)))).coeff 0) =
      Polynomial.X * Polynomial.C (Polynomial.C ((wittVector_20 p K (S.ρ i)).coeff 0)) := by
  rw [(facts p K _ _).2.2 _ _ 0 Nat.two_pos, aeval_X]
  simp only [polynomialInProof_22, WittVector.teichmuller_coeff_zero]

private theorem renameInl_9 (f : MvPolynomial ι ℤ) {j : ℕ} (hj : j < 2) : ev K _ (S.polynomialInProof_22 K)
    ((wittVector_20 (ι := ι ⊕ Option κ) p K (rename .inl f)).coeff j) =
      Polynomial.C (Polynomial.C ((wittVector_20 p K f).coeff j)) := by
  rw [(facts p K _ _).2.2 _ _ j hj, aevalEqWittVector_4, WittVector.map_coeff, RingHom.comp_apply]

private theorem polynomialIdentity_163 {H : MatrixCoeffCarrier K 2 (ι ⊕ Option κ)} (hH : H ∈ S.idealInProof_28 K) :
    ∃ a b, ev K _ (S.polynomialInProof_22 K) H = a * Polynomial.X ^ p +
      b * Polynomial.C (Polynomial.X * Polynomial.C ((wittVector_20 p K S.Δ).coeff 0) - 1) := by
  have hvImpl : ev K _ (S.polynomialInProof_22 K)
      ((wittVector_20 (ι := ι ⊕ Option κ) p K (X (.inr none) * rename .inl S.Δ - 1)).coeff 0) =
        Polynomial.C (Polynomial.X * Polynomial.C ((wittVector_20 p K S.Δ).coeff 0) - 1) := by
    rw [(facts p K _ _).2.2 _ _ 0 Nat.two_pos, map_sub, map_mul, map_one, aeval_X, aevalEqWittVector_4,
      ← WittVector.constantCoeff_apply, map_sub, map_mul, map_one]
    simp only [polynomialInProof_22, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero, WittVector.map_coeff,
      RingHom.comp_apply, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_1]
  have hle : Ideal.map (ev K (fun _ : ι ⊕ Option κ => 2) (S.polynomialInProof_22 K)).toRingHom (S.idealInProof_28 K) ≤
      Ideal.span {Polynomial.X ^ p} ⊔
        Ideal.span {Polynomial.C (Polynomial.X * Polynomial.C ((wittVector_20 p K S.Δ).coeff 0) - 1)} := by
    rw [idealInProof_28, Ideal.map_sup, Ideal.map_pow, Ideal.map_span, Ideal.map_span, ← Ideal.span_singleton_pow]
    refine sup_le_sup (Ideal.pow_right_mono (Ideal.span_le.2 ?_) p) (Ideal.span_le.2 ?_)
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      have h1 := Ideal.mul_mem_right (Polynomial.C (Polynomial.C ((wittVector_20 p K (S.ρ i)).coeff 0))) _
        (Ideal.mem_span_singleton_self Polynomial.X)
      rw [← inrCoeff S K facts i] at h1
      exact h1
    · rintro _ ⟨_, rfl, rfl⟩
      exact Ideal.subset_span hvImpl
  obtain ⟨u, hu, v, hv', h⟩ := Submodule.mem_sup.1 (hle (Ideal.mem_map_of_mem _ hH))
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hu
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hv'
  exact ⟨a, b, h.symm⟩

private theorem posBoundEqRange (weight : SubmoduleDepShiftCondition) (h₀ : (wittVector_20 p K S.Δ).coeff 0 ≠ 0) {b b' : ℝ}
    {G B : MatrixCoeffCarrier K 2 ι} (hG : G ∈ submoduleDep p _ K 1 b') (hB : B ∈ submoduleDep p _ K 1 b) {g : MatrixCoeffCarrier K 2 (ι ⊕ Option κ)}
    (hg : S.shift K G - g ∈ S.idealInProof_28 K) {γ : Polynomial (MatrixCoeffCarrier K 2 ι)}
    (hγ : ev K _ (S.polynomialInProof_22 K) g = γ.map Polynomial.C) :
    S.posBound K (G * B) = ∑ j ∈ Finset.range p, clear (2 * p) ((wittVector_20 p K S.Δ).coeff 0)
      ((γ.map Polynomial.C * ev K _ (S.polynomialInProof_22 K) (S.shift K B)).coeff j) := by
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  obtain ⟨a, a', h⟩ := polynomialIdentity_163 S K facts (Ideal.mul_mem_right (S.shift K B) _ hg)
  rw [sub_mul, ← map_mul (S.shift K), map_sub, map_mul _ g, hγ] at h
  have hc := congrArg (fun F => Polynomial.coeff F j) h
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow', if_neg (not_le.2 hj'),
    Polynomial.coeff_mul_C, zero_add] at hc
  have h1 := (mvPolynomialEqCoeff_2 S K facts weight (mulMemDep hG hB) hj').1
  have h2 : ((γ.map Polynomial.C * ev K _ (S.polynomialInProof_22 K) (S.shift K B)).coeff j).natDegree ≤ 2 * p := by
    rw [Polynomial.coeff_mul]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun x hx => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    rw [Polynomial.coeff_map]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (mvPolynomialEqCoeff_2 S K facts weight hB (by omega)).1
  have h3 := clearEqZero (n := 2 * p) h₀ (a'.coeff j)
    (by rw [← hc]; exact (Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2))
  rw [← hc, map_sub] at h3
  exact sub_eq_zero.1 h3

private theorem submoduleLeSubmoduleDep_2 (j : ℕ) : S.submoduleInProof_645 K ^ j ≤ submoduleDep p _ K 1 (j * (c * 1 / p)) := by
  induction j with
  | zero =>
    rw [pow_zero, Submodule.one_le, Nat.cast_zero, zero_mul]
    exact depMembership_2
  | succ j ih =>
    have h1 : S.submoduleInProof_645 K ≤ submoduleDep p _ K 1 (c * 1 / p) := Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      exact ((facts p K ι (S.ρ i)).1 c 1 1 (S.hTotalDegreeLeC i) zero_le_one fun _ => le_rfl).1)
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h1).trans depBound_7
end NormedAddCommGroupInnerProduct_4

private theorem rangeEqCoeff_4 {R : Type} [CommRing R] (F : Polynomial R) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (F - Polynomial.X * F).coeff j = F.coeff n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Polynomial.coeff_sub, Polynomial.coeff_X_mul]
    ring

open NormedAddCommGroupInnerProduct_4 in
theorem factsWeight : FactsCondition := by
  intro facts weight relations grpOverPrimes_2 _ ι κ _ _ c p _ S K _ _ _ h₀ b A hA
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 hp1
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have mvPolynomialInProof_1019 : ∀ {w : ℝ}, w = 1 → (submoduleDep_2 p (fun _ : κ => 2) K 1 w).map
      (ev K (fun _ : κ => 2) fun i => wittVector_20 p K (S.ρ i)).toLinearMap ≤
        submoduleInProof_15 p K 2 (b + (9 * c + 2)) fun i => wittVector_20 p K (S.ρ i) := by
    rintro _ rfl
    refine Submodule.map_mono fun Q hQ => ⟨depIffSupport_3.2 fun a ha => (depIffSupport_2.1 hQ a ha).ge,
      depIffSupport.2 fun a ha => (depIffSupport_2.1 hQ a ha).le.trans ?_⟩
    push_cast
    linarith
  have hZImpl := (submoduleLeSubmoduleDep S K p).trans (mvPolynomialInProof_1019 (div_self hp.ne'))
  let 𝒯 := (grpOverPrimes_2 ι κ c p S K).1.mk' _
  change A ∈ (submoduleSubfield_9 p K S.ρ (b + (9 * c + 2))).comap 𝒯
  refine (?_ : submoduleInProof_247 p K S.ρ b ≤ _) hA
  rw [submoduleInProof_247, ← Submodule.span_eq (submoduleDep p _ K 1 b), Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨i, j, hj, rfl⟩, B, hB, rfl⟩
  change S.posBound K (_ * B) ∈ submoduleSubfield_9 p K S.ρ (b + (9 * c + 2))
  have hG := (facts p K ι (S.ρ i)).1 c 1 1 (S.hTotalDegreeLeC i) zero_le_one fun _ => le_rfl
  have h0 : (wittVector_20 p K (S.ρ i)).coeff 0 ∈ S.submoduleInProof_645 K := Submodule.subset_span ⟨i, rfl⟩
  have hrel := relations ι κ c p S K i j hj
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · rw [posBoundEqRange S K facts weight h₀ hG.1 hB hrel
      (γ := Polynomial.C ((wittVector_20 p K (S.ρ i)).coeff 0) * (1 - Polynomial.X)) (by
        rw [WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero, map_add, map_neg, inrCoeff S K facts,
          renameInl_9 S K facts _ hj]
        simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_one, Polynomial.map_X]
        ring)]
    have addLeMultiplicative := rangeEqCoeff_4 (ev K _ (S.polynomialInProof_22 K) (S.shift K B)) (p - 1)
    rw [Nat.sub_add_cancel hp1] at addLeMultiplicative
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_one, Polynomial.map_X,
      mul_assoc, sub_mul, one_mul, Polynomial.coeff_C_mul, clearIdentity]
    rw [← Finset.mul_sum, ← map_sum (clear _ _), addLeMultiplicative]
    have h1 := Submodule.mul_mem_mul h0 (mvPolynomialEqCoeff_2 S K facts weight hB (Nat.sub_lt hp1 one_pos)).2
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp1] at h1
    refine mul_le_mul' hZImpl (depBound_11 ?_) h1
    push_cast
    linarith
  · have h1 : (wittVector_20 p K (S.ρ i)).coeff 1 ∈
        submoduleInProof_15 p K 2 (b + (9 * c + 2)) fun i => wittVector_20 p K (S.ρ i) :=
      mvPolynomialInProof_1019 (w := natDegreeBound (dep := fun _ : κ => 2) p ⟨(i, 1), hj⟩) (div_self (pow_pos hp 2).ne')
        ⟨X ⟨(i, 1), hj⟩, depMemSubmoduleDep_22 _, aeval_X _ _⟩
    rw [posBoundEqRange S K facts weight h₀ hG.2 hB hrel
      (γ := Polynomial.C ((wittVector_20 p K (S.ρ i)).coeff 1) + Polynomial.C ((wittVector_20 p K (S.ρ i)).coeff 0 ^ p) *
        (eval₂Hom (Int.castRingHom (Polynomial ℤ)) ![1, -Polynomial.X] (D.mvPolynomialInProof_182 p)).map (Int.castRingHom _)) (by
        rw [D.coeffIdentity_13, WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_pos _ _ _ one_pos,
          add_zero, map_add, renameInl_9 S K facts _ hj, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul,
          Polynomial.map_C, Polynomial.map_map, ← Polynomial.coe_mapRingHom, D.evalIdentity_89]
        congr 1
        refine (D.evalIdentity_89 (ev K (fun _ : ι ⊕ Option κ => 2) (S.polynomialInProof_22 K)).toRingHom _ _ _).trans ?_
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_neg, map_one, map_pow, Polynomial.coe_mapRingHom,
          Polynomial.map_X, Polynomial.map_neg, Polynomial.map_one]
        rw [inrCoeff S K facts, renameInl_9 S K facts _ Nat.two_pos, ← evalIdentity_174, mul_neg, mul_comm Polynomial.X])]
    refine Submodule.sum_mem _ fun j hj' => ?_
    rw [Polynomial.coeff_mul, map_sum]
    refine Submodule.sum_mem _ fun x hx => ?_
    have hx' : x.2 < p := by
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      have := Finset.mem_range.1 hj'
      omega
    rw [Polynomial.coeff_map, clearIdentity]
    refine Submodule.mul_mem_mul ?_ ?_
    · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map, eq_intCast, mul_comm (_ ^ p),
        ← zsmul_eq_mul,
        Polynomial.coeff_C]
      refine add_mem ?_ (zsmul_mem (hZImpl (Submodule.pow_mem_pow _ h0 p)) _)
      split_ifs
      exacts [h1, zero_mem _]
    · refine ((mul_le_mul' (submoduleLeSubmoduleDep_2 S K facts _) le_rfl).trans (depBound_7.trans (depBound_11 ?_)))
        (mvPolynomialEqCoeff_2 S K facts weight hB hx').2
      have h5 : (x.2 : ℝ) * (c * 1 / p) ≤ c :=
        calc (x.2 : ℝ) * (c * 1 / p) ≤ p * (c * 1 / p) := by gcongr
          _ = c := by field_simp
      push_cast
      linarith

end Arithmetic.CurveReduction.EffectiveFormImpl
