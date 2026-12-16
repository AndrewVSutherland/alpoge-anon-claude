import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.PrimeInfinitePlaceCondition

noncomputable section
namespace ExplicitBounds.SubspaceTheorem.AlgHomExtMemSupRightTheory
open Arithmetic
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section degrees
variable {p : ℕ} [Fact p.Prime] {σ : Type} {dep : σ → ℕ} {K : Type} [Field K] {ω : σ → ℝ}

theorem qMemDep {Q : idealMvPowerSeries K dep} {a b : ℝ} (hQ : Q ∈ submoduleDep p dep K ω a) (h : a ≤ b) :
    Q ∈ submoduleDep p dep K ω b :=
  depIffSupport.2 fun x hx => (depIffSupport.1 hQ x hx).trans h

theorem depMembership_8 : (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω 0 := by
  refine depIffSupport.2 fun a ha => ?_
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), asIdealEqP, map_zero]

theorem powMemDep_4 {Q : idealMvPowerSeries K dep} {a : ℝ} (hQ : Q ∈ submoduleDep p dep K ω a) (n : ℕ) :
    Q ^ n ∈ submoduleDep p dep K ω (n * a) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact depMembership_8
  | succ n ih =>
    rw [pow_succ]
    exact qMemDep (mulMemDep ih hQ) (le_of_eq (by push_cast; ring))

theorem prodMemDep {ι : Type} (s : Finset ι) (f : ι → idealMvPowerSeries K dep) (a : ι → ℝ)
    (h : ∀ i ∈ s, f i ∈ submoduleDep p dep K ω (a i)) : ∏ i ∈ s, f i ∈ submoduleDep p dep K ω (∑ i ∈ s, a i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.prod_empty, Finset.sum_empty]
    exact depMembership_8
  · intro i s hi ih h
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mulMemDep (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem aevalMemDep {τ : Type} (y : τ → idealMvPowerSeries K dep) {w : ℝ} (hw : 0 ≤ w)
    (hy : ∀ v, y v ∈ submoduleDep p dep K ω w) (f : MvPolynomial τ K) :
    aeval y f ∈ submoduleDep p dep K ω (w * f.totalDegree) := by
  have e : aeval y f = ∑ a ∈ f.support, aeval y (monomial a (f.coeff a)) := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
  rw [e]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  have hmem : (a.prod fun i k => y i ^ k) ∈ submoduleDep p dep K ω (∑ i ∈ a.support, (a i : ℝ) * w) :=
    prodMemDep _ _ _ fun i _ => powMemDep_4 (hy i) (a i)
  refine Submodule.smul_mem _ _ (qMemDep hmem ?_)
  have h1 := le_totalDegree ha
  rw [Finsupp.sum] at h1
  have h1Impl : (∑ i ∈ a.support, (a i : ℝ)) ≤ f.totalDegree := by exact_mod_cast h1
  have h2 : ∑ i ∈ a.support, (a i : ℝ) * w = w * ∑ i ∈ a.support, (a i : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h2]
  exact mul_le_mul_of_nonneg_left h1Impl hw

end degrees

section grpOverPrimes_2
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} {K : Type} [Field K]
  {ω : σ → ℝ}

omit [Fintype σ] [DecidableEq σ] in
theorem depMembership_4 (l : σ) :
    grpOver p (fun _ : σ => m + 1) K (X l) ∈ submoduleDep p (fun _ : σ => m + 1) K ω (ω l) := by
  have e : grpOver p (fun _ : σ => m + 1) K (X l) =
      monomial (Finsupp.single (⟨(l, 0), Nat.succ_pos m⟩ : elimInr fun _ : σ => m + 1) (p ^ m)) 1 := by
    rw [grpOver, aeval_X, ← X_pow_eq_monomial]
    simp only [aevalIdentity, WittVector.coeff_mk]
    rw [dif_pos (Nat.succ_pos m)]
    rfl
  rw [e]
  refine depIffSupport.2 fun b hb => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key : ((p ^ m : ℕ) : ℝ) * (ω l * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1))) = ω l := by
    rw [zero_add, pow_one, Nat.cast_pow, pow_succ]
    field_simp
  have hw := Finsupp.weight_single (fun v : elimInr (fun _ : σ => m + 1) => ω v.1.1 * natDegreeBound p v)
    (⟨(l, 0), Nat.succ_pos m⟩ : elimInr fun _ : σ => m + 1) (p ^ m)
  rw [nsmul_eq_mul] at hw
  exact (hw.trans key).le

omit [Fact p.Prime] [Fintype σ] [DecidableEq σ] in
theorem grpOverEqAeval_4 :
    grpOver p (fun _ : σ => m + 1) K = aeval fun l => grpOver p (fun _ : σ => m + 1) K (X l) :=
  algHom_ext fun l => by rw [aeval_X]

omit [Fact p.Prime] [Fintype σ] [DecidableEq σ] in
theorem grpOverIdentity_5 (c : K) : grpOver p (fun _ : σ => m + 1) K (C c) = algebraMap K _ c := by
  rw [← (grpOver p (fun _ : σ => m + 1) K).commutes c, MvPolynomial.algebraMap_eq]

omit [Fintype σ] [DecidableEq σ] in
theorem grpOverMemSubmoduleDep_3 {w : ℝ} (hw : 0 ≤ w) (hω : ∀ l, ω l ≤ w) (f : MvPolynomial σ K) :
    grpOver p (fun _ : σ => m + 1) K f ∈ submoduleDep p (fun _ : σ => m + 1) K ω (w * f.totalDegree) := by
  rw [grpOverEqAeval_4]
  exact aevalMemDep _ hw (fun v => qMemDep (depMembership_4 v) (hω v)) f

omit [Fintype σ] [DecidableEq σ] in
theorem grpOverMemSubmoduleDep_8 {τ : Type} {w : ℝ} (hw : 0 ≤ w) (f : τ → σ) (hf : ∀ v, ω (f v) ≤ w)
    (P : MvPolynomial τ K) :
    grpOver p (fun _ : σ => m + 1) K (rename f P) ∈
      submoduleDep p (fun _ : σ => m + 1) K ω (w * P.totalDegree) := by
  rw [grpOverEqAeval_4, aeval_rename]
  exact aevalMemDep _ hw (fun v => qMemDep (depMembership_4 (f v)) (hf v)) P

omit [Fintype σ] [DecidableEq σ] in
theorem totalDegreeMembership (f : MvPolynomial σ K) {N : ℕ} (hf : f.totalDegree ≤ N) :
    grpOver p (fun _ : σ => m + 1) K f ∈ submoduleDep p (fun _ : σ => m + 1) K 1 (N : ℝ) := by
  refine qMemDep (grpOverMemSubmoduleDep_3 zero_le_one (fun _ => le_rfl) f) ?_
  rw [one_mul]
  exact_mod_cast hf

end grpOverPrimes_2

section chain
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
  {rr : Pt p κ (idealMvPowerSeries K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → idealMvPowerSeries K fun _ : ι => n}

theorem mulBoundInProof_98 {A : Type} [CommRing A] [Algebra K A] {M N P Q : Submodule K A}
    (h₁ : M ≤ P) (h₂ : N ≤ Q) : M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

omit [Fact p.Prime] in
theorem xMemArithmetic {j : ℕ} {x : idealMvPowerSeries K fun _ : ι => n} (h1 : x ∈ submoduleDep p (fun _ : ι => n) K 1 k)
    (h2 : x ∈ submoduleDep p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ submoduleInProof_15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U j) *
      submoduleDep p (fun _ : ι => n) K 1 k) :
    x ∈ Arithmetic.null p K n k rr τ γ U (j + 1) := by
  rw [Arithmetic.null]
  exact Submodule.mem_sup_right
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem arithmeticMembership_2 {d kkImpl : ℕ} (F : ℕ → idealMvPowerSeries K fun _ : ι => n) (hd : 1 ≤ d) (hk : 2 * kkImpl ≤ k)
    (h0 : F 0 ∈
      (Arithmetic.null p K n k rr τ γ U 1 ⊔ submoduleInProof_15 p K n k rr) * submoduleDep p (fun _ : ι => n) K 1 (kkImpl : ℝ))
    (hs : ∀ j < d, ∀ f, F (j + 1) ∈ (Submodule.span K {U (j + 1) f} ⊔ submoduleInProof_15 p K n k rr ⊔
      Submodule.span K {F j}) * submoduleDep p (fun _ : ι => n) K 1 (kkImpl : ℝ))
    (hdegImpl : ∀ j, 1 ≤ j → j ≤ d →
      F j ∈ submoduleDep p (fun _ : ι => n) K 1 (k : ℝ) ∧ F j ∈ submoduleDep p (fun _ : ι => n) K τ (γ j)) :
    F d ∈ Arithmetic.null p K n k rr τ γ U (d + 1) := by
  have hkkImpl : (kkImpl : ℝ) ≤ k := by exact_mod_cast (by omega : kkImpl ≤ k)
  have h2 : (kkImpl : ℝ) + kkImpl ≤ k := by exact_mod_cast (by omega : kkImpl + kkImpl ≤ k)
  have hD : submoduleDep p (fun _ : ι => n) K 1 (kkImpl : ℝ) ≤ submoduleDep p (fun _ : ι => n) K 1 (k : ℝ) :=
    fun _ hx => qMemDep hx hkkImpl
  have hDD : submoduleDep p (fun _ : ι => n) K 1 (kkImpl : ℝ) * submoduleDep p (fun _ : ι => n) K 1 (kkImpl : ℝ) ≤
      submoduleDep p (fun _ : ι => n) K 1 (k : ℝ) :=
    Submodule.mul_le.2 fun _ hQ _ hR => qMemDep (mulMemDep hQ hR) h2
  have key : ∀ j, 1 ≤ j → j ≤ d → F j ∈ Arithmetic.null p K n k rr τ γ U (j + 1) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ hjd
      obtain ⟨hd1Impl, hd2Impl⟩ := hdegImpl (j + 1) (by omega) hjd
      refine xMemArithmetic hd1Impl hd2Impl fun f => ?_
      have hA : Submodule.span K {U (j + 1) f} ≤
          Submodule.span K {U (j + 1) f} ⊔ submoduleInProof_15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1) :=
        le_sup_left.trans le_sup_left
      have hB : submoduleInProof_15 p K n k rr ≤
          Submodule.span K {U (j + 1) f} ⊔ submoduleInProof_15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1) :=
        le_sup_right.trans le_sup_left
      have hC : Arithmetic.null p K n k rr τ γ U (j + 1) ≤
          Submodule.span K {U (j + 1) f} ⊔ submoduleInProof_15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1) :=
        le_sup_right
      have hF : Submodule.span K {F j} * submoduleDep p (fun _ : ι => n) K 1 (kkImpl : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ submoduleInProof_15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1)) *
            submoduleDep p (fun _ : ι => n) K 1 (k : ℝ) := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · have hs0 : Submodule.span K {F 0} ≤
              (Arithmetic.null p K n k rr τ γ U 1 ⊔ submoduleInProof_15 p K n k rr) *
                submoduleDep p (fun _ : ι => n) K 1 (kkImpl : ℝ) :=
            (Submodule.span_singleton_le_iff_mem _ _).2 h0
          calc Submodule.span K {F 0} * submoduleDep p (fun _ : ι => n) K 1 (kkImpl : ℝ)
              ≤ (Arithmetic.null p K n k rr τ γ U 1 ⊔ submoduleInProof_15 p K n k rr) *
                  submoduleDep p (fun _ : ι => n) K 1 (kkImpl : ℝ) * submoduleDep p (fun _ : ι => n) K 1 (kkImpl : ℝ) :=
                mulBoundInProof_98 hs0 le_rfl
            _ = (Arithmetic.null p K n k rr τ γ U 1 ⊔ submoduleInProof_15 p K n k rr) *
                  (submoduleDep p (fun _ : ι => n) K 1 (kkImpl : ℝ) * submoduleDep p (fun _ : ι => n) K 1 (kkImpl : ℝ)) :=
                mul_assoc _ _ _
            _ ≤ _ := mulBoundInProof_98 (sup_le hC hB) hDD
        · have hs1 : Submodule.span K {F j} ≤
              Submodule.span K {U (j + 1) f} ⊔ submoduleInProof_15 p K n k rr ⊔
                Arithmetic.null p K n k rr τ γ U (j + 1) :=
            ((Submodule.span_singleton_le_iff_mem _ _).2 (ih hj (by omega))).trans hC
          exact mulBoundInProof_98 hs1 hD
      have hallImpl : (Submodule.span K {U (j + 1) f} ⊔ submoduleInProof_15 p K n k rr ⊔ Submodule.span K {F j}) *
          submoduleDep p (fun _ : ι => n) K 1 (kkImpl : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ submoduleInProof_15 p K n k rr ⊔ Arithmetic.null p K n k rr τ γ U (j + 1)) *
            submoduleDep p (fun _ : ι => n) K 1 (k : ℝ) := by
        rw [Submodule.sup_mul, Submodule.sup_mul]
        exact sup_le (sup_le (mulBoundInProof_98 hA hD) (mulBoundInProof_98 hB hD)) hF
      exact hallImpl (hs j (by omega) f)
  exact key d hd le_rfl

end chain

end ExplicitBounds.SubspaceTheorem.AlgHomExtMemSupRightTheory
