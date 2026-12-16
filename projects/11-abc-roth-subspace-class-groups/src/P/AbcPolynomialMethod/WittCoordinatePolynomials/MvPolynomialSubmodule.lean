import P.AbcPolynomialMethod.WittCoordinatePolynomials.PrimeCharPCondition
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
import P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction
import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep

open scoped BigOperators
noncomputable section

namespace ExplicitBounds.WittVectorCharPTheory

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

section natCastNonneg_2
variable {S σ : Type} [CommRing S]

theorem powMemMul_7 (Φ : WittVectorDegrees.MulCompatibleAddSubgroups S) {γ : ℤ} {x : S} (hx : x ∈ Φ.F γ) (e : ℕ) :
    x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih =>
    rw [pow_succ]
    convert Φ.mul ih hx using 2
    push_cast; ring

theorem prodMemSum_2 (Φ : WittVectorDegrees.MulCompatibleAddSubgroups S) (s : Finset σ) (x : σ → S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ v ∈ s, x v ∈ Φ.F (γ v)) : ∏ v ∈ s, x v ^ e v ∈ Φ.F (∑ v ∈ s, (e v : ℤ) * γ v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert v s hvImpl ih =>
    rw [Finset.prod_insert hvImpl, Finset.sum_insert hvImpl]
    exact Φ.mul (powMemMul_7 Φ (h v (Finset.mem_insert_self _ _)) _)
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

variable {p : ℕ} [Fact p.Prime]

theorem finsuppGtPow {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} {m : ℕ} (s : Finset σ) (z : σ → WittVector p S) (e : σ → ℕ)
    {γ : ℤ} (h : ∀ v ∈ s, WittVectorDegrees.AnalyticAtCondition Φ γ m (z v)) :
    WittVectorDegrees.AnalyticAtCondition Φ (((∑ v ∈ s, e v : ℕ) : ℤ) * γ) m (∏ v ∈ s, z v ^ e v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (WittVectorDegrees.AnalyticAtCondition.ackMembership : WittVectorDegrees.AnalyticAtCondition Φ 0 m (1 : WittVector p S))
  | insert v s hvImpl ih =>
    rw [Finset.prod_insert hvImpl, Finset.sum_insert hvImpl]
    exact (((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))).of_eqImpl (by push_cast; ring)

end natCastNonneg_2

section mvPolynomialInProof_64
variable (p : ℕ) {ι : Type} {dep : ι → ℕ} {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

def addSubgroupDep (M : ℝ → Submodule K A) : AddSubgroup (idealMvPowerSeries A dep) where
  carrier := {P | ∀ J, P.coeff J ∈ M (asIdealEqP p 1 J)}
  add_mem' {a b} ha hb J := by simpa using add_mem (ha J) (hb J)
  zero_mem' J := by simp
  neg_mem' {a} ha J := by simpa using neg_mem (ha J)

variable {p}

theorem coeffIff_14 {M : ℝ → Submodule K A} {P : idealMvPowerSeries A dep} :
    P ∈ addSubgroupDep p M ↔ ∀ J, P.coeff J ∈ M (asIdealEqP p 1 J) := Iff.rfl

variable (p dep)

def mvPolynomialInProof_29 (M : ℤ → ℝ → Submodule K A) (one : (1 : A) ∈ M 0 0)
    (mul : ∀ γ δ s t, M γ s * M δ t ≤ M (γ + δ) (s + t)) : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries A dep) where
  F γ := addSubgroupDep p (M γ)
  one := coeffIff_14.2 fun J => by
    classical
    rw [coeff_one]
    split_ifs with h
    · rw [← h, depEqZero_4]; exact one
    · exact zero_mem _
  mul {γ δ a b} ha hb := coeffIff_14.2 fun J => by
    classical
    rw [coeff_mul]
    refine sum_mem fun x hx => ?_
    have hJImpl : asIdealEqP p 1 x.1 + asIdealEqP p 1 x.2 = asIdealEqP p 1 J := by
      rw [← addIdentity_99, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
    have := mul γ δ _ _ (Submodule.mul_mem_mul (coeffIff_14.1 ha x.1) (coeffIff_14.1 hb x.2))
    rwa [hJImpl] at this

end mvPolynomialInProof_64

section outPrime
variable {p : ℕ} {K : Type} [Field K] {n : ℕ} {ι κ : Type}

variable (p n) in
def arithmeticSubmoduleMatrix_31 : ℝ := (p : ℝ) / (p : ℝ) ^ n

theorem valueNonneg_115 : 0 ≤ arithmeticSubmoduleMatrix_31 p n := by
  unfold arithmeticSubmoduleMatrix_31; positivity

theorem inrIdentity_5 (v : elimInr fun _ : ι => n) : natDegreeBound p v = (p : ℝ) ^ v.1.2 * arithmeticSubmoduleMatrix_31 p n := by
  simp only [natDegreeBound, arithmeticSubmoduleMatrix_31]; ring

variable (p K n ι) in
def submoduleInProof_293 (γ : ℤ) (s : ℝ) : Submodule K (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι) := if (γ : ℝ) * arithmeticSubmoduleMatrix_31 p n
    ≤ s then ⊤ else ⊥

theorem xMemSubmodule_3 {γ : ℤ} {s : ℝ} {x : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι} (h : (γ : ℝ) * arithmeticSubmoduleMatrix_31
    p n ≤ s) :
    x ∈ submoduleInProof_293 p K n ι γ s := by
  simp [submoduleInProof_293, h]

theorem xEqZero_21 {γ : ℤ} {s : ℝ} {x : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι} (hx : x ∈ submoduleInProof_293
    p K n ι γ s)
    (h : ¬ (γ : ℝ) * arithmeticSubmoduleMatrix_31 p n ≤ s) : x = 0 := by
  simpa [submoduleInProof_293, h] using hx

variable (p K n ι) in
def mvPolynomialSubmodule_2 : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι) fun _ : ι => n) :=
  mvPolynomialInProof_29 p _ (submoduleInProof_293 p K n ι) (xMemSubmodule_3 (by simp)) fun γ δ s t => by
    by_cases h1 : (γ : ℝ) * arithmeticSubmoduleMatrix_31 p n ≤ s
    · by_cases h2 : (δ : ℝ) * arithmeticSubmoduleMatrix_31 p n ≤ t
      · have h3 : ((γ : ℝ) + δ) * arithmeticSubmoduleMatrix_31 p n ≤ s + t := by linarith
        simp [submoduleInProof_293, h1, h2, h3]
      · simp [submoduleInProof_293, h2]
    · simp [submoduleInProof_293, h1]

theorem coeffIff_7 {γ : ℤ} {P : idealMvPowerSeries (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι) fun _ : ι => n} :
    P ∈ (mvPolynomialSubmodule_2 p K n ι).F γ ↔ ∀ J, P.coeff J ∈ submoduleInProof_293 p K n ι γ (asIdealEqP p 1 J) := Iff.rfl

variable [Fact p.Prime]

variable (p K n ι) in
def mvPolynomialSubmoduleDep : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι) fun _ : ι => n) :=
  mvPolynomialInProof_29 p _ (fun γ s => submoduleDep p (fun _ : ι => n) K 1 (γ * arithmeticSubmoduleMatrix_31 p n - s)) (depMembership_2 (by simp))
    fun γ δ s t =>
    Submodule.mul_le.2 fun x hx y hy => by
      have e : ((γ + δ : ℤ) : ℝ) * arithmeticSubmoduleMatrix_31 p n - (s + t) =
          (γ * arithmeticSubmoduleMatrix_31 p n - s) + (δ * arithmeticSubmoduleMatrix_31 p n - t) := by
        push_cast; ring
      change x * y ∈ submoduleDep p (fun _ : ι => n) K 1 (((γ + δ : ℤ) : ℝ) * arithmeticSubmoduleMatrix_31 p n - (s + t))
      rw [e]; exact mulMemDep hx hy

theorem coeffIff_8 {γ : ℤ} {P : idealMvPowerSeries (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι) fun _ : ι => n} :
    P ∈ (mvPolynomialSubmoduleDep p K n ι).F γ ↔
      ∀ J, P.coeff J ∈ submoduleDep p (fun _ : ι => n) K 1 (γ * arithmeticSubmoduleMatrix_31 p n - asIdealEqP p 1 J) := Iff.rfl

theorem monotoneInProof_25 : Monotone (mvPolynomialSubmoduleDep p K n ι).F := by
  intro γ δ h P hP
  refine coeffIff_8.2 fun J => depBound ?_ (coeffIff_8.1 hP J)
  have h' : (γ : ℝ) ≤ δ := by exact_mod_cast h
  nlinarith [valueNonneg_115 (p := p) (n := n)]

variable (K) in
def submoduleInProof_285 (r : Pt p κ (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι)) (lo hi e : ℝ) : Submodule K
    (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι) :=
  (submoduleDep_3 p (fun _ : κ => n) K 1 lo ⊓ submoduleDep p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap *
    submoduleDep p (fun _ : ι => n) K 1 e

variable {r : Pt p κ (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι)}

private theorem depBound_8 {dep : ι → ℕ} {a b : ℝ} :
    submoduleDep p dep K 1 a * submoduleDep p dep K 1 b ≤ submoduleDep p dep K 1 (a + b) :=
  Submodule.mul_le.2 fun _ hx _ hy => mulMemDep hx hy

theorem submoduleBound_35 {lo₁ hi₁ e₁ lo₂ hi₂ e₂ lo hi e : ℝ} (hl : lo₁ + lo₂ = lo) (hh : hi₁ + hi₂ = hi)
    (he : e₁ + e₂ = e) : submoduleInProof_285 K r lo₁ hi₁ e₁ * submoduleInProof_285 K r lo₂ hi₂ e₂ ≤ submoduleInProof_285 K r lo hi e := by
  subst hl hh he
  have hw : (submoduleDep_3 p (fun _ : κ => n) K 1 lo₁ ⊓ submoduleDep p (fun _ : κ => n) K 1 hi₁).map
        (ev K (fun _ : κ => n) r).toLinearMap *
      (submoduleDep_3 p (fun _ : κ => n) K 1 lo₂ ⊓ submoduleDep p (fun _ : κ => n) K 1 hi₂).map
        (ev K (fun _ : κ => n) r).toLinearMap ≤
      (submoduleDep_3 p (fun _ : κ => n) K 1 (lo₁ + lo₂) ⊓ submoduleDep p (fun _ : κ => n) K 1 (hi₁ + hi₂)).map
        (ev K (fun _ : κ => n) r).toLinearMap := by
    rw [← Submodule.map_mul]
    exact Submodule.map_mono <|
      Submodule.mul_le.2 fun a ha b hb => ⟨mulMemDep_4 ha.1 hb.1, mulMemDep ha.2 hb.2⟩
  unfold submoduleInProof_285
  rw [mul_mul_mul_comm]
  exact mul_le_mul' hw depBound_8

theorem submoduleBound_29 {lo hi e lo' hi' e' : ℝ} (hl : lo' ≤ lo) (hh : hi ≤ hi') (he : e ≤ e') :
    submoduleInProof_285 K r lo hi e ≤ submoduleInProof_285 K r lo' hi' e' :=
  Submodule.mul_le.2 fun _ hx _ hy => Submodule.mul_mem_mul
    (Submodule.map_mono (inf_le_inf (submoduleDepBound_3 hl) (depBound hh)) hx) (depBound he hy)

theorem mulMemSubmodule_5 {lo hi e e' : ℝ} {x y : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι} (hx : x ∈ submoduleInProof_285 K r
    lo hi e)
    (hy : y ∈ submoduleDep p (fun _ : ι => n) K 1 e') : x * y ∈ submoduleInProof_285 K r lo hi (e + e') := by
  have h : submoduleInProof_285 K r lo hi e * submoduleDep p (fun _ : ι => n) K 1 e' ≤ submoduleInProof_285 K r lo hi (e + e') := by
    unfold submoduleInProof_285
    rw [mul_assoc]
    exact mul_le_mul' le_rfl depBound_8
  exact h (Submodule.mul_mem_mul hx hy)

theorem xMemSubmodule_7 {lo hi e : ℝ} {x : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι} (hl : lo ≤ 0) (hh : 0 ≤
    hi)
    (hx : x ∈ submoduleDep p (fun _ : ι => n) K 1 e) : x ∈ submoduleInProof_285 K r lo hi e := by
  rw [← one_mul x]
  exact Submodule.mul_mem_mul ⟨1, ⟨depMemSubmoduleDep_6 hl, depMembership_2 hh⟩, by simp⟩ hx

variable (K r) in
def mvPolynomialSubmodule_5 (c : ℝ) : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι) fun _ : ι => n) :=
  mvPolynomialInProof_29 p _
    (fun γ s => submoduleInProof_285 K r (γ * arithmeticSubmoduleMatrix_31 p n - s) (γ * arithmeticSubmoduleMatrix_31 p n) (c * (γ * arithmeticSubmoduleMatrix_31 p n) - s))
    (xMemSubmodule_7 (by simp) (by simp) (depMembership_2 (by simp))) fun γ δ s t =>
      submoduleBound_35 (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)

theorem coeffIff_9 {c : ℝ} {γ : ℤ} {P : idealMvPowerSeries (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι) fun _ : ι => n} :
    P ∈ (mvPolynomialSubmodule_5 K r c).F γ ↔ ∀ J, P.coeff J ∈
      submoduleInProof_285 K r (γ * arithmeticSubmoduleMatrix_31 p n - asIdealEqP p 1 J) (γ * arithmeticSubmoduleMatrix_31 p n)
        (c * (γ * arithmeticSubmoduleMatrix_31 p n) - asIdealEqP p 1 J) := Iff.rfl

theorem pMembership_5 {c : ℝ} {γ δ : ℤ} {P : idealMvPowerSeries (SharpInequalityReduction.ExplicitBoundsCarrier_2 K n ι) fun _ : ι => n}
    (hI : P ∈ (mvPolynomialSubmodule_2 p K n ι).F γ) (hT : P ∈ (mvPolynomialSubmoduleDep p K n ι).F δ) (hδ : (δ : ℝ) = c * γ)
    (hγ : 0 ≤ γ) : P ∈ (mvPolynomialSubmodule_5 K r c).F γ := by
  refine coeffIff_9.2 fun J => ?_
  by_cases h : (γ : ℝ) * arithmeticSubmoduleMatrix_31 p n ≤ asIdealEqP p 1 J
  · refine xMemSubmodule_7 (by linarith) (mul_nonneg (by exact_mod_cast hγ) valueNonneg_115) ?_
    have := coeffIff_8.1 hT J
    rwa [hδ, mul_assoc] at this
  · rw [xEqZero_21 (coeffIff_7.1 hI J) h]
    exact zero_mem _

end outPrime

end ExplicitBounds.WittVectorCharPTheory
