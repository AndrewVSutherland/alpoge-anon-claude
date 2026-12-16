import P.AbcPolynomialMethod.WittCoordinatePolynomials.AvoidsCenters
import P.AbcPolynomialMethod.WittCoordinatePolynomials.PderivEqZero
import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.ArithmeticAction
import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInrDep

section

noncomputable section
namespace Arithmetic.WittVectorMethod.CharPElimination.HomMonomialMapFinsuppProdTheory
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof

section degrees
variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem aEqZero_6 {σ R : Type} [CommSemiring R] {r : R} {a : σ →₀ ℕ}
    (h : a ∈ (C r : MvPolynomial σ R).support) : a = 0 := by
  classical
  rw [mem_support_iff, coeff_C] at h
  split_ifs at h with h'
  · exact h'.symm
  · exact absurd rfl h

theorem depEqZero_4 (ω : ι → ℝ) : asIdealEqP p ω (0 : ProjectiveVarietiesCondition dep) = 0 := by
  rw [asIdealEqP, map_zero]

theorem addIdentity_99 (ω : ι → ℝ) (a b : ProjectiveVarietiesCondition dep) : asIdealEqP p ω (a + b) = asIdealEqP p ω a + asIdealEqP p ω b := by
  rw [asIdealEqP, asIdealEqP, asIdealEqP, map_add]

theorem finsuppEqDep (v : elimInr dep) : asIdealEqP p 1 (Finsupp.single v 1) = natDegreeBound p v := by
  rw [asIdealEqP, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp

variable [Fact p.Prime]

theorem depMembership_5 {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : 0 ≤ γ) : (C r : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω γ :=
  depIffSupport.2 fun a ha => by rw [aEqZero_6 ha, depEqZero_4]; exact hγ

theorem depMemSubmoduleDep_15 {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : γ ≤ 0) : (C r : idealMvPowerSeries K dep) ∈ submoduleDep_3 p dep K ω γ :=
  depIffSupport_3.2 fun a ha => by rw [aEqZero_6 ha, depEqZero_4]; exact hγ

theorem depMembership_2 {ω : ι → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) : (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω γ := by
  rw [← C_1]; exact depMembership_5 1 hγ

theorem depMemSubmoduleDep_6 {ω : ι → ℝ} {γ : ℝ} (hγ : γ ≤ 0) : (1 : idealMvPowerSeries K dep) ∈ submoduleDep_3 p dep K ω γ := by
  rw [← C_1]; exact depMemSubmoduleDep_15 1 hγ

theorem depMembership_6 [Nontrivial K] {γ : ℝ} (v : elimInr dep) (h : natDegreeBound p v ≤ γ) :
    (X v : idealMvPowerSeries K dep) ∈ submoduleDep p dep K 1 γ :=
  depIffSupport.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, finsuppEqDep]; exact h

theorem depMemSubmoduleDep_14 [Nontrivial K] {γ : ℝ} (v : elimInr dep) (h : γ ≤ natDegreeBound p v) :
    (X v : idealMvPowerSeries K dep) ∈ submoduleDep_3 p dep K 1 γ :=
  depIffSupport_3.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, finsuppEqDep]; exact h

theorem depBound {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : submoduleDep p dep K ω γ ≤ submoduleDep p dep K ω γ' :=
  fun _ hQ => depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

theorem submoduleDepBound_3 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ' ≤ γ) : submoduleDep_3 p dep K ω γ ≤ submoduleDep_3 p dep K ω γ' :=
  fun _ hQ => depIffSupport_3.2 fun a ha => h.trans (depIffSupport_3.1 hQ a ha)

end degrees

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

theorem finsuppGtPow {Φ : WittVectorDegrees.MulCompatibleAddSubgroups S} {m : ℕ} (s : Finset σ) (z : σ → WittVector p S)
    (e : σ → ℕ) {γ : ℤ}
    (h : ∀ v ∈ s, WittVectorDegrees.AnalyticAtCondition Φ γ m (z v)) :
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
def submoduleInProof_293 (γ : ℤ) (s : ℝ) : Submodule K (MatrixCoeffCarrier K n ι) := if (γ : ℝ) * arithmeticSubmoduleMatrix_31 p n ≤ s then ⊤ else ⊥

theorem xMemSubmodule_3 {γ : ℤ} {s : ℝ} {x : MatrixCoeffCarrier K n ι} (h : (γ : ℝ) * arithmeticSubmoduleMatrix_31 p n ≤ s) :
    x ∈ submoduleInProof_293 p K n ι γ s := by
  simp [submoduleInProof_293, h]

theorem xEqZero_21 {γ : ℤ} {s : ℝ} {x : MatrixCoeffCarrier K n ι} (hx : x ∈ submoduleInProof_293 p K n ι γ s)
    (h : ¬ (γ : ℝ) * arithmeticSubmoduleMatrix_31 p n ≤ s) : x = 0 := by
  simpa [submoduleInProof_293, h] using hx

variable (p K n ι) in
def mvPolynomialSubmodule_2 : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries (MatrixCoeffCarrier K n ι) fun _ : ι => n) :=
  mvPolynomialInProof_29 p _ (submoduleInProof_293 p K n ι) (xMemSubmodule_3 (by simp)) fun γ δ s t => by
    by_cases h1 : (γ : ℝ) * arithmeticSubmoduleMatrix_31 p n ≤ s
    · by_cases h2 : (δ : ℝ) * arithmeticSubmoduleMatrix_31 p n ≤ t
      · have h3 : ((γ : ℝ) + δ) * arithmeticSubmoduleMatrix_31 p n ≤ s + t := by linarith
        simp [submoduleInProof_293, h1, h2, h3]
      · simp [submoduleInProof_293, h2]
    · simp [submoduleInProof_293, h1]

theorem coeffIff_7 {γ : ℤ} {P : idealMvPowerSeries (MatrixCoeffCarrier K n ι) fun _ : ι => n} :
    P ∈ (mvPolynomialSubmodule_2 p K n ι).F γ ↔ ∀ J, P.coeff J ∈ submoduleInProof_293 p K n ι γ (asIdealEqP p 1 J) := Iff.rfl

variable [Fact p.Prime]

variable (p K n ι) in
def mvPolynomialSubmoduleDep : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries (MatrixCoeffCarrier K n ι) fun _ : ι => n) :=
  mvPolynomialInProof_29 p _ (fun γ s => submoduleDep p (fun _ : ι => n) K 1 (γ * arithmeticSubmoduleMatrix_31 p n - s))
      (depMembership_2 (by simp)) fun γ δ s t =>
    Submodule.mul_le.2 fun x hx y hy => by
      have e : ((γ + δ : ℤ) : ℝ) * arithmeticSubmoduleMatrix_31 p n - (s + t) =
          (γ * arithmeticSubmoduleMatrix_31 p n - s) + (δ * arithmeticSubmoduleMatrix_31 p n - t) := by
        push_cast; ring
      show x * y ∈ submoduleDep p (fun _ : ι => n) K 1 (((γ + δ : ℤ) : ℝ) * arithmeticSubmoduleMatrix_31 p n - (s + t))
      rw [e]; exact mulMemDep hx hy

theorem coeffIff_8 {γ : ℤ} {P : idealMvPowerSeries (MatrixCoeffCarrier K n ι) fun _ : ι => n} :
    P ∈ (mvPolynomialSubmoduleDep p K n ι).F γ ↔ ∀ J, P.coeff J ∈ submoduleDep p (fun _ : ι => n) K 1
        (γ * arithmeticSubmoduleMatrix_31 p n - asIdealEqP p 1 J) := Iff.rfl

theorem monotoneInProof_25 : Monotone (mvPolynomialSubmoduleDep p K n ι).F := fun γ δ h _ hP => coeffIff_8.2 fun J => by
  have h' : (γ : ℝ) ≤ δ := by exact_mod_cast h
  refine depBound ?_ (coeffIff_8.1 hP J)
  nlinarith [valueNonneg_115 (p := p) (n := n)]

variable (K) in
def submoduleInProof_285 (r : Pt p κ (MatrixCoeffCarrier K n ι)) (lo hi e : ℝ) : Submodule K (MatrixCoeffCarrier K n ι) :=
  (submoduleDep_3 p (fun _ : κ => n) K 1 lo ⊓ submoduleDep p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap *
    submoduleDep p (fun _ : ι => n) K 1 e

variable {r : Pt p κ (MatrixCoeffCarrier K n ι)}

theorem submoduleBound_35 {lo₁ hi₁ e₁ lo₂ hi₂ e₂ lo hi e : ℝ} (hl : lo₁ + lo₂ = lo) (hh : hi₁ + hi₂ = hi)
    (he : e₁ + e₂ = e) : submoduleInProof_285 K r lo₁ hi₁ e₁ * submoduleInProof_285 K r lo₂ hi₂ e₂ ≤ submoduleInProof_285 K r lo hi e := by
  subst hl hh he
  unfold submoduleInProof_285
  rw [mul_mul_mul_comm]
  have h1 : (submoduleDep_3 p (fun _ : κ => n) K 1 lo₁ ⊓ submoduleDep p (fun _ : κ => n) K 1 hi₁).map
      (ev K (fun _ : κ => n) r).toLinearMap *
      (submoduleDep_3 p (fun _ : κ => n) K 1 lo₂ ⊓ submoduleDep p (fun _ : κ => n) K 1 hi₂).map
          (ev K (fun _ : κ => n) r).toLinearMap ≤
      (submoduleDep_3 p (fun _ : κ => n) K 1 (lo₁ + lo₂) ⊓ submoduleDep p (fun _ : κ => n) K 1 (hi₁ + hi₂)).map
        (ev K (fun _ : κ => n) r).toLinearMap := by
    refine Submodule.mul_le.2 fun a ha b hb => ?_
    obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 ha
    obtain ⟨Q', hQ', rfl⟩ := Submodule.mem_map.1 hb
    refine Submodule.mem_map.2 ⟨Q * Q', Submodule.mem_inf.2 ⟨mulMemDep_4 (Submodule.mem_inf.1 hQ).1
      (Submodule.mem_inf.1 hQ').1, mulMemDep (Submodule.mem_inf.1 hQ).2
          (Submodule.mem_inf.1 hQ').2⟩, ?_⟩
    simp
  have h2 : submoduleDep p (fun _ : ι => n) K 1 e₁ * submoduleDep p (fun _ : ι => n) K 1 e₂ ≤
      submoduleDep p (fun _ : ι => n) K 1 (e₁ + e₂) :=
    Submodule.mul_le.2 fun a ha b hb => mulMemDep ha hb
  exact Submodule.mul_le.2 fun x hx y hy => Submodule.mul_mem_mul (h1 hx) (h2 hy)

theorem submoduleBound_29 {lo hi e lo' hi' e' : ℝ} (hl : lo' ≤ lo) (hh : hi ≤ hi') (he : e ≤ e') :
    submoduleInProof_285 K r lo hi e ≤ submoduleInProof_285 K r lo' hi' e' :=
  Submodule.mul_le.2 fun _ hx _ hy => Submodule.mul_mem_mul
    (Submodule.map_mono (inf_le_inf (submoduleDepBound_3 hl) (depBound hh)) hx) (depBound he hy)

theorem mulMemSubmodule_5 {lo hi e e' : ℝ} {x y : MatrixCoeffCarrier K n ι} (hx : x ∈ submoduleInProof_285 K r lo hi e)
    (hy : y ∈ submoduleDep p (fun _ : ι => n) K 1 e') : x * y ∈ submoduleInProof_285 K r lo hi (e + e') := by
  have h := Submodule.mul_mem_mul hx hy
  unfold submoduleInProof_285 at h ⊢
  rw [mul_assoc] at h
  exact (Submodule.mul_le.2 fun u hu w hw => Submodule.mul_mem_mul hu
    ((Submodule.mul_le.2 fun a ha b hb => mulMemDep ha hb :
      submoduleDep p (fun _ : ι => n) K 1 e * submoduleDep p (fun _ : ι => n) K 1 e' ≤
              submoduleDep p (fun _ : ι => n) K 1 (e + e')) hw)) h

theorem xMemSubmodule_7 {lo hi e : ℝ} {x : MatrixCoeffCarrier K n ι} (hl : lo ≤ 0) (hh : 0 ≤ hi)
    (hx : x ∈ submoduleDep p (fun _ : ι => n) K 1 e) : x ∈ submoduleInProof_285 K r lo hi e := by
  have h1 : (1 : MatrixCoeffCarrier K n ι) ∈ (submoduleDep_3 p (fun _ : κ => n) K 1 lo ⊓ submoduleDep p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap :=
    Submodule.mem_map.2 ⟨1, Submodule.mem_inf.2 ⟨depMemSubmoduleDep_6 hl, depMembership_2 hh⟩, by simp⟩
  have h := Submodule.mul_mem_mul h1 hx
  rw [one_mul] at h
  exact h

variable (K r) in
def mvPolynomialSubmodule_5 (c : ℝ) : WittVectorDegrees.MulCompatibleAddSubgroups (idealMvPowerSeries (MatrixCoeffCarrier K n ι) fun _ : ι => n) :=
  mvPolynomialInProof_29 p _ (fun γ s => submoduleInProof_285 K r (γ * arithmeticSubmoduleMatrix_31 p n - s) (γ * arithmeticSubmoduleMatrix_31 p n)
      (c * (γ * arithmeticSubmoduleMatrix_31 p n) - s))
    (xMemSubmodule_7 (by simp) (by simp) (depMembership_2 (by simp))) fun γ δ s t =>
      submoduleBound_35 (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)

theorem coeffIff_9 {c : ℝ} {γ : ℤ} {P : idealMvPowerSeries (MatrixCoeffCarrier K n ι) fun _ : ι => n} :
    P ∈ (mvPolynomialSubmodule_5 K r c).F γ ↔ ∀ J, P.coeff J ∈
      submoduleInProof_285 K r (γ * arithmeticSubmoduleMatrix_31 p n - asIdealEqP p 1 J) (γ * arithmeticSubmoduleMatrix_31 p n)
          (c * (γ * arithmeticSubmoduleMatrix_31 p n) - asIdealEqP p 1 J) := Iff.rfl

theorem pMembership_5 {c : ℝ} {γ δ : ℤ} {P : idealMvPowerSeries (MatrixCoeffCarrier K n ι) fun _ : ι => n}
    (hI : P ∈ (mvPolynomialSubmodule_2 p K n ι).F γ)
    (hT : P ∈ (mvPolynomialSubmoduleDep p K n ι).F δ) (hδ : (δ : ℝ) = c * γ) (hγ : 0 ≤ γ) : P ∈ (mvPolynomialSubmodule_5 K r c).F γ :=
  coeffIff_9.2 fun J => by
    by_cases h : (γ : ℝ) * arithmeticSubmoduleMatrix_31 p n ≤ asIdealEqP p 1 J
    · refine xMemSubmodule_7 (by linarith) (mul_nonneg (by exact_mod_cast hγ) valueNonneg_115) ?_
      have := coeffIff_8.1 hT J
      rwa [hδ, mul_assoc] at this
    · rw [xEqZero_21 (coeffIff_7.1 hI J) h]; exact zero_mem _

end outPrime

section surjectiveEqCoeff
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}

theorem wittVectorEqSubfield {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (φ : S →+* S')
    (hφ : ∀ a : K, φ (algebraMap K S a) = algebraMap K S' a) (x : α → WittVector p S)
    (P : MvPolynomial α (WittVector p K)) :
    WittVector.map φ (mvPolynomialWittVector p K x P) = mvPolynomialWittVector p K (fun a => WittVector.map φ (x a)) P := by
  have e : (WittVector.map φ).comp (mvPolynomialWittVector p K x) =
      mvPolynomialWittVector p K (fun a => WittVector.map φ (x a)) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) fun i => ?_
    · ext j
      simp [mvPolynomialWittVector, WittVector.map_coeff, hφ]
    · simp [mvPolynomialWittVector]
  exact RingHom.congr_fun e P

theorem coeffIdentity_97 {α S : Type} [CommRing S] [Algebra K S]
    {x x' : α → WittVector p S} {N : ℕ}
    (h : ∀ a, WittVector.truncate N (x a) = WittVector.truncate N (x' a))
    (P : MvPolynomial α (WittVector p K))
    {j : ℕ} (hj : j < N) : (mvPolynomialWittVector p K x P).coeff j = (mvPolynomialWittVector p K x' P).coeff j := by
  have e : (WittVector.truncate N).comp (mvPolynomialWittVector p K x) =
      (WittVector.truncate N).comp (mvPolynomialWittVector p K x') :=
    MvPolynomial.ringHom_ext (fun w => by simp [mvPolynomialWittVector]) fun i => by simpa [mvPolynomialWittVector] using h i
  exact DepWittVectorTheory.wittVectorIffCoeff.1 (RingHom.congr_fun e P) j hj

variable (p K n ι) in
def aevalIdentity_180 : Pt p ι (idealMvPowerSeries (MatrixCoeffCarrier K n ι) fun _ : ι => n) :=
  Pt.map (C : MatrixCoeffCarrier K n ι →+* idealMvPowerSeries (MatrixCoeffCarrier K n ι) fun _ : ι => n) (aevalIdentity p (fun _ : ι => n) K)

variable (p K n ι) in
def mvPolynomialElimInr_5 : Pt p ι (idealMvPowerSeries (MatrixCoeffCarrier K n ι) fun _ : ι => n) :=
  aevalIdentity_180 p K n ι + aevalIdentity p (fun _ : ι => n) (MatrixCoeffCarrier K n ι)

theorem aevalIdentityEqCoeff_4 (P : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j < n) :
    isRelPrimeBind p (fun _ : ι => n) K ((mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => n) K) P).coeff j) =
      (mvPolynomialWittVector p K (mvPolynomialElimInr_5 p K n ι) P).coeff j := by
  have h1 : isRelPrimeBind p (fun _ : ι => n) K ((mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => n) K) P).coeff j) =
      (WittVector.map (ev K (fun _ : ι => n) (mvPolynomialElimInr_5 p K n ι) :
          MatrixCoeffCarrier K n ι →+* idealMvPowerSeries (MatrixCoeffCarrier K n ι) fun _ : ι => n)
        (mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => n) K) P)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1, wittVectorEqSubfield _ (fun a => by simp)]
  exact coeffIdentity_97 (fun l => wittVectorIdentity_2 (mvPolynomialElimInr_5 p K n ι) l) P hj

theorem aevalIdentityEqWittVector_2 (P : MvPolynomial ι (WittVector p K)) :
    mvPolynomialWittVector p K (aevalIdentity_180 p K n ι) P =
      WittVector.map (C : MatrixCoeffCarrier K n ι →+* idealMvPowerSeries (MatrixCoeffCarrier K n ι) fun _ : ι => n)
          (mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => n) K) P) :=
  (wittVectorEqSubfield _ (fun a => (MvPolynomial.algebraMap_apply a).symm) _ P).symm

theorem coeffIffDegreeNonneg {m : ℕ} (a : WittVector p (idealMvPowerSeries (MatrixCoeffCarrier K n ι) fun _ : ι => n)) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialSubmodule_2 p K n ι) 0 m a := fun j _ => coeffIff_7.2 fun J => xMemSubmodule_3 (by
  have := degreeNonneg (p := p) (ω := 1) (fun _ => zero_le_one) J
  simpa using this)

omit [Fact p.Prime] in
theorem aevalIdentityGt_4 {m : ℕ} (hm : m < n) (l : ι) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialSubmodule_2 p K n ι) 1 m (aevalIdentity p (fun _ : ι => n) (MatrixCoeffCarrier K n ι) l) := fun j hj => by
  have hjn : j < n := lt_of_le_of_lt hj hm
  refine coeffIff_7.2 fun J => ?_
  classical
  rw [DepWittVectorTheory.aevalIdentityIdentity (dep := fun _ : ι => n) hjn, coeff_X]
  split_ifs with h
  · refine xMemSubmodule_3 ?_
    rw [← h, finsuppEqDep, inrIdentity_5]
    simp [DepWittVectorTheory.elimInrDep_4]
  · exact zero_mem _

theorem algebraMapMembership_17 (a : K) :
    algebraMap K (idealMvPowerSeries (MatrixCoeffCarrier K n ι) fun _ : ι => n) a ∈ (mvPolynomialSubmoduleDep p K n ι).F 0 := coeffIff_8.2 fun J => by
  classical
  rw [MvPolynomial.algebraMap_apply, coeff_C]
  split_ifs with h
  · rw [← h, depEqZero_4, MvPolynomial.algebraMap_eq]; exact depMembership_5 a (by simp)
  · exact zero_mem _

theorem aevalIdentity_247 {m : ℕ} (hm : m < n) (l : ι) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialSubmoduleDep p K n ι) 1 m (aevalIdentity_180 p K n ι l) :=
  fun j hj => by
    have hjn : j < n := lt_of_le_of_lt hj hm
    refine coeffIff_8.2 fun J => ?_
    classical
    simp only [aevalIdentity_180, Pt.map, WittVector.map_coeff,
        DepWittVectorTheory.aevalIdentityIdentity (dep := fun _ : ι => n) hjn]
    rw [coeff_C]
    split_ifs with h
    · rw [← h, depEqZero_4, sub_zero]
      refine depMembership_6 _ (le_of_eq ?_)
      rw [inrIdentity_5]; simp [DepWittVectorTheory.elimInrDep_4]
    · exact zero_mem _

theorem aevalIdentityGt_3 {m : ℕ} (hm : m < n) (l : ι) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialSubmoduleDep p K n ι) 1 m (aevalIdentity p (fun _ : ι => n) (MatrixCoeffCarrier K n ι) l) := fun j hj => by
  have hjn : j < n := lt_of_le_of_lt hj hm
  refine coeffIff_8.2 fun J => ?_
  classical
  rw [DepWittVectorTheory.aevalIdentityIdentity (dep := fun _ : ι => n) hjn, coeff_X]
  split_ifs with h
  · rw [← h, finsuppEqDep, inrIdentity_5]
    exact depMembership_2 (by simp [DepWittVectorTheory.elimInrDep_4])
  · exact zero_mem _

theorem aevalIdentity_427 {m : ℕ} (hm : m < n) (l : ι) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialSubmoduleDep p K n ι) 1 m (mvPolynomialElimInr_5 p K n ι l) :=
  (aevalIdentity_247 hm l).add (aevalIdentityGt_3 hm l)

theorem asSumMapSum {m : ℕ} {z : ι → WittVector p (idealMvPowerSeries (MatrixCoeffCarrier K n ι) fun _ : ι => n)}
    (hz : ∀ l, WittVectorDegrees.AnalyticAtCondition (mvPolynomialSubmoduleDep p K n ι) 1 m (z l)) (c : ℕ) (P : MvPolynomial ι (WittVector p K))
    (hP : P.totalDegree ≤ c) : WittVectorDegrees.AnalyticAtCondition (mvPolynomialSubmoduleDep p K n ι) c m (mvPolynomialWittVector p K z P) := by
  classical
  rw [P.as_sum, map_sum]
  refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun a ha => ?_
  rw [mvPolynomialWittVector, eval₂Hom_monomial]
  have h1 : WittVectorDegrees.AnalyticAtCondition (mvPolynomialSubmoduleDep p K n ι) 0 m (WittVector.map (algebraMap K _) (P.coeff a)) :=
    WittVectorDegrees.AnalyticAtCondition.coeffEqSupport (fun w => algebraMapMembership_17 w) (P.coeff a)
  have h2 := finsuppGtPow (m := m) a.support z (fun l => a l) (γ := 1) fun l _ => hz l
  refine (h1.mul h2).mono monotoneInProof_25 ?_
  have h3 : (∑ l ∈ a.support, a l) ≤ c := (le_totalDegree ha).trans hP
  have h4 : ((∑ l ∈ a.support, a l : ℕ) : ℤ) ≤ c := by exact_mod_cast h3
  linarith

theorem aevalIdentity_220 {m : ℕ} (hm : m < n) (P : MvPolynomial ι (WittVector p K)) :
    WittVectorDegrees.AnalyticAtCondition (mvPolynomialSubmodule_2 p K n ι) 1 m (mvPolynomialWittVector p K (mvPolynomialElimInr_5 p K n ι) P - mvPolynomialWittVector p K
        (aevalIdentity_180 p K n ι) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [mvPolynomialWittVector, eval₂Hom_C, sub_self]; exact WittVectorDegrees.AnalyticAtCondition.aevalIff
  | add P Q hP hQ => rw [map_add, map_add, add_sub_add_comm]; exact hP.add hQ
  | mul_X P l hP =>
    have e : mvPolynomialWittVector p K (mvPolynomialElimInr_5 p K n ι) (P * X l) - mvPolynomialWittVector p K (aevalIdentity_180 p K n ι) (P * X l) =
        mvPolynomialWittVector p K (mvPolynomialElimInr_5 p K n ι) P * aevalIdentity p (fun _ : ι => n) (MatrixCoeffCarrier K n ι) l +
          (mvPolynomialWittVector p K (mvPolynomialElimInr_5 p K n ι) P - mvPolynomialWittVector p K (aevalIdentity_180 p K n ι) P) * aevalIdentity_180 p K n
              ι l := by
      simp only [map_mul, mvPolynomialWittVector, eval₂Hom_X', mvPolynomialElimInr_5, Pi.add_apply]
      ring
    rw [e]
    exact (((coeffIffDegreeNonneg _).mul (aevalIdentityGt_4 hm l)).of_eqImpl (zero_add 1)).add
      ((hP.mul (coeffIffDegreeNonneg _)).of_eqImpl (add_zero 1))

theorem coeffMemSubmodule_2 {r : Pt p κ (MatrixCoeffCarrier K n ι)} (i : κ) {j : ℕ} (hj : j < n) {lo hi e : ℝ}
    (hl : lo ≤ (p : ℝ) ^ j * arithmeticSubmoduleMatrix_31 p n) (hh : (p : ℝ) ^ j * arithmeticSubmoduleMatrix_31 p n ≤ hi) (he : 0 ≤ e) :
    (r i).coeff j ∈ submoduleInProof_285 K r lo hi e := by
  have h1 : (r i).coeff j ∈ (submoduleDep_3 p (fun _ : κ => n) K 1 lo ⊓ submoduleDep p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap :=
    Submodule.mem_map.2 ⟨X (DepWittVectorTheory.elimInrDep_4 i j hj), Submodule.mem_inf.2
      ⟨depMemSubmoduleDep_14 _ (by rw [inrIdentity_5]; exact hl), depMembership_6 _ (by rw [inrIdentity_5]; exact hh)⟩, by
        exact depEqCoeff r _⟩
  have h := Submodule.mul_mem_mul h1 (depMembership_2 (p := p) (dep := fun _ : ι => n) (K := K)
      (ω := 1) he)
  rw [mul_one] at h
  exact h

theorem coeffMemPow_4 {r : Pt p κ (MatrixCoeffCarrier K n ι)} {c : ℝ} (hc : 0 ≤ c) (i : κ) {j : ℕ}
    (hj : j < n) :
    (C ((r i).coeff j) : idealMvPowerSeries (MatrixCoeffCarrier K n ι) fun _ : ι => n) ∈ (mvPolynomialSubmodule_5 K r c).F (1 * (p : ℤ) ^ j) :=
  coeffIff_9.2 fun J => by
    classical
    rw [coeff_C]
    split_ifs with h
    · rw [← h, depEqZero_4, sub_zero, sub_zero]
      exact coeffMemSubmodule_2 i hj (le_of_eq (by push_cast; ring)) (le_of_eq (by push_cast; ring))
        (mul_nonneg hc (mul_nonneg (by positivity) valueNonneg_115))
    · exact zero_mem _

theorem aevalIdentityMembership_10 (F : κ → MvPolynomial ι (WittVector p K)) (c : ℕ)
    (hF : ∀ i, (F i).totalDegree ≤ c)
    (i : κ) {j : ℕ} (hj : j < n) :
    isRelPrimeBind p (fun _ : ι => n) K ((mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => n) K) (F i)).coeff j) ∈
      (mvPolynomialSubmodule_5 K (fun i => mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => n) K) (F i)) c).F ((p : ℤ) ^ j) := by
  have hm : n - 1 < n := by omega
  have hjm : j ≤ n - 1 := by omega
  rw [aevalIdentityEqCoeff_4 _ hj]
  have hT : WittVectorDegrees.AnalyticAtCondition (mvPolynomialSubmoduleDep p K n ι) c (n - 1)
      (mvPolynomialWittVector p K (mvPolynomialElimInr_5 p K n ι) (F i) - mvPolynomialWittVector p K (aevalIdentity_180 p K n ι) (F i)) := by
    rw [sub_eq_add_neg]
    exact (asSumMapSum (aevalIdentity_427 hm) c _ (hF i)).add
      (asSumMapSum (aevalIdentity_247 hm) c _ (hF i)).existsCharZeroIsAlgClosed
  have hG : WittVectorDegrees.AnalyticAtCondition (mvPolynomialSubmodule_5 K (fun i => mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => n) K) (F i)) c) 1 (n - 1)
      (mvPolynomialWittVector p K (mvPolynomialElimInr_5 p K n ι) (F i) - mvPolynomialWittVector p K (aevalIdentity_180 p K n ι) (F i)) := fun j' hj' =>
    pMembership_5 (aevalIdentity_220 hm (F i) j' hj') (hT j' hj') (by push_cast; ring) (by positivity)
  have hY : WittVectorDegrees.AnalyticAtCondition (mvPolynomialSubmodule_5 K (fun i => mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => n) K) (F i)) c) 1 (n - 1)
      (mvPolynomialWittVector p K (aevalIdentity_180 p K n ι) (F i)) := fun j' hj' => by
    rw [aevalIdentityEqWittVector_2, WittVector.map_coeff]
    exact coeffMemPow_4 (r := fun i => mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => n) K) (F i))
        (Nat.cast_nonneg c) i
      (by omega)
  have h := (hY.add hG) j hjm
  have e : mvPolynomialWittVector p K (aevalIdentity_180 p K n ι) (F i) +
      (mvPolynomialWittVector p K (mvPolynomialElimInr_5 p K n ι) (F i) - mvPolynomialWittVector p K (aevalIdentity_180 p K n ι) (F i)) =
      mvPolynomialWittVector p K (mvPolynomialElimInr_5 p K n ι) (F i) := by abel
  rw [e, one_mul] at h
  exact h

theorem aevalIdentityMembership_9 (F : κ → MvPolynomial ι (WittVector p K)) (c : ℕ)
    (hF : ∀ i, (F i).totalDegree ≤ c)
    (a : ProjectiveVarietiesCondition fun _ : κ => n) :
    isRelPrimeBind p (fun _ : ι => n) K
            (ev K (fun _ : κ => n) (fun i => mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => n) K) (F i))
                (monomial a 1)) ∈
      (mvPolynomialSubmodule_5 K (fun i => mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => n) K) (F i)) c).F
        (∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2) := by
  rw [ev, aeval_monomial, map_one, one_mul, map_finsuppProd]
  simp only [map_pow]
  exact prodMemSum_2 _ a.support _ (fun v => a v) _ fun v _ =>
      aevalIdentityMembership_10 F c hF v.1.1 v.2

omit [Fact p.Prime] in
theorem finsuppIdentity_12 (a : ProjectiveVarietiesCondition fun _ : κ => n) :
    asIdealEqP p 1 a = ((∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2 : ℤ) : ℝ) * arithmeticSubmoduleMatrix_31 p n := by
  rw [asIdealEqP, Finsupp.weight_apply, Finsupp.sum]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [inrIdentity_5]
  simp only [Pi.one_apply, one_mul, nsmul_eq_mul]
  ring

theorem aevalIdentityMemSubmodule [Fintype ι] (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ)
    (t b : ℝ)
    (hF : ∀ i, (F i).totalDegree ≤ c) (I : ProjectiveVarietiesCondition fun _ : ι => n) (a : ProjectiveVarietiesCondition fun _ : κ => n)
    (addBoundCls : t ≤ asIdealEqP p 1 a)
    (hak : asIdealEqP p 1 a ≤ k) {B : MatrixCoeffCarrier K n ι} (hB : B ∈ submoduleDep p (fun _ : ι => n) K 1 b) :
    D p K I (ev K (fun _ : κ => n) (fun i => mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => n) K) (F i))
        (monomial a 1) * B) ∈
      submoduleInProof_285 K (fun i => mvPolynomialWittVector p K (aevalIdentity p (fun _ : ι => n) K) (F i)) (t - asIdealEqP p 1 I) k
          (b + c * k) := by
  classical
  rw [mulEqHasAntidiagonal]
  refine sum_mem fun x hx => ?_
  have hx' : asIdealEqP p 1 x.1 + asIdealEqP p 1 x.2 = asIdealEqP p 1 I := by
    rw [← addIdentity_99, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
  have h1 := coeffIff_9.1 (aevalIdentityMembership_9 F c hF a) x.1
  rw [← finsuppIdentity_12] at h1
  have h3 := mulMemSubmodule_5 h1 (depMembership x.2 hB)
  have hx1 : 0 ≤ asIdealEqP p 1 x.1 := degreeNonneg (ω := 1) (fun _ => zero_le_one) _
  have hx2 : 0 ≤ asIdealEqP p 1 x.2 := degreeNonneg (ω := 1) (fun _ => zero_le_one) _
  have hTotalDegreeLePow : (c : ℝ) * asIdealEqP p 1 a ≤ c * k := mul_le_mul_of_nonneg_left hak (Nat.cast_nonneg c)
  exact submoduleBound_29 (by linarith) hak (by linarith) h3

end surjectiveEqCoeff

end Arithmetic.WittVectorMethod.CharPElimination.HomMonomialMapFinsuppProdTheory

namespace Arithmetic.WittVectorMethod.CharPElimination
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.WittVectorMethod.RationalPointInProof HomMonomialMapFinsuppProdTheory

theorem primeCharP_9 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    MvPolynomialWittVectorCondition p K n := by
  intro p _ K _ _ n ι κ _ _ F c k t b I A hF hA
  classical
  refine Submodule.mul_induction_on hA (fun x hx y hy => ?_) fun x y hx hy => ?_
  · obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hx
    rw [Q.as_sum, map_sum, Finset.sum_mul, map_sum]
    refine sum_mem fun a ha => ?_
    have e : monomial a (Q.coeff a) = Q.coeff a • monomial a 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [e, map_smul, smul_mul_assoc, map_smul]
    exact Submodule.smul_mem _ _ (aevalIdentityMemSubmodule F c k t b hF I a
      (depIffSupport_3.1 (Submodule.mem_inf.1 hQ).1 a ha) (depIffSupport.1 (Submodule.mem_inf.1 hQ).2 a ha) hy)
  · rw [map_add]; exact add_mem hx hy

end Arithmetic.WittVectorMethod.CharPElimination
