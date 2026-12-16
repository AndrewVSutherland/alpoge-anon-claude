import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ExplicitBoundsCondition
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep

noncomputable section
namespace ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial.BinaryAevalXLeftTheory
open Arithmetic Arithmetic.Roth Arithmetic.Roth.Subspace
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem qMemDep_2 {x y : ℝ} {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K ω x) (h : x ≤ y) :
    Q ∈ submoduleDep p dep K ω y :=
  depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

theorem depBound {x y : ℝ} (h : x ≤ y) : submoduleDep p dep K ω x ≤ submoduleDep p dep K ω y :=
  fun _ hQ => qMemDep_2 hQ h

theorem depMembership_2 : (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω 0 := by
  simpa using powMemDep (Submodule.zero_mem (submoduleDep p dep K ω 0)) 0

theorem depMembership_5 {x : ℝ} (hx : 0 ≤ x) (c : K) : (C c : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω x := by
  rw [← mul_one (C c : idealMvPowerSeries K dep), ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (qMemDep_2 depMembership_2 hx)

theorem depBound_7 (x y : ℝ) : submoduleDep p dep K ω x * submoduleDep p dep K ω y ≤ submoduleDep p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => mulMemDep ha hb

theorem xMemMul {M M' N N' : Submodule K (idealMvPowerSeries K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : idealMvPowerSeries K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem mulMemDep_10 (M : Submodule K (idealMvPowerSeries K dep)) {x y : ℝ} {P Q : idealMvPowerSeries K dep}
    (hP : P ∈ M * submoduleDep p dep K ω x) (hQ : Q ∈ submoduleDep p dep K ω y) :
        P * Q ∈ M * submoduleDep p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * submoduleDep p dep K ω x * submoduleDep p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact xMemMul le_rfl (depBound_7 x y) h1

theorem mulMemDep_7 (M : Submodule K (idealMvPowerSeries K dep)) {x y : ℝ} {P Q : idealMvPowerSeries K dep}
    (hP : P ∈ submoduleDep p dep K ω x) (hQ : Q ∈ M * submoduleDep p dep K ω y) :
        P * Q ∈ M * submoduleDep p dep K ω (y + x) := by
  rw [mul_comm P Q]; exact mulMemDep_10 M hQ hP

theorem mulMemDep_8 (A B : Submodule K (idealMvPowerSeries K dep)) {x y : ℝ} {P Q : idealMvPowerSeries K dep}
    (hP : P ∈ A * submoduleDep p dep K ω x) (hQ : Q ∈ B * submoduleDep p dep K ω y) :
        P * Q ∈ (A * B) * submoduleDep p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * submoduleDep p dep K ω x * (B * submoduleDep p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact xMemMul le_rfl (depBound_7 x y) h1

theorem xMemDep (M : Submodule K (idealMvPowerSeries K dep)) {x y : ℝ} {P : idealMvPowerSeries K dep}
    (hP : P ∈ M * submoduleDep p dep K ω x)
    (h : x ≤ y) : P ∈ M * submoduleDep p dep K ω y :=
  xMemMul le_rfl (depBound h) hP

theorem xMemDep_2 (M : Submodule K (idealMvPowerSeries K dep)) {x : ℝ} (hx : 0 ≤ x) {P : idealMvPowerSeries K dep}
    (hP : P ∈ M) :
    P ∈ M * submoduleDep p dep K ω x := by
  simpa using Submodule.mul_mem_mul hP (qMemDep_2 (depMembership_2 (p := p) (ω := ω)) hx)

theorem prodMemDep {α : Type} (S : Finset α) (f : α → idealMvPowerSeries K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ submoduleDep p dep K ω (c i)) : ∏ i ∈ S, f i ∈ submoduleDep p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using depMembership_2
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mulMemDep (h j (Finset.mem_insert_self _ _))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem submoduleDepMembership_4 {α : Type} [DecidableEq α] (M : Submodule K (idealMvPowerSeries K dep))
    (A : α → Submodule K (idealMvPowerSeries K dep))
    (y : α → idealMvPowerSeries K dep) {a b c e β : ℝ} (hAddBound_15 : e + a ≤ β) (hBBound_7 : b ≤ β) (hCBound_5 : c ≤ β)
    (hA : ∀ i, A i ≤ submoduleDep p dep K ω e)
    (hy : ∀ i, y i ∈ A i * submoduleDep p dep K ω a ⊔ M * submoduleDep p dep K ω b) (hc : ∀ i, y i ∈ submoduleDep p dep K ω c)
    (S : Finset α) :
    (∏ i ∈ S, A i ≤ submoduleDep p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * submoduleDep p dep K ω (S.card * a) ⊔ M * submoduleDep p dep K ω
        (S.card * β) := by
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
    refine ⟨Submodule.mul_le.2 fun x hx z hz =>
        qMemDep_2 (mulMemDep (hA j hx) (hIhy hz)) (by push_cast; linarith), ?_⟩
    obtain ⟨x1, hx1, x2Impl, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨y1Impl, hy1, y2, hy2, hyyImpl⟩ := Submodule.mem_sup.1 (hy j)
    have hDepIdentity_7 : x1 ∈ submoduleDep p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v hvImpl => mulMemDep (hIhy hu) hvImpl) hx1
    have e1 : y j * (x1 + x2Impl) = y1Impl * x1 + y2 * x1 + y j * x2Impl := by rw [← hyyImpl]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_))
        (Submodule.mem_sup_right ?_)
    · exact xMemDep _ (mulMemDep_8 _ _ hy1 hx1) (by push_cast; linarith)
    · exact xMemDep _ (mulMemDep_10 M hy2 hDepIdentity_7)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left hAddBound_15 hn])
    · exact xMemDep _ (mulMemDep_7 M (hc j) hx2) (by push_cast; nlinarith)

theorem depMembership_11 {α : Type} [DecidableEq α] (M : Submodule K (idealMvPowerSeries K dep)) (x y : α → idealMvPowerSeries K dep)
    (b : ℝ) (c : α → ℝ) (S : Finset α) (hc : ∀ i ∈ S, 0 ≤ c i)
    (hxy : ∀ i ∈ S, x i - y i ∈ M * submoduleDep p dep K ω (b + c i))
    (hx : ∀ i ∈ S, x i ∈ submoduleDep p dep K ω (c i)) (hy : ∀ i ∈ S, y i ∈ submoduleDep p dep K ω (c i)) :
    ∏ i ∈ S, x i - ∏ i ∈ S, y i ∈ M * submoduleDep p dep K ω (b + ∑ i ∈ S, c i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have hS : ∀ i ∈ S, i ∈ insert j S := fun i hi => Finset.mem_insert_of_mem hi
    have hjSImpl : j ∈ insert j S := Finset.mem_insert_self _ _
    have ih' := ih (fun i hi => hc i (hS i hi)) (fun i hi => hxy i (hS i hi))
        (fun i hi => hx i (hS i hi))
      (fun i hi => hy i (hS i hi))
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have e1 : x j * ∏ i ∈ S, x i - y j * ∏ i ∈ S, y i =
        x j * (∏ i ∈ S, x i - ∏ i ∈ S, y i) + (x j - y j) * ∏ i ∈ S, y i := by ring
    rw [e1]
    refine add_mem ?_ ?_
    · exact xMemDep _ (mulMemDep_7 M (hx j hjSImpl) ih') (by linarith)
    · exact xMemDep _ (mulMemDep_10 M (hxy j hjSImpl)
        (prodMemDep S y c fun i hi => hy i (hS i hi))) (by linarith)

theorem powMemDep_3 (M : Submodule K (idealMvPowerSeries K dep)) {x y : idealMvPowerSeries K dep} {b c : ℝ} (hc0 : 0 ≤ c)
    (hxy : x - y ∈ M * submoduleDep p dep K ω b) (hx : x ∈ submoduleDep p dep K ω c) (hy : y ∈ submoduleDep p dep K ω c)
    (n : ℕ) :
    x ^ n - y ^ n ∈ M * submoduleDep p dep K ω (b + n * c) := by
  have key := depMembership_11 M (fun _ : ℕ => x) (fun _ => y) b (fun _ => c) (Finset.range n)
    (fun _ _ => hc0) (fun _ _ => xMemDep M hxy (by linarith)) (fun _ _ => hx)
        (fun _ _ => hy)
  simpa [Finset.prod_const, Finset.card_range, Finset.sum_const, nsmul_eq_mul] using key

end degrees

section forms
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem aevalMemDep_2 (M : Submodule K (idealMvPowerSeries K dep)) (x y : Fin 2 → idealMvPowerSeries K dep) {b c : ℝ}
    (hc : 0 ≤ c)
    (hxy : ∀ j, x j - y j ∈ M * submoduleDep p dep K ω b) (hx : ∀ j, x j ∈ submoduleDep p dep K ω c)
    (hy : ∀ j, y j ∈ submoduleDep p dep K ω c) (h : MvPolynomial (Fin 2) K) {δ : ℕ}
    (hδ : h.totalDegree ≤ δ) :
    aeval x h - aeval y h ∈ M * submoduleDep p dep K ω (b + δ * c) := by
  classical
  rw [h.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, aeval_monomial, ← mul_sub, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have key := depMembership_11 M (fun j => x j ^ s j) (fun j => y j ^ s j) b
      (fun j => (s j : ℝ) * c)
    Finset.univ (fun j _ => mul_nonneg (Nat.cast_nonneg _) hc)
    (fun j _ => powMemDep_3 M hc (hxy j) (hx j) (hy j) (s j)) (fun j _ => powMemDep (hx j) (s j))
    (fun j _ => powMemDep (hy j) (s j))
  refine xMemDep M key ?_
  have hs' : (∑ j, s j : ℕ) ≤ δ := by
    have := le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hδ
  have hs'' : (∑ j, (s j : ℝ)) ≤ δ := by exact_mod_cast hs'
  rw [← Finset.sum_mul]
  nlinarith

theorem aevalEqAlgebraMap_3 {S : Type} [CommRing S] [Algebra K S]
    {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) (g : S) (v : Fin 2 → S) : aeval (fun j => g * v j) h =
        g ^ δ * aeval v h := by
  classical
  rw [h.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have h1 := hh (mem_support_iff.1 hs)
  have h2 : ∑ j, s j = δ := by
    rw [← h1, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp
  rw [h2]
  ring

def mvPolynomialInProof_46 (j : K) (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  aeval ![X 0, X 1 - C j * X 0] h

theorem aevalIdentity_84 {S : Type} [CommRing S] [Algebra K S] (j : K) (h : MvPolynomial (Fin 2) K)
    (v : Fin 2 → S) :
    aeval v (mvPolynomialInProof_46 j h) = aeval ![v 0, v 1 - algebraMap K S j * v 0] h := by
  rw [mvPolynomialInProof_46, ← AlgHom.comp_apply, comp_aeval]
  have e : (fun i => aeval v ((![X 0, X 1 - C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) i)) =
      ![v 0, v 1 - algebraMap K S j * v 0] := by
    funext i
    fin_cases i <;> simp [Algebra.smul_def]
  rw [e]

theorem mvPolynomialNeZero_8 (j : K) {h : MvPolynomial (Fin 2) K} (hh : h ≠ 0) :
    mvPolynomialInProof_46 j h ≠ 0 := by
  intro h0
  apply hh
  have e := congrArg (aeval (![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K)) h0
  rw [aevalIdentity_84, map_zero] at e
  have e2 : (![(![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) 0,
      (![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) 1 -
        algebraMap K (MvPolynomial (Fin 2) K)
            j * (![X 0, X 1 + C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K) 0] :
        Fin 2 → MvPolynomial (Fin 2) K) = X := by
    funext i
    fin_cases i <;> simp [algebraMap_eq]
  rw [e2, aeval_X_left, AlgHom.id_apply] at e
  exact e

theorem mvPolynomialIsHomogeneous_5 (j : K) {h : MvPolynomial (Fin 2) K} {δ : ℕ}
    (hh : h.IsHomogeneous δ) :
    (mvPolynomialInProof_46 j h).IsHomogeneous δ := by
  have hg : ∀ i, ((![X 0, X 1 - C j * X 0] : Fin 2 → MvPolynomial (Fin 2) K)
      i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · simpa using isHomogeneous_X K (0 : Fin 2)
    · have h1 : (C j * X 0 : MvPolynomial (Fin 2) K).IsHomogeneous 1 := by
        simpa using (isHomogeneous_C (Fin 2) j).mul (isHomogeneous_X K (0 : Fin 2))
      simpa [sub_eq_add_neg] using (isHomogeneous_X K (1 : Fin 2)).add h1.neg
  have := hh.eval₂ (algebraMap K (MvPolynomial (Fin 2) K)) _ (fun r => isHomogeneous_C (Fin 2) r) hg
  rw [one_mul] at this
  rw [mvPolynomialInProof_46, aeval_def]
  exact this

end forms

section existsMatrixDiagonal
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

theorem depMembership_4 {K : Type} [Field K] {κ : Type} [Fintype κ] [DecidableEq κ] (n : ℕ) (l : κ) :
    grpOver p (fun _ : κ => n + 1) K (X l) ∈ submoduleDep p (fun _ : κ => n + 1) K 1 1 := by
  simpa using SigDepTheory.qMemSubmoduleDep (grpOverMemSubmoduleDep (p := p) (K := K) (dep := fun _ : κ => n + 1)
    (fun _ => by omega) (isHomogeneous_X K l))

theorem grpOverMemSubmoduleDep_5 {K : Type} [Field K] {κ : Type} [Fintype κ] [DecidableEq κ]
    (n : ℕ) (l : κ)
    (e : ℕ) : grpOver p (fun _ : κ => n + 1) K (X l) ^ e ∈ submoduleDep p (fun _ : κ => n + 1) K 1 e := by
  simpa using powMemDep (depMembership_4 (p := p) (K := K) n l) e

theorem subfieldMemSubmoduleDep_24 (i : Fin d) (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p))
    {P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin N => explicitBounds_10 N q t + 1} {γ : ℝ} (hP : P ∈ submoduleDep_2 p _ _ 1 γ) :
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : Fin N => explicitBounds_10 N q t + 1) (subfieldInProof_37 p N q d (explicitBounds_10 N q t + 1) i a) P ∈
      submoduleDep p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) 1 γ := by
  have hz : ∀ j, WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
      (explicitBounds_10 N q t + 1) Finset.univ) 1 (explicitBounds_10 N q t) (subfieldInProof_37 p N q d (explicitBounds_10 N q t + 1) i a j) := by
    intro j
    refine WittVectorDegrees.AnalyticAtCondition.mprInProof fun b _ => ?_
    have h1 : WittVectorDegrees.AnalyticAtCondition (depInProof_4 p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
        (explicitBounds_10 N q t + 1) Finset.univ) 0 (explicitBounds_10 N q t)
        (WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p)
          fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (a b)) := fun j' _ => by
      rw [WittVector.map_coeff, zero_mul]
      exact SigDepTheory.algebraMapMemDep _
    have h2 := depMembership_3 (p := p) (K := ResidueGeometry.PrimeFieldClosure p)
      (dep := fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (n := explicitBounds_10 N q t + 1) Finset.univ
      (InrCarrier.y b j, i) (explicitBounds_10 N q t)
    exact (h1.mul h2).of_eqImpl (by simp)
  simpa using SigDepTheory.depMemSubmoduleDep (fun _ => le_rfl) hz (SigDepTheory.qMemSubmoduleDep hP)

theorem subfieldMemSubmoduleDep_19 (i : Fin d) (a : Fin (N - 1) → WittVector p (ResidueGeometry.PrimeFieldClosure p))
    {P : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin N => explicitBounds_10 N q t + 1} {γ : ℝ} (hP : P ∈ submoduleDep_2 p _ _ 1 γ) :
    subfieldInProof_10 p N q d t (explicitBounds_10 N q t + 1) i a P ∈
      submoduleDep p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p) 1 (explicitBounds_8 N q d t + γ) :=
  mulMemDep (grpOverMemSubmoduleDep_5 (explicitBounds_10 N q t) _ _) (subfieldMemSubmoduleDep_24 i a hP)

end existsMatrixDiagonal

section product
variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

theorem prodMemSubmoduleSubfield (hd : 1 ≤ d) (σ : Fin d → (R →+* WittVector p (ResidueGeometry.PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (finiteIndexInProof_15 : Fin d → Fin q) (M M₀ : ℤ) (jjImpl : ℕ) (j₁ j₂ : Fin N)
    (c : Fin d → Fin N → ℝ) (h' : ℝ) {DsImpl : ℝ} (hDs : 0 ≤ DsImpl)
    (hk1Impl : (d : ℝ) * explicitBounds_35 N q d t ≤ primeWittVector N q d t u)
    (hk2Impl : (d : ℝ) * (explicitBounds_8 N q d t + explicitBounds_35 N q d t) ≤ primeWittVector N q d t u)
    (x r : Fin d → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1)
    (hr1 : ∀ i, r i ∈ submoduleDep p _ _ 1 (explicitBounds_35 N q d t))
    (hr2Impl : ∀ i, r i ∈ submoduleDep p _ _ (fun x => inlInr_25 N q d t c h' x.1) (explicitBounds_19 N q d t u h' 0 / d))
    (hxr : ∀ i, x i - r i ∈ submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t + 1) (primeWittVector N q d t u)
          (subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1)) * submoduleDep p _ _ 1 (explicitBounds_35 N q d t))
    (hxd : ∀ i, x i ∈ (Submodule.span (ResidueGeometry.PrimeFieldClosure p)
        {grpOver p _ (ResidueGeometry.PrimeFieldClosure p) (X (InrCarrier.existsMatrixTrace, i)) ^ explicitBounds_8 N q d t} ⊔
        submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t + 1) (primeWittVector N q d t u)
          (subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1))) * submoduleDep p _ _ 1 (explicitBounds_35 N q d t))
    (hxg : ∀ i, x i ∈ submoduleDep p _ _ 1 (explicitBounds_8 N q d t + DsImpl)) :
    ∏ i, x i ∈ (submoduleSubfield_21 p N q d σ (explicitBounds_10 N q t + 1) (primeWittVector N q d t u) (mvPolynomialInProof_102 N q d t R B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂)
          (inlInr_25 N q d t c h') (explicitBounds_19 N q d t u h') (explicitBounds_18 N q d t u) 1 ⊔
        submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t + 1) (primeWittVector N q d t u)
          (subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1))) *
        submoduleDep p _ _ 1 (d * (explicitBounds_8 N q d t + DsImpl + explicitBounds_35 N q d t)) := by
  classical
  have hT0Impl : (0 : ℝ) ≤ explicitBounds_8 N q d t := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ explicitBounds_35 N q d t := Nat.cast_nonneg _
  have hd0Impl : (d : ℝ) ≠ 0 := by have : 0 < d := hd; positivity
  have hA : ∀ i : Fin d, Submodule.span (ResidueGeometry.PrimeFieldClosure p)
      {grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
          (X (InrCarrier.existsMatrixTrace, i)) ^ explicitBounds_8 N q d t} ≤
        submoduleDep p _ _ 1 (explicitBounds_8 N q d t : ℝ) := by
    intro i
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact grpOverMemSubmoduleDep_5 (explicitBounds_10 N q t) _ (explicitBounds_8 N q d t)
  have hy : ∀ i, r i ∈ Submodule.span (ResidueGeometry.PrimeFieldClosure p)
      {grpOver p (fun _ : InrCarrier N q d × Fin d => explicitBounds_10 N q t + 1) (ResidueGeometry.PrimeFieldClosure p)
          (X (InrCarrier.existsMatrixTrace, i)) ^ explicitBounds_8 N q d t} *
        submoduleDep p _ _ 1 (explicitBounds_35 N q d t : ℝ) ⊔ (submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t + 1) (primeWittVector N q d t u)
                (subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1))) * submoduleDep p _ _ 1
                (explicitBounds_35 N q d t : ℝ) := by
    intro i
    have h1 := hxd i
    rw [Submodule.sup_mul] at h1
    have e : r i = x i - (x i - r i) := by ring
    rw [e]
    exact sub_mem h1 (Submodule.mem_sup_right (hxr i))
  have key := (submoduleDepMembership_4 (submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t + 1) (primeWittVector N q d t u)
      (subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1))) _ r (a := (explicitBounds_35 N q d t : ℝ))
          (b := (explicitBounds_35 N q d t : ℝ)) (c := (explicitBounds_35 N q d t : ℝ)) (e := (explicitBounds_8 N q d t : ℝ))
              (β := (explicitBounds_8 N q d t : ℝ) + (explicitBounds_35 N q d t : ℝ)) le_rfl
    (by linarith) (by linarith) hA hy hr1 Finset.univ).2
  rw [Finset.card_univ, Fintype.card_fin, Submodule.prod_span_singleton, Finset.prod_pow] at key
  have hZImpl : ∏ i, r i ∈ submoduleSubfield_21 p N q d σ (explicitBounds_10 N q t + 1) (primeWittVector N q d t u)
      (mvPolynomialInProof_102 N q d t R B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂)
          (inlInr_25 N q d t c h') (explicitBounds_19 N q d t u h') (explicitBounds_18 N q d t u) 1 := by
    simp only [submoduleSubfield_21, null, bot_sup_eq, sup_bot_eq]
    refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, Submodule.mem_iInf _ |>.2 fun _ => ?_⟩
    · exact qMemDep_2 (prodMemDep _ _ (fun _ => (explicitBounds_35 N q d t : ℝ)) fun i _ => hr1 i)
          (by simpa using hk1Impl)
    · refine qMemDep_2 (prodMemDep _ _ (fun _ => explicitBounds_19 N q d t u h' 0 / d) fun i _ => hr2Impl i) ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by field_simp)
    · exact SetLike.le_def.1 (sup_le
        (Submodule.mul_le.2 fun u hu v hvImpl =>
          Submodule.mul_mem_mul (Submodule.mem_sup_left hu) (depBound hk1Impl hvImpl))
        (Submodule.mul_le.2 fun u hu v hvImpl =>
          Submodule.mul_mem_mul (Submodule.mem_sup_right hu) (depBound hk2Impl hvImpl))) key
  have hdiff := depMembership_11 (submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) (explicitBounds_10 N q t + 1) (primeWittVector N q d t u)
      (subfieldInProof_17 p N q d t σ B finiteIndexInProof_15 M M₀ jjImpl j₁ j₂ (explicitBounds_10 N q t + 1))) x r 0
          (fun _ => (explicitBounds_8 N q d t : ℝ) + DsImpl + (explicitBounds_35 N q d t : ℝ)) Finset.univ (fun _ _ => by linarith)
    (fun i _ => xMemDep _ (hxr i) (by linarith))
        (fun i _ => qMemDep_2 (hxg i) (by linarith))
    (fun i _ => qMemDep_2 (hr1 i) (by linarith))
  have e : ∏ i, x i = (∏ i, x i - ∏ i, r i) + ∏ i, r i := by ring
  rw [e]
  refine add_mem ?_ ?_
  · exact xMemMul le_sup_right (depBound (le_of_eq (by
      rw [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))) hdiff
  · exact xMemDep_2 _ (mul_nonneg (Nat.cast_nonneg _) (by linarith))
        (Submodule.mem_sup_left hZImpl)

end product

section binary
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {d : ℕ}

theorem mvPolynomialMemSubmoduleDep {HasDerivAtCondition : Type} (V : Submodule K (idealMvPowerSeries K dep)) (adm : HasDerivAtCondition → Prop)
    (ψ : Fin d → idealMvPowerSeries K dep)
    (x : Fin d → HasDerivAtCondition → idealMvPowerSeries K dep) (ValuationCondition : Fin d → Set (MvPolynomial (Fin 2) K))
    (form : Fin d → MvPolynomial (Fin 2) K → idealMvPowerSeries K dep) {δ₀ b : ℝ}
    (h0 : ∀ ch : Fin d → HasDerivAtCondition, (∀ i, adm (ch i)) → ∏ i, ψ i * x i (ch i) ∈ V * submoduleDep p dep K 1 δ₀)
    (hNeInProof : ∃ c, adm c) (submoduleDep_17 : ∀ i (nonUnitalSubalgebra : Submodule K (idealMvPowerSeries K dep)), (∀ c, adm c → x i c ∈ nonUnitalSubalgebra) →
      ∃ h ∈ ValuationCondition i, form i h ∈ nonUnitalSubalgebra * submoduleDep p dep K 1 b) :
    ∃ h : Fin d → MvPolynomial (Fin 2) K, (∀ i, h i ∈ ValuationCondition i) ∧
      ∏ i, ψ i * form i (h i) ∈ V * submoduleDep p dep K 1 (δ₀ + d * b) := by
  classical
  have key : ∀ s : Finset (Fin d), ∃ h : Fin d → MvPolynomial (Fin 2) K, (∀ i ∈ s, h i ∈ ValuationCondition i) ∧
      ∀ ch : Fin d → HasDerivAtCondition, (∀ i, adm (ch i)) →
        ∏ i, ψ i * (if i ∈ s then form i (h i) else x i (ch i)) ∈ V * submoduleDep p dep K 1
            (δ₀ + s.card * b) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, fun ch hch => by simpa using h0 ch hch⟩
    | insert j s hj ih =>
      obtain ⟨h, hg, hh⟩ := ih
      let f : (Fin d → HasDerivAtCondition) → Fin d → idealMvPowerSeries K dep :=
          fun ch i => if i ∈ s then form i (h i) else x i (ch i)
      let coef : (Fin d → HasDerivAtCondition) → idealMvPowerSeries K dep := fun ch => ψ j * ∏ i ∈ Finset.univ.erase j, ψ i * f ch i
      have hsplit : ∀ (ch : Fin d → HasDerivAtCondition) (z : idealMvPowerSeries K dep) (g : Fin d → idealMvPowerSeries K dep),
          (∀ i, i ≠ j → g i = f ch i) → g j = z → ∏ i, ψ i * g i = coef ch * z := by
        intro ch z g hgi hgjImpl
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hgjImpl]
        have e : ∏ i ∈ Finset.univ.erase j, ψ i * g i = ∏ i ∈ Finset.univ.erase j, ψ i * f ch i :=
          Finset.prod_congr rfl fun i hi => by rw [hgi i (Finset.ne_of_mem_erase hi)]
        rw [e]
        simp only [coef]
        ring
      let nonUnitalSubalgebra : Submodule K (idealMvPowerSeries K dep) := ⨅ (ch : Fin d → HasDerivAtCondition) (_ : ∀ i, adm (ch i)),
        (V * submoduleDep p dep K 1 (δ₀ + s.card * b)).comap (LinearMap.mulLeft K (coef ch))
      have hNN : ∀ c, adm c → x j c ∈ nonUnitalSubalgebra := by
        intro c hc
        refine Submodule.mem_iInf _ |>.2 fun ch => Submodule.mem_iInf _ |>.2 fun hch => ?_
        rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
        have h1 := hh (Function.update ch j c) fun i => by
          by_cases hi : i = j
          · subst hi; simpa using hc
          · rw [Function.update_of_ne hi]; exact hch i
        rwa [hsplit ch (x j c) (fun i => if i ∈ s then form i (h i) else x i
            (Function.update ch j c i))
          (fun i hi => by simp only [f, Function.update_of_ne hi]) (by simp [hj])] at h1
      obtain ⟨castGt_2, hOrderEqBy, hjm⟩ := submoduleDep_17 j nonUnitalSubalgebra hNN
      refine ⟨Function.update h j castGt_2, fun i hi => ?_, fun ch hch => ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · simpa using hOrderEqBy
        · have hij : i ≠ j := fun e => hj (e ▸ hi)
          rw [Function.update_of_ne hij]; exact hg i hi
      · rw [hsplit ch (form j castGt_2) _ (fun i hi => by
            by_cases his : i ∈ s
            · simp [f, his, Function.update_of_ne hi]
            · simp [f, his, hi]) (by simp)]
        have hle : nonUnitalSubalgebra * submoduleDep p dep K 1 b ≤
            (V * submoduleDep p dep K 1 (δ₀ + (insert j s).card * b)).comap
                (LinearMap.mulLeft K (coef ch)) := by
          refine Submodule.mul_le.2 fun n hn w hw => ?_
          rw [Submodule.mem_comap, LinearMap.mulLeft_apply, ← mul_assoc]
          have hn' := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hn ch) hch
          rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at hn'
          refine xMemDep _ (mulMemDep_10 V hn' hw) ?_
          rw [Finset.card_insert_of_notMem hj]
          push_cast
          linarith
        exact hle hjm
  obtain ⟨h, hg, hh⟩ := key Finset.univ
  refine ⟨h, fun i => hg i (Finset.mem_univ i), ?_⟩
  obtain ⟨c0, hc0⟩ := hNeInProof
  simpa using hh (fun _ => c0) fun _ => hc0
end binary

section pair
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem aevalMemDep (x : Fin 2 → idealMvPowerSeries K dep) {c : ℝ} (hc : 0 ≤ c) (hx : ∀ j, x j ∈ submoduleDep p dep K ω c)
    (h : MvPolynomial (Fin 2) K) {δ : ℕ} (hδ : h.totalDegree ≤ δ) :
        aeval x h ∈ submoduleDep p dep K ω (δ * c) := by
  classical
  rw [h.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (qMemDep_2 (prodMemDep _ _ (fun j => (s j : ℝ) * c)
    fun j _ => powMemDep (hx j) (s j)) ?_)
  have hs' : (∑ j, s j : ℕ) ≤ δ := by
    have := le_totalDegree hs
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hδ
  have hs'' : (∑ j, (s j : ℝ)) ≤ δ := by exact_mod_cast hs'
  rw [← Finset.sum_mul]
  nlinarith

theorem grpOverMemSubmoduleDep_4 [Fintype ι] [DecidableEq ι] (m N : ℕ) (y : Fin (N - 1) → Fin N → ι)
    (j : Fin N) :
    grpOver p (fun _ : ι => m + 1) K (mvPolynomialInProof_38 K y j) ∈ submoduleDep p (fun _ : ι => m + 1) K 1
            ((N - 1 : ℕ) : ℝ) := by
  have e : grpOver p (fun _ : ι => m + 1) K (mvPolynomialInProof_38 K y j) = (-1) ^ (j : ℕ) *
      (Matrix.of fun b i : Fin (N - 1) => grpOver p (fun _ : ι => m + 1) K
          (X (y b (inrCarrier j i)))).det := by
    simp only [mvPolynomialInProof_38, map_mul, map_pow, map_neg, map_one, AlgHom.map_det]
    congr 2
  rw [e]
  have h1 : ((-1) ^ (j : ℕ) : idealMvPowerSeries K fun _ : ι => m + 1) ∈ submoduleDep p _ K 1 0 := by
    simpa using powMemDep (neg_mem (depMembership_2 (p := p) (ω := (1 : ι → ℝ))
        (dep := fun _ : ι => m + 1)
      (K := K))) (j : ℕ)
  have h2 : (Matrix.of fun b i : Fin (N - 1) =>
      grpOver p (fun _ : ι => m + 1) K (X (y b (inrCarrier j i)))).det ∈
      submoduleDep p _ K 1 ((N - 1 : ℕ) : ℝ) := by
    rw [Matrix.det_apply]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [Units.smul_def]
    refine Submodule.smul_of_tower_mem _ _ ?_
    have := prodMemDep (p := p) (ω := 1) Finset.univ
      (fun i : Fin (N - 1) => (Matrix.of fun b i : Fin (N - 1) =>
        grpOver p (fun _ : ι => m + 1) K (X (y b (inrCarrier j i)))) (s i) i) (fun _ => 1)
      (fun i _ => depMembership_4 (p := p) (K := K) m _)
    simpa using this
  simpa using mulMemDep h1 h2

end pair

end ExplicitBounds.SubspaceTheorem.WittAuxiliaryPolynomial.BinaryAevalXLeftTheory
