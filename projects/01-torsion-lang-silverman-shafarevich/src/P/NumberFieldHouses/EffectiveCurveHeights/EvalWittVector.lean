import P.NumberFieldHouses.EffectiveCurveHeights.WittVectorLam
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep

noncomputable section
namespace Arithmetic.D
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SigDepTheory (elimInrDep_2 wittVectorEqAevalIdentity renameMemSubmoduleDep finsuppIdentity_5)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

abbrev arithmeticInProof_34 (d : ℕ) : Fin 5 × Fin d → ℕ := fun _ => 2

def renameDep (K : Type) [CommRing K] {d : ℕ} (i : Fin d) : idealMvPowerSeries K notAlgebraicIndependent →ₐ[K] idealMvPowerSeries K (arithmeticInProof_34 d) :=
  rename (elimInrDep_2 (fun l : Fin 5 => (l, i)) (naturalInProof_37 := notAlgebraicIndependent) (dep := arithmeticInProof_34 d) fun _ => rfl)

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

theorem qMemDep_2 {x y : ℝ} {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K ω x) (h : x ≤ y) : Q ∈ submoduleDep p dep K ω y :=
  depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

theorem depBound {x y : ℝ} (h : x ≤ y) : submoduleDep p dep K ω x ≤ submoduleDep p dep K ω y := fun _ hQ => qMemDep_2 hQ h

theorem depMembership_2 : (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω 0 := by
  simpa using powMemDep (Submodule.zero_mem (submoduleDep p dep K ω 0)) 0

theorem depBound_7 (x y : ℝ) : submoduleDep p dep K ω x * submoduleDep p dep K ω y ≤ submoduleDep p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => mulMemDep ha hb

theorem xMemMul {M M' N N' : Submodule K (idealMvPowerSeries K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : idealMvPowerSeries K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  Submodule.mul_le.2 (fun _ ha _ hb => Submodule.mul_mem_mul (hM ha) (hN hb)) hx

theorem mulMemDep_10 (M : Submodule K (idealMvPowerSeries K dep)) {x y : ℝ} {P Q : idealMvPowerSeries K dep}
    (hP : P ∈ M * submoduleDep p dep K ω x) (hQ : Q ∈ submoduleDep p dep K ω y) : P * Q ∈ M * submoduleDep p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * submoduleDep p dep K ω x * submoduleDep p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact xMemMul le_rfl (depBound_7 x y) h1

theorem mulMemDep_7 (M : Submodule K (idealMvPowerSeries K dep)) {x y : ℝ} {P Q : idealMvPowerSeries K dep}
    (hP : P ∈ submoduleDep p dep K ω x) (hQ : Q ∈ M * submoduleDep p dep K ω y) : P * Q ∈ M * submoduleDep p dep K ω (y + x) := by
  rw [mul_comm P Q]; exact mulMemDep_10 M hQ hP

theorem mulMemDep_8 (A B : Submodule K (idealMvPowerSeries K dep)) {x y : ℝ} {P Q : idealMvPowerSeries K dep}
    (hP : P ∈ A * submoduleDep p dep K ω x) (hQ : Q ∈ B * submoduleDep p dep K ω y) : P * Q ∈ (A * B) * submoduleDep p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * submoduleDep p dep K ω x * (B * submoduleDep p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact xMemMul le_rfl (depBound_7 x y) h1

theorem xMemDep (M : Submodule K (idealMvPowerSeries K dep)) {x y : ℝ} {P : idealMvPowerSeries K dep} (hP : P ∈ M * submoduleDep p dep K ω x)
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

theorem qMemSubmoduleDep_9 {c γ : ℝ} (hc : 0 ≤ c) {Q : idealMvPowerSeries K dep} (hQ : Q ∈ submoduleDep p dep K ω γ) :
    Q ∈ submoduleDep p dep K (fun l => c * ω l) (c * γ) := by
  refine depIffSupport.2 fun a ha => ?_
  have h1 := depIffSupport.1 hQ a ha
  have e : asIdealEqP p (fun l => c * ω l) a = c * asIdealEqP p ω a := by
    simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h1 hc

theorem submoduleDepMembership_4 {α : Type} [DecidableEq α] (M : Submodule K (idealMvPowerSeries K dep)) (A : α → Submodule K (idealMvPowerSeries K dep))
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
    refine ⟨Submodule.mul_le.2 fun x hx z hz => qMemDep_2 (mulMemDep (hA j hx) (hIhy hz)) (by push_cast; linarith), ?_⟩
    obtain ⟨x1, hx1, x2Impl, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨y1Impl, hy1, y2, hy2, hyyImpl⟩ := Submodule.mem_sup.1 (hy j)
    have hDepIdentity_7 : x1 ∈ submoduleDep p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v hvImpl => mulMemDep (hIhy hu) hvImpl) hx1
    have e1 : y j * (x1 + x2Impl) = y1Impl * x1 + y2 * x1 + y j * x2Impl := by rw [← hyyImpl]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)) (Submodule.mem_sup_right ?_)
    · exact xMemDep _ (mulMemDep_8 _ _ hy1 hx1) (by push_cast; linarith)
    · exact xMemDep _ (mulMemDep_10 M hy2 hDepIdentity_7)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left hAddBound_15 hn])
    · exact xMemDep _ (mulMemDep_7 M (hc j) hx2) (by push_cast; nlinarith)

end degrees

section rename
variable {p : ℕ} {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ} {naturalInProof_37 : κ → ℕ}
  {S : Type} [CommRing S] [Algebra K S]

theorem depIdentity_25 (φ : κ → ι) (h : ∀ k, naturalInProof_37 k = dep (φ k)) (z : Pt p ι S) :
    ev K naturalInProof_37 (fun k => z (φ k)) = (ev K dep z).comp (rename (elimInrDep_2 φ h)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, rename_X, depEqCoeff, depEqCoeff]
  rfl

theorem renameMemDep_2 (φ : κ → ι) (h : ∀ k, naturalInProof_37 k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ} {Q : idealMvPowerSeries K naturalInProof_37}
    (hQ : Q ∈ submoduleDep_3 p naturalInProof_37 K (fun k => ω (φ k)) γ) : rename (elimInrDep_2 φ h) Q ∈ submoduleDep_3 p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  show γ ≤ asIdealEqP p ω _
  rw [finsuppIdentity_5]
  exact hQ (mem_support_iff.2 hb)

end rename

section conj
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d : ℕ}

omit [Fact p.Prime] in
theorem aevalIdentity_31 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (G : Polynomial (MvPolynomial (Fin 2) R))
    (m0 : R) (q : Fin 2) :
    matrixZMod (G.map (MvPolynomial.map φ)) (φ m0) q = MvPolynomial.map φ (matrixZMod G m0 q) := by
  fin_cases q
  · simp only [matrixZMod, mvPolynomialInProof_143, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, MvPolynomial.map_X]
    congr 1
    apply MvPolynomial.ringHom_ext <;> intro x <;> simp
  · simp [matrixZMod]

theorem wittVector_86 (i : Fin d) :
    (WittVector.map (p := p) (renameDep K i : idealMvPowerSeries K notAlgebraicIndependent →+* idealMvPowerSeries K (arithmeticInProof_34 d))).comp
      (WittVector.map (p := p) (C : K →+* idealMvPowerSeries K notAlgebraicIndependent)) = WittVector.map (p := p) (C : K →+* idealMvPowerSeries K (arithmeticInProof_34 d)) := by
  ext x j
  simp [WittVector.map_coeff, renameDep]

variable {R : Type} [CommRing R]

def evalWittVector_10 (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (i : Fin d) :
    Pt p (Fin 2) (idealMvPowerSeries K fun _ : Fin 5 => 2) :=
  fun q => eval₂ (WittVector.map C) (aevalIdentity p notAlgebraicIndependent K) (matrixZMod (G.map (MvPolynomial.map (σ i))) (σ i m0) q)

def evalWittVector_9 (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) :
    Pt p (Fin 2 × Fin d) (idealMvPowerSeries K fun _ : Fin 5 × Fin d => 2) :=
  fun q => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => aevalIdentity p (arithmeticInProof_34 d) K (l, q.2)) (matrixZMod G m0 q.1)

theorem renameDepIdentity (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R))
    (m0 : R) (i : Fin d) :
    Pt.map (renameDep K i : idealMvPowerSeries K notAlgebraicIndependent →+* idealMvPowerSeries K (arithmeticInProof_34 d)) (evalWittVector_10 σ G m0 i) = fun j => evalWittVector_9 σ G m0 (j, i) := by
  funext j
  simp only [Pt.map, evalWittVector_10, evalWittVector_9]
  rw [aevalIdentity_31, eval₂_comp_left, eval₂_map, wittVector_86]
  congr 1
  funext l
  exact wittVectorEqAevalIdentity (φ := fun l : Fin 5 => (l, i)) (naturalInProof_37 := notAlgebraicIndependent) (dep := arithmeticInProof_34 d) (fun _ => rfl) l

omit [Fact p.Prime] in
theorem renameDepIdentity_2 (w : Pt p (Fin 5 × Fin d) K) (i : Fin d) (P : idealMvPowerSeries K notAlgebraicIndependent) :
    ev K (arithmeticInProof_34 d) w (renameDep K i P) = ev K notAlgebraicIndependent (fun l => w (l, i)) P :=
  (DFunLike.congr_fun (depIdentity_25 (naturalInProof_37 := notAlgebraicIndependent) (dep := arithmeticInProof_34 d) (fun l : Fin 5 => (l, i))
    (fun _ => rfl) w) P).symm

omit [Fact p.Prime] in
theorem renameDepMemSubmoduleDep (i : Fin d) {ω : Fin 5 × Fin d → ℝ} {γ : ℝ} {Q : idealMvPowerSeries K notAlgebraicIndependent}
    (hQ : Q ∈ submoduleDep p notAlgebraicIndependent K (fun l => ω (l, i)) γ) : renameDep K i Q ∈ submoduleDep p (arithmeticInProof_34 d) K ω γ :=
  renameMemSubmoduleDep (φ := fun l : Fin 5 => (l, i)) (naturalInProof_37 := notAlgebraicIndependent) (dep := arithmeticInProof_34 d) (fun _ => rfl) hQ

theorem renameDepEqGrpOver (i : Fin d) (l : Fin 5) :
    renameDep K i (grpOver p notAlgebraicIndependent K (X l)) = grpOver p (arithmeticInProof_34 d) K (X (l, i)) := by
  rw [grpOver, grpOver, aeval_X, aeval_X, map_pow]
  congr 1
  rw [← wittVectorEqAevalIdentity (p := p) (K := K) (φ := fun l : Fin 5 => (l, i)) (naturalInProof_37 := notAlgebraicIndependent) (dep := arithmeticInProof_34 d)
    (fun _ => rfl) l, WittVector.map_coeff]
  rfl

theorem submoduleBound_60 (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R))
    (m0 : R) (i : Fin d) {k k' : ℕ} (hk : k ≤ k') :
    (submoduleInProof_15 p K 2 k (evalWittVector_10 σ G m0 i)).map (renameDep K i).toLinearMap ≤ submoduleInProof_15 p K 2 k' (evalWittVector_9 σ G m0) := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  have hk' : (k : ℝ) ≤ k' := by exact_mod_cast hk
  refine Submodule.mem_map.2 ⟨rename (elimInrDep_2 (fun j : Fin 2 => (j, i)) (naturalInProof_37 := fun _ : Fin 2 => 2)
    (dep := fun _ : Fin 2 × Fin d => 2) fun _ => rfl) A,
    Submodule.mem_inf.2 ⟨renameMemDep_2 (ω := 1) _ _ hA'.1, renameMemSubmoduleDep (ω := 1) _ (qMemDep_2 hA'.2 hk')⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [subfieldIdentity, renameDepIdentity]
  exact (DFunLike.congr_fun (depIdentity_25 (naturalInProof_37 := fun _ : Fin 2 => 2) (dep := fun _ : Fin 2 × Fin d => 2)
    (fun j : Fin 2 => (j, i)) (fun _ => rfl) (evalWittVector_9 σ G m0)) A).symm

theorem renameDepMemSubmodule (σ : Fin d → (R →+* WittVector p K)) (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R)
    (n k primeWittVector_2 : ℕ) (hk : primeWittVector_2 ≤ k) (i : Fin d) {P : idealMvPowerSeries K notAlgebraicIndependent}
    (hP : P ∈ (Submodule.span K {grpOver p notAlgebraicIndependent K (X 0) ^ (n + 1)} ⊔ submoduleInProof_15 p K 2 primeWittVector_2 (evalWittVector_10 σ G m0 i)) *
      submoduleDep p notAlgebraicIndependent K 1 primeWittVector_2) :
    renameDep K i P ∈ Submodule.span K {grpOver p (arithmeticInProof_34 d) K (X (0, i)) ^ (n + 1)} * submoduleDep p (arithmeticInProof_34 d) K 1 primeWittVector_2 ⊔
      submoduleInProof_15 p K 2 k (evalWittVector_9 σ G m0) * submoduleDep p (arithmeticInProof_34 d) K 1 primeWittVector_2 := by
  rw [← Submodule.sup_mul]
  have h1 : Submodule.span K {grpOver p notAlgebraicIndependent K (X 0) ^ (n + 1)} ⊔ submoduleInProof_15 p K 2 primeWittVector_2 (evalWittVector_10 σ G m0 i) ≤
      (Submodule.span K {grpOver p (arithmeticInProof_34 d) K (X (0, i)) ^ (n + 1)} ⊔ submoduleInProof_15 p K 2 k (evalWittVector_9 σ G m0)).comap
        (renameDep K i).toLinearMap := by
    refine sup_le ?_ ?_
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      rw [SetLike.mem_coe, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow, renameDepEqGrpOver]
      exact Submodule.mem_sup_left (Submodule.subset_span rfl)
    · exact (Submodule.map_le_iff_le_comap.1 (submoduleBound_60 σ G m0 i hk)).trans
        (Submodule.comap_mono le_sup_right)
  have h2 : (Submodule.span K {grpOver p notAlgebraicIndependent K (X 0) ^ (n + 1)} ⊔ submoduleInProof_15 p K 2 primeWittVector_2 (evalWittVector_10 σ G m0 i)) *
      submoduleDep p notAlgebraicIndependent K 1 primeWittVector_2 ≤ ((Submodule.span K {grpOver p (arithmeticInProof_34 d) K (X (0, i)) ^ (n + 1)} ⊔
        submoduleInProof_15 p K 2 k (evalWittVector_9 σ G m0)) * submoduleDep p (arithmeticInProof_34 d) K 1 primeWittVector_2).comap (renameDep K i).toLinearMap :=
    Submodule.mul_le.2 fun u hu v hvImpl => by
      rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, map_mul]
      exact Submodule.mul_mem_mul (h1 hu) (renameDepMemSubmoduleDep (ω := 1) i hvImpl)
  exact h2 hP

end conj

theorem hdimLeCore : PrimeWittVectorCondition_17 := by
  intro a N d k p _ R _ σ G m0 z realInProof_74 hτ hk hP
  classical
  choose P hP1 hP2 hdimLe modularGroup using hP
  have coreInProof : algebraMapNeZero a N + 1 ≤ primeWittVector_2 a N := by unfold primeWittVector_2; omega
  have hMulEqBy_72 : (d : ℝ) * primeWittVector_2 a N ≤ k := by
    have : d * primeWittVector_2 a N ≤ k := (Nat.mul_le_mul_right (primeWittVector_2 a N) (by omega : d ≤ 2 * d)).trans hk
    exact_mod_cast this
  have hMulEqBy_108 : (d : ℝ) * (2 * primeWittVector_2 a N) ≤ k := by
    have : d * (2 * primeWittVector_2 a N) ≤ k := by rw [← mul_assoc, mul_comm d 2]; exact hk
    exact_mod_cast this
  refine ⟨∏ i, renameDep (PrimeFieldClosure p) i (P i), ?_, ?_⟩
  · have hdegImpl : ∏ i, renameDep (PrimeFieldClosure p) i (P i) ∈ submoduleDep p (arithmeticInProof_34 d) (PrimeFieldClosure p) 1 k := by
      refine qMemDep_2 (prodMemDep _ _ (fun _ => (primeWittVector_2 a N : ℝ)) fun i _ => renameDepMemSubmoduleDep (ω := 1) i (hP1 i)) ?_
      simpa using hMulEqBy_72
    have hwt : ∏ i, renameDep (PrimeFieldClosure p) i (P i) ∈
        submoduleDep p (arithmeticInProof_34 d) (PrimeFieldClosure p) (fun q => realInProof_74 * wt a q.1) (d * algebraMapNeZero a N * realInProof_74) := by
      refine qMemDep_2 (prodMemDep _ _ (fun _ => realInProof_74 * (algebraMapNeZero a N : ℝ)) fun i _ =>
        renameDepMemSubmoduleDep (ω := fun q => realInProof_74 * wt a q.1) i (qMemSubmoduleDep_9 hτ (hP2 i))) ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by ring)
    have hmainImpl : ∏ i, renameDep (PrimeFieldClosure p) i (P i) ∈
        (Submodule.span (PrimeFieldClosure p) {(∏ i : Fin d, grpOver p (arithmeticInProof_34 d) (PrimeFieldClosure p) (X (0, i))) ^ (algebraMapNeZero a N + 1)} ⊔
          submoduleInProof_15 p (PrimeFieldClosure p) 2 k (evalWittVector_9 σ G m0)) * submoduleDep p (arithmeticInProof_34 d) (PrimeFieldClosure p) 1 k := by
      have hA : ∀ i : Fin d, Submodule.span (PrimeFieldClosure p) {grpOver p (arithmeticInProof_34 d) (PrimeFieldClosure p) (X (0, i)) ^ (algebraMapNeZero a N + 1)} ≤
          submoduleDep p (arithmeticInProof_34 d) (PrimeFieldClosure p) 1 ((algebraMapNeZero a N + 1 : ℕ) : ℝ) := by
        intro i
        rw [Submodule.span_le, Set.singleton_subset_iff]
        have hx : grpOver p (arithmeticInProof_34 d) (PrimeFieldClosure p) (X (0, i)) ∈ submoduleDep p (arithmeticInProof_34 d) (PrimeFieldClosure p) 1 ((1 : ℕ) : ℝ) :=
          SigDepTheory.qMemSubmoduleDep (grpOverMemSubmoduleDep (fun _ => by norm_num) (isHomogeneous_X _ _))
        simpa using powMemDep hx (algebraMapNeZero a N + 1)
      have hy := fun i : Fin d => renameDepMemSubmodule σ G m0 (algebraMapNeZero a N) k (primeWittVector_2 a N)
        ((Nat.le_mul_of_pos_left (primeWittVector_2 a N) (by have := i.pos; omega : 0 < 2 * d)).trans hk) i (hdimLe i)
      have hc : ∀ i : Fin d, renameDep (PrimeFieldClosure p) i (P i) ∈ submoduleDep p (arithmeticInProof_34 d) (PrimeFieldClosure p) 1 (primeWittVector_2 a N : ℝ) :=
        fun i => renameDepMemSubmoduleDep (ω := 1) i (hP1 i)
      have h0 : (0 : ℝ) ≤ primeWittVector_2 a N := Nat.cast_nonneg _
      have hAddBound_15 : ((algebraMapNeZero a N + 1 : ℕ) : ℝ) + primeWittVector_2 a N ≤ 2 * primeWittVector_2 a N := by
        have : ((algebraMapNeZero a N + 1 : ℕ) : ℝ) ≤ primeWittVector_2 a N := by exact_mod_cast coreInProof
        linarith
      have key := (submoduleDepMembership_4 _ _ _ hAddBound_15 (by linarith : (primeWittVector_2 a N : ℝ) ≤ 2 * primeWittVector_2 a N)
        (by linarith : (primeWittVector_2 a N : ℝ) ≤ 2 * primeWittVector_2 a N) hA hy hc Finset.univ).2
      rw [Finset.card_univ, Fintype.card_fin, Submodule.prod_span_singleton, Finset.prod_pow] at key
      exact SetLike.le_def.1 (sup_le
        (Submodule.mul_le.2 fun u hu v hvImpl => Submodule.mul_mem_mul (Submodule.mem_sup_left hu) (depBound hMulEqBy_72 hvImpl))
        (Submodule.mul_le.2 fun u hu v hvImpl => Submodule.mul_mem_mul (Submodule.mem_sup_right hu)
          (depBound hMulEqBy_108 hvImpl))) key
    simp only [null, bot_sup_eq, sup_bot_eq]
    exact Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hdegImpl, hwt⟩, Submodule.mem_iInf _ |>.2 fun _ => hmainImpl⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [renameDepIdentity_2]; exact modularGroup i

end Arithmetic.D
