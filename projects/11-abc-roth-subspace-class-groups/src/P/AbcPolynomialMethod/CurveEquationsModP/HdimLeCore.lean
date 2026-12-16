import P.AbcPolynomialMethod.VanishingRuleSystems.NumberFieldMvPolynomialCondition
import P.AbcPolynomialMethod.EffectiveSubspaceTheorem.ElimInrDep

noncomputable section
namespace ExplicitBounds.CurvesImpl
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SigDepTheory (elimInrDep_2 wittVectorEqAevalIdentity renameMemSubmoduleDep finsuppIdentity_5)
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

private abbrev explicitBoundsCurves_16 (d : ℕ) : Fin 5 × Fin d → ℕ := fun _ => 2

private def renameDep_2 (K : Type) [CommRing K] {d : ℕ} (i : Fin d) :
    idealMvPowerSeries K explicitBoundsCurves_7 →ₐ[K] idealMvPowerSeries K (explicitBoundsCurves_16 d) :=
  rename (elimInrDep_2 (fun l : Fin 5 => (l, i)) (naturalInProof_37 := explicitBoundsCurves_7) (dep := explicitBoundsCurves_16 d) fun _ => rfl)

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

private theorem depBound {x y : ℝ} (h : x ≤ y) : submoduleDep p dep K ω x ≤ submoduleDep p dep K ω y :=
  fun _ hQ => depIffSupport.2 fun a ha => (depIffSupport.1 hQ a ha).trans h

private theorem depMembership_2 : (1 : idealMvPowerSeries K dep) ∈ submoduleDep p dep K ω 0 := by
  simpa using powMemDep (Submodule.zero_mem (submoduleDep p dep K ω 0)) 0

private theorem depBound_7 (x y : ℝ) :
    submoduleDep p dep K ω x * submoduleDep p dep K ω y ≤ submoduleDep p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => mulMemDep ha hb

private theorem mulMemDep_8 (A B : Submodule K (idealMvPowerSeries K dep)) {x y : ℝ} {P Q : idealMvPowerSeries K dep}
    (hP : P ∈ A * submoduleDep p dep K ω x) (hQ : Q ∈ B * submoduleDep p dep K ω y) :
    P * Q ∈ (A * B) * submoduleDep p dep K ω (x + y) := by
  have h := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h
  exact mul_le_mul' le_rfl (depBound_7 x y) h

private theorem mulMemDep_2 (M : Submodule K (idealMvPowerSeries K dep)) {x y : ℝ} {P Q : idealMvPowerSeries K dep}
    (hP : P ∈ M * submoduleDep p dep K ω x) (hQ : Q ∈ submoduleDep p dep K ω y) :
    P * Q ∈ M * submoduleDep p dep K ω (x + y) := by
  have h := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h
  exact mul_le_mul' le_rfl (depBound_7 x y) h

private theorem xMemDep (M : Submodule K (idealMvPowerSeries K dep)) {x y : ℝ} {P : idealMvPowerSeries K dep}
    (hP : P ∈ M * submoduleDep p dep K ω x) (h : x ≤ y) : P ∈ M * submoduleDep p dep K ω y :=
  mul_le_mul' le_rfl (depBound h) hP

private theorem prodMemDep {α : Type} (S : Finset α) (f : α → idealMvPowerSeries K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ submoduleDep p dep K ω (c i)) : ∏ i ∈ S, f i ∈ submoduleDep p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using depMembership_2
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mulMemDep (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem qMemSubmoduleDep_27 {c γ : ℝ} (hc : 0 ≤ c) {Q : idealMvPowerSeries K dep}
    (hQ : Q ∈ submoduleDep p dep K ω γ) : Q ∈ submoduleDep p dep K (fun l => c * ω l) (c * γ) := by
  refine depIffSupport.2 fun a ha => ?_
  have e : asIdealEqP p (fun l => c * ω l) a = c * asIdealEqP p ω a := by
    simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (depIffSupport.1 hQ a ha) hc

private theorem submoduleDepMembership_4 {α : Type} (M : Submodule K (idealMvPowerSeries K dep))
    (A : α → Submodule K (idealMvPowerSeries K dep)) (y : α → idealMvPowerSeries K dep) {a b c e β : ℝ} (hAddBound_15 : e + a ≤ β)
    (hBBound_7 : b ≤ β) (hCBound_5 : c ≤ β) (hA : ∀ i, A i ≤ submoduleDep p dep K ω e)
    (hy : ∀ i, y i ∈ A i * submoduleDep p dep K ω a ⊔ M * submoduleDep p dep K ω b)
    (hc : ∀ i, y i ∈ submoduleDep p dep K ω c) (S : Finset α) :
    (∏ i ∈ S, A i ≤ submoduleDep p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * submoduleDep p dep K ω (S.card * a) ⊔
      M * submoduleDep p dep K ω (S.card * β) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨?_, Submodule.mem_sup_left ?_⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact depMembership_2
    · simpa using Submodule.mul_mem_mul (Submodule.one_le.mp le_rfl)
        (depMembership_2 (p := p) (ω := ω) (dep := dep) (K := K))
  | insert j S hj ih =>
    obtain ⟨hIhy, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨Submodule.mul_le.2 fun x hx z hz =>
      depBound (by push_cast; linarith) (mulMemDep (hA j hx) (hIhy hz)), ?_⟩
    obtain ⟨x1, hx1, x2Impl, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨y1Impl, hy1, y2, hy2, hyyImpl⟩ := Submodule.mem_sup.1 (hy j)
    have hDepIdentity_7 : x1 ∈ submoduleDep p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v hvImpl => mulMemDep (hIhy hu) hvImpl) hx1
    have e1 : y j * (x1 + x2Impl) = y1Impl * x1 + y2 * x1 + x2Impl * y j := by rw [← hyyImpl]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_))
      (Submodule.mem_sup_right ?_)
    · exact xMemDep _ (mulMemDep_8 _ _ hy1 hx1) (by push_cast; linarith)
    · exact xMemDep _ (mulMemDep_2 M hy2 hDepIdentity_7)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left hAddBound_15 hn])
    · exact xMemDep _ (mulMemDep_2 M hx2 (hc j)) (by push_cast; nlinarith)

end degrees

section rename
variable {p : ℕ} {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ} {naturalInProof_37 : κ → ℕ}
  {S : Type} [CommRing S] [Algebra K S]

private theorem depIdentity_25 (φ : κ → ι) (h : ∀ k, naturalInProof_37 k = dep (φ k)) (z : Pt p ι S) :
    ev K naturalInProof_37 (fun k => z (φ k)) = (ev K dep z).comp (rename (elimInrDep_2 φ h)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, rename_X, depEqCoeff, depEqCoeff]
  rfl

private theorem renameMemDep (φ : κ → ι) (h : ∀ k, naturalInProof_37 k = dep (φ k)) {ω : ι → ℝ} {γ : ℝ}
    {Q : idealMvPowerSeries K naturalInProof_37} (hQ : Q ∈ submoduleDep_3 p naturalInProof_37 K (fun k => ω (φ k)) γ) :
    rename (elimInrDep_2 φ h) Q ∈ submoduleDep_3 p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  change γ ≤ asIdealEqP p ω _
  rw [finsuppIdentity_5]
  exact hQ (mem_support_iff.2 hb)

end rename

section conj
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d : ℕ}

omit [Fact p.Prime] in
theorem mvPolynomialIdentity_557 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (G : Polynomial
    (MvPolynomial (Fin 2) R))
    (m0 : R) (q : Fin 2) :
    mvPolynomialInProof_122 (G.map (MvPolynomial.map φ)) (φ m0) q = MvPolynomial.map φ
      (mvPolynomialInProof_122 G m0 q) := by
  fin_cases q
  · simp only [mvPolynomialInProof_122, mvPolynomialInProof_184, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, MvPolynomial.map_X]
    congr 1
    apply MvPolynomial.ringHom_ext <;> intro x <;> simp
  · simp [mvPolynomialInProof_122]

private theorem wittVector_102 (i : Fin d) :
    (WittVector.map (p := p) (renameDep_2 K i : idealMvPowerSeries K explicitBoundsCurves_7 →+* idealMvPowerSeries K (explicitBoundsCurves_16 d))).comp
      (WittVector.map (p := p) (C : K →+* idealMvPowerSeries K explicitBoundsCurves_7)) =
      WittVector.map (p := p) (C : K →+* idealMvPowerSeries K (explicitBoundsCurves_16 d)) := by
  ext x j
  simp [WittVector.map_coeff, renameDep_2]

variable {R : Type} [CommRing R]

private def evalWittVector_12 (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (i : Fin d) :
    Pt p (Fin 2) (idealMvPowerSeries K explicitBoundsCurves_7) :=
  fun q => eval₂ (WittVector.map C) (aevalIdentity p explicitBoundsCurves_7 K)
    (mvPolynomialInProof_122 (G.map (MvPolynomial.map (σ i))) (σ i m0) q)

private def evalWittVector_13 (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) :
    Pt p (Fin 2 × Fin d) (idealMvPowerSeries K (explicitBoundsCurves_16 d)) :=
  fun q => eval₂ ((WittVector.map C).comp (σ q.2)) (fun l => aevalIdentity p (explicitBoundsCurves_16 d) K (l, q.2))
    (mvPolynomialInProof_122 G m0 q.1)

private theorem renameDepIdentity_4 (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (i : Fin d) :
    Pt.map (renameDep_2 K i : idealMvPowerSeries K explicitBoundsCurves_7 →+* idealMvPowerSeries K (explicitBoundsCurves_16 d))
      (evalWittVector_12 σ G m0 i) = fun j => evalWittVector_13 σ G m0 (j, i) := by
  funext j
  simp only [Pt.map, evalWittVector_12, evalWittVector_13]
  rw [mvPolynomialIdentity_557, eval₂_comp_left, eval₂_map, wittVector_102]
  congr 1
  funext l
  exact wittVectorEqAevalIdentity (φ := fun l : Fin 5 => (l, i)) (naturalInProof_37 := explicitBoundsCurves_7)
    (dep := explicitBoundsCurves_16 d) (fun _ => rfl) l

omit [Fact p.Prime] in
private theorem renameDepIdentity_3 (w : Pt p (Fin 5 × Fin d) K) (i : Fin d) (P : idealMvPowerSeries K explicitBoundsCurves_7) :
    ev K (explicitBoundsCurves_16 d) w (renameDep_2 K i P) = ev K explicitBoundsCurves_7 (fun l => w (l, i)) P :=
  (DFunLike.congr_fun (depIdentity_25 (naturalInProof_37 := explicitBoundsCurves_7) (dep := explicitBoundsCurves_16 d)
    (fun l : Fin 5 => (l, i)) (fun _ => rfl) w) P).symm

omit [Fact p.Prime] in
private theorem renameDepMemSubmoduleDep_2 (i : Fin d) {ω : Fin 5 × Fin d → ℝ} {γ : ℝ}
    {Q : idealMvPowerSeries K explicitBoundsCurves_7} (hQ : Q ∈ submoduleDep p explicitBoundsCurves_7 K (fun l => ω (l, i)) γ) :
    renameDep_2 K i Q ∈ submoduleDep p (explicitBoundsCurves_16 d) K ω γ :=
  renameMemSubmoduleDep (φ := fun l : Fin 5 => (l, i)) (naturalInProof_37 := explicitBoundsCurves_7) (dep := explicitBoundsCurves_16 d)
    (fun _ => rfl) hQ

private theorem renameDepEqGrpOver_2 (i : Fin d) (l : Fin 5) :
    renameDep_2 K i (grpOver p explicitBoundsCurves_7 K (X l)) = grpOver p (explicitBoundsCurves_16 d) K (X (l, i)) := by
  rw [grpOver, grpOver, aeval_X, aeval_X, map_pow]
  congr 1
  rw [← wittVectorEqAevalIdentity (p := p) (K := K) (φ := fun l : Fin 5 => (l, i)) (naturalInProof_37 := explicitBoundsCurves_7)
    (dep := explicitBoundsCurves_16 d) (fun _ => rfl) l, WittVector.map_coeff]
  rfl

private theorem arithmeticBound_30 (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (i : Fin d) {k k' : ℕ} (hk : k ≤ k') :
    (Arithmetic.submoduleInProof_15 p K 2 k (evalWittVector_12 σ G m0 i)).map (renameDep_2 K i).toLinearMap ≤
      Arithmetic.submoduleInProof_15 p K 2 k' (evalWittVector_13 σ G m0) := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  refine Submodule.mem_map.2 ⟨rename (elimInrDep_2 (fun j : Fin 2 => (j, i)) (naturalInProof_37 := fun _ : Fin 2 => 2)
    (dep := fun _ : Fin 2 × Fin d => 2) fun _ => rfl) A, Submodule.mem_inf.2
      ⟨renameMemDep (ω := 1) _ _ hA'.1,
        renameMemSubmoduleDep (ω := 1) _ (depBound (by exact_mod_cast hk) hA'.2)⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [subfieldIdentity, renameDepIdentity_4]
  exact (DFunLike.congr_fun (depIdentity_25 (naturalInProof_37 := fun _ : Fin 2 => 2)
    (dep := fun _ : Fin 2 × Fin d => 2) (fun j : Fin 2 => (j, i)) (fun _ => rfl)
    (evalWittVector_13 σ G m0)) A).symm

private theorem renameDepMemSubmodule_2 (σ : Fin d → (R →+* WittVector p K))
    (G : Polynomial (MvPolynomial (Fin 2) R)) (m0 : R) (n k primeWittVector_2 : ℕ) (hk : primeWittVector_2 ≤ k) (i : Fin d)
    {P : idealMvPowerSeries K explicitBoundsCurves_7}
    (hP : P ∈ (Submodule.span K {grpOver p explicitBoundsCurves_7 K (X 0) ^ (n + 1)} ⊔
      Arithmetic.submoduleInProof_15 p K 2 primeWittVector_2 (evalWittVector_12 σ G m0 i)) * submoduleDep p explicitBoundsCurves_7 K 1 primeWittVector_2) :
    renameDep_2 K i P ∈
      Submodule.span K {grpOver p (explicitBoundsCurves_16 d) K (X (0, i)) ^ (n + 1)} *
          submoduleDep p (explicitBoundsCurves_16 d) K 1 primeWittVector_2 ⊔
        Arithmetic.submoduleInProof_15 p K 2 k (evalWittVector_13 σ G m0) * submoduleDep p (explicitBoundsCurves_16 d) K 1 primeWittVector_2 := by
  rw [← Submodule.sup_mul]
  have h1 : Submodule.span K {grpOver p explicitBoundsCurves_7 K (X 0) ^ (n + 1)} ⊔
      Arithmetic.submoduleInProof_15 p K 2 primeWittVector_2 (evalWittVector_12 σ G m0 i) ≤
      (Submodule.span K {grpOver p (explicitBoundsCurves_16 d) K (X (0, i)) ^ (n + 1)} ⊔
        Arithmetic.submoduleInProof_15 p K 2 k (evalWittVector_13 σ G m0)).comap (renameDep_2 K
            i).toLinearMap := by
    refine sup_le ?_ ?_
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_comap,
        AlgHom.toLinearMap_apply, map_pow, renameDepEqGrpOver_2]
      exact Submodule.mem_sup_left (Submodule.subset_span rfl)
    · exact (Submodule.map_le_iff_le_comap.1 (arithmeticBound_30 σ G m0 i hk)).trans
        (Submodule.comap_mono le_sup_right)
  have h2 := Submodule.mem_map_of_mem (f := (renameDep_2 K i).toLinearMap) hP
  rw [Submodule.map_mul] at h2
  exact mul_le_mul' (Submodule.map_le_iff_le_comap.2 h1)
    (Submodule.map_le_iff_le_comap.2 fun v hvImpl =>
      Submodule.mem_comap.2 (renameDepMemSubmoduleDep_2 (ω := 1) i hvImpl)) h2

end conj

theorem hdimLeCore_2 : PrimeWittVectorCondition_28 := by
  intro a N d k p _ R _ σ G m0 z realInProof_74 hτ hk hP
  classical
  choose P hP1 hP2 hdimLe modularGroup using hP
  set primeWittVector_2 := explicitBoundsCurves_4 a N
  set n := explicitBoundsCurves a N
  have coreInProof : n + 1 ≤ primeWittVector_2 := by simp only [primeWittVector_2, n, explicitBoundsCurves_4]; omega
  have hdk : (d : ℝ) * primeWittVector_2 ≤ k :=
    mod_cast (Nat.mul_le_mul_right primeWittVector_2 (by omega : d ≤ 2 * d)).trans hk
  have hMulEqBy_131 : (d : ℝ) * (2 * primeWittVector_2) ≤ k := by
    exact_mod_cast (show d * (2 * primeWittVector_2) ≤ k by rw [← mul_assoc, mul_comm d 2]; exact hk)
  refine ⟨∏ i, renameDep_2 (PrimeFieldClosure p) i (P i), ?_, ?_⟩
  · have hdegImpl : ∏ i, renameDep_2 (PrimeFieldClosure p) i (P i) ∈ submoduleDep p (explicitBoundsCurves_16 d) (PrimeFieldClosure p) 1 k :=
      depBound (by simpa using hdk) (prodMemDep _ _ (fun _ => (primeWittVector_2 : ℝ))
        fun i _ => renameDepMemSubmoduleDep_2 (ω := 1) i (hP1 i))
    have hwt : ∏ i, renameDep_2 (PrimeFieldClosure p) i (P i) ∈
        submoduleDep p (explicitBoundsCurves_16 d) (PrimeFieldClosure p) (fun q => realInProof_74 * explicitBoundsCurves_3 a q.1) (d * n * realInProof_74) := by
      refine depBound (le_of_eq ?_) (prodMemDep _ _ (fun _ => realInProof_74 * (n : ℝ)) fun i _ =>
        renameDepMemSubmoduleDep_2 (ω := fun q => realInProof_74 * explicitBoundsCurves_3 a q.1) i
          (qMemSubmoduleDep_27 hτ (hP2 i)))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hA : ∀ i : Fin d,
        Submodule.span (PrimeFieldClosure p) {grpOver p (explicitBoundsCurves_16 d) (PrimeFieldClosure p) (X (0, i)) ^ (n + 1)} ≤
          submoduleDep p (explicitBoundsCurves_16 d) (PrimeFieldClosure p) 1 ((n + 1 : ℕ) : ℝ) := by
      intro i
      rw [Submodule.span_le, Set.singleton_subset_iff]
      have hx : grpOver p (explicitBoundsCurves_16 d) (PrimeFieldClosure p) (X (0, i)) ∈
          submoduleDep p (explicitBoundsCurves_16 d) (PrimeFieldClosure p) 1 ((1 : ℕ) : ℝ) :=
        SigDepTheory.qMemSubmoduleDep (grpOverMemSubmoduleDep (fun _ => by norm_num) (isHomogeneous_X _ _))
      simpa using powMemDep hx (n + 1)
    have hy := fun i : Fin d => renameDepMemSubmodule_2 σ G m0 n k primeWittVector_2
      ((Nat.le_mul_of_pos_left primeWittVector_2 (by have := i.pos; omega : 0 < 2 * d)).trans hk) i (hdimLe i)
    have hβ : ((n + 1 : ℕ) : ℝ) + primeWittVector_2 ≤ 2 * primeWittVector_2 := by
      have : ((n + 1 : ℕ) : ℝ) ≤ primeWittVector_2 := by exact_mod_cast coreInProof
      linarith
    have key := (submoduleDepMembership_4 _ _ _ hβ (by linarith) (by linarith) hA hy
      (fun i => renameDepMemSubmoduleDep_2 (ω := 1) i (hP1 i)) Finset.univ).2
    rw [Finset.card_univ, Fintype.card_fin, Submodule.prod_span_singleton, Finset.prod_pow] at key
    have hmainImpl : ∏ i, renameDep_2 (PrimeFieldClosure p) i (P i) ∈
        (Submodule.span (PrimeFieldClosure p) {(∏ i : Fin d, grpOver p (explicitBoundsCurves_16 d) (PrimeFieldClosure p) (X (0, i))) ^
          (n + 1)} ⊔ Arithmetic.submoduleInProof_15 p (PrimeFieldClosure p) 2 k (evalWittVector_13 σ G m0)) *
          submoduleDep p (explicitBoundsCurves_16 d) (PrimeFieldClosure p) 1 k := by
      refine SetLike.le_def.1 (sup_le ?_ ?_) key
      exacts [mul_le_mul' le_sup_left (depBound hdk), mul_le_mul' le_sup_right (depBound hMulEqBy_131)]
    simp only [Arithmetic.null, bot_sup_eq, sup_bot_eq]
    exact Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hdegImpl, hwt⟩, Submodule.mem_iInf _ |>.2 fun _ =>
      hmainImpl⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [renameDepIdentity_3]; exact modularGroup i

end ExplicitBounds.CurvesImpl
