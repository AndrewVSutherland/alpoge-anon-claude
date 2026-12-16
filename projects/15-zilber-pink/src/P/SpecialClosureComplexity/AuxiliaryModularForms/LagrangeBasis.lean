import Mathlib
import P.SpecialClosureComplexity.AuxiliaryModularForms.ValuationConditionLieCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix Complex NumberField PureShimura.SpecialClosureComplexity
open SubgroupZModCondition (MatrixSubmoduleArithmeticAction isAlgebraicIff)
open E (snocLast subfieldInProof_2 canonicalHeights_3)
open PureShimura.Lie (IsUnitCondition colIdentity)
open Polynomial

section corootInProof_3
variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K]

theorem addIdentity_943 (x y : MatrixMvPolynomialCondition n K) : ad L K (x + y) = ad L K x + ad L K y := by
  simp [ad, add_smul, Finset.sum_add_distrib]

theorem smulSumSmulSmulEq_4 (c : K) (x : MatrixMvPolynomialCondition n K) : ad L K (c • x) = c • ad L K x := by
  simp [ad, Finset.smul_sum, smul_smul]

theorem valueEqZero_1023 : ad L K (0 : MatrixMvPolynomialCondition n K) = 0 := by simp [ad]

theorem castInProof_91 (i j : Fin n) :
    (L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast - (L.c j).map Int.cast * (L.c i).map Int.cast
      = ∑ k, ((L.c i k j : ℤ) : K) • (L.c k).map (Int.cast : ℤ → K) := by
  have h := congrArg (Int.castRingHom K).mapMatrix (L.jac i j)
  simp only [map_sub, map_mul, map_sum, map_zsmul, RingHom.mapMatrix_apply, Int.coe_castRingHom] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Int.cast_smul_eq_zsmul]

theorem colIdentityEqSum_2 (x y : MatrixMvPolynomialCondition n K) (k : Fin n) :
    colIdentity L K x y k = ∑ i, ∑ j, x i * y j * ((L.c i k j : ℤ) : K) := by
  simp only [colIdentity, ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem castInProof_78 (x y : MatrixMvPolynomialCondition n K) : ad L K x * ad L K y =
    ∑ i, ∑ j, (x i * y j) • ((L.c i).map (Int.cast : ℤ → K) * (L.c j).map Int.cast) := by
  simp only [ad, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  first | rfl | exact Finset.sum_comm

theorem matrixMulVecEq_12 (c : K) (M : FlipCondition n K) (v : MatrixMvPolynomialCondition n K) : (c • M) *ᵥ v = c • (M *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem colIdentityEqMul_4 (x y : MatrixMvPolynomialCondition n K) :
    ad L K (colIdentity L K x y) = ad L K x * ad L K y - ad L K y * ad L K x := by
  have e1 : ad L K (colIdentity L K x y) = ∑ i, ∑ j, (x i * y j) • ∑ k, ((L.c i k j : ℤ) : K) • (L.c k).map (Int.cast : ℤ → K) := by
    simp only [ad, colIdentityEqSum_2, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have e2 := castInProof_78 L x y
  have e3Impl : ad L K y * ad L K x = ∑ i, ∑ j, (x i * y j) • ((L.c j).map (Int.cast : ℤ → K) * (L.c i).map Int.cast) := by
    rw [castInProof_78, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  rw [e1, e2, e3Impl, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_sub, castInProof_91]

theorem colIdentityIdentity_44 (x y v : MatrixMvPolynomialCondition n K) :
    ad L K x *ᵥ colIdentity L K y v = colIdentity L K (ad L K x *ᵥ y) v + colIdentity L K y (ad L K x *ᵥ v) := by
  have h := congrArg (· *ᵥ v) (colIdentityEqMul_4 L x y)
  simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec] at h
  simp only [colIdentity] at h ⊢
  rw [h]; abel

theorem colIdentityIdentity_25 (x y v : MatrixMvPolynomialCondition n K) (a b : K) (hy : ad L K x *ᵥ y = a • y) (hvImpl : ad L K x *ᵥ v = b • v) :
    ad L K x *ᵥ colIdentity L K y v = (a + b) • colIdentity L K y v := by
  rw [colIdentityIdentity_44, hy, hvImpl]
  simp only [colIdentity, smulSumSmulSmulEq_4, matrixMulVecEq_12, Matrix.mulVec_smul, add_smul]

theorem colIdentityIdentity_31 (y y' v : MatrixMvPolynomialCondition n K) : colIdentity L K (y + y') v = colIdentity L K y v + colIdentity L K y' v := by
  simp [colIdentity, addIdentity_943, Matrix.add_mulVec]

theorem colIdentityIdentity_18 (y v v' : MatrixMvPolynomialCondition n K) : colIdentity L K y (v + v') = colIdentity L K y v + colIdentity L K y v' := by
  simp [colIdentity, Matrix.mulVec_add]

theorem colIdentityIdentity_33 (c : K) (y v : MatrixMvPolynomialCondition n K) : colIdentity L K (c • y) v = c • colIdentity L K y v := by
  simp [colIdentity, smulSumSmulSmulEq_4, matrixMulVecEq_12]

theorem colIdentityIdentity_20 (c : K) (y v : MatrixMvPolynomialCondition n K) : colIdentity L K y (c • v) = c • colIdentity L K y v := by
  simp [colIdentity, Matrix.mulVec_smul]

theorem colIdentityEqZero_6 (v : MatrixMvPolynomialCondition n K) : colIdentity L K 0 v = 0 := by simp [colIdentity, valueEqZero_1023]
theorem colIdentityEqZero_8 (v : MatrixMvPolynomialCondition n K) : colIdentity L K v 0 = 0 := by simp [colIdentity]

theorem colIdentityIdentity_11 (y y' v : MatrixMvPolynomialCondition n K) : colIdentity L K (y - y') v = colIdentity L K y v - colIdentity L K y' v := by
  have := colIdentityIdentity_31 L (y - y') y' v
  rw [sub_add_cancel] at this; rw [this]; abel

theorem colIdentityIdentity_36 (y v v' : MatrixMvPolynomialCondition n K) : colIdentity L K y (v - v') = colIdentity L K y v - colIdentity L K y v' := by
  simp [colIdentity, Matrix.mulVec_sub]

theorem colIdentityIdentity_28 (c c' b : MatrixMvPolynomialCondition n K) :
    colIdentity L K (colIdentity L K c c') b = colIdentity L K c (colIdentity L K c' b) - colIdentity L K c' (colIdentity L K c b) := by
  have h := colIdentityEqMul_4 L c c'
  simp only [colIdentity] at h ⊢
  rw [h, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
end corootInProof_3

section eigenspaceInProof_5
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]

theorem aevalEqEval_39 {f : Module.End K V} {μ : K} {v : V} (hvImpl : v ∈ f.eigenspace μ) (p : K[X]) :
    aeval f p v = p.eval μ • v := by
  by_cases h0 : v = 0
  · simp [h0]
  · exact Module.End.aeval_apply_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨hvImpl, h0⟩)

theorem minpolyMembership_4 [FiniteDimensional K V] {f : Module.End K V} {μ : K} {v : V} (hvImpl : v ∈ f.eigenspace μ)
    (h0 : v ≠ 0) : μ ∈ (minpoly K f).roots.toFinset := by
  have he : f.HasEigenvalue μ := Module.End.hasEigenvalue_of_hasEigenvector (Module.End.hasEigenvector_iff.mpr ⟨hvImpl, h0⟩)
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (minpoly.ne_zero (Algebra.IsIntegral.isIntegral f))]
  exact Module.End.hasEigenvalue_iff_isRoot.mp he

theorem submoduleISupInduction_4 {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) {P : V → Prop} (h0 : P 0)
    (haddImpl : ∀ a b, P a → P b → P (a + b)) (weierstrassPInProof_12 : ∀ μ, ∀ v ∈ f.eigenspace μ, P v) (v : V) : P v :=
  Submodule.iSup_induction _ (motive := P) (by rw [hD]; exact Submodule.mem_top) weierstrassPInProof_12 h0 haddImpl
end eigenspaceInProof_5

theorem aevalIdentity_778 {n : ℕ} {K : Type} [Field K] (M : FlipCondition n K) (p : K[X]) (v : MatrixMvPolynomialCondition n K) :
    aeval M p *ᵥ v = aeval M.mulVecLin p v := by
  have h : (Matrix.toLinAlgEquiv' M : Module.End K (MatrixMvPolynomialCondition n K)) = M.mulVecLin :=
    LinearMap.ext fun w => by rw [Matrix.toLinAlgEquiv'_apply, Matrix.mulVecLin_apply]
  rw [← h, Polynomial.aeval_algHom_apply, Matrix.toLinAlgEquiv'_apply]


section eigenspaceInProof_3
attribute [local instance] Classical.propDecidable
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def minpolyRoots (f : Module.End K V) : Finset K := (minpoly K f).roots.toFinset
def lagrangeBasis (f : Module.End K V) (μ : K) : K[X] := Lagrange.basis (minpolyRoots f) id μ

theorem lagrangeBasisEqOne_2 (f : Module.End K V) {μ : K} (hμ : μ ∈ minpolyRoots f) : (lagrangeBasis f μ).eval μ = 1 := by
  show (Lagrange.basis (minpolyRoots f) id μ).eval μ = 1
  simpa using Lagrange.eval_basis_self (v := id) (s := minpolyRoots f) (Set.injOn_id _) hμ

theorem lagrangeBasisEqZero (f : Module.End K V) {μ ν : K} (h : μ ≠ ν) (hν : ν ∈ minpolyRoots f) :
    (lagrangeBasis f μ).eval ν = 0 := by
  show (Lagrange.basis (minpolyRoots f) id μ).eval ν = 0
  simpa using Lagrange.eval_basis_of_ne (v := id) (s := minpolyRoots f) h hν

theorem vEqMinpolyRoots_2 {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) (v : V) :
    v = ∑ μ ∈ minpolyRoots f, aeval f (lagrangeBasis f μ) v := by
  refine submoduleISupInduction_4 hD (P := fun v => v = ∑ μ ∈ minpolyRoots f, aeval f (lagrangeBasis f μ) v) (by simp) ?_ ?_ v
  · intro a b ha hb
    simp only [map_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) ha hb
  · intro ν w hw
    simp only [aevalEqEval_39 hw]
    by_cases h0 : w = 0
    · simp [h0]
    have hν : ν ∈ minpolyRoots f := minpolyMembership_4 hw h0
    rw [Finset.sum_eq_single ν (fun μ _ hμ => by rw [lagrangeBasisEqZero f hμ hν, zero_smul])
      (fun h => absurd hν h), lagrangeBasisEqOne_2 f hν, one_smul]

theorem aevalMemEigenspace_2 {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) (μ : K) (v : V) :
    aeval f (lagrangeBasis f μ) v ∈ f.eigenspace μ := by
  refine submoduleISupInduction_4 hD (P := fun v => aeval f (lagrangeBasis f μ) v ∈ f.eigenspace μ) (by simp) ?_ ?_ v
  · intro a b ha hb; rw [map_add]; exact add_mem ha hb
  · intro ν w hw
    rw [aevalEqEval_39 hw]
    by_cases h0 : w = 0
    · simp [h0]
    by_cases hμν : μ = ν
    · subst hμν; exact Submodule.smul_mem _ _ hw
    · rw [lagrangeBasisEqZero f hμν (minpolyMembership_4 hw h0), zero_smul]; exact zero_mem _

theorem aevalMemI {f : Module.End K V} (I : Submodule K V) (hI : ∀ w ∈ I, f w ∈ I) (p : K[X]) :
    ∀ w ∈ I, aeval f p w ∈ I := by
  induction p using Polynomial.induction_on with
  | C a => intro w hw; simpa [Algebra.algebraMap_eq_smul_one] using I.smul_mem a hw
  | add p q hp hq => intro w hw; rw [map_add, LinearMap.add_apply]; exact add_mem (hp w hw) (hq w hw)
  | monomial k a ih =>
    intro w hw
    rw [pow_succ, ← mul_assoc, map_mul, Module.End.mul_apply, aeval_X]
    exact ih _ (hI w hw)

theorem aevalNeZero_53 {f : Module.End K V} (hD : ⨆ μ, f.eigenspace μ = ⊤) {w : V}
    (hw : w ∉ ⨆ i : ℤ, f.eigenspace (i : K)) :
    ∃ μ ∈ minpolyRoots f, (∀ i : ℤ, μ ≠ i) ∧ aeval f (lagrangeBasis f μ) w ≠ 0 := by
  by_contra h
  push Not at h
  apply hw
  rw [vEqMinpolyRoots_2 hD w]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  by_cases hi : ∃ i : ℤ, μ = i
  · obtain ⟨i, rfl⟩ := hi
    exact (le_iSup (fun i : ℤ => f.eigenspace (i : K)) i) (aevalMemEigenspace_2 hD _ w)
  · push Not at hi
    rw [h μ hμ hi]; exact zero_mem _
end eigenspaceInProof_3

theorem iDistinct (i : ℤ) : (1 / 2 : ℚ) ≠ i := by
  intro h
  have h2 : ((1 : ℤ) : ℚ) = ((2 * i : ℤ) : ℚ) := by push_cast; linarith
  have := Int.cast_injective h2
  omega

theorem existsProjectiveExistsDualEqOne_3 {K : Type} [Field K] [CharZero K] (μ : K) (hμ : ∀ i : ℤ, μ ≠ i) :
    ∃ φ : K →ₗ[ℚ] ℚ, φ 1 = 1 ∧ ∀ i : ℤ, φ μ ≠ i := by
  obtain ⟨toOverBaseChange, h01Impl⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero : (1 : K) ≠ 0)
  by_cases hq : ∃ q : ℚ, (q : K) = μ
  · obtain ⟨q, rfl⟩ := hq
    refine ⟨toOverBaseChange, h01Impl, fun i hi => ?_⟩
    have hAevalIdentity_17 : toOverBaseChange (q : K) = q := by
      rw [← Rat.smul_one_eq_cast, map_smul, h01Impl, smul_eq_mul, mul_one]
    rw [hAevalIdentity_17] at hi
    exact hμ i (by rw [hi]; push_cast; rfl)
  · have hspImpl : μ ∉ Submodule.span ℚ {(1 : K)} := by
      rw [Submodule.mem_span_singleton]
      rintro ⟨a, ha⟩
      exact hq ⟨a, by rw [← ha, Rat.smul_one_eq_cast]⟩
    obtain ⟨ψ, hSubmoduleExistsDualMapEqBotOfNot, hψ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hspImpl inferInstance
    have hCoeffEqU : ψ 1 = 0 := by
      have : ψ 1 ∈ (Submodule.span ℚ {(1 : K)}).map ψ :=
        Submodule.mem_map_of_mem (Submodule.subset_span rfl)
      rw [hψ] at this; exact (Submodule.mem_bot ℚ).mp this
    refine ⟨toOverBaseChange + ((1 / 2 - toOverBaseChange μ) / ψ μ) • ψ, ?_, fun i => ?_⟩
    · simp [h01Impl, hCoeffEqU]
    · have : (toOverBaseChange + ((1 / 2 - toOverBaseChange μ) / ψ μ) • ψ) μ = 1 / 2 := by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        field_simp
        ring
      rw [this]; exact iDistinct i

theorem existsIsPrimitiveRoot {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {N : ℕ} (hN : 0 < N) :
    ∃ ζ : K, IsPrimitiveRoot ζ N := by
  haveI : NeZero (N : K) := ⟨Nat.cast_ne_zero.mpr hN.ne'⟩
  obtain ⟨ζ, hz⟩ := IsAlgClosed.exists_root (cyclotomic N K) (degree_cyclotomic_pos N K hN).ne'
  exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff).mp hz⟩

theorem denIdentity_23 {K : Type} [Field K] [CharZero K] (φ : K →ₗ[ℚ] ℚ) (S : Finset K) :
    0 < ∏ μ ∈ S, (φ μ).den ∧ ∀ μ ∈ S, ((⌊((∏ μ ∈ S, (φ μ).den : ℕ) : ℚ) * φ μ⌋ : ℤ) : ℚ) =
      ((∏ μ ∈ S, (φ μ).den : ℕ) : ℚ) * φ μ := by
  refine ⟨Finset.prod_pos fun μ _ => (φ μ).den_pos, fun μ hμ => ?_⟩
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun ν => (φ ν).den) hμ
  have : ((∏ μ ∈ S, (φ μ).den : ℕ) : ℚ) * φ μ = ((m * (φ μ).num : ℤ) : ℚ) := by
    rw [hm]; push_cast
    rw [mul_comm ((φ μ).den : ℚ) (m : ℚ), mul_assoc, mul_comm ((φ μ).den : ℚ), Rat.mul_den_eq_num]
  rw [this, Int.floor_intCast]

section eigenspaceInProof_2
attribute [local instance] Classical.propDecidable

theorem endIff_2 {n : ℕ} {K : Type} [Field K] (M : FlipCondition n K) (μ : K) (v : MatrixMvPolynomialCondition n K) :
    v ∈ Module.End.eigenspace M.mulVecLin μ ↔ M *ᵥ v = μ • v := by
  rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]

theorem aEqB_107 {n : ℕ} {K : Type} [Field K] {A B : FlipCondition n K} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.ext_of_mulVec_single fun i => h _

theorem endMulVecLin : MinpolySeparableCondition_3 := by
  intro n L K _ _ _ I eigenspaceInProof hI A x hxI hsep hadj hnot
  set M := ad L K x with hM
  set f : Module.End K (MatrixMvPolynomialCondition n K) := M.mulVecLin with hf
  have hsA : Module.End.IsSemisimple (A.mulVecLin : Module.End K (MatrixMvPolynomialCondition n K)) :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree
      (LinearMap.ext fun v => by rw [← aevalIdentity_778, minpoly.aeval]; simp)
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hadj
  obtain ⟨q, hq0Impl⟩ := hadj
  have hq : aeval A q = M := hq0Impl
  have hfq : f = aeval A.mulVecLin q :=
    LinearMap.ext fun v => by rw [← aevalIdentity_778, hq, hf, Matrix.mulVecLin_apply]
  have hD : ⨆ μ, f.eigenspace μ = ⊤ := by
    rw [hfq]; exact (hsA.aeval q).iSup_eigenspace_eq_top
  have hIf : ∀ w ∈ I, f w ∈ I := by
    intro w hw
    have hw' : w ∈ inlEqMvPolynomial L I := by rw [hI.1.2]; exact Submodule.mem_top
    simp only [inlEqMvPolynomial, Submodule.mem_iInf, Submodule.mem_comap] at hw'
    exact hw' x hxI
  obtain ⟨w, hwI, hNotLeIffExists_5⟩ := SetLike.not_le_iff_exists.mp hnot
  have hEigenspaceIdentity : w ∉ ⨆ i : ℤ, f.eigenspace (i : K) := hNotLeIffExists_5
  obtain ⟨analyticAtInProof, hAnalyticAtRange, hLogEqLogNonneg_93, hw0⟩ := aevalNeZero_53 hD hEigenspaceIdentity
  set finsuppStrictBound := aeval f (lagrangeBasis f analyticAtInProof) w with argInProof_23
  have hEigenspace : finsuppStrictBound ∈ I := aevalMemI I hIf _ w hwI
  have hEigenspaceEqAnalyticAt : finsuppStrictBound ∈ f.eigenspace analyticAtInProof := aevalMemEigenspace_2 hD analyticAtInProof w
  obtain ⟨φ, hφ1, hAnalyticAt_11⟩ := existsProjectiveExistsDualEqOne_3 analyticAtInProof hLogEqLogNonneg_93
  obtain ⟨hNpos, hNe⟩ := denIdentity_23 φ (minpolyRoots f)
  set N := ∏ μ ∈ minpolyRoots f, (φ μ).den with hN
  obtain ⟨ζ, hζ⟩ := existsIsPrimitiveRoot (K := K) hNpos
  have hValueNonneg_2 : ζ ≠ 0 := hζ.ne_zero hNpos.ne'
  let e : K → ℤ := fun μ => ⌊(N : ℚ) * φ μ⌋
  let c : K → K := fun μ => ζ ^ (e μ)
  have he : ∀ μ ∈ minpolyRoots f, ((e μ : ℤ) : ℚ) = N * φ μ := hNe
  have addMembership_19 : ∀ μ ν, μ ∈ minpolyRoots f → ν ∈ minpolyRoots f → μ + ν ∈ minpolyRoots f → c (μ + ν) = c μ * c ν := by
    intro μ ν hμ hν hμν
    have : e (μ + ν) = e μ + e ν := by
      have h1 := he _ hμν; have h2 := he _ hμ; have h3 := he _ hν
      rw [map_add, mul_add, ← h2, ← h3] at h1
      exact_mod_cast h1
    simp only [c, this, zpow_add₀ hValueNonneg_2]
  have hPowIdentity_910 : ∀ μ ∈ minpolyRoots f, c μ ^ N = 1 := by
    intro μ _
    simp only [c]
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hζ.pow_eq_one, _root_.one_zpow]
  have hMinpolyRoots : ∀ i : ℤ, ((i : K)) ∈ minpolyRoots f → c i = 1 := by
    intro i hi
    have hInjectiveEqMvPolynomial : φ (i : K) = i := by
      have : (i : K) = (i : ℚ) • (1 : K) := by rw [Rat.smul_one_eq_cast, Rat.cast_intCast]
      rw [this, map_smul, hφ1, smul_eq_mul, mul_one]
    have : e i = N * i := by
      have h1 := he _ hi
      rw [hInjectiveEqMvPolynomial] at h1
      exact_mod_cast h1
    simp only [c, this]
    rw [_root_.zpow_mul, zpow_natCast, hζ.pow_eq_one, _root_.one_zpow]
  have hAnalyticAtIdentity_11 : c analyticAtInProof ≠ 1 := by
    intro h1
    rw [hζ.zpow_eq_one_iff_dvd] at h1
    obtain ⟨k, hk⟩ := h1
    apply hAnalyticAt_11 k
    have h2 := he _ hAnalyticAtRange
    rw [hk] at h2
    push_cast at h2
    have inlInr : (N : ℚ) ≠ 0 := by exact_mod_cast hNpos.ne'
    exact (mul_left_cancel₀ inlInr h2).symm
  let p : K[X] := ∑ μ ∈ minpolyRoots f, Polynomial.C (c μ) * lagrangeBasis f μ
  have hp : ∀ μ ∈ minpolyRoots f, p.eval μ = c μ := by
    intro μ hμ
    simp only [p, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Finset.sum_eq_single μ (fun ν _ hν => by rw [lagrangeBasisEqZero f hν hμ, mul_zero])
      (fun h => absurd hμ h), lagrangeBasisEqOne_2 f hμ, mul_one]
  set T : FlipCondition n K := aeval M p with hT
  have hTvImpl : ∀ μ v, v ∈ f.eigenspace μ → T *ᵥ v = p.eval μ • v := by
    intro μ v hvImpl
    rw [hT, aevalIdentity_778]; exact aevalEqEval_39 hvImpl p
  have hadmImpl : T ^ N = 1 := by
    refine aEqB_107 fun v => ?_
    rw [Matrix.one_mulVec]
    refine submoduleISupInduction_4 hD (P := fun v => T ^ N *ᵥ v = v) (by simp) (fun a b ha hb => by
      rw [Matrix.mulVec_add, ha, hb]) (fun μ v hvImpl => ?_) v
    rw [hT, ← map_pow, aevalIdentity_778, aevalEqEval_39 hvImpl, Polynomial.eval_pow]
    by_cases h0 : v = 0
    · simp [h0]
    rw [hp μ (minpolyMembership_4 hvImpl h0), hPowIdentity_910 μ (minpolyMembership_4 hvImpl h0), one_smul]
  have hColIdentityIdentity_6 : ∀ y v, T *ᵥ colIdentity L K y v = colIdentity L K (T *ᵥ y) (T *ᵥ v) := by
    intro y
    refine submoduleISupInduction_4 hD (P := fun y => ∀ v, T *ᵥ colIdentity L K y v = colIdentity L K (T *ᵥ y) (T *ᵥ v))
      (fun v => by simp [colIdentityEqZero_6]) (fun a b ha hb v => by
        rw [colIdentityIdentity_31, Matrix.mulVec_add, ha, hb, Matrix.mulVec_add, colIdentityIdentity_31]) ?_ y
    intro μ y hy v
    refine submoduleISupInduction_4 hD (P := fun v => T *ᵥ colIdentity L K y v = colIdentity L K (T *ᵥ y) (T *ᵥ v))
      (by simp [colIdentityEqZero_8]) (fun a b ha hb => by
        rw [colIdentityIdentity_18, Matrix.mulVec_add, ha, hb, Matrix.mulVec_add, colIdentityIdentity_18]) ?_ v
    intro ν v hvImpl
    have hbrImpl : colIdentity L K y v ∈ f.eigenspace (μ + ν) := by
      rw [endIff_2] at hy hvImpl ⊢
      exact colIdentityIdentity_25 L x y v μ ν hy hvImpl
    rw [hTvImpl _ _ hbrImpl, hTvImpl _ _ hy, hTvImpl _ _ hvImpl, colIdentityIdentity_33, colIdentityIdentity_20, smul_smul]
    by_cases hb0Impl : colIdentity L K y v = 0
    · simp [hb0Impl]
    have hy0 : y ≠ 0 := fun h => hb0Impl (by rw [h, colIdentityEqZero_6])
    have hv0Impl : v ≠ 0 := fun h => hb0Impl (by rw [h, colIdentityEqZero_8])
    have hμ := minpolyMembership_4 hy hy0
    have hν := minpolyMembership_4 hvImpl hv0Impl
    have hμν := minpolyMembership_4 hbrImpl hb0Impl
    rw [hp _ hμ, hp _ hν, hp _ hμν, addMembership_19 μ ν hμ hν hμν, mul_comm]
  have hIsUnitIdentity_14 : IsUnit T := IsUnit.of_pow_eq_one hadmImpl hNpos.ne'
  have hCardIdentity_46 : IsUnitCondition L T := by
    refine ⟨hIsUnitIdentity_14, fun y => aEqB_107 fun v => ?_⟩
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact hColIdentityIdentity_6 y v
  have hsplit : ∀ μ v, v ∈ f.eigenspace μ → T *ᵥ v = v ∨ ∃ u, v = T *ᵥ u - u := by
    intro μ v hvImpl
    by_cases h1 : p.eval μ = 1
    · left; rw [hTvImpl _ _ hvImpl, h1, one_smul]
    · right
      refine ⟨(p.eval μ - 1)⁻¹ • v, ?_⟩
      rw [Matrix.mulVec_smul, hTvImpl _ _ hvImpl, smul_smul, ← sub_smul]
      have : p.eval μ - 1 ≠ 0 := sub_ne_zero.mpr h1
      rw [show (p.eval μ - 1)⁻¹ * p.eval μ - (p.eval μ - 1)⁻¹ = (p.eval μ - 1)⁻¹ * (p.eval μ - 1) by ring,
        inv_mul_cancel₀ this, one_smul]
  refine ⟨T, Polynomial.aeval_mem_adjoin_singleton K M, hCardIdentity_46, isOfFinOrder_iff_pow_eq_one.mpr ⟨N, hNpos, hadmImpl⟩, ?_, ?_⟩
  · intro v hvImpl
    refine Submodule.iSup_induction _ (motive := fun v => T *ᵥ v = v) hvImpl (fun i v hvImpl => ?_) (by simp)
      (fun a b ha hb => by rw [Matrix.mulVec_add, ha, hb])
    have hv' : v ∈ f.eigenspace (i : K) := hvImpl
    rw [hTvImpl _ _ hv']
    by_cases h0 : v = 0
    · simp [h0]
    have hi := minpolyMembership_4 hv' h0
    rw [hp _ hi, hMinpolyRoots i hi, one_smul]
  · intro 𝔫 hsub hm
    let J : adjoinFiniteDimensional n K := sInf {V : adjoinFiniteDimensional n K | Lie.Sub L V ∧ ∀ v, T *ᵥ v - v ∈ V}
    have hJn : J ≤ 𝔫 := sInf_le ⟨hsub, hm⟩
    have hJLeIsLocalRing : ∀ v, T *ᵥ v - v ∈ J := fun v => Submodule.mem_sInf.mpr fun V hV => hV.2 v
    have hJsubImpl : Lie.Sub L J := by
      intro a ha b hb
      exact Submodule.mem_sInf.mpr fun V hV => hV.1 a (Submodule.mem_sInf.mp ha V hV) b (Submodule.mem_sInf.mp hb V hV)
    have hfix : ∀ b, T *ᵥ b = b → ∀ c' ∈ J, colIdentity L K c' b ∈ J := by
      intro b hb
      let abcAndLogarithmicRadicalBound_7 : MatrixMvPolynomialCondition n K →ₗ[K] MatrixMvPolynomialCondition n K :=
        { toFun := fun c' => colIdentity L K c' b
          map_add' := fun _ _ => colIdentityIdentity_31 L _ _ _
          map_smul' := fun _ _ => colIdentityIdentity_33 L _ _ _ }
      let mulIdentity : adjoinFiniteDimensional n K := J ⊓ J.comap abcAndLogarithmicRadicalBound_7
      have hMulIdentityEqSqrt : J ≤ mulIdentity := by
        refine sInf_le ⟨?_, fun v => ⟨hJLeIsLocalRing v, ?_⟩⟩
        · rintro a ⟨haJ, hALeB⟩ a' ⟨hMulLeMulOfNonnegRightIdentity_28, eigenspaceInProof_4⟩
          refine ⟨hJsubImpl a haJ a' hMulLeMulOfNonnegRightIdentity_28, ?_⟩
          show colIdentity L K (colIdentity L K a a') b ∈ J
          rw [colIdentityIdentity_28]
          exact sub_mem (hJsubImpl a haJ _ eigenspaceInProof_4) (hJsubImpl a' hMulLeMulOfNonnegRightIdentity_28 _ hALeB)
        · show colIdentity L K (T *ᵥ v - v) b ∈ J
          rw [colIdentityIdentity_11, ← hb, ← hColIdentityIdentity_6, hb]
          exact hJLeIsLocalRing _
      exact fun c' hc' => (hMulIdentityEqSqrt hc').2
    have hallImpl : ∀ z c', c' ∈ J → colIdentity L K c' z ∈ J := by
      intro z
      refine submoduleISupInduction_4 hD (P := fun z => ∀ c', c' ∈ J → colIdentity L K c' z ∈ J)
        (fun c' _ => by rw [colIdentityEqZero_8]; exact zero_mem _)
        (fun a b ha hb c' hc' => by rw [colIdentityIdentity_18]; exact add_mem (ha c' hc') (hb c' hc')) ?_ z
      intro μ z hz c' hc'
      rcases hsplit μ z hz with h | ⟨u, rfl⟩
      · exact hfix z h c' hc'
      · exact hJsubImpl c' hc' _ (hJLeIsLocalRing u)
    have hTopIdentity_39 : inlEqMvPolynomial L (J ⊓ I) = ⊤ := by
      refine eq_top_iff.mpr fun z _ => ?_
      simp only [inlEqMvPolynomial, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply]
      intro c' hc'
      refine ⟨hallImpl z c' hc'.1, ?_⟩
      have hz : z ∈ inlEqMvPolynomial L I := by rw [hI.1.2]; exact Submodule.mem_top
      simp only [inlEqMvPolynomial, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at hz
      exact hz c' hc'.2
    have hNeInProof : J ⊓ I ≠ ⊥ := by
      rw [Submodule.ne_bot_iff]
      refine ⟨finsuppStrictBound, ⟨?_, hEigenspace⟩, hw0⟩
      rcases hsplit analyticAtInProof finsuppStrictBound hEigenspaceEqAnalyticAt with h | ⟨u, hu⟩
      · exfalso
        rw [hTvImpl _ _ hEigenspaceEqAnalyticAt, hp _ hAnalyticAtRange] at h
        have : (c analyticAtInProof - 1) • finsuppStrictBound = 0 := by rw [sub_smul, h, one_smul, sub_self]
        exact hw0 ((smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hAnalyticAtIdentity_11))
      · rw [hu]; exact hJLeIsLocalRing u
    exact le_trans (hI.2 ⟨hNeInProof, hTopIdentity_39⟩ inf_le_right) (le_trans inf_le_left hJn)
end eigenspaceInProof_2

end PureShimura.E7
