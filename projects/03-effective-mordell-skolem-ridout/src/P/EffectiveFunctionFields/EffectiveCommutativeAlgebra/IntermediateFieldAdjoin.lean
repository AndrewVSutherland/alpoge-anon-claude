module
public import P.EffectiveFunctionFields.EffectiveCommutativeAlgebra.IsAlgebraicIntermediateField

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra.Order
open MvPolynomial Arithmetic.V.EffectiveForm

section Ring
variable {K ι : Type} [Field K] [CharZero K] {y : ι → K}

theorem aevalMemElim (a : MvPolynomial ι ℚ) : aeval y a ∈ subalgebraInProof_16 y := by
  rw [subalgebraInProof_16, Algebra.adjoin_range_eq_range_aeval]; exact ⟨a, rfl⟩

theorem totalDegreeEqAeval_3 {r : K} (hr : r ∈ subalgebraInProof_16 y) : ∃ a : MvPolynomial ι ℚ, aeval y a = r := by
  rw [subalgebraInProof_16, Algebra.adjoin_range_eq_range_aeval] at hr; exact hr

theorem aevalMembership_4 (a : MvPolynomial ι ℤ) : aeval y a ∈ subalgebraInProof_16 y := by
  have h := aeval_map_algebraMap (R := ℤ) (A := ℚ) y a
  rw [← h]; exact aevalMemElim _

theorem rMemGen {r : K} (hr : r ∈ subalgebraInProof_16 y) : r ∈ gen y :=
  IntermediateField.algebra_adjoin_le_adjoin ℚ _ hr

variable {g : ℕ} {z : Fin g → K} {O : Subring K}

theorem rMemO (hO : (O : Set K) = Submodule.span (subalgebraInProof_16 y) (Set.range z)) {r : K}
    (hr : r ∈ subalgebraInProof_16 y) : r ∈ O := by
  have h1 : (1 : K) ∈ Submodule.span (subalgebraInProof_16 y) (Set.range z) := by
    rw [← SetLike.mem_coe, ← hO]; exact O.one_mem
  have h2 := Submodule.smul_mem _ (⟨r, hr⟩ : subalgebraInProof_16 y) h1
  rw [← SetLike.mem_coe, hO]
  simpa [Subalgebra.smul_def] using h2

theorem sumIdentity_98 (hO : (O : Set K) = Submodule.span (subalgebraInProof_16 y) (Set.range z)) {x : K} :
    x ∈ O ↔ ∃ a : Fin g → K, (∀ k, a k ∈ subalgebraInProof_16 y) ∧ x = ∑ k, a k * z k := by
  rw [← SetLike.mem_coe, hO, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun k => c k, fun k => (c k).2, by rw [← hc]; simp [Subalgebra.smul_def]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨fun k => ⟨a k, ha k⟩, by simp [Subalgebra.smul_def]⟩

end Ring

section Trace
variable (E : FieldCharZeroCharZeroQuotData) (θ : E.K)

open Classical in
def intermediateFieldAdjoin_20 (x : E.K) : E.K :=
  if h : x ∈ IntermediateField.adjoin (gen E.y) {θ} then
    ((Algebra.trace (gen E.y) (IntermediateField.adjoin (gen E.y) {θ}) ⟨x, h⟩ : gen E.y) : E.K)
  else 0

theorem traceIdentity_43 (v : IntermediateField.adjoin (gen E.y) {θ}) :
    intermediateFieldAdjoin_20 E θ v = ((Algebra.trace (gen E.y) (IntermediateField.adjoin (gen E.y) {θ}) v : gen E.y) : E.K) := by
  simp [intermediateFieldAdjoin_20, v.2]

theorem sumIdentity_344 {g : ℕ} (a w : Fin g → E.K) (ha : ∀ k, a k ∈ gen E.y)
    (hw : ∀ k, w k ∈ IntermediateField.adjoin (gen E.y) {θ}) :
    intermediateFieldAdjoin_20 E θ (∑ k, a k * w k) = ∑ k, a k * intermediateFieldAdjoin_20 E θ (w k) := by
  have hmem : ∑ k, a k * w k = ((∑ k, (⟨a k, ha k⟩ : gen E.y) •
      (⟨w k, hw k⟩ : IntermediateField.adjoin (gen E.y) {θ}) : IntermediateField.adjoin (gen E.y) {θ}) : E.K) := by
    push_cast; rfl
  rw [hmem, traceIdentity_43, map_sum]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul]
  push_cast
  exact congrArg _ (traceIdentity_43 E θ ⟨w k, hw k⟩).symm

end Trace


section powerBasisInProof_3
variable (E : FieldCharZeroCharZeroQuotData) {G : ℕ → ℕ}

theorem intermediateFieldIdentity_43 {θ : E.K} (hθ : IsIntegral (gen E.y) θ) (v : IntermediateField.adjoin (gen E.y) {θ}) :
    intermediateFieldAdjoin_20 E θ v = ∑ j, (((IntermediateField.adjoin.powerBasis hθ).basis.repr
      (v * (IntermediateField.adjoin.powerBasis hθ).basis j) j : gen E.y) : E.K) := by
  classical
  rw [traceIdentity_43, Algebra.trace_eq_matrix_trace (IntermediateField.adjoin.powerBasis hθ).basis, Matrix.trace]
  push_cast
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul]

theorem intermediateFieldEqPow_2 {θ : E.K} (hθ : IsIntegral (gen E.y) θ) (i : Fin (IntermediateField.adjoin.powerBasis hθ).dim) :
    (((IntermediateField.adjoin.powerBasis hθ).basis i : IntermediateField.adjoin (gen E.y) {θ}) : E.K) =
      θ ^ (i : ℕ) := by
  rw [(IntermediateField.adjoin.powerBasis hθ).basis_eq_pow]
  push_cast
  rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.AdjoinSimple.coe_gen]

theorem submoduleMembership_19 {θ : E.K} (hθ : IsIntegral (gen E.y) θ) (v : IntermediateField.adjoin (gen E.y) {θ}) :
    (v : E.K) ∈ Submodule.span (gen E.y)
      (Set.range fun i : Fin (IntermediateField.adjoin.powerBasis hθ).dim => θ ^ (i : ℕ)) := by
  rw [← (IntermediateField.adjoin.powerBasis hθ).basis.sum_repr v]
  push_cast
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [intermediateFieldEqPow_2]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem intermediateFieldIdentity_72 {θ : E.K} (hθ : IsIntegral (gen E.y) θ) (v : IntermediateField.adjoin (gen E.y) {θ})
    (a : Fin (IntermediateField.adjoin.powerBasis hθ).dim → E.K) (ha : ∀ i, a i ∈ gen E.y)
    (hvImpl : (v : E.K) = ∑ i, a i * θ ^ (i : ℕ)) (j : Fin (IntermediateField.adjoin.powerBasis hθ).dim) :
    (((IntermediateField.adjoin.powerBasis hθ).basis.repr v j : gen E.y) : E.K) = a j := by
  have hv' : v = (IntermediateField.adjoin.powerBasis hθ).basis.equivFun.symm fun i => ⟨a i, ha i⟩ := by
    apply Subtype.ext
    rw [Module.Basis.equivFun_symm_apply, hvImpl]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intermediateFieldEqPow_2, Algebra.smul_def]
    rfl
  rw [← Module.Basis.equivFun_apply, hv', LinearEquiv.apply_symm_apply]

theorem algOfSize_49 (hG : ValuationCondition G) (hS : PairFilterLogUpdateCommData G) {θ : E.K} (hθ : IsIntegral (gen E.y) θ) {s : ℕ}
    (hs1 : 1 ≤ s) (hτ : Fintype.card E.τ ≤ s) (hθs : AlgOfSize s E.y θ)
    (hdegImpl : (minpoly (gen E.y) θ).natDegree ≤ s) {x : E.K} (hx : x ∈ IntermediateField.adjoin (gen E.y) {θ})
    (hxs : AlgOfSize s E.y x) : AlgOfSize (G^[5] s) E.y (intermediateFieldAdjoin_20 E θ x) := by
  classical
  obtain ⟨⟨phiInProof_4, hR, -, -, -, hSp, -⟩, -⟩ := hS
  have hn : (IntermediateField.adjoin.powerBasis hθ).dim ≤ s := by
    rw [IntermediateField.adjoin.powerBasis_dim]; exact hdegImpl
  have hsG : ∀ i j, i ≤ j → G^[i] s ≤ G^[j] s := fun i j hij => hG.powLeSize hij le_rfl
  have hpowImpl : ∀ j : ℕ, j ≤ s → AlgOfSize (G s) E.y (θ ^ j) := fun j hj => by
    have h := algOfSizeAeval hR E (w := fun _ : Unit => θ) (fun _ => hθs)
      (boundedDegree (boundedDegreeMvPolynomial_8 () j) hj)
    simpa using h
  have hPowEqAeval : ∀ i, AlgOfSize (G s) E.y (E.y i) := (phiInProof_4 E s θ θ hθs hθs).2.2.2.2.1
  have hG1Impl : s ≤ G s := (hG.valuationStrictBound_2 s).le
  have hcoefImpl : ∀ j : Fin (IntermediateField.adjoin.powerBasis hθ).dim, ∃ a : Fin (IntermediateField.adjoin.powerBasis hθ).dim → E.K, (∀ i, a i ∈ gen E.y ∧ AlgOfSize (G^[3] s) E.y (a i)) ∧
      x * θ ^ (j : ℕ) = ∑ i, a i * θ ^ (i : ℕ) := fun j => by
    have hxj : AlgOfSize (G^[2] s) E.y (x * θ ^ (j : ℕ)) :=
      (phiInProof_4 E (G s) x _ (algOfSize hxs hG1Impl) (hpowImpl j (j.2.le.trans hn))).2.1
    have hfy : E.FamImpl (G^[2] s) E.y := ⟨hτ.trans (hsG 0 2 (by norm_num)), hτ.trans (hsG 0 2 (by norm_num)),
      fun i => algOfSize (hPowEqAeval i) (hsG 1 2 (by norm_num))⟩
    have hfp : E.FamImpl (G^[2] s) (fun i : Fin (IntermediateField.adjoin.powerBasis hθ).dim => θ ^ (i : ℕ)) :=
      ⟨hτ.trans (hsG 0 2 (by norm_num)), by simpa using hn.trans (hsG 0 2 (by norm_num)),
        fun i => algOfSize (hpowImpl i (i.2.le.trans hn)) (hsG 1 2 (by norm_num))⟩
    have hmem : x * θ ^ (j : ℕ) ∈ Submodule.span (gen E.y) (Set.range fun i : Fin (IntermediateField.adjoin.powerBasis hθ).dim => θ ^ (i : ℕ)) := by
      have := submoduleMembership_19 E hθ (⟨x, hx⟩ * (IntermediateField.adjoin.powerBasis hθ).basis j)
      rwa [MulMemClass.coe_mul, intermediateFieldEqPow_2] at this
    obtain ⟨a, ha, hxa⟩ := hSp E (G^[2] s) E.τ (Fin (IntermediateField.adjoin.powerBasis hθ).dim) E.y _ _ hfy hfp hxj hmem
    exact ⟨a, fun i => ⟨(ha i).1, by simpa [Function.iterate_succ_apply'] using (ha i).2⟩, hxa⟩
  choose a ha hxa using hcoefImpl
  have htrImpl : intermediateFieldAdjoin_20 E θ x = ∑ j, a j j := by
    have h := intermediateFieldIdentity_43 E hθ ⟨x, hx⟩
    simp only at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine intermediateFieldIdentity_72 E hθ _ (a j) (fun i => (ha j i).1) ?_ j
    push_cast
    rw [intermediateFieldEqPow_2]
    exact hxa j
  rw [htrImpl]
  have h := algOfSizeMembership hR E (fun j : Fin (IntermediateField.adjoin.powerBasis hθ).dim => (ha j j).2) (hs1.trans (hG.bLePow 3 s))
  refine algOfSize h ?_
  rw [show G^[5] s = G (G^[4] s) from Function.iterate_succ_apply' G 4 s]
  refine hG.1 ?_
  rw [Fintype.card_fin]
  exact hG.add_memInProof le_rfl (hn.trans (hG.bLePow 3 s))

end powerBasisInProof_3

end Arithmetic.EffectiveAlgebra.Order
