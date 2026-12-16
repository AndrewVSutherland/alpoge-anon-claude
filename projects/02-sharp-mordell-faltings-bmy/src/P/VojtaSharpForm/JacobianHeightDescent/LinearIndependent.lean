module
public import P.VojtaSharpForm.JacobianHeightDescent.SizeDimCondition
public import P.VojtaSharpForm.JacobianHeightDescent.ExistsMaxSubmatrix

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Matrix
open Fintype (card)

namespace GermDerivationCondition_2

section Values
variable {K F : Type} [Field K] [Field F] (z : Arithmetic.V.PointImpl K F)

theorem pointEq {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [Arithmetic.V.PointImpl.val, h]

theorem valueEqZero_2 : z.val 0 = 0 := by
  rw [pointEq z (zero_mem z.A)]
  exact map_zero z.φ

theorem addNePadicValRat {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [pointEq z (add_mem hx hy), pointEq z hx, pointEq z hy]
  exact map_add z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem algebraMapInProof_2 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [pointEq z (mul_mem hx hy), pointEq z hx, pointEq z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem algebraMapEqSum {σ : Type} (s : Finset σ) (g : σ → K) (h : ∀ i, g i ∈ z.A) :
    z.val (∑ i ∈ s, g i) = ∑ i ∈ s, z.val (g i) := by
  induction s using Finset.cons_induction with
  | empty => simp [valueEqZero_2]
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, addNePadicValRat z (h i) (sum_mem fun j _ => h j), ih]

theorem mvPolynomialIdentity_16 {σ : Type} (Y : σ → K) (hY : ∀ o, Y o ∈ z.A) (P : MvPolynomial σ ℤ) :
    aeval Y P ∈ z.A ∧ z.val (aeval Y P) = aeval (z.val ∘ Y) P := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    have hn : (n : K) ∈ z.A := intCast_mem z.A n
    refine ⟨by simp [hn], ?_⟩
    have : (⟨(n : K), hn⟩ : z.A) = (n : z.A) := Subtype.ext (by simp)
    simp [pointEq z hn, this]
  | add p q hp hq =>
    rw [map_add, map_add, addNePadicValRat z hp.1 hq.1, hp.2, hq.2]
    exact ⟨add_mem hp.1 hq.1, rfl⟩
  | mul_X p o hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X, algebraMapInProof_2 z hp.1 (hY o), hp.2]
    exact ⟨mul_mem hp.1 (hY o), rfl⟩

end Values

theorem aevalIdentity_42 {K σ : Type} [Field K] [CharZero K] [Fintype σ] [DecidableEq σ] (d : Derivation ℚ K K)
    (Y : σ → K) (P : MvPolynomial σ ℤ) : d (aeval Y P) = ∑ o, aeval Y (pderiv o P) * d (Y o) := by
  induction P using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p o hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    simp only [pderiv_mul, pderiv_X, Pi.single_apply, map_add, map_mul, aeval_X, apply_ite (aeval Y),
      map_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [add_comm]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ => by ring) rfl

theorem rangeIdentity_23 (𝒢 : Germ ℚ) (hexpImpl : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ i, d (𝒢.T i) • 𝒢.D i)
    (d : Derivation ℚ 𝒢.K 𝒢.K) (y : 𝒢.K) : d y = ∑ i, d (𝒢.T i) * 𝒢.D i y := by
  conv_lhs => rw [hexpImpl d]
  simp

theorem mvPolynomialEqTop (𝒢 : Germ ℚ) (hexpImpl : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ i, d (𝒢.T i) • 𝒢.D i)
    (hD : LinearIndependent 𝒢.K 𝒢.D) {μ : Type} [Fintype μ] (w : μ → Derivation ℚ 𝒢.K 𝒢.K)
    (hw : LinearIndependent 𝒢.K w) (hcard : card μ = 𝒢.s) : Submodule.span 𝒢.K (Set.range w) = ⊤ := by
  let derivOfComplex : Module.Basis (Fin 𝒢.s) 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) := Module.Basis.mk hD fun d _ => by
    rw [hexpImpl d]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have : Module.Finite 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) := Module.Finite.of_basis derivOfComplex
  exact Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card hw, Module.finrank_eq_card_basis derivOfComplex, Fintype.card_fin, hcard])

end GermDerivationCondition_2

open GermDerivationCondition_2 in
theorem linearIndependentInProof_11 : GermDerivationCondition_2 := by
  intro updateInProof_19 _ integralNormalizationInProof 𝒢 a X L ι κ β _ _ _ _ f v u hR hU hB hvImpl mulLeAdd
  have injectiveAlgebraMap_25 := updateInProof_19 ℚ 𝒢 a X L
  have hexpImpl := injectiveAlgebraMap_25.2.2.1
  have hLinearIndependentIdentity_26 : LinearIndependent 𝒢.K 𝒢.D := (injectiveAlgebraMap_25.2.1 hR.2.2.1).1.1
  have hmem : ∀ b l, u b (f l) ∈ 𝒢.z.A := fun b l =>
    (injectiveAlgebraMap_25.2.2.2.2.2.1 (f l) (u b) hR (hU.2 l).1 fun i => hB.1.2 (Sum.inr b) i).1
  have hrank : (𝒢.mvPolynomialIffEval u f)ᵀ.rank = card β := by
    rw [rank_transpose, rank_eq_finrank_span_row, finrank_span_eq_card mulLeAdd]
  obtain ⟨I, hI⟩ := CutOutInWeightImpl.MatrixLinearIndependentCondition_4.AbsoluteValueMatrixCondition_9.submatrixNeZero _ hrank
  have hInj := CutOutInWeightImpl.MatrixLinearIndependentCondition_4.AbsoluteValueMatrixCondition_9.injectiveInProof_16 _ I hI
  have hdetImpl : (Matrix.of fun b c => 𝒢.mvPolynomialIffEval u f b (I c)).det ≠ 0 := by
    have : (Matrix.of fun b c => 𝒢.mvPolynomialIffEval u f b (I c)) = ((𝒢.mvPolynomialIffEval u f)ᵀ.submatrix I id)ᵀ := rfl
    rwa [this, det_transpose]
  let MA : Matrix β β 𝒢.z.A := Matrix.of fun b c => ⟨u b (f (I c)), hmem b (I c)⟩
  let lieInProof : Matrix β β 𝒢.K := Matrix.of fun b c => u b (f (I c))
  have lieInProof_141 : lieInProof.det ≠ 0 := by
    intro h0
    have h1 : 𝒢.z.A.subtype MA.det = lieInProof.det := by rw [RingHom.map_det]; rfl
    have h2 : MA.det = 0 := Subtype.ext (by simpa using h1.trans h0)
    apply hdetImpl
    have h3 : 𝒢.z.φ MA.det = (Matrix.of fun b c => 𝒢.mvPolynomialIffEval u f b (I c)).det := by
      rw [RingHom.map_det]
      congr 1
      ext b c
      simp [MA, Germ.mvPolynomialIffEval, pointEq _ (hmem b (I c))]
    rw [← h3, h2, map_zero]
  have hAI : AlgebraicIndependent ℚ (f ∘ I) := by
    refine (integralNormalizationInProof ℚ 𝒢 β (f ∘ I)).1.mpr (Fintype.linearIndependent_iff.mpr fun g hg => ?_)
    have hgi : ∀ i, ∑ c, g c * 𝒢.D i (f (I c)) = 0 := fun i => by
      simpa using congrFun hg i
    have hMg : lieInProof *ᵥ g = 0 := by
      funext b
      calc (lieInProof *ᵥ g) b = ∑ c, (∑ i, u b (𝒢.T i) * 𝒢.D i (f (I c))) * g c :=
            Finset.sum_congr rfl fun c _ => by rw [← rangeIdentity_23 𝒢 hexpImpl (u b) (f (I c))]; rfl
        _ = ∑ i, u b (𝒢.T i) * ∑ c, g c * 𝒢.D i (f (I c)) := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring
        _ = 0 := by simp [hgi]
    exact congrFun (eq_zero_of_mulVec_eq_zero lieInProof_141 hMg)
  have hkill : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ c, d (f (I c)) = 0) → ∀ l, d (f l) = 0 := by
    intro d hd l
    have htop := mvPolynomialEqTop 𝒢 hexpImpl hLinearIndependentIdentity_26 (Sum.elim v u) hB.1.1 (by rw [Fintype.card_sum, hB.2])
    obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).mp (htop ▸ Submodule.mem_top : d ∈ _)
    rw [Fintype.sum_sum_type] at hw
    have happ : ∀ y, (∀ k, v k y = 0) → d y = ∑ b, w (Sum.inr b) * u b y := fun y hy => by
      rw [← hw]
      simp [hy]
    have hw0 : (fun b => w (Sum.inr b)) = 0 := eq_zero_of_vecMul_eq_zero lieInProof_141 (by
      funext c
      rw [Pi.zero_apply, ← hd c, happ _ fun k => hvImpl k (I c)]
      rfl)
    rw [happ _ fun k => hvImpl k l]
    simp [congrFun hw0]
  choose P hP using fun l => (integralNormalizationInProof ℚ 𝒢 β (f ∘ I)).2 a X L (f l) hR hAI (fun c => (hU.2 (I c)).1) (hU.2 l).1
    fun d hd => hkill d hd l
  refine ⟨I, P, hInj, hdetImpl, hAI, fun l => ?_⟩
  obtain ⟨Y, hAlgebraMapEqAeval⟩ : ∃ Y : Option β → 𝒢.K, Y = fun o => o.elim (f l) (f ∘ I) := ⟨_, rfl⟩
  have hSqrtBound_2 : Y none = f l := by rw [hAlgebraMapEqAeval]; rfl
  have hYLeS : ∀ c, Y (some c) = f (I c) := fun c => by rw [hAlgebraMapEqAeval]; rfl
  have hY : ∀ o, Y o ∈ 𝒢.z.A := fun o => by
    cases o with
    | none => rw [hSqrtBound_2]; exact (hU.2 l).1.1
    | some c => rw [hYLeS]; exact (hU.2 (I c)).1.1
  have topInProof_64 : (fun o : Option β => o.elim ((𝒢.z.val ∘ f) l) ((𝒢.z.val ∘ f) ∘ I)) = 𝒢.z.val ∘ Y := by
    rw [hAlgebraMapEqAeval]
    funext o
    cases o <;> rfl
  obtain ⟨hS, h0, hd⟩ := hP l
  rw [← hAlgebraMapEqAeval] at h0
  rw [topInProof_64]
  refine ⟨hS, ?_, by rw [hAlgebraMapEqAeval]; exact hd, fun b => ?_⟩
  · rw [← (mvPolynomialIdentity_16 𝒢.z Y hY (P l)).2, h0, valueEqZero_2]
  · have hc := aevalIdentity_42 (u b) Y (P l)
    rw [h0, map_zero, Fintype.sum_option, hSqrtBound_2] at hc
    simp only [hYLeS] at hc
    have hm : ∀ o, aeval Y (pderiv o (P l)) ∈ 𝒢.z.A := fun o => (mvPolynomialIdentity_16 𝒢.z Y hY _).1
    have hv' := congrArg 𝒢.z.val hc
    rw [valueEqZero_2, addNePadicValRat _ (mul_mem (hm _) (hmem b l)) (sum_mem fun c _ => mul_mem (hm _) (hmem b (I c))),
      algebraMapInProof_2 _ (hm _) (hmem b l), algebraMapEqSum _ _ _ fun c => mul_mem (hm _) (hmem b (I c))] at hv'
    simp only [algebraMapInProof_2 _ (hm _) (hmem _ _), (mvPolynomialIdentity_16 𝒢.z Y hY _).2] at hv'
    exact hv'.symm

end Arithmetic.V.SharpForm
