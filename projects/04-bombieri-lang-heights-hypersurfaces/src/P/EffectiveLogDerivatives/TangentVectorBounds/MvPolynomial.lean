module
public import P.EffectiveLogDerivatives.TangentVectorBounds.DualConditionCondition
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
public import P.EffectiveLogDerivatives.TangentVectorBounds.Restrict
public import P.EffectiveLogDerivatives.TangentVectorBounds.HvTangent
public import P.EffectiveLogDerivatives.TangentVectorBounds.HvSubEqZero
public import P.EffectiveLogDerivatives.TangentVectorBounds.DetMapDet

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.mvPolynomialMatrix
namespace MvPolynomialCardCondition_13
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.Variants.LogDerivativeLemmas.Field.MatrixTranslateIsSymmPhaseCases
open Fintype (card)

section Point
variable {K F : Type} [Field K] [Field F] (z : PointImpl K F)

theorem algebraMapInProof_2 {p q : K} (hp : p ∈ z.A) (hq : q ∈ z.A) : z.val (p * q) = z.val p * z.val q := by
  rw [CoeEtaCoeSubtypeTheory.pointEq z hp, CoeEtaCoeSubtypeTheory.pointEq z hq,
    CoeEtaCoeSubtypeTheory.pointEq z (z.A.mul_mem hp hq)]
  exact z.φ.map_mul ⟨p, hp⟩ ⟨q, hq⟩

theorem valuationEqOne : z.val 1 = 1 := by
  rw [CoeEtaCoeSubtypeTheory.pointEq z z.A.one_mem]
  exact z.φ.map_one

theorem xEqZero_10 {p : K} (hp : p ∈ z.A) (hi : p⁻¹ ∈ z.A) (h : z.val p = 0) : p = 0 := by
  by_contra hNeInProof
  have := algebraMapInProof_2 z hp hi
  rw [mul_inv_cancel₀ hNeInProof, valuationEqOne, h, zero_mul] at this
  exact one_ne_zero this

theorem eqOrNeInvZeroEq {p : K} (hp : p ∈ z.A) (hi : p⁻¹ ∈ z.A) : z.val p⁻¹ = (z.val p)⁻¹ := by
  by_cases h0 : p = 0
  · subst h0
    have h0 : z.val (0 : K) = 0 := by
      rw [CoeEtaCoeSubtypeTheory.pointEq z z.A.zero_mem]
      exact z.φ.map_zero
    rw [inv_zero, h0, inv_zero]
  · have := algebraMapInProof_2 z hp hi
    rw [mul_inv_cancel₀ h0, valuationEqOne] at this
    exact (eq_inv_of_mul_eq_one_right this.symm)


theorem valueEqZero_2 : z.val 0 = 0 := by
  rw [CoeEtaCoeSubtypeTheory.pointEq z z.A.zero_mem]
  exact z.φ.map_zero

end Point

theorem unfoldSumCongrEq_2 {F B B' ι ι' : Type} [Field F] [NumberField F] (j : B → F) (u : B → ι → F)
    (a : InfinitePlace F → B) (b : FinitePlace F → B) (j' : B' → F) (u' : B' → ι' → F)
    (a' : InfinitePlace F → B') (b' : FinitePlace F → B') (ha : ∀ w, j (a w) = j' (a' w))
    (hb : ∀ w, j (b w) = j' (b' w)) (hu : ∀ w : FinitePlace F, (∃ i, w (u (b w) i) ≠ 1) ↔ ∃ i, w (u' (b' w) i) ≠ 1) :
    infinitePlaceMult j u a b = infinitePlaceMult j' u' a' b' := by
  unfold infinitePlaceMult
  congr 1
  · exact Finset.sum_congr rfl fun w _ => by rw [ha w]
  · refine finsum_congr fun w => ?_
    rw [hb w]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd ((hu w).1 h1) h2
    · exact absurd ((hu w).2 h2) h1
    · rfl


theorem boundedDegree_18 {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : Bounded e P) : Bounded e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem algOfSize_6 {τ K : Type} [CommRing K] {y : τ → K} {p : K} {e e' : ℕ} (h : e ≤ e')
    (hp : AlgOfSize e y p) : AlgOfSize e' y p := by
  obtain ⟨P, hP0, hPb, hPe⟩ := hp
  exact ⟨P, hP0, boundedDegree_18 h hPb, hPe⟩

theorem valueNonneg_2 {F : Type} [Field F] [NumberField F] (p : F) : 0 ≤ ht p :=
  div_nonneg (Height.zero_le_logHeight₁ p) (Nat.cast_nonneg _)

def mvPolynomialInProof_130 {ι : Type} (n : ℕ) (α : Fin n → ι) : MvPolynomial (ι ⊕ Unit) ℤ :=
  ∑ k : Fin n, X (.inl (α k)) * X (.inr ()) ^ (k : ℕ)

theorem boundedDegreeMvPolynomial_20 {ι : Type} (n : ℕ) (α : Fin n → ι) : Bounded (n + n) (mvPolynomialInProof_130 n α) := by
  obtain ⟨-, -, hX, -⟩ := boundedDegree_2 (ι ⊕ Unit) (Fin n) 0 0 0 0
  have htermImpl : ∀ k : Fin n, Bounded n (X (.inl (α k)) * X (.inr ()) ^ (k : ℕ) : MvPolynomial (ι ⊕ Unit) ℤ) := by
    intro k
    obtain ⟨-, -, -, -, -, -, -, hpowImpl, -⟩ := boundedDegree_2 (ι ⊕ Unit) (Fin n) 1 0 (X (.inr ())) 0
    obtain ⟨-, -, -, -, -, -, hmul, -⟩ :=
      boundedDegree_2 (ι ⊕ Unit) (Fin n) 1 ((k : ℕ) * 1) (X (.inl (α k))) (X (.inr ()) ^ (k : ℕ))
    obtain ⟨hmono, -⟩ := boundedDegree_2 (ι ⊕ Unit) (Fin n) (1 + (k : ℕ) * 1) n
      (X (.inl (α k)) * X (.inr ()) ^ (k : ℕ)) 0
    exact hmono (by have := k.2; omega) (hmul (hX _) (hpowImpl (hX _) k))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ := boundedDegree_2 (ι ⊕ Unit) (Fin n) n 0 0 0
  have := (hsum Finset.univ _ fun k _ => htermImpl k).1
  rwa [Finset.card_univ, Fintype.card_fin] at this

theorem aevalEqPolynomial_7 {ι F : Type} [Field F] [CharZero F] (P : Polynomial ℚ) (n : ℕ) (hn : P.natDegree < n)
    (α : Fin n → ι)
    (c : ι → F) (hc : ∀ k, c (α k) = (P.coeff k : F)) (t : F) :
    aeval (Sum.elim c fun _ : Unit => t) (mvPolynomialInProof_130 n α) = Polynomial.aeval t P ∧
      aeval (Sum.elim c fun _ : Unit => t) (pderiv (.inr ()) (mvPolynomialInProof_130 n α)) =
        Polynomial.aeval t (Polynomial.derivative P) := by
  constructor
  · rw [Polynomial.aeval_eq_sum_range' hn, ← Fin.sum_univ_eq_sum_range (fun i => P.coeff i • t ^ i)]
    simp [mvPolynomialInProof_130, hc, Algebra.smul_def]
  · rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← Polynomial.derivative_map,
      Polynomial.derivative_eval, Polynomial.sum_over_range' _ (fun _ => by simp) n
        ((Polynomial.natDegree_map_le).trans_lt hn),
      ← Fin.sum_univ_eq_sum_range (fun i => (P.map (algebraMap ℚ F)).coeff i * (i : F) * t ^ (i - 1))]
    simp [mvPolynomialInProof_130, hc, mul_assoc]

theorem matrixDetIdentity_2 {σ ι K F : Type} [Fintype σ] [DecidableEq σ] [Field K] [Field F] (z : PointImpl K F)
    (x' : ι → K) (v' : σ → ι → K) (x : ι → F) (v : σ → ι → F) (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l)
    (hxi : ∀ l, (x' l)⁻¹ ∈ z.A) (hvImpl : ∀ s l, v' s l ∈ z.A ∧ z.val (v' s l) = v s l) (I : σ → ι) :
    matrixDet_3 x' v' I ∈ z.A ∧ z.val (matrixDet_3 x' v' I) = matrixDet_3 x v I := by
  set W : σ × σ → K := fun p => v' p.1 (I p.2) / x' (I p.2)
  have hW : ∀ p, W p ∈ z.A ∧ z.val (W p) = v p.1 (I p.2) / x (I p.2) := fun p => by
    simp only [W, div_eq_mul_inv]
    refine ⟨z.A.mul_mem (hvImpl _ _).1 (hxi _), ?_⟩
    rw [algebraMapInProof_2 z (hvImpl _ _).1 (hxi _), eqOrNeInvZeroEq z (hx _).1 (hxi _), (hvImpl _ _).2, (hx _).2]
  have h := CoeEtaCoeSubtypeTheory.mvPolynomialIdentity_16 z W _ hW
    (Matrix.of fun s t => (X (s, t) : MvPolynomial (σ × σ) ℤ)).det
  rw [MapDetAlgHomTheory.aevalEqMatrix, MapDetAlgHomTheory.aevalEqMatrix] at h
  simpa [matrixDet_3, W] using h

theorem algebraMapEqMatrixDet (hTB : Field.ArithmeticRelativeFormCondition_2) {σ ν K : Type} [Fintype σ] [DecidableEq σ] [Fintype ν]
    [DecidableEq ν] [Field K] [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x' : σ ⊕ ν → K)
    (hzero' : ∀ i, aeval x' (ρ i) = 0) (hdet' : (Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ i))).det ≠ 0)
    (hind : AlgebraicIndependent ℚ (x' ∘ .inl)) :
    ∃ (v' : σ → σ ⊕ ν → K) (aevalEqPolynomial : Basis (Fin (card σ)) (gen x') (Derivation ℚ (gen x') (gen x'))),
      TangentImpl ρ x' v' ∧ ∀ I : σ → σ ⊕ ν, algebraMap (gen x') K
        (matrixDet_2 aevalEqPolynomial (HzeroFieldRangeValTheory.restrictImpl x' ∘ I ∘ (Fintype.equivFin σ).symm)) = matrixDet_3 x' v' I := by
  open HzeroFieldRangeValTheory in
  set ι : gen x' →+* K := algebraMap (gen x') K
  have hinj : Function.Injective ι := ι.injective
  set x₀ := restrictImpl x'
  have hcomp : ι ∘ x₀ = x' := algebraMapEqW x'
  have logHeightLeFinrank : ∀ p : MvPolynomial (σ ⊕ ν) ℤ, ι (aeval x₀ p) = aeval x' p := fun p => by
    rw [mvPolynomialIdentity_7, hcomp]
  have hzeroImpl : ∀ i, aeval x₀ (ρ i) = 0 := fun i => hinj (by rw [logHeightLeFinrank, hzero', map_zero])
  have hdetImpl : (Matrix.of fun i j => aeval x₀ (pderiv (.inr j) (ρ i))).det ≠ 0 := by
    intro h
    apply hdet'
    have := congrArg ι h
    rw [RingHom.map_det, map_zero] at this
    rw [← this]
    congr 1
    ext i j
    simp [logHeightLeFinrank]
  have hAlgebraicIndependentIdentity_5 : AlgebraicIndependent ℚ (x₀ ∘ .inl) :=
    AlgebraicIndependent.of_comp (gen x').val (by exact hind)
  obtain ⟨aevalEqPolynomial, hderImpl⟩ := hTB σ ν (gen x') ρ x₀ (genEqTop_2 x') hzeroImpl hdetImpl hAlgebraicIndependentIdentity_5
  obtain ⟨-, -, hδ, hsum⟩ := hderImpl
  refine ⟨fun s l => ι (aevalEqPolynomial s (x₀ l)), aevalEqPolynomial.reindex (Fintype.equivFin σ), ⟨hzero', hdet', fun s t => ?_, fun s i => ?_⟩,
    fun I => ?_⟩
  · have h := hδ s t
    simp only at h ⊢
    rw [h]
    split_ifs <;> simp
  · have := congrArg ι (hsum s i)
    rw [map_zero, map_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, logHeightLeFinrank]
  · rw [matrixDet_2, RingHom.map_det, matrixDet_3, ← Matrix.det_submatrix_equiv_self (Fintype.equivFin σ).symm]
    congr 1
    ext a i
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
      Basis.reindex_apply, Function.comp_apply, map_div₀]
    rfl

end MvPolynomialCardCondition_13

open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.Variants.LogDerivativeLemmas.Field.MatrixTranslateIsSymmPhaseCases MvPolynomialCardCondition_13
open Fintype (card)

theorem liftCondition_54 : LiftCondition_66 := by
  classical
  intro hclosedInProof_2 baseInProof_25 hMin hTB G G₁ H G' hAr bGt hLogLePow_16 zeroRe bGtHcard depthInProof_20 g σ ν _ _ _ _ ρ hcard hρ F _ _ hdegImpl x v a b hT
    hS hjaImpl hjb hContradiction
  obtain ⟨hL1Impl, hGH, hL2⟩ := hAr
  have hG : ValuationCondition G := hL1Impl.1
  have hH : ValuationCondition H := hL2.1
  have hCoeffIdentity_14 : ∀ k c, G^[k] c ≤ H^[k] c := fun k c =>
    hG.1.iterate_le_of_le (fun c => (hG.powLeSize (i := 1) (j := 99) (by norm_num) le_rfl).trans
      ((hL1Impl.2 c).trans (hGH c))) k c
  set g₀ := 2 * (g + 1) * (g + 1) with hzeroInProof
  have hg₀ : g₀ ≤ H^[3] g := by
    have h1 : g + 1 ≤ H^[1] g := hH.valuationStrictBound_2 g
    have h2 : 2 ≤ H^[1] g := le_trans (by omega) (hH.addBound_4 g)
    exact hH.mulLeMax (hH.mulLeMax h2 h1) (hH.up h1 (by norm_num))
  have hPowEqPowBound_17 : H g₀ ≤ H^[4] g := hH.powBoundInProof_4 hg₀
  set S : ℝ := ∑ l, ht (x l) with consInProof_35
  have hdropHyp : (H g₀ : ℝ) ≤ S :=
    le_trans (by exact_mod_cast (hH.up hPowEqPowBound_17 (by norm_num : 4 ≤ 99)).trans (hL2.2 g)) hS
  have hS1 : (1 : ℝ) ≤ S := le_trans (by exact_mod_cast (by have := hH.addBound_4 g₀; omega : 1 ≤ H g₀)) hdropHyp
  have hxS : ∀ l, ht (x l) ≤ S := fun l =>
    Finset.single_le_sum (f := fun l => ht (x l)) (fun l _ => valueNonneg_2 _) (Finset.mem_univ l)
  have finiteIndexInProof_21 : card σ ≤ g := by have := hcard; rw [Fintype.card_sum] at this; omega
  let ω : (σ ⊕ ν) × Fin (g + 1) → ℚ := fun t => (minpoly ℚ (x t.1)).coeff t.2
  have hτ : card ((σ ⊕ ν) × Fin (g + 1)) ≤ g₀ := by
    rw [Fintype.card_prod, Fintype.card_fin]
    have := Nat.mul_le_mul_right (g + 1) hcard
    nlinarith
  have hω : ∀ t, ht (ω t) ≤ g₀ * S := by
    intro t
    have h := hMin F (x t.1) t.2
    have hd : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast hdegImpl
    have hx0 := valueNonneg_2 (x t.1)
    have hxt := hxS t.1
    have hAddIdentity_131 : (g₀ : ℝ) = 2 * (g + 1) * (g + 1) := by push_cast [hzeroInProof]; ring
    have hgr : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    calc ht (ω t) ≤ finrank ℚ F * (ht (x t.1) + 1) := h
      _ ≤ g * (S + 1) := mul_le_mul hd (by linarith) (by linarith) hgr
      _ ≤ g * (2 * S) := mul_le_mul_of_nonneg_left (by linarith) hgr
      _ ≤ g₀ * S := by
        have h2 : (g : ℝ) * 2 ≤ 2 * (g + 1) * (g + 1) := by nlinarith
        rw [hAddIdentity_131]
        nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ S)]
  obtain ⟨X₀, hValuationIdentity_3⟩ := baseInProof_25
  obtain ⟨X, -, g₁, ⟨α, hα, -⟩, hHdropHyp, hg₁, hX⟩ := depthInProof_20 X₀ g₀ S _ ω hτ hω (hValuationIdentity_3 H g₀ S hdropHyp)
  have hLeTransIdentity_15 : g ≤ g₁ := le_trans (by nlinarith) hHdropHyp
  have hPowIdentity_92 : g₁ ≤ H^[4] g := hg₁.trans hPowEqPowBound_17
  have hbound : ∀ k ≤ 95, G^[k] g₁ ≤ G' g := fun k hk =>
    (hCoeffIdentity_14 k g₁).trans ((hH.1.iterate k hPowIdentity_92).trans (by
      rw [← Function.iterate_add_apply]
      exact (hH.powLeSize (by omega) le_rfl).trans (hL2.2 g)))
  have hXs : X.CardNatAbsCondition g₁ := hX.1
  have hSubfieldIdentity_10 : ∀ l, (minpoly ℚ (x l)).natDegree < g + 1 := fun l =>
    (minpoly.natDegree_le (x l)).trans_lt (by omega)
  have hfx := fun l => aevalEqPolynomial_7 (minpoly ℚ (x l)) (g + 1) (hSubfieldIdentity_10 l) (fun k => α (l, k))
    (fun k => ((X.z.val (X.w k) : ℚ) : F)) (fun k => by rw [hα]) (x l)
  obtain ⟨K₁, _, _, _, 𝒯, x', z, hoverImpl, hD, hx', hvalImpl, hgen⟩ := zeroRe X g₁ (σ ⊕ ν) F x
    (fun l => mvPolynomialInProof_130 (g + 1) fun k => α (l, k)) hXs
    (fun l => boundedDegree_18 (by nlinarith) (boundedDegreeMvPolynomial_20 _ _))
    (fun l => ⟨(hfx l).1.trans (minpoly.aeval ℚ (x l)), by
      rw [(hfx l).2]
      exact Polynomial.Separable.aeval_derivative_ne_zero (Algebra.IsSeparable.isSeparable ℚ (x l))
        (minpoly.aeval ℚ (x l))⟩) (hcard.trans hLeTransIdentity_15)
  set g₂ := G^[3] g₁
  have algebraMapInProof_156 : ∀ k, k ≤ 96 → X.DisjointSubgroupEquivCondition G (G^[k] g₁) S := fun k hk =>
    hclosedInProof_2 G G₁ X g₁ (G^[k] g₁) k S hG (hG.bLePow k g₁) le_rfl
      (fun c _ => (hG.powLeSize (by omega) le_rfl).trans (hL1Impl.2 c)) hX
  have hX₂ : X.DisjointSubgroupEquivCondition G g₂ S := algebraMapInProof_156 3 (by norm_num)
  have hNeInProof : ¬ Exceptional (G (G g₂)) (X.z.val ∘ X.y) := by
    obtain ⟨-, -, g', -, -, hswapInProof⟩ := algebraMapInProof_156 4 (by norm_num)
    exact fun h => hswapInProof (Or.inl h)
  have leMaxRight : AlgOfSizeCondition (G g₂) (algebraMap X.K K₁ ∘ X.y) z :=
    (hgen (G g₂) (hG.bLePow 4 g₁)).resolve_left hNeInProof
  have hyind : AlgebraicIndependent ℚ (algebraMap X.K K₁ ∘ X.y) :=
    hXs.indep.map' (f := (algebraMap X.K K₁).toRatAlgHom) (algebraMap X.K K₁).injective
  let E : FieldCharZeroCharZeroQuotData := ⟨K₁, Fin X.m ⊕ Fin X.s, algebraMap X.K K₁ ∘ X.y, hyind⟩
  have hCardEqCardLe : card E.τ ≤ g₁ := by have := hXs.card_le; change card (Fin X.m ⊕ Fin X.s) ≤ g₁; omega
  have hsx : ∀ l, AlgOfSize (G g₁) E.y (x' l) := fun l => (hx' l).1
  have hAlgOfSizeIdentity_9 : ∀ l, AlgOfSize (G (G g₁)) E.y (x' l)⁻¹ := fun l =>
    (bGt.1 E (G g₁) _ _ (hsx l) (hsx l)).2.2.2.1
  have honeImpl : Bounded (G g₁) (1 : MvPolynomial (σ ⊕ ν) ℤ) := by
    have := (boundedDegree_2 (σ ⊕ ν) Unit (G g₁) 0 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
    rwa [map_one] at this
  have hr : ∀ i, AlgOfSize (G (G g₁)) E.y (aeval x' (ρ i)) := fun i =>
    (bGt.2.1 E (G g₁) (σ ⊕ ν)).1 x' _ hsx
      ⟨ρ i, 1, boundedDegree_18 (hLeTransIdentity_15.trans (hG.bLePow 1 g₁)) (hρ i), honeImpl, by simp, by simp⟩
  have hri : ∀ i, AlgOfSize (G (G (G g₁))) E.y (aeval x' (ρ i))⁻¹ := fun i =>
    (bGt.1 E _ _ _ (hr i) (hr i)).2.2.2.1
  have hmem : ∀ (k : ℕ) (p : K₁), k ≤ 4 → AlgOfSize (G^[k] g₁) E.y p → p ∈ z.A := fun k p hk hp =>
    leMaxRight p (algOfSize_6 (hG.powLeSize (i := k) (j := 4) hk le_rfl) hp)
  have hxA : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l := fun l => ⟨hmem 1 _ (by norm_num) (hsx l), (hx' l).2⟩
  have hHstop : ∀ l, (x' l)⁻¹ ∈ z.A := fun l => hmem 2 _ (by norm_num) (hAlgOfSizeIdentity_9 l)
  have hzero' : ∀ i, aeval x' (ρ i) = 0 := fun i =>
    xEqZero_10 z (CoeEtaCoeSubtypeTheory.mvPolynomialIdentity_16 z x' x hxA (ρ i)).1 (hmem 3 _ (by norm_num) (hri i))
      (by rw [(CoeEtaCoeSubtypeTheory.mvPolynomialIdentity_16 z x' x hxA (ρ i)).2, hT.1 i])
  have hspec : Specialises x' x := fun p hp => by
    rw [← (CoeEtaCoeSubtypeTheory.mvPolynomialIdentity_16 z x' x hxA p).2, hp, valueEqZero_2]
  have hdet' := detInProof_3 σ ν K₁ F ρ x' x hspec hT.2.1
  by_cases hind : AlgebraicIndependent ℚ (x' ∘ .inl)
  swap
  · obtain ⟨P, hP0, hPb, hPx⟩ := bGt.2.2.1 E (G g₁) σ (x' ∘ .inl)
      ⟨hCardEqCardLe.trans (hG.bLePow 1 g₁), finiteIndexInProof_21.trans (hLeTransIdentity_15.trans (hG.bLePow 1 g₁)), fun l => hsx _⟩ hind
    refine ⟨P, hP0, boundedDegree_18 (hbound 2 (by norm_num)) hPb, ?_⟩
    have := (CoeEtaCoeSubtypeTheory.mvPolynomialIdentity_16 z (x' ∘ .inl) (x ∘ .inl) (fun l => hxA _) P).2
    rw [hPx, valueEqZero_2] at this
    exact this.symm
  exfalso
  obtain ⟨v', aevalEqPolynomial, hAevalIdentity_33, differentiableOnEqExp⟩ := algebraMapEqMatrixDet hTB ρ x' hzero' hdet' hind
  obtain ⟨-, polynomialAeval_26, hjqImpl⟩ := hLogLePow_16 g₁ σ ν K₁ ρ x' v' (hcard.trans hLeTransIdentity_15) (fun i => boundedDegree_18 hLeTransIdentity_15 (hρ i)) hAevalIdentity_33
  have hsvImpl : ∀ s l, AlgOfSize (G (G g₁)) E.y (v' s l) := fun s l =>
    (bGt.2.1 E (G g₁) (σ ⊕ ν)).1 x' _ hsx (polynomialAeval_26 s l)
  have hsj : ∀ I, AlgOfSize (G (G g₁)) E.y (matrixDet_3 x' v' I) := fun I =>
    (bGt.2.1 E (G g₁) (σ ⊕ ν)).1 x' _ hsx (hjqImpl I)
  have algebraMapInProof_153 : ∀ s l, v' s l ∈ z.A := fun s l => hmem 2 _ (by norm_num) (hsvImpl s l)
  have hvv := hvTangent hvSubEqZero σ ν K₁ F ρ z x' v' x v hAevalIdentity_33 hT hxA algebraMapInProof_153
  have hJImpl := fun I => matrixDetIdentity_2 z x' v' x v hxA hHstop (fun s l => ⟨algebraMapInProof_153 s l, hvv s l⟩) I
  let B := {I : σ → σ ⊕ ν // matrixDet_3 x v I ≠ 0}
  let u : B → Fin (card σ) → gen x' := fun β => HzeroFieldRangeValTheory.restrictImpl x' ∘ β.1 ∘ (Fintype.equivFin σ).symm
  have hcardB : card σ + card (σ ⊕ ν) + card B ≤ g₂ := by
    have hB : card B ≤ G^[1] g₁ := by
      refine (Fintype.card_subtype_le _).trans ?_
      rw [Fintype.card_fun]
      calc card (σ ⊕ ν) ^ card σ ≤ (g + 2) ^ (g + 2) :=
            (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
        _ ≤ G g := hG.2 g
        _ ≤ G g₁ := hG.1 hLeTransIdentity_15
    have h2 : card σ + card (σ ⊕ ν) ≤ G^[1] g₁ :=
      hG.add_memInProof (i := 0) (finiteIndexInProof_21.trans hLeTransIdentity_15) (hcard.trans hLeTransIdentity_15)
    exact hG.up (hG.add_memInProof h2 hB) (by norm_num)
  have hle : ∀ {k p}, k ≤ 3 → AlgOfSize (G^[k] g₁) E.y p → AlgOfSize g₂ E.y p := fun hk hp =>
    algOfSize_6 (hG.powLeSize hk le_rfl) hp
  have hfr := bGtHcard X g₂ S K₁ 𝒯 (gen x') (σ ⊕ ν) (algebraMap (gen x') K₁) (HzeroFieldRangeValTheory.restrictImpl x')
    (card σ) aevalEqPolynomial B u hX₂ hoverImpl hD (HzeroFieldRangeValTheory.genEqTop_2 x') hcardB
    (fun l => hle (k := 1) (by norm_num) (hsx l)) (fun β k => hle (k := 1) (by norm_num) (hsx _))
    (fun β => ⟨fun h0 => β.2 (by
        have h := (hJImpl β.1).2
        rw [← differentiableOnEqExp β.1] at h
        change z.val (algebraMap (gen x') K₁ (matrixDet_2 aevalEqPolynomial (u β))) = _ at h
        rw [h0, map_zero, valueEqZero_2] at h
        exact h.symm), by
      change AlgOfSize g₂ E.y (algebraMap (gen x') K₁ (matrixDet_2 aevalEqPolynomial (HzeroFieldRangeValTheory.restrictImpl x' ∘ β.1 ∘ _)))
      rw [differentiableOnEqExp β.1]
      exact hle (k := 2) (by norm_num) (hsj _)⟩)
    F z leMaxRight (fun y hy => (hvalImpl y hy).2) (fun w => ⟨a w, hjaImpl w⟩) (fun w => ⟨b w, hjb w⟩)
  have heq : infinitePlaceMult (matrixDet_3 x v) (fun I s => x (I s)) a b =
      infinitePlaceMult (fun β => z.val (algebraMap (gen x') K₁ (matrixDet_2 aevalEqPolynomial (u β))))
        (fun β k => z.val (algebraMap (gen x') K₁ (u β k))) (fun w => ⟨a w, hjaImpl w⟩) (fun w => ⟨b w, hjb w⟩) := by
    refine unfoldSumCongrEq_2 _ _ _ _ _ _ _ _ (fun w => ?_) (fun w => ?_) (fun w => ⟨fun ⟨i, hi⟩ => ?_, fun ⟨k, hk⟩ => ?_⟩)
    · change _ = z.val (algebraMap (gen x') K₁ (matrixDet_2 aevalEqPolynomial (HzeroFieldRangeValTheory.restrictImpl x' ∘ a w ∘ _)))
      rw [differentiableOnEqExp, (hJImpl _).2]
    · change _ = z.val (algebraMap (gen x') K₁ (matrixDet_2 aevalEqPolynomial (HzeroFieldRangeValTheory.restrictImpl x' ∘ b w ∘ _)))
      rw [differentiableOnEqExp, (hJImpl _).2]
    · refine ⟨Fintype.equivFin σ i, ?_⟩
      change w (z.val (x' (b w ((Fintype.equivFin σ).symm (Fintype.equivFin σ i))))) ≠ 1
      rwa [Equiv.symm_apply_apply, (hx' _).2]
    · refine ⟨(Fintype.equivFin σ).symm k, ?_⟩
      change w (z.val (x' (b w ((Fintype.equivFin σ).symm k)))) ≠ 1 at hk
      rwa [(hx' _).2] at hk
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hsum : ∑ l, logHeight₁ (x l) = finrank ℚ F * S := by
    rw [consInProof_35, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ht, mul_div_cancel₀ _ hd.ne']
  have hg₂ : (g : ℝ) ≤ g₂ := by exact_mod_cast hLeTransIdentity_15.trans (hG.bLePow 3 g₁)
  have h1 : (1 : ℝ) / ((g₂ : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hdSImpl : 0 ≤ (finrank ℚ F : ℝ) * S := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 hdSImpl
  rw [heq, hsum] at hContradiction
  have h3 : (finrank ℚ F : ℝ) * (S / ((g₂ : ℝ) + 1)) = finrank ℚ F * S * (1 / ((g₂ : ℝ) + 1)) := by ring
  nlinarith

end Arithmetic.V.EffectiveLogDerivatives.mvPolynomialMatrix
