import P.MilnorWoodMethod.HolomorphicFormNorms.MapMulAlgEquivEq
import P.MilnorWoodMethod.HolomorphicFormNorms.Forms

noncomputable section

namespace Arithmetic.MilnorWood.FormsL2Norm

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open GenusImpl PointedCurveAlgebra
open Hyperbolic (Space detIdentity)
open GenusImpl PointedCurveAlgebra
open Hyperbolic (Space detIdentity)

theorem hEqConjTranspose {g : ℕ} (H : Matrix (Fin g) (Fin g) ℂ) (hH : H.PosSemidef) :
    ∃ B : Matrix (Fin g) (Fin g) ℂ, H = B.conjTranspose * B := by
  open scoped MatrixOrder in
  obtain ⟨X, hX, -, ecInProof_2⟩ := CFC.exists_sqrt_of_isSelfAdjoint_of_quasispectrumRestricts
    hH.isHermitian (QuasispectrumRestricts.nnreal_of_nonneg hH.nonneg)
  refine ⟨X, ?_⟩
  rw [← ecInProof_2, ← Matrix.star_eq_conjTranspose, hX.star_eq]

theorem unfoldTsumCongrEq {X : Type} {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X n) {f f' : X → ℝ≥0∞}
    (h : ∀ x ∈ U.Ω, f x = f' x) : U.eNNRealLeMetric f = U.eNNRealLeMetric f' := by
  unfold SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric
  congr 1
  ext ξ
  exact tsum_congr fun x => h x.1 x.2.1

theorem valueEqZero_1436 {X : Type} {n : ℕ} (U : SpaceMvPolynomialIsCoveringMapOnData X n) {f : X → ℝ≥0∞}
    (h : ∀ x ∈ U.Ω, f x = 0) : U.eNNRealLeMetric f = 0 := by
  rw [unfoldTsumCongrEq U (f' := fun _ => 0) h]
  simp [SpaceMvPolynomialIsCoveringMapOnData.eNNRealLeMetric]

theorem sumGt_58 {Y : Type} [TopologicalSpace Y] {g : ℕ} (F : SpaceMvPolynomialIsCoveringMapOnData Y 1)
    (h : Fin g → Y → ℂ) (hh : ∀ i, F.OpensDifferentiableAtToMulData (h i)) (c : Fin g → ℂ) :
    F.OpensDifferentiableAtToMulData fun y => ∑ i, c i * h i y := by
  intro O σ hσ
  have e : ((fun y => ∑ i, c i * h i y) ∘ σ) = fun ξ => ∑ i, c i * (h i ∘ σ) ξ := rfl
  rw [e]
  have hs := DifferentiableOn.sum (u := Finset.univ) fun i _ => (hh i O σ hσ).const_mul (c i)
  convert hs using 1
  ext ξ
  simp

theorem matrixNeZero_66 {Y : Type} {g : ℕ} (Ω : Set Y) (h : Fin g → Y → ℂ)
    (hind : ∀ c : Fin g → ℂ, (∀ y ∈ Ω, ∑ i, c i * h i y = 0) → c = 0) :
    ∃ y : Fin g → Y, (∀ j, y j ∈ Ω) ∧ (Matrix.of fun i j => h i (y j)).det ≠ 0 := by
  classical
  let v : Ω → (Fin g → ℂ) := fun y i => h i y.1
  have hspanImpl : Submodule.span ℂ (Set.range v) = ⊤ := by
    by_contra hNeInProof
    obtain ⟨f, rEqZero, hfp⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hNeInProof) inferInstance
    apply rEqZero
    have hc := hind (fun i => f (fun j => if i = j then 1 else 0)) (by
      intro y hy
      have h1 : f (v ⟨y, hy⟩) = 0 := by
        have hm : f (v ⟨y, hy⟩) ∈ Submodule.map f (Submodule.span ℂ (Set.range v)) :=
          Submodule.mem_map_of_mem (Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩)
        rw [hfp] at hm
        exact (Submodule.mem_bot ℂ).1 hm
      rw [LinearMap.pi_apply_eq_sum_univ f] at h1
      refine Eq.trans ?_ h1
      exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm])
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    simp only [LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [congrFun hc i]; simp
  obtain ⟨κ, a, -, hspan', hli⟩ := exists_linearIndependent' ℂ v
  let b := Module.Basis.mk hli (by rw [hspan', hspanImpl])
  let e : κ ≃ Fin g := b.indexEquiv (Pi.basisFun ℂ (Fin g))
  refine ⟨fun j => (a (e.symm j)).1, fun j => (a (e.symm j)).2, ?_⟩
  have hLinearIndependentIdentity_2 : LinearIndependent ℂ (Matrix.of fun i j => h i (a (e.symm j)).1).col :=
    hli.comp e.symm e.symm.injective
  rw [Matrix.linearIndependent_cols_iff_isUnit] at hLinearIndependentIdentity_2
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hLinearIndependentIdentity_2).ne_zero

open Matrix in
theorem matrixEqOne_90 {Y : Type} [TopologicalSpace Y] {g : ℕ} (F : SpaceMvPolynomialIsCoveringMapOnData Y 1)
    (h : Fin g → Y → ℂ) (H : Matrix (Fin g) (Fin g) ℂ) (hF : PosDefENNRealCondition F h H) :
    ∃ (h' : Fin g → Y → ℂ) (B N : Matrix (Fin g) (Fin g) ℂ), PosDefENNRealCondition F h' 1 ∧
      (∀ j y, h j y = ∑ i, B i j * h' i y) ∧ (∀ i y, h' i y = ∑ j, N j i * h j y) ∧
      ‖N.det‖ ^ 2 * H.det.re = 1 := by
  classical
  obtain ⟨B, independentInProof_2⟩ := hEqConjTranspose H hF.1.posSemidef
  have hDetEqStar : H.det = star B.det * B.det := by
    rw [independentInProof_2, Matrix.det_mul, Matrix.det_conjTranspose]
  have valuationAeval : H.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det H).1 hF.1.isUnit).ne_zero
  have hd : B.det ≠ 0 := fun h0 => valuationAeval (by rw [hDetEqStar, h0, mul_zero])
  have hBuImpl : IsUnit B.det := isUnit_iff_ne_zero.2 hd
  have hNB : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hBuImpl
  have hBN : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hBuImpl
  have hCombIdentity : ∀ (c : Fin g → ℂ) y,
      ∑ i, c i * (∑ j, B⁻¹ j i * h j y) = ∑ j, (B⁻¹ *ᵥ c) j * h j y := by
    intro c y
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  refine ⟨fun i y => ∑ j, B⁻¹ j i * h j y, B, B⁻¹,
    ⟨Matrix.PosDef.one, fun i => sumGt_58 F h hF.2.1 _, ?_, ?_⟩, ?_, fun i y => rfl, ?_⟩
  · intro f hf
    obtain ⟨c, hc⟩ := hF.2.2.1 f hf
    refine ⟨B *ᵥ c, fun y hy => ?_⟩
    rw [hc y hy, hCombIdentity, Matrix.mulVec_mulVec, hNB, Matrix.one_mulVec]
  · intro c
    have e : (fun y => ‖∑ i, c i * ∑ j, B⁻¹ j i * h j y‖ₑ ^ 2) =
        fun y => ‖∑ j, (B⁻¹ *ᵥ c) j * h j y‖ₑ ^ 2 := by
      funext y
      rw [hCombIdentity]
    have hq : star (B⁻¹ *ᵥ c) ⬝ᵥ H *ᵥ (B⁻¹ *ᵥ c) =
        star c ⬝ᵥ (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ c := by
        rw [independentInProof_2, Matrix.mulVec_mulVec, Matrix.mul_assoc, hBN, Matrix.mul_one,
          Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, Matrix.mulVec_mulVec, hBN,
          Matrix.one_mulVec]
    rw [e, hF.2.2.2 (B⁻¹ *ᵥ c), hq]
  · intro j y
    calc h j y = ∑ k, (B⁻¹ * B) k j * h k y := by rw [hNB]; simp [Matrix.one_apply]
      _ = ∑ i, B i j * ∑ k, B⁻¹ k i * h k y := by
        simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  · rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hDetEqStar, Complex.star_def, Complex.conj_mul',
      norm_inv]
    have hn : ‖B.det‖ ≠ 0 := norm_ne_zero_iff.2 hd
    norm_cast
    field_simp

def matrixSubmatrix_2 {g : ℕ} (f : Fin g → Fin g) : ℂ :=
  ((1 : Matrix (Fin g) (Fin g) ℂ).submatrix f id).det

theorem submatrixEqMatrixSubmatrix {g : ℕ} (A : Matrix (Fin g) (Fin g) ℂ) (f : Fin g → Fin g) :
    (A.submatrix f id).det = matrixSubmatrix_2 f * A.det := by
  rw [matrixSubmatrix_2, ← Matrix.det_mul]
  congr 1
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

theorem matrixSubmatrixEqFactorial (g : ℕ) :
    ∑ f : Fin g → Fin g, ‖matrixSubmatrix_2 f‖ ^ 2 = (g.factorial : ℝ) := by
  classical
  have hz : ∀ f ∈ (Finset.univ : Finset (Fin g → Fin g)),
      f ∉ Finset.univ.image (fun σ : Equiv.Perm (Fin g) => (σ : Fin g → Fin g)) →
        ‖matrixSubmatrix_2 f‖ ^ 2 = 0 := by
    intro f _ hf
    have hni : ¬ Function.Injective f := by
      intro hinj
      exact hf (Finset.mem_image.2
        ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), Finset.mem_univ _, rfl⟩)
    simp only [Function.Injective, not_forall] at hni
    obtain ⟨i, j, hij, hNeInProof⟩ := hni
    have h0 : matrixSubmatrix_2 f = 0 :=
      Matrix.det_zero_of_row_eq hNeInProof (by
        show (fun k => (1 : Matrix (Fin g) (Fin g) ℂ) (f i) (id k)) =
          fun k => (1 : Matrix (Fin g) (Fin g) ℂ) (f j) (id k)
        rw [hij])
    simp [h0]
  rw [← Finset.sum_subset (Finset.subset_univ _) hz,
    Finset.sum_image (fun σ _ τ _ h => DFunLike.coe_injective h)]
  have h1 : ∀ σ : Equiv.Perm (Fin g), ‖matrixSubmatrix_2 (σ : Fin g → Fin g)‖ ^ 2 = 1 := by
    intro σ
    rw [matrixSubmatrix_2, Matrix.det_permute, Matrix.det_one, mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  simp [h1, Fintype.card_perm]

def equivArrowCongr_3 (l g : ℕ) : (Fin (l * g) → Fin g) ≃ (Fin l → Fin g → Fin g) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans (Equiv.curry _ _ _)

theorem finProdFinEquivIdentity_4 {l g : ℕ} (I : Fin (l * g) → Fin g) (m : Fin l) (k : Fin g) :
    equivArrowCongr_3 l g I m k = I (finProdFinEquiv (m, k)) := rfl

theorem prodEqSum_26 {l g : ℕ} (φ : (Fin g → Fin g) → ℝ) :
    ∑ I : Fin (l * g) → Fin g, ∏ m, φ (equivArrowCongr_3 l g I m) = (∑ f, φ f) ^ l := by
  classical
  rw [Equiv.sum_comp (equivArrowCongr_3 l g) (fun J => ∏ m, φ (J m)),
    ← Fintype.prod_sum (fun (_ : Fin l) f => φ f), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

theorem equivEqMatrix {Y : Type} {l g : ℕ} (h' : Fin g → Y → ℂ) (y : Fin g → Y)
    (I : Fin (l * g) → Fin g) :
    ∑ σ : Fin l → Equiv.Perm (Fin g), (∏ m, (Equiv.Perm.sign (σ m) : ℂ)) *
      ∏ j, h' (I j) (y (σ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)) =
    ∏ m, ((Matrix.of fun i j => h' i (y j)).submatrix (equivArrowCongr_3 l g I m) id).det := by
  classical
  have e1 : ∀ σ : Fin l → Equiv.Perm (Fin g),
      ∏ j, h' (I j) (y (σ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)) =
        ∏ m, ∏ k, h' (equivArrowCongr_3 l g I m k) (y (σ m k)) := by
    intro σ
    rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
    simp only [Equiv.symm_apply_apply]
    rfl
  simp_rw [e1, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun m (τ : Equiv.Perm (Fin g)) =>
    (Equiv.Perm.sign τ : ℂ) * ∏ k, h' (equivArrowCongr_3 l g I m k) (y (τ k)))]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

theorem hBHh : ModelConditionCondition_66 := by
  intro _ hT g l Y _ F h H hF hB
  classical
  obtain ⟨h', B, N, hB', hCardEqBy_2, hh', hdetImpl⟩ := matrixEqOne_90 F h H hB
  have hT' := hT g (l * g) Y F h' hF hB'
  refine ⟨matrixNeZero_66 F.Ω h ?_, ?_, ?_⟩
  · intro c hc
    by_contra hNeInProof
    have hm := hB.2.2.2 c
    rw [valueEqZero_1436 F (fun y hy => by simp [hc y hy])] at hm
    have hpos := hB.1.re_dotProduct_pos hNeInProof
    have hle := ENNReal.ofReal_eq_zero.1 hm.symm
    simp only [RCLike.re_to_complex] at hpos
    linarith
  · have e : (fun y : Fin (l * g) → Y => ‖∏ j, h (finProdFinEquiv.symm j).2 (y j)‖ₑ ^ 2) =
        fun y => ‖∑ I : Fin (l * g) → Fin g,
          (∏ j, B (I j) (finProdFinEquiv.symm j).2) * ∏ j, h' (I j) (y j)‖ₑ ^ 2 := by
      funext y
      simp_rw [hCardEqBy_2]
      rw [Fintype.prod_sum]
      simp_rw [Finset.prod_mul_distrib]
    rw [e, hT'.1]
    exact ENNReal.ofReal_lt_top
  · intro G hG monicInProof_33
    obtain ⟨d, hd⟩ := hT'.2 G hG monicInProof_33
    have hENNRealGt : (existsSubalgebraAlgebraicIndependent F (l * g)).eNNRealLeMetric (fun y => ‖G y‖ₑ ^ 2) = ENNReal.ofReal (detIdentity d) := by
      rw [← hT'.1 d]
      exact unfoldTsumCongrEq _ fun y hy => by rw [hd y hy]
    set hOneIdentity_16 : ℂ := ∑ I, d I * ∏ m, matrixSubmatrix_2 (equivArrowCongr_3 l g I m) with hValueNeZero_17
    refine ⟨hOneIdentity_16 * N.det ^ l, fun y hy => ?_, ?_⟩
    · have hA : (Matrix.of fun i j => h' i (y j)).det =
          N.det * (Matrix.of fun i j => h i (y j)).det := by
        rw [← Matrix.det_transpose N, ← Matrix.det_mul]
        congr 1
        ext i j
        simp [Matrix.mul_apply, hh']
      calc evalEqCoeff_2 G y = ∑ σ : Fin l → Equiv.Perm (Fin g),
            ∑ I, d I * ((∏ m, (Equiv.Perm.sign (σ m) : ℂ)) *
            ∏ j, h' (I j) (y (σ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))) := by
            unfold evalEqCoeff_2
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [hd (fun j => y (σ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))
              (fun j => hy _), Finset.mul_sum]
            exact Finset.sum_congr rfl fun I _ => by ring
        _ = ∑ I, d I * ∑ σ : Fin l → Equiv.Perm (Fin g), (∏ m, (Equiv.Perm.sign (σ m) : ℂ)) *
            ∏ j, h' (I j) (y (σ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)) := by
            rw [Finset.sum_comm]
            simp_rw [Finset.mul_sum]
        _ = ∑ I, d I * ((∏ m, matrixSubmatrix_2 (equivArrowCongr_3 l g I m)) *
            (Matrix.of fun i j => h' i (y j)).det ^ l) := by
            refine Finset.sum_congr rfl fun I _ => ?_
            rw [equivEqMatrix]
            simp_rw [submatrixEqMatrixSubmatrix]
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = hOneIdentity_16 * N.det ^ l * (Matrix.of fun i j => h i (y j)).det ^ l := by
            rw [hA, mul_pow, hValueNeZero_17, Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun I _ => by ring
    · have hnorm : ‖hOneIdentity_16 * N.det ^ l‖ ^ 2 * H.det.re ^ l = ‖hOneIdentity_16‖ ^ 2 := by
        rw [norm_mul, norm_pow]
        have e : (‖hOneIdentity_16‖ * ‖N.det‖ ^ l) ^ 2 * H.det.re ^ l =
            ‖hOneIdentity_16‖ ^ 2 * (‖N.det‖ ^ 2 * H.det.re) ^ l := by ring
        rw [e, hdetImpl, one_pow, mul_one]
      have h1 : ‖hOneIdentity_16‖ ≤ ∑ I, ‖d I‖ * ‖∏ m, matrixSubmatrix_2 (equivArrowCongr_3 l g I m)‖ := by
        rw [hValueNeZero_17]
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp_rw [norm_mul]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun I => ‖d I‖)
        (fun I => ‖∏ m, matrixSubmatrix_2 (equivArrowCongr_3 l g I m)‖)
      have h3 : ∑ I : Fin (l * g) → Fin g, ‖∏ m, matrixSubmatrix_2 (equivArrowCongr_3 l g I m)‖ ^ 2 =
          (g.factorial : ℝ) ^ l := by
        simp_rw [norm_prod, ← Finset.prod_pow]
        rw [prodEqSum_26 (fun f => ‖matrixSubmatrix_2 f‖ ^ 2), matrixSubmatrixEqFactorial]
      have hcs : ‖hOneIdentity_16‖ ^ 2 ≤ (g.factorial : ℝ) ^ l * detIdentity d := by
        calc ‖hOneIdentity_16‖ ^ 2 ≤ (∑ I, ‖d I‖ * ‖∏ m, matrixSubmatrix_2 (equivArrowCongr_3 l g I m)‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ ≤ _ := h2
          _ = (g.factorial : ℝ) ^ l * detIdentity d := by rw [h3, mul_comm]; rfl
      rw [hnorm, hENNRealGt]
      calc ENNReal.ofReal (‖hOneIdentity_16‖ ^ 2) ≤ ENNReal.ofReal ((g.factorial : ℝ) ^ l * detIdentity d) :=
            ENNReal.ofReal_le_ofReal hcs
        _ = (g.factorial : ℝ≥0∞) ^ l * ENNReal.ofReal (detIdentity d) := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
              ENNReal.ofReal_natCast]

end Arithmetic.MilnorWood.FormsL2Norm
