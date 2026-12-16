module
public import P.VojtaSharpForm.SizedDerivations.MatrixConditionCondition
public import P.VojtaSharpForm.SizedDerivations.GermSized

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm.MatrixConditionCondition_5
open Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.UltrafilterLogDerivatives
open Fintype (card)

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem germInProof_3 {κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] {x : ι → ℚ} {V : Matrix κ ι ℚ}
    {U : Matrix β ι ℚ} {G G' : ℝ} (h : ComputableFactorialCondition x V U G) (hG : G' ≤ G) : ComputableFactorialCondition x V U G' := by
  obtain ⟨o, ho, hG₀, hw⟩ := h
  exact ⟨o, ho, hG.trans hG₀, hw⟩

namespace VecMulInjectiveIffLinearTheory

theorem sumIdentity_42 {K F : Type} [Field K] [Field F] (z : PointImpl K F) {σ : Type} [Fintype σ] (p q : σ → K)
    (hp : ∀ i, p i ∈ z.A) (hq : ∀ i, q i ∈ z.A) :
    z.val (∑ i, p i * q i) = ∑ i, z.val (p i) * z.val (q i) := by
  have hmem : ∑ i, p i * q i ∈ z.A := z.A.sum_mem fun i _ => z.A.mul_mem (hp i) (hq i)
  have e : (⟨∑ i, p i * q i, hmem⟩ : z.A) = ∑ i, ⟨p i, hp i⟩ * ⟨q i, hq i⟩ := by
    ext
    simp
  have key : ∀ (y : K) (h : y ∈ z.A), z.val y = z.φ ⟨y, h⟩ := fun y h => by simp [PointImpl.val, h]
  rw [key _ hmem, e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, key _ (hp i), key _ (hq i)]

theorem finset_sum_derivation_apply {K : Type} [Field K] [CharZero K] {σ : Type} (t : Finset σ) (d : σ → Derivation ℚ K K) (y : K) :
    (∑ i ∈ t, d i) y = ∑ i ∈ t, d i y := by
  have := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℚ) (A := K) (M := K)) d t) y
  simp only [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply] at this
  exact this

theorem linearIndependentGtRow_4 (injectiveAlgebraMap_25 : CharZeroGermCondition) {𝒢 : Germ ℚ} {κ : Type} [Fintype κ]
    {w : κ → Derivation ℚ 𝒢.K 𝒢.K} (hw : LinearIndependent 𝒢.K w) :
    LinearIndependent 𝒢.K (Matrix.of fun c i => w c (𝒢.T i)).row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  refine Fintype.linearIndependent_iff.1 hw g (SizedCommutatorApplyTheory.dEqZero injectiveAlgebraMap_25 𝒢 _ fun j => ?_)
  have := congrFun hg j
  simpa [finset_sum_derivation_apply, Derivation.smul_apply, Finset.sum_apply] using this

omit [Fintype ι] in
theorem matrixCons_3 (injectiveAlgebraMap_25 : CharZeroGermCondition) {𝒢 : Germ ℚ} {a X L : ℕ} (hX : 2 ≤ X) (hR : 𝒢.IntermediateFieldValMaskMaskData a X L 2) {κ : Type}
    [Fintype κ] {f : ι → 𝒢.K} (hf : ∀ l, 𝒢.CoeffEvalCondition X L (f l)) {w : κ → Derivation ℚ 𝒢.K 𝒢.K}
    (hw : ∀ c i, 𝒢.CoeffEvalCondition X L (w c (𝒢.T i))) :
    𝒢.mvPolynomialIffEval w f = (Matrix.of fun c i => w c (𝒢.T i)).map 𝒢.z.val * 𝒢.mvPolynomialIffEval 𝒢.D f := by
  ext c l
  have hDf : ∀ i, 𝒢.D i (f l) ∈ 𝒢.z.A := fun i =>
    ((injectiveAlgebraMap_25 ℚ 𝒢 a X L).2.2.2.2.2.1 (f l) (𝒢.D i) hR (hf l) fun j => (SizedCommutatorApplyTheory.lawsInProof injectiveAlgebraMap_25 𝒢 hX).2 i j).1
  have h1 : w c (f l) = ∑ i, w c (𝒢.T i) * 𝒢.D i (f l) := by
    conv_lhs => rw [(injectiveAlgebraMap_25 ℚ 𝒢 a X L).2.2.1 (w c)]
    rw [finset_sum_derivation_apply]
    simp [Derivation.smul_apply]
  simp only [Germ.mvPolynomialIffEval, Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, h1]
  exact sumIdentity_42 _ _ _ (fun i => (hw c i).1) hDf

theorem isUnitGtDet_4 (injectiveAlgebraMap_25 : CharZeroGermCondition) (hlength : PrimeCharPCondition_4) {𝒢 : Germ ℚ} {a X L : ℕ} (hR : 𝒢.IntermediateFieldValMaskMaskData a X L 2)
    {w : Fin 𝒢.s → Derivation ℚ 𝒢.K 𝒢.K} (hw : 𝒢.LeadInlCarrier X L w) :
    IsUnit ((Matrix.of fun c i => w c (𝒢.T i)).map 𝒢.z.val).det := by
  have hN := linearIndependentGtRow_4 injectiveAlgebraMap_25 hw.1
  have hrank := (hlength ℚ 𝒢 a X L hR).1 (Fin 𝒢.s) (Fin 𝒢.s) (Matrix.of fun c i => w c (𝒢.T i))
    (by simpa using hR.1) fun c i => hw.2 c i
  have hind : LinearIndependent ℚ ((Matrix.of fun c i => w c (𝒢.T i)).map 𝒢.z.val).row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← Matrix.rank_eq_finrank_span_row, hrank,
      hN.rank_matrix]
  exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hind)

theorem powLeSize_8 {n : ℕ} (hn : 2 ≤ n) : 8 * (n + 1) ^ 2 ≤ 2 ^ size n := by
  unfold size
  have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2 : n - 1 < 2 ^ (n - 1) := Nat.lt_two_pow_self
  have hp : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  have h3 : n + 2 ≤ 2 ^ n := by omega
  have h4 : 2 ^ (n + 2) ≤ 2 ^ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h3
  have h5 : 2 * n + 3 ≤ 2 ^ (n + 2) := by rw [pow_add]; norm_num; omega
  calc 8 * (n + 1) ^ 2 ≤ 8 * (2 ^ n) ^ 2 := by gcongr
    _ = 2 ^ (2 * n + 3) := by ring
    _ ≤ 2 ^ 2 ^ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (h5.trans h4)

theorem dimBound_33 {a L : ℕ} (hL : 0 < L) : L + dimInProof a 2 ≤ dimInProof a 9 * L := by
  have memComplSingletonIff_3 : dimInProof a 9 = dimInProof a 2 * dimInProof a 7 := SizedCommutatorApplyTheory.dimIdentity_6 a 2 7
  have h7 : 7 ≤ dimInProof a 7 := SizedCommutatorApplyTheory.kLeDim a 7
  have h2 : 1 ≤ dimInProof a 2 := SizedCommutatorApplyTheory.oneLeLog_3 a 2
  rw [memComplSingletonIff_3]
  generalize dimInProof a 2 = c2 at h2 ⊢
  generalize dimInProof a 7 = dvdRflMk at h7 ⊢
  nlinarith [Nat.mul_le_mul_right L (Nat.mul_le_mul_left c2 h7), Nat.mul_le_mul_left c2 hL,
    Nat.mul_le_mul_right L h2]

omit [Fintype ι] in
theorem matrixFromRows (logMax_19 : MatrixCondition_19) {κ β : Type} [Fintype κ] [Fintype β] [DecidableEq β] {x : ι → ℚ}
    {W : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G : ℝ} (h : ComputableFactorialCondition x W U G) :
    ComputableFactorialCondition x (Matrix.fromRows (matrixEmpty ι) W) U G := by
  classical
  exact logMax_19.1 ι ι κ (Empty ⊕ κ) β β x id W U (Matrix.fromRows (matrixEmpty ι) W) U (Matrix.fromRows 0 1) 0 1
    (Equiv.refl β) G G le_rfl (by simp [Matrix.fromRows_mul, matrixEmpty]) (by simp) (by simp) h

end VecMulInjectiveIffLinearTheory

open VecMulInjectiveIffLinearTheory in
theorem notCardDim (germInProof_20 : MatrixDetNumberFieldCondition) (encodeInProof_10 : MatrixLinearIndependentCondition_4) (logMax_19 : MatrixCondition_19) (injectiveAlgebraMap_25 : CharZeroGermCondition) (hlength : PrimeCharPCondition_4)
    {𝒢 : Germ ℚ} {a X L : ℕ} {J G : ℝ} {β : Type} [Fintype β] [DecidableEq β] {r : ℕ} {f : ι → 𝒢.K}
    {v : Fin r → Derivation ℚ 𝒢.K 𝒢.K} {u : β → Derivation ℚ 𝒢.K 𝒢.K} (ha : 0 < a)
    (hD : 𝒢.DisjointSubgroupEquivCondition a X L (dimInProof a 9 * L) J) (hF : 𝒢.LinearIndependentRowCondition a X L J f v u) (hG : 0 ≤ G)
    (hQ : 𝒢.GermCondition_3 f v u G) : ¬ ComputableFactorialCondition (𝒢.z.val ∘ f) (matrixEmpty ι) (𝒢.mvPolynomialIffEval v f) (2 * J) := by
  classical
  intro hSphereMembership
  obtain ⟨primeCharP, hGerm_5, hx'UInProof, -⟩ := hF
  obtain ⟨hs, hALeL, hL0Impl, hX, -⟩ := id hD
  have hsr : r + card β = 𝒢.s := by simpa using hx'UInProof.2
  have hDimIdentity_6 := (injectiveAlgebraMap_25 ℚ 𝒢 a X L).2.2.2.2.2.2 (dimInProof a 9 * L) J hD
  have hL' : L ≤ dimInProof a 9 * L := Nat.le_mul_of_pos_left L (SizedCommutatorApplyTheory.dimPos a 9)
  have h9Impl : 9 ≤ dimInProof a 9 := SizedCommutatorApplyTheory.kLeDim a 9
  have hL2 : 2 ≤ dimInProof a 9 * L := by nlinarith
  have hbig : (4 : ℝ) * ((𝒢.s : ℝ) + 1) ^ 2 ≤ J := by
    have hN : 8 * (𝒢.s + 1) ^ 2 ≤ 2 ^ size (dimInProof a 9 * L) :=
      (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 2)).trans (powLeSize_8 hL2)
    have realInProof_33 : (8 : ℝ) * ((𝒢.s : ℝ) + 1) ^ 2 ≤ ((2 ^ size (dimInProof a 9 * L) : ℕ) : ℝ) := by exact_mod_cast hN
    have differentiableOnEqExp : (1 / 2 : ℝ) < Real.log X := by
      have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
      have := Real.log_two_gt_d9
      linarith
    have hpos : (0 : ℝ) ≤ ((2 ^ size (dimInProof a 9 * L) : ℕ) : ℝ) := by positivity
    calc (4 : ℝ) * ((𝒢.s : ℝ) + 1) ^ 2 ≤ ((2 ^ size (dimInProof a 9 * L) : ℕ) : ℝ) * (1 / 2) := by linarith
      _ ≤ ((2 ^ size (dimInProof a 9 * L) : ℕ) : ℝ) * Real.log X := mul_le_mul_of_nonneg_left differentiableOnEqExp.le hpos
      _ ≤ J := hDimIdentity_6.1
  have hJImpl : 0 ≤ J := le_trans (by positivity) hbig
  have hk : L + dimInProof a 2 ≤ dimInProof a 9 * L := dimBound_33 hL0Impl
  have hR2Impl : 𝒢.IntermediateFieldValMaskMaskData a X L 2 := (hDimIdentity_6.2 a L 0 hs hALeL hL0Impl).2.1 2 hk
  have hcard : card (Fin 𝒢.s) = card (Fin r ⊕ β) := by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hsr]
  let e : Fin 𝒢.s ≃ Fin r ⊕ β := Fintype.equivOfCardEq hcard
  have hw : 𝒢.LeadInlCarrier X L fun c => Sum.elim v u (e c) := SizedCommutatorApplyTheory.arithmeticInProof_89 hx'UInProof.1 e e.injective
  have hrows := matrixCons_3 injectiveAlgebraMap_25 (by omega) hR2Impl (fun l => (primeCharP.1.2 l).1) hw.2
  have hunit := isUnitGtDet_4 injectiveAlgebraMap_25 hlength hR2Impl hw
  set ValuationSubringRelativeInequality := (Matrix.of fun c i => Sum.elim v u (e c) (𝒢.T i)).map 𝒢.z.val with aevalInProof_81
  have hLinearIndependentEqBy_2 : LinearIndependent ℚ (𝒢.mvPolynomialIffEval (fun c => Sum.elim v u (e c)) f).row := by
    rw [hrows, ← Matrix.vecMul_injective_iff]
    rw [← Matrix.vecMul_injective_iff] at hGerm_5
    have hInjectiveIdentity_13 : Function.Injective ValuationSubringRelativeInequality.vecMul :=
      Matrix.vecMul_injective_iff.2 (Matrix.linearIndependent_rows_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 hunit))
    intro y y' h
    simp only [← Matrix.vecMul_vecMul] at h
    exact hInjectiveIdentity_13 (hGerm_5 h)
  have hsub : (Matrix.fromRows (𝒢.mvPolynomialIffEval v f) (𝒢.mvPolynomialIffEval u f)).submatrix e id =
      𝒢.mvPolynomialIffEval (fun c => Sum.elim v u (e c)) f := by
    ext c l
    rcases h : e c with b | b <;> simp [Germ.mvPolynomialIffEval, h]
  have hx : ∀ l, (𝒢.z.val ∘ f) l ≠ 0 := fun l => (primeCharP.1.2 l).2
  let σ : (Empty ⊕ Fin r) ⊕ β ≃ Fin 𝒢.s :=
    (Equiv.sumCongr (Equiv.emptySum Empty (Fin r)) (Equiv.refl β)).trans e.symm
  have hLinearIndependentEqBy_25 : LinearIndependent ℚ (Matrix.fromRows (Matrix.fromRows (matrixEmpty ι) (𝒢.mvPolynomialIffEval v f)) (𝒢.mvPolynomialIffEval u f)).row := by
    convert hLinearIndependentEqBy_2.comp σ σ.injective using 1
    funext k l
    rcases k with (k | k) | k
    · exact k.elim
    · simp [σ, Germ.mvPolynomialIffEval]
    · simp [σ, Germ.mvPolynomialIffEval]
  have haddImpl := encodeInProof_10 ι Empty (Fin r) β (𝒢.z.val ∘ f) (matrixEmpty ι) (𝒢.mvPolynomialIffEval v f) (𝒢.mvPolynomialIffEval u f) G (2 * J) hx hLinearIndependentEqBy_25
    (matrixFromRows logMax_19 hQ) hSphereMembership
  have algebraMapInProof_157 : 𝒢.AevalIdentityCondition_2 X L (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) 𝒢.D := by
    refine ⟨?_, by simp⟩
    have heq : (Sum.elim (Empty.elim : Empty → Derivation ℚ 𝒢.K 𝒢.K) 𝒢.D) = 𝒢.D ∘ Equiv.emptySum Empty (Fin 𝒢.s) := by
      funext k
      rcases k with k | k
      · exact k.elim
      · rfl
    rw [heq]
    exact SizedCommutatorApplyTheory.arithmeticInProof_89 (SizedCommutatorApplyTheory.lawsInProof injectiveAlgebraMap_25 𝒢 (by omega)) _ (Equiv.injective _)
  refine germInProof_20 𝒢 a X L J ι Empty (Fin 𝒢.s) f Empty.elim 𝒢.D ha hD primeCharP algebraMapInProof_157 (fun i => i.elim) hGerm_5 ?_
  refine logMax_19.1 ι ι Empty Empty (Fin r ⊕ β) (Fin 𝒢.s) (𝒢.z.val ∘ f) id (matrixEmpty ι)
    (Matrix.fromRows (𝒢.mvPolynomialIffEval v f) (𝒢.mvPolynomialIffEval u f)) (matrixEmpty ι) (𝒢.mvPolynomialIffEval 𝒢.D f) 0 0 ValuationSubringRelativeInequality⁻¹ e _ _ ?_
    (Subsingleton.elim _ _) ?_ (Matrix.isUnit_nonsing_inv_det ValuationSubringRelativeInequality hunit).ne_zero haddImpl
  · have hc : (card Empty + card (Fin r) + card β + 1 : ℕ) = 𝒢.s + 1 := by simp; omega
    have hdivImpl : J / a ≤ J := div_le_self hJImpl (by exact_mod_cast ha)
    rw [hc]
    push_cast
    linarith
  · rw [hsub, Matrix.submatrix_id_id, Matrix.zero_mul, zero_add, hrows, Matrix.nonsing_inv_mul_cancel_left _ _ hunit]

theorem matrixDistinct_6 (hPL : PlaceDeterminants.NumberFieldPlaceCondition) (hAlgebraMapIdentity_8 : PrimesMatrixCondition_2) (uniformPoints_4 : CharZeroValuationSubringCondition_7) {κ : Type} [Fintype κ]
    [DecidableEq κ] (x : ι → ℚ) (V : Matrix κ ι ℚ) (θ : κ → ℚ) (ε : ℝ) (hx : ∀ l, x l ≠ 0)
    (hV : LinearIndependent ℚ V.row) (hS : PolynomialNatDegreeCondition_2 x V ε θ) (w : Option Nat.Primes) :
    ∃ I, (matrixInProof_80 x V I).det ≠ 0 ∧ ∀ i, elimPadicNorm w (((matrixInProof_80 x V I)⁻¹ *ᵥ θ) i) ≤ w.elim ε fun _ => 1 := by
  classical
  obtain ⟨I, hI, hb⟩ := uniformPoints_4 ℚ ι κ (PlaceDeterminants.surjectiveIffValuation w) x V hx hV
  refine ⟨I, hI, fun i => ?_⟩
  have hball : CoeffCondition_6 w 1 x ((matrixInProof_80 x V I)⁻¹ i ᵥ* V) := by
    refine ((hAlgebraMapIdentity_8 ι x hx).2 w 1 _).2 fun l => ?_
    rw [← hPL.1 w]
    exact hb i l
  exact hS w _ hball

theorem logHeightLeAdd (hFH : MatrixExpCondition_3) {r a : ℕ} {J Λ : ℝ} (x : ι → ℚ) (V : Matrix (Fin r) ι ℚ)
    (θ : Fin r → ℚ) (hx : ∀ l, x l ≠ 0) (hlev : ∑ l, logHeight₁ (x l) ≤ a * J) (hr : ((r ^ 2 : ℕ) : ℝ) ≤ J)
    (hΛ : -J ≤ Λ) (hS : PolynomialNatDegreeCondition_2 x V (Real.exp (-Λ)) θ) (hng : ¬ ComputableFactorialCondition x (matrixEmpty ι) V (2 * J)) (I : Fin r → ι)
    (hI : (matrixInProof_80 x V I).det ≠ 0) : logHeight ((matrixInProof_80 x V I)⁻¹ *ᵥ θ) ≤ (2 * a + 4) * J := by
  have hJImpl : 0 ≤ J := le_trans (by positivity) hr
  have hS' : PolynomialNatDegreeCondition_2 x V (Real.exp (max 0 (-Λ))) θ := by
    intro w c hc
    have := hS w c hc
    cases w with
    | none => exact this.trans (Real.exp_le_exp.2 (le_max_right _ _))
    | some q => exact this
  have h := hFH ι (Fin r) x V θ (2 * J) (max 0 (-Λ)) hx (le_max_left _ _) hS' hng I hI
  have hm : max 0 (-Λ) ≤ J := max_le hJImpl (by linarith)
  simp only [Fintype.card_fin] at h
  push_cast at hr
  linarith

end Arithmetic.V.SharpForm.MatrixConditionCondition_5
