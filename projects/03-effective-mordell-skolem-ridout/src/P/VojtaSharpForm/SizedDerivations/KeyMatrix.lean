module
public import P.VojtaSharpForm.SizedDerivations.MatrixConditionCondition
public import P.VojtaSharpForm.SizedDerivations.GermSized

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open MvPolynomial Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.SharpForm.SizedCommutatorApplyTheory
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition supportCoeff)
open Fintype (card)

section Values
variable {K F : Type} [Field K] [Field F] (z : PointImpl K F)

private theorem pointEq {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by simp [PointImpl.val, hx]

private theorem valueEqZero_2 : z.val 0 = 0 := by
  rw [pointEq z z.A.zero_mem]; exact z.φ.map_zero

private theorem valuationEqOne : z.val 1 = 1 := by
  rw [pointEq z z.A.one_mem]; exact z.φ.map_one

private theorem addNePadicValRat {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [pointEq z hx, pointEq z hy, pointEq z (z.A.add_mem hx hy)]
  exact z.φ.map_add ⟨x, hx⟩ ⟨y, hy⟩

private theorem algebraMapInProof_2 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [pointEq z hx, pointEq z hy, pointEq z (z.A.mul_mem hx hy)]
  exact z.φ.map_mul ⟨x, hx⟩ ⟨y, hy⟩

private theorem padicValIntIdentity (n : ℤ) : z.val (n : K) = n := by
  rw [pointEq z (intCast_mem z.A n), show (⟨(n : K), intCast_mem z.A n⟩ : z.A) = (n : z.A) from
    Subtype.ext (by simp)]
  exact map_intCast z.φ n

private theorem algebraMapEqSum {ι : Type} (s : Finset ι) (x : ι → K) (hx : ∀ i, x i ∈ z.A) :
    z.val (∑ i ∈ s, x i) = ∑ i ∈ s, z.val (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using valueEqZero_2 z
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      addNePadicValRat z (hx i) (z.A.sum_mem fun j _ => hx j), ih]

private theorem eqOrNeInvZeroEq {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) : z.val x⁻¹ = (z.val x)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp [valueEqZero_2]
  have h := algebraMapInProof_2 z hx hx'
  rw [mul_inv_cancel₀ h0, valuationEqOne] at h
  exact eq_inv_of_mul_eq_one_right h.symm

private theorem detEqMatrix {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ K)
    (hM : ∀ i j, M i j ∈ z.A) :
    M.det ∈ z.A ∧ z.val M.det = (M.map z.val).det := by
  let M' : Matrix κ κ z.A := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have h1 : M.det = z.A.subtype M'.det := by rw [RingHom.map_det]; rfl
  have h2 : z.φ.mapMatrix M' = M.map z.val := by
    ext i j; exact (pointEq z (hM i j)).symm
  refine ⟨h1 ▸ (M'.det).2, ?_⟩
  rw [pointEq z (h1 ▸ (M'.det).2), ← h2, ← RingHom.map_det]
  congr 1; exact Subtype.ext h1

private theorem finset_sum_derivation_apply {ι : Type} [CharZero K] (s : Finset ι)
    (D : ι → Derivation ℚ K K) (x : K) : (∑ b ∈ s, D b) x = ∑ b ∈ s, D b x := by
  rw [show ⇑(∑ b ∈ s, D b) = ∑ b ∈ s, ⇑(D b) from map_sum Derivation.coeFnAddMonoidHom D s,
    Finset.sum_apply]
end Values

section PairFilterLogUpdateCommData
variable {σ : Type}

private theorem supportCoeffEqCoeff_17 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) :
    supportCoeff P = ∑ m ∈ S, (P.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by simp [MvPolynomial.notMem_support_iff.mp hm]

private theorem supportCoeffBound_3 (P Q : MvPolynomial σ ℤ) : supportCoeff (P + Q) ≤ supportCoeff P + supportCoeff Q := by
  classical
  rw [supportCoeffEqCoeff_17 (MvPolynomial.support_add (p := P) (q := Q)),
    supportCoeffEqCoeff_17 (Finset.subset_union_left (s₂ := Q.support)),
    supportCoeffEqCoeff_17 (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le _ _

private theorem supportCoeffBound {ι : Type} (s : Finset ι) (P : ι → MvPolynomial σ ℤ) :
    supportCoeff (∑ i ∈ s, P i) ≤ ∑ i ∈ s, supportCoeff (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeff]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_3 _ _).trans (Nat.add_le_add_left ih _)

private theorem supportCoeffLeNatAbs_12 (m : σ →₀ ℕ) (c : ℤ) : supportCoeff (monomial m c) ≤ c.natAbs := by
  classical
  rw [supportCoeffEqCoeff_17 (MvPolynomial.support_monomial_subset (s := m) (a := c))]
  simp

private theorem monomialFinsupp_3 {ι : Type} [Fintype ι] (p q : ι → σ) (c : ι → ℤ) {X N : ℕ}
    (hN : 2 ≤ N) (hc : ∑ i, (c i).natAbs ≤ X ^ N) :
    MatrixDerivationCondition X N (∑ i, monomial (Finsupp.single (p i) 1 + Finsupp.single (q i) 1) (c i)) := by
  refine ⟨(totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun i _ => (totalDegree_monomial_le _ _).trans ?_), ?_⟩
  · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    simpa using hN
  · exact (supportCoeffBound _ _).trans ((Finset.sum_le_sum fun i _ => supportCoeffLeNatAbs_12 _ _).trans hc)

private theorem aevalEqSum_14 {K ι : Type} [CommRing K] [Fintype ι] (p q : ι → σ) (c : ι → ℤ)
    (y : σ → K) :
    aeval y (∑ i, monomial (Finsupp.single (p i) 1 + Finsupp.single (q i) 1) (c i)) =
      ∑ i, (c i : K) * (y (p i) * y (q i)) := by
  simp [aeval_monomial, Finsupp.prod_add_index', pow_add]

private theorem mulLePow_11 (n : ℕ) : n + n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega

private theorem addLeSize_2 (n : ℕ) : n + n ≤ size n := by
  exact (mulLePow_11 n).trans (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)

private theorem mulLeSize {a L X : ℕ} (ha : a ≤ L) (hX : 2 ≤ X) : a * a ≤ X ^ size L := by
  calc a * a ≤ 2 ^ a * 2 ^ a := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
    _ = 2 ^ (a + a) := (pow_add _ _ _).symm
    _ ≤ 2 ^ size L :=
      Nat.pow_le_pow_right (by norm_num) ((Nat.add_le_add ha ha).trans (addLeSize_2 L))
    _ ≤ X ^ size L := Nat.pow_le_pow_left hX _

private theorem dimBound_36 (a : ℕ) : dimInProof a 3 + 3 * dimInProof a 1 + 1 ≤ dimInProof a 4 := by
  simp only [dimInProof]
  have hc : 1000 ≤ 1000 * (a + 1) := by omega
  have h3 : 1000 * (a + 1) ≤ (1000 * (a + 1)) ^ 3 :=
    (pow_one _).symm.le.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have h5 : (1000 * (a + 1)) ^ 3 * 1000 ≤ (1000 * (a + 1)) ^ 3 * (1000 * (a + 1)) :=
    Nat.mul_le_mul_left _ hc
  rw [pow_one, pow_succ _ 3]
  linarith
end PairFilterLogUpdateCommData

section Laws
variable {𝒢 : Germ ℚ}

private theorem sizeDim {a X L k L' k' : ℕ} (h : 𝒢.IntermediateFieldValMaskMaskData a X L k) (ha : a ≤ L')
    (hle : L' + dimInProof a k' ≤ L + dimInProof a k) : 𝒢.IntermediateFieldValMaskMaskData a X L' k' := by
  obtain ⟨hs, -, hX, hH⟩ := h
  refine ⟨hs, ha, hX, fun H hH0 hS => hH H hH0 ⟨hS.1.trans (sizeBound_2 hle), hS.2.trans ?_⟩⟩
  exact Nat.pow_le_pow_right (by omega) (sizeBound_2 hle)

private theorem polynomialIdentityAeval (injectiveAlgebraMap_25 : CharZeroGermCondition) {a X L : ℕ} {ι : Type} [Fintype ι] {y : ι → 𝒢.K}
    {P : MvPolynomial ι ℤ} (hr : 𝒢.IntermediateFieldValMaskMaskData a X L 0) (hι : card ι ≤ 2 ^ a) (hy : ∀ l, 𝒢.CoeffEvalCondition X L (y l))
    (hP : MatrixDerivationCondition X (size L) P) : 𝒢.CoeffEvalCondition X (L + dimInProof a 1) (aeval y P) :=
  (injectiveAlgebraMap_25 ℚ 𝒢 a X L).2.2.2.1 ι y P hr.1 hr.2.1 hr.2.2.1 hι hy hP

private theorem addDistinct (injectiveAlgebraMap_25 : CharZeroGermCondition) {a X L : ℕ} {f : 𝒢.K} (hr : 𝒢.IntermediateFieldValMaskMaskData a X L 0)
    (hf : 𝒢.CoeffEvalCondition X L f) :
    𝒢.CoeffEvalCondition X (L + dimInProof a 1) f⁻¹ :=
  sizedInProof_2 (by have := hr.2.2.1; omega) le_rfl (by have := oneLeLog_3 a 1; omega)
    ((injectiveAlgebraMap_25 ℚ 𝒢 a X L).2.2.2.2.1 f hr hf).2

private theorem valuationNeZero (injectiveAlgebraMap_25 : CharZeroGermCondition) {a X L : ℕ} {f : 𝒢.K} (hr : 𝒢.IntermediateFieldValMaskMaskData a X L 0)
    (hf : 𝒢.CoeffEvalCondition X L f) (h0 : f ≠ 0) : 𝒢.z.val f ≠ 0 :=
  ((injectiveAlgebraMap_25 ℚ 𝒢 a X L).2.2.2.2.1 f hr hf).1 h0
end Laws

private theorem logHeightBound_73 {κ : Type} [Fintype κ] (y : κ → ℚ) (R : ℕ) (l : κ) (e : κ → ℤ)
    (he : ∀ i, |e i| ≤ R) (hNeInProof : ∑ i, (e i : ℚ) * (y i / y l) ≠ 0) :
    logHeight₁ (∑ i, (e i : ℚ) * (y i / y l)) ≤ logHeight y + card κ * R := by
  classical
  have hR : 1 ≤ R := by
    by_contra h
    refine hNeInProof (Finset.sum_eq_zero fun i _ => ?_)
    have := he i
    have : e i = 0 := abs_nonpos_iff.mp (by omega)
    simp [this]
  have hsum : ∑ i, (e i : ℚ) * (y i / y l) = (∑ i, (e i : ℚ) * y i) / y l := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm
  let A : Fin 2 × κ → ℤ := fun p => if p.1 = 0 then e p.2 else if p.2 = l then 1 else 0
  have periodPair : ![∑ i, (e i : ℚ) * y i, y l] = fun j => ∑ i, ((Int.cast ∘ A) (j, i) : ℚ) * y i := by
    funext j; fin_cases j <;> simp [A]
  have hA1 : A (1, l) = 1 := by simp [A]
  have hgcd : Finset.univ.gcd A = 1 :=
    Int.eq_one_of_dvd_one (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd)
      (hA1 ▸ Finset.gcd_dvd (Finset.mem_univ _))
  have : Nonempty κ := ⟨l⟩
  have hsup : (⨆ p, |A p|) ≤ R := ciSup_le fun p => by
    simp only [A]; split_ifs
    · exact he _
    · rw [abs_one]; exact_mod_cast hR
    · simp
  have hFinitePlaceIdentity_3 : 1 ≤ ⨆ p, |A p| := by
    have := le_ciSup (Set.finite_range fun p => |A p|).bddAbove (1, l)
    simpa [hA1] using this
  have hκ : 1 ≤ card κ := Fintype.card_pos
  have hLogLeAdd_3 : logHeight (Int.cast ∘ A : Fin 2 × κ → ℚ) ≤ Real.log R := by
    rw [Rat.logHeight_eq_max_abs_of_gcd_eq_one hgcd]
    exact Real.log_le_log (by exact_mod_cast (by omega : (0 : ℤ) < ⨆ p, |A p|))
      (by exact_mod_cast hsup)
  rw [hsum, logHeight₁_div_eq_logHeight, periodPair]
  refine (logHeight_linearMap_apply_le _ _).trans ?_
  rw [NumberField.totalWeight_eq_finrank, Module.finrank_self, Nat.card_eq_fintype_card]
  have hpos : (0 : ℝ) < card κ * R := by positivity
  have differentiableOnEqExp := Real.log_le_sub_one_of_pos hpos
  rw [Real.log_mul (by positivity) (by positivity)] at differentiableOnEqExp
  push_cast
  linarith

section Frame
variable {𝒢 : Germ ℚ} {a X L : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {f : ι → 𝒢.K}
  {v : κ → Derivation ℚ 𝒢.K 𝒢.K} {g : κ → 𝒢.K}

private theorem cardBound_253 {I : κ → ι}
    (hI : (matrixInProof_80 (𝒢.z.val ∘ f) (𝒢.mvPolynomialIffEval v f) I).det ≠ 0) :
    card κ ≤ card ι := by
  refine Fintype.card_le_of_injective I fun i j hij => ?_
  by_contra hNeInProof
  exact hI (det_zero_of_column_eq hNeInProof fun k => by simp [matrixInProof_80, hij])

private theorem factorialBound_3 (injectiveAlgebraMap_25 : CharZeroGermCondition) (hDF : CharZeroGermCondition_2) (hr : 𝒢.IntermediateFieldValMaskMaskData a X L 4)
    (hf : 𝒢.FieldIdentitySubmatrixCondition a X L f) (hvImpl : 𝒢.LeadInlCarrier X L v) (hg : ∀ i, 𝒢.CoeffEvalCondition X L (g i)) (I : κ → ι)
    (hI : (matrixInProof_80 (𝒢.z.val ∘ f) (𝒢.mvPolynomialIffEval v f) I).det ≠ 0) :
    ∃ γ : κ → 𝒢.K, (∀ i, 𝒢.CoeffEvalCondition X (L + dimInProof a 3 + dimInProof a 1) (γ i)) ∧
      𝒢.z.val ∘ γ = (matrixInProof_80 (𝒢.z.val ∘ f) (𝒢.mvPolynomialIffEval v f) I)⁻¹ *ᵥ (𝒢.z.val ∘ g) ∧
      ∀ i, aevalInProof_2 (f ∘ I) γ (v i) = g i := by
  have hX : 2 ≤ X := hr.2.2.1
  have hκ : card κ ≤ a := (cardBound_253 hI).trans hf.1
  have hmem : ∀ l, f l ∈ 𝒢.z.A := fun l => (hf.2 l).1.1
  have hmemImpl : ∀ l, (f l)⁻¹ ∈ 𝒢.z.A := fun l => 𝒢.isLocal _ (hmem l) (hf.2 l).2
  have hNeInProof : ∀ l, f l ≠ 0 := fun l h0 => (hf.2 l).2 (by rw [h0]; exact valueEqZero_2 _)
  have hr2Impl : 𝒢.IntermediateFieldValMaskMaskData a X L 2 :=
    sizeDim hr hr.2.1 (by have := dimBound_2 a (by norm_num : 2 ≤ 4); omega)
  have hvf : ∀ b l, v b (f l) ∈ 𝒢.z.A := fun b l =>
    ((injectiveAlgebraMap_25 ℚ 𝒢 a X L).2.2.2.2.2.1 (f l) (v b) hr2Impl (hf.2 l).1 fun i => hvImpl.2 b i).1
  let M : Matrix κ κ 𝒢.K := Matrix.of fun b k => v b (f (I k)) / f (I k)
  have hIdealIdentity_11 : ∀ b k, M b k ∈ 𝒢.z.A := fun b k => by
    simp only [M, Matrix.of_apply, div_eq_mul_inv]; exact 𝒢.z.A.mul_mem (hvf b _) (hmemImpl _)
  have hDetIdentity_12 : M.map 𝒢.z.val = matrixInProof_80 (𝒢.z.val ∘ f) (𝒢.mvPolynomialIffEval v f) I := by
    ext b k
    simp only [M, Matrix.map_apply, Matrix.of_apply, matrixInProof_80, Germ.mvPolynomialIffEval, Function.comp_apply,
      div_eq_mul_inv]
    rw [algebraMapInProof_2 _ (hvf b _) (hmemImpl _), eqOrNeInvZeroEq _ (hmem _) (hmemImpl _)]
  have hJImpl : matrixDet_2 v (f ∘ I) ≠ 0 := by
    intro h0
    have h := (detEqMatrix 𝒢.z M hIdealIdentity_11).2
    rw [show M.det = matrixDet_2 v (f ∘ I) from rfl, h0, valueEqZero_2, hDetIdentity_12] at h
    exact hI h.symm
  obtain ⟨P, hP⟩ := hDF ℚ 𝒢 a X L κ (f ∘ I) v
    (sizeDim hr hr.2.1 (by have := dimBound_2 a (by norm_num : 3 ≤ 4); omega))
    ⟨hκ, fun i => hf.2 (I i)⟩ hvImpl hJImpl
  obtain ⟨hHcomm_5, hPinfEqMax, -, -, hSpanGtWithLp, -⟩ := hP
  have hPowBound_76 : P * M = 1 := by
    ext i k
    have h := hSpanGtWithLp i k
    simp only [Function.comp_apply, finset_sum_derivation_apply, Derivation.smul_apply, smul_eq_mul] at h
    simp only [M, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ← mul_div_assoc,
      ← Finset.sum_div, h]
    split_ifs <;> simp [hNeInProof]
  have hMLeP : M * P = 1 := mul_eq_one_comm.mp hPowBound_76
  refine ⟨P *ᵥ g, fun i => ?_, ?_, fun j => ?_⟩
  · have hc : card (κ ⊕ κ) ≤ 2 ^ a := by
      rw [Fintype.card_sum]; exact (Nat.add_le_add hκ hκ).trans (mulLePow_11 a)
    have hL : L ≤ L + dimInProof a 3 := Nat.le_add_right _ _
    have h := polynomialIdentityAeval injectiveAlgebraMap_25 (ι := κ ⊕ κ) (y := Sum.elim (P i) g)
      (P := ∑ b, monomial (Finsupp.single (Sum.inl b) 1 + Finsupp.single (Sum.inr b) 1) (1 : ℤ))
      (sizeDim hr (hr.2.1.trans hL) (by have := dimBound_36 a; rw [dimEqOne]; omega)) hc
      (fun o => by
        cases o with
        | inl b => exact hHcomm_5 i b
        | inr b => exact sizedInProof_2 (by omega) le_rfl hL (hg b))
      (monomialFinsupp_3 _ _ _ (sizeBound_4 _) ?_)
    · rw [aevalEqSum_14] at h
      simpa [Matrix.mulVec, dotProduct] using h
    · simpa using hκ.trans ((Nat.le_mul_self a).trans (mulLeSize (hr.2.1.trans hL) hX))
  · funext i
    have hMatrixIdentity_162 : P.map 𝒢.z.val = (matrixInProof_80 (𝒢.z.val ∘ f) (𝒢.mvPolynomialIffEval v f) I)⁻¹ := hPinfEqMax
    rw [← hMatrixIdentity_162]
    simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [algebraMapEqSum _ _ _ fun b => 𝒢.z.A.mul_mem (hHcomm_5 i b).1 (hg b).1]
    exact Finset.sum_congr rfl fun b _ => algebraMapInProof_2 _ (hHcomm_5 i b).1 (hg b).1
  · have h := congrFun (show M *ᵥ (P *ᵥ g) = g by rw [mulVec_mulVec, hMLeP, one_mulVec]) j
    simpa [aevalInProof_2, M, Matrix.mulVec, dotProduct, mul_comm] using h

omit [DecidableEq κ] in
private theorem dimNeSum (injectiveAlgebraMap_25 : CharZeroGermCondition) {R : ℕ} (hr : 𝒢.IntermediateFieldValMaskMaskData a X L 4) (hκ : card κ ≤ a)
    (hR : R ≤ a) {γ : κ → 𝒢.K} (hγ : ∀ i, 𝒢.CoeffEvalCondition X (L + dimInProof a 3 + dimInProof a 1) (γ i)) (l : κ)
    (e : κ → ℤ) (he : ∀ i, |e i| ≤ R)
    (hNeInProof : ∑ i, (e i : 𝒢.K) * (γ i / γ l) ≠ 0) :
    𝒢.CoeffEvalCondition X (L + dimInProof a 4) (∑ i, (e i : 𝒢.K) * (γ i / γ l)) ∧
      𝒢.z.val (∑ i, (e i : 𝒢.K) * (γ i / γ l)) ≠ 0 ∧
      𝒢.z.val (∑ i, (e i : 𝒢.K) * (γ i / γ l)) =
        ∑ i, (e i : ℚ) * (𝒢.z.val (γ i) / 𝒢.z.val (γ l)) := by
  have hX : 2 ≤ X := hr.2.2.1
  have hc := dimBound_36 a
  have h1 := oneLeLog_3 a 1
  set L₂ := L + dimInProof a 3 + dimInProof a 1
  have ha : a ≤ L₂ := hr.2.1.trans (by omega)
  have hinv := addDistinct injectiveAlgebraMap_25 (sizeDim hr ha (by rw [dimEqOne]; omega)) (hγ l)
  have hy : ∀ o : Option κ, 𝒢.CoeffEvalCondition X (L₂ + dimInProof a 1) (o.elim (γ l)⁻¹ γ) := fun o => by
    cases o with
    | none => exact hinv
    | some i => exact sizedInProof_2 (by omega) le_rfl (Nat.le_add_right _ _) (hγ i)
  have hs : MatrixDerivationCondition X (size (L₂ + dimInProof a 1))
      (∑ i, monomial (Finsupp.single (some i) 1 + Finsupp.single none 1) (e i)) := by
    refine monomialFinsupp_3 _ _ _ (sizeBound_4 _) ?_
    refine le_trans ?_ (mulLeSize (ha.trans (Nat.le_add_right _ _)) hX)
    calc ∑ i, (e i).natAbs ≤ ∑ _i : κ, R := Finset.sum_le_sum fun i _ => by
            have := he i; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
      _ = card κ * R := by simp
      _ ≤ a * a := Nat.mul_le_mul hκ hR
  have hreg := polynomialIdentityAeval injectiveAlgebraMap_25
    (sizeDim hr (ha.trans (Nat.le_add_right _ _)) (by rw [dimEqOne]; omega))
    (by rw [Fintype.card_option]; exact Nat.lt_two_pow_self.trans_le' (by omega)) hy hs
  rw [aevalEqSum_14] at hreg
  simp only [Option.elim] at hreg
  have heq : ∑ i, (e i : 𝒢.K) * (γ i * (γ l)⁻¹) = ∑ i, (e i : 𝒢.K) * (γ i / γ l) := by
    simp [div_eq_mul_inv]
  rw [heq] at hreg
  refine ⟨sizedInProof_2 (by omega) le_rfl (by omega) hreg,
    valuationNeZero injectiveAlgebraMap_25 (sizeDim hr (ha.trans (by omega)) (by rw [dimEqOne]; omega)) hreg hNeInProof, ?_⟩
  have hm : ∀ i, γ i ∈ 𝒢.z.A := fun i => (hγ i).1
  simp only [div_eq_mul_inv]
  rw [algebraMapEqSum _ _ _ fun i => 𝒢.z.A.mul_mem (intCast_mem 𝒢.z.A _) (𝒢.z.A.mul_mem (hm i) hinv.1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [algebraMapInProof_2 _ (intCast_mem 𝒢.z.A _) (𝒢.z.A.mul_mem (hm i) hinv.1), padicValIntIdentity,
    algebraMapInProof_2 _ (hm i) hinv.1, eqOrNeInvZeroEq _ (hm l) hinv.1]
end Frame

theorem keyMatrix_4 : MatrixConditionCondition_13 := by
  intro injectiveAlgebraMap_25 hDF 𝒢 a X L R h ι κ _ _ _ f v g x V hr hR hf hvImpl hg hH
  classical
  have key : ∀ I : κ → ι, (matrixInProof_80 x V I).det ≠ 0 → ∃ γ : κ → 𝒢.K,
      (∀ i, 𝒢.CoeffEvalCondition X (L + dimInProof a 3 + dimInProof a 1) (γ i)) ∧
        𝒢.z.val ∘ γ = (matrixInProof_80 x V I)⁻¹ *ᵥ (𝒢.z.val ∘ g) ∧
        ∀ i, aevalInProof_2 (f ∘ I) γ (v i) = g i :=
    fun I hI => factorialBound_3 injectiveAlgebraMap_25 hDF hr hf hvImpl hg I hI
  let Γ : (κ → ι) → κ → 𝒢.K := fun I =>
    if hI : (matrixInProof_80 x V I).det ≠ 0 then (key I hI).choose else 0
  have hΓ : ∀ I (hI : (matrixInProof_80 x V I).det ≠ 0), Γ I = (key I hI).choose := fun I hI => by
    simp [Γ, hI]
  let E := Finset.Icc (-(R : ℤ)) R
  let elimEqMonomial : (κ → ι) × κ × (κ → E) → 𝒢.K := fun t =>
    ∑ i, (((t.2.2 i : ℤ)) : 𝒢.K) * (Γ t.1 i / Γ t.1 t.2.1)
  let T := {t : (κ → ι) × κ × (κ → E) // (matrixInProof_80 x V t.1).det ≠ 0 ∧ elimEqMonomial t ≠ 0}
  have hX : 2 ≤ X := hr.2.2.1
  have hE : ∀ (t : (κ → ι) × κ × (κ → E)) i, |((t.2.2 i : ℤ))| ≤ R := fun t i =>
    abs_le.mpr (Finset.mem_Icc.mp (t.2.2 i).2)
  have hnew : ∀ t : T, 𝒢.CoeffEvalCondition X (L + dimInProof a 4) (elimEqMonomial t.1) ∧ 𝒢.z.val (elimEqMonomial t.1) ≠ 0 ∧
      logHeight₁ (𝒢.z.val (elimEqMonomial t.1)) ≤ h + card κ * R := by
    intro ⟨⟨I, l, e⟩, hI, hNeInProof⟩
    have hs := (key I hI).choose_spec
    have hκ : card κ ≤ a := (cardBound_253 hI).trans hf.1
    simp only [elimEqMonomial, hΓ I hI] at hNeInProof ⊢
    obtain ⟨hreg, hvalImpl, hform⟩ :=
      dimNeSum injectiveAlgebraMap_25 hr hκ hR hs.1 l (fun i => e i) (fun i => hE (I, l, e) i) hNeInProof
    refine ⟨hreg, hvalImpl, ?_⟩
    rw [hform] at hvalImpl ⊢
    have hy : 𝒢.z.val ∘ (key I hI).choose = _ := hs.2.1
    refine (logHeightBound_73 (𝒢.z.val ∘ (key I hI).choose) R l (fun i => e i)
      (fun i => hE (I, l, e) i) hvalImpl).trans ?_
    rw [hy]
    linarith [hH I hI]
  refine ⟨card T, fun k => elimEqMonomial ((Fintype.equivFin T).symm k).1, ⟨?_, fun k => ?_⟩, fun k => ?_,
    fun I hI => ?_⟩
  · rw [Fintype.card_fin]
    refine (Fintype.card_subtype_le _).trans (le_of_eq ?_)
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, E, Int.card_Icc]
    rw [show (R + 1 - -R : ℤ).toNat = 2 * R + 1 by omega, mul_pow]
    ring
  · exact ⟨(hnew _).1, (hnew _).2.1⟩
  · exact (hnew _).2.2
  · have hs := (key I hI).choose_spec
    refine ⟨(key I hI).choose, fun i => sizedInProof_2 (by omega) le_rfl ?_ (hs.1 i), hs.2.1, hs.2.2, ?_⟩
    · have := dimBound_36 a; omega
    intro l e he
    by_cases hz : ∑ i, (e i : 𝒢.K) * ((key I hI).choose i / (key I hI).choose l) = 0
    · exact Or.inl hz
    right
    let e' : κ → E := fun i => ⟨e i, Finset.mem_Icc.mpr (abs_le.mp (he i))⟩
    have hc : elimEqMonomial (I, l, e') = ∑ i, (e i : 𝒢.K) * ((key I hI).choose i / (key I hI).choose l) := by
      simp [elimEqMonomial, e', hΓ I hI]
    refine ⟨Fintype.equivFin T ⟨(I, l, e'), hI, hc ▸ hz⟩, ?_⟩
    simp [hc]

end Arithmetic.V.SharpForm
