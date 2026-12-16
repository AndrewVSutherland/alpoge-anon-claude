module
public import P.EffectiveFunctionFields.PlaceDeterminants.BoundConditionCondition
public import P.EffectiveVojtaInequality.IteratedDerivatives.MvPolynomialIdentity
public import P.EffectiveFunctionFields.PlaceDeterminants.Matrix
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.PlaceDeterminants
open AbcStatement Module Matrix Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition
open Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants.MatrixTranslateIsSymmPhaseCases (matrixInProof_224 matrixNeZero_35 aevalEqMatrix_3 cEqD
  matrixIdentity_834)
open Fintype (card)

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x :=
  let ⟨H, h0, hb, hz⟩ := hx; ⟨H, h0, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem algOfSize_2 {τ K : Type} [CommRing K] {y : τ → K} {g : ℕ} (hg : 1 ≤ g) :
    AlgOfSize g y (0 : K) := by
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]; exact hg
  · simpa [MvPolynomial.support_X, MvPolynomial.coeff_X] using Nat.one_le_two_pow

private theorem sizeBound_2 {X : EtaleCoordinates} {g g' : ℕ} (h : g ≤ g') (hX : X.CardNatAbsCondition g) : X.CardNatAbsCondition g' :=
  ⟨hX.indep, hX.base, hX.top, hX.card_le.trans h, fun j => algOfSize h (hX.size.1 j),
    fun l => algOfSize h (hX.size.2.1 l), fun i => algOfSize h (hX.size.2.2 i)⟩

private theorem mulLeMulOfNonnegRight_2 {X : EtaleCoordinates} {g g' : ℕ} {J : ℝ} (h : g ≤ g') (hJImpl : 0 ≤ J) (hX : X.EtaleCoordinatesCondition_2 g J) :
    X.EtaleCoordinatesCondition_2 g' J :=
  have e : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast h) hJImpl
  ⟨fun l => (hX.1 l).trans e, fun i => (hX.2 i).trans e⟩

private theorem unfoldInProof_2 {X : EtaleCoordinates} {g g' : ℕ} {Φ : Finset X.K} (h : g ≤ g') (hΦ : X.CharZeroCondition_2 g Φ) :
    X.CharZeroCondition_2 g' Φ :=
  ⟨⟨hΦ.1.1.trans h, fun x hx => algOfSize h (hΦ.1.2 x hx)⟩, hΦ.2⟩

private theorem arithmeticInProof_55 {X : EtaleCoordinates} {g g' : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K} (h : g ≤ g')
    (hvImpl : X.LinearIndependentCondition g v) : X.LinearIndependentCondition g' v :=
  ⟨hvImpl.1, hvImpl.2.1, fun a i => algOfSize h (hvImpl.2.2 a i)⟩

private def indepInProof_4 (X : EtaleCoordinates) (h : AlgebraicIndependent ℚ X.y) : FieldCharZeroCharZeroQuotData where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := h

private theorem algOfSizeNatAbs {G : ℕ → ℕ} (hL : SizeCalculus.ModelCondition G) {X : EtaleCoordinates} (hi : AlgebraicIndependent ℚ X.y) {g : ℕ}
    {a b : X.K} (ha : AlgOfSize g X.y a) (hb : AlgOfSize g X.y b) :
    AlgOfSize (G g) X.y (a + b) ∧ AlgOfSize (G g) X.y (a * b) ∧ AlgOfSize (G g) X.y (-a) ∧
      AlgOfSize (G g) X.y a⁻¹ ∧ ∀ m : ℤ, m.natAbs ≤ 2 ^ g → AlgOfSize (G g) X.y (m : X.K) :=
  let ⟨h1, h2, h3, h4, _, h6Impl⟩ := hL.1 (indepInProof_4 X hi) g a b ha hb; ⟨h1, h2, h3, h4, h6Impl⟩

private theorem algOfSize_82 {G : ℕ → ℕ} (hL : SizeCalculus.ModelCondition G) {X : EtaleCoordinates} (hi : AlgebraicIndependent ℚ X.y) {g : ℕ}
    (hg : 1 ≤ g) : AlgOfSize (G g) X.y (0 : X.K) ∧ AlgOfSize (G g) X.y (1 : X.K) := by
  have hm := (algOfSizeNatAbs hL hi (algOfSize_2 hg) (algOfSize_2 hg)).2.2.2.2
  exact ⟨by simpa using hm 0 (by simp), by simpa using hm 1 (by simpa using Nat.one_le_two_pow)⟩

private theorem algOfSize_39 {G : ℕ → ℕ} (hG : ValuationCondition G) (hL : SizeCalculus.ModelCondition G) (hD : EtaleCoordinatesDerivationCondition G) {X : EtaleCoordinates}
    {g r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (hX : X.CardNatAbsCondition g) (hvImpl : X.LinearIndependentCondition g v) {f : X.K}
    (hf : AlgOfSize g X.y f) (a : Fin r) : AlgOfSize (G^[3] g) X.y (v a f / f) := by
  have hf₁ : AlgOfSize (G g) X.y f := algOfSize (hG.valuationStrictBound_2 g).le hf
  have hvf : AlgOfSize (G (G g)) X.y (v a f) :=
    algOfSize (hG.valuationStrictBound_2 _).le ((hD X g (Fin r) v hX hvImpl).2.1 a f hf)
  rw [div_eq_mul_inv]
  exact (algOfSizeNatAbs hL hX.indep hvf (algOfSizeNatAbs hL hX.indep hf₁ hf₁).2.2.2.1).2.1

private theorem algOfSize_83 {G : ℕ → ℕ} (hG : ValuationCondition G) (hL : SizeCalculus.ModelCondition G) {X : EtaleCoordinates}
    (hi : AlgebraicIndependent ℚ X.y) {g r : ℕ} (hg : 1 ≤ g) (hr : 2 * r ≤ G g)
    (M N : Matrix (Fin r) (Fin r) X.K) (γ : Fin r → X.K) (hM : M.det ≠ 0)
    (hMs : ∀ a k, AlgOfSize g X.y (M a k)) (hNsImpl : ∀ a k, AlgOfSize g X.y (N a k))
    (hγ : ∀ k, AlgOfSize g X.y (γ k)) (k : Fin r) : AlgOfSize (G^[4] g) X.y ((M⁻¹ *ᵥ (N *ᵥ γ)) k) := by
  classical
  set A : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) X.K := Matrix.fromBlocks M (-N) 0 1 with hAEqAdd
  set b : Fin r ⊕ Fin r → X.K := Sum.elim 0 γ with hBEqMatrix
  set x : Fin r → X.K := M⁻¹ *ᵥ (N *ᵥ γ) with hxdef
  have hA : IsUnit A.det := isUnit_iff_ne_zero.2 (by
    rwa [hAEqAdd, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one])
  have hAy : A *ᵥ Sum.elim x γ = b := by
    rw [hAEqAdd, Matrix.fromBlocks_mulVec]
    funext p
    rcases p with a | l
    · have hx : M *ᵥ x = N *ᵥ γ := by
        rw [hxdef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hM), Matrix.one_mulVec]
      have e1 : (Sum.elim x γ ∘ Sum.inl) = x := rfl
      have e2 : (Sum.elim x γ ∘ Sum.inr) = γ := rfl
      simp only [Sum.elim_inl, e1, e2, hx, Matrix.neg_mulVec, add_neg_cancel, hBEqMatrix, Pi.zero_apply]
    · simp only [Sum.elim_inr, show (Sum.elim x γ ∘ Sum.inr) = γ from rfl, Matrix.zero_mulVec,
        Matrix.one_mulVec, zero_add, hBEqMatrix]
  have hy : Sum.elim x γ = A.det⁻¹ • Matrix.cramer A b := by
    have : Sum.elim x γ = A⁻¹ *ᵥ b := by
      rw [← hAy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]
    rw [this, Matrix.inv_def, Matrix.smul_mulVec, Matrix.cramer_eq_adjugate_mulVec, Ring.inverse_eq_inv']
  have hxk : x k = A.det⁻¹ * (A.updateCol (Sum.inl k) b).det := by
    simpa [Matrix.cramer_apply] using congrFun hy (Sum.inl k)
  obtain ⟨h0, h1⟩ := algOfSize_82 hL hi hg
  have up : ∀ {z : X.K}, AlgOfSize g X.y z → AlgOfSize (G g) X.y z := fun hz => algOfSize (ValuationCondition.valuationStrictBound_2 hG g).le hz
  have hAs : ∀ p q, AlgOfSize (G g) X.y (A p q) := by
    intro p q
    rcases p with a | l <;> rcases q with c | c
    · exact up (hMs a c)
    · exact (algOfSizeNatAbs hL hi (hNsImpl a c) (hNsImpl a c)).2.2.1
    · exact h0
    · simp only [hAEqAdd, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      split_ifs; exacts [h1, h0]
  have hbs : ∀ p, AlgOfSize (G g) X.y (b p) := fun p => by
    rcases p with a | l; exacts [h0, up (hγ l)]
  have hcard : Fintype.card (Fin r ⊕ Fin r) ≤ G g := by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  have hdetImpl : AlgOfSize (G (G g)) X.y A.det := (hL.2.1 (indepInProof_4 X hi) (G g) (Fin r ⊕ Fin r)).2 A hcard hAs
  have hZModEqBy_6 : AlgOfSize (G (G g)) X.y (A.updateCol (Sum.inl k) b).det := by
    refine (hL.2.1 (indepInProof_4 X hi) (G g) (Fin r ⊕ Fin r)).2 _ hcard fun p q => ?_
    rw [Matrix.updateCol_apply]
    split_ifs; exacts [hbs p, hAs p q]
  have hinv : AlgOfSize (G (G (G g))) X.y A.det⁻¹ := (algOfSizeNatAbs hL hi hdetImpl hdetImpl).2.2.2.1
  have hAlgOfSizeEqValuationCondition : AlgOfSize (G (G (G g))) X.y (A.updateCol (Sum.inl k) b).det := algOfSize (ValuationCondition.valuationStrictBound_2 hG _).le hZModEqBy_6
  show AlgOfSize (G (G (G (G g)))) X.y (x k)
  rw [hxk]
  exact (algOfSizeNatAbs hL hi hinv hAlgOfSizeEqValuationCondition).2.1

private theorem logBound_11 (a b : ℚ) : ht (a / b) ≤ ht a + ht b := by
  simp only [ht, Module.finrank_self, Nat.cast_one, div_one]
  rw [div_eq_mul_inv]
  refine (Height.logHeight₁_mul_le a b⁻¹).trans (le_of_eq ?_)
  rw [Height.logHeight₁_inv]

private theorem matrixMulVecGt_3 {K : Type} [Field K] (z : Arithmetic.V.PointImpl K ℚ) {r : ℕ} (M : Matrix (Fin r) (Fin r) K)
    (x : Fin r → K) (hM : ∀ a k, M a k ∈ z.A) (hx : ∀ k, x k ∈ z.A) (a : Fin r) :
    z.val ((M *ᵥ x) a) = ((M.map z.val) *ᵥ fun k => z.val (x k)) a := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.algebraMapEqSum z _ _ fun k _ => z.A.mul_mem (hM a k) (hx k)]
  exact Finset.sum_congr rfl fun k _ => Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.algebraMapInProof_2 z (hM a k) (hx k)

private theorem valuationConditionBound {G G₁ H G' : ℕ → ℕ} (hA : LiftCondition_17 G G₁ H G') :
    ValuationCondition G ∧ ValuationCondition H ∧ (∀ b, G^[99] b ≤ G₁ b) ∧ (∀ n b, G^[n] b ≤ H^[n] b) ∧ ∀ b, H^[99] b ≤ G' b := by
  obtain ⟨⟨hG, hPreimageIdentity⟩, hHsize_11, hH, hPowBound_114⟩ := hA
  have hle : ∀ b, G b ≤ H b := fun b =>
    (hG.powLeSize (i := 1) (j := 99) (by norm_num) le_rfl).trans ((hPreimageIdentity b).trans (hHsize_11 b))
  refine ⟨hG, hH, hPreimageIdentity, fun n => ?_, hPowBound_114⟩
  induction n with
  | zero => exact fun b => le_rfl
  | succ n ih =>
    intro b
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (hle _).trans (hH.1 (ih b))

private theorem powBoundInProof_1849 {H G' : ℕ → ℕ} (hH : ValuationCondition H) (hPowBound_114 : ∀ b, H^[99] b ≤ G' b) {X : EtaleCoordinates} {g : ℕ} {J : ℝ}
    (hX : X.DisjointSubgroupEquivCondition G' g J) : ((H^[99] g : ℕ) : ℝ) ≤ J ∧ 0 ≤ J ∧ 1 ≤ J := by
  obtain ⟨-, -, g', hg', hs, -⟩ := hX
  have h₁ : H^[99] g ≤ G' g' := (hH.powLeSize le_rfl hg').trans (hPowBound_114 g')
  have h₂ : ((H^[99] g : ℕ) : ℝ) ≤ J := le_trans (by exact_mod_cast h₁) hs.1
  have h₄ : (1 : ℝ) ≤ J := le_trans (by exact_mod_cast le_trans (by omega) (hH.addLeMax 99 g)) h₂
  exact ⟨h₂, by linarith, h₄⟩

private theorem hGHsizeLeRfl (hGHsize : EtaleCoordinatesValuationCondition) {G G' : ℕ → ℕ} (values : DerivationValuationCondition G) (hG : ValuationCondition G) {X : EtaleCoordinates}
    {g k : ℕ} {J : ℝ} (hGG' : ∀ b ≥ g, G^[k + 4] b ≤ G' b) (hX : X.DisjointSubgroupEquivCondition G' g J) :
    X.IntermediateFieldValMaskMaskData (G^[k] g) (G (G^[k] g)) J ∧ X.DisjointSubgroupEquivCondition G (G^[k + 1] g) J := by
  have hD : X.DisjointSubgroupEquivCondition G (G^[k + 1] g) J :=
    hGHsize G G' X g (G^[k + 1] g) (k + 1) J hG (hG.bLePow _ _) le_rfl
      (fun b hb => by simpa [show k + 1 + 3 = k + 4 by omega] using hGG' b hb) hX
  obtain ⟨-, -, hslImpl, hgen⟩ := (values X (G^[k + 1] g) J).1 hD
  have hJImpl : 0 ≤ J := let ⟨_, _, _, _, hs, _⟩ := hX; le_trans (Nat.cast_nonneg _) hs.1
  have he : G (G^[k] g) = G^[k + 1] g := (Function.iterate_succ_apply' G k g).symm
  exact ⟨⟨sizeBound_2 (hG.bLePow k g) hX.1, mulLeMulOfNonnegRight_2 (hG.bLePow k g) hJImpl hX.2.1, he ▸ hslImpl,
    he ▸ hgen⟩, hD⟩

private theorem powBoundInProof_522 {G : ℕ → ℕ} (hG : ValuationCondition G) {g r n : ℕ} (hr : r ≤ g) (hn : n ≤ g) :
    n ^ r ≤ G^[1] g :=
  (Nat.pow_le_pow_left (by omega) r).trans ((Nat.pow_le_pow_right (by omega) (by omega :
    r ≤ g + 2)).trans (hG.2 g))

private theorem addLePow_38 {G : ℕ → ℕ} (hG : ValuationCondition G) {g r n : ℕ} {J : ℝ} (hJImpl : 1 ≤ J) (hr : r ≤ g)
    (hn : n ≤ g) : 2 * (g * J + r + ((n ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J)) ≤ ((G^[12] g : ℕ) : ℝ) * J := by
  have hP : n ^ r * r ≤ G^[9] g :=
    hG.up (hG.mulLeMax (powBoundInProof_522 hG hr hn) (hr.trans (hG.bLePow 1 g))) (by norm_num)
  have hP' : n ^ r * r * G^[9] g ≤ G^[10] g := hG.mulLeMax hP le_rfl
  have h2 : 2 ≤ G^[1] g := by
    have := hG.addBound_4 g
    simp only [Function.iterate_one]; omega
  have h2g : 2 * g ≤ G^[10] g := hG.up (hG.mulLeMax h2 (hG.bLePow 1 g)) (by norm_num)
  have hs : 2 * g + n ^ r * r * G^[9] g ≤ G^[11] g := hG.add_memInProof h2g hP'
  have hN : 2 * (2 * g + n ^ r * r * G^[9] g) ≤ G^[12] g :=
    hG.mulLeMax (hG.up h2 (by norm_num)) hs
  have hLogBound : ((2 * (2 * g + n ^ r * r * G^[9] g) : ℕ) : ℝ) ≤ ((G^[12] g : ℕ) : ℝ) := by exact_mod_cast hN
  have hJ0Impl : (0 : ℝ) ≤ J := by linarith
  have hRLeJ_2 : (r : ℝ) ≤ g * J := by
    have : (r : ℝ) ≤ g := by exact_mod_cast hr
    nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  calc 2 * (g * J + r + ((n ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J))
      ≤ 2 * (g * J + g * J + ((n ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J)) := by linarith
    _ = ((2 * (2 * g + n ^ r * r * G^[9] g) : ℕ) : ℝ) * J := by push_cast; ring
    _ ≤ ((G^[12] g : ℕ) : ℝ) * J := mul_le_mul_of_nonneg_right hLogBound hJ0Impl

private theorem powLeAdd_34 {G H : ℕ → ℕ} (hH : ValuationCondition H) (hGH : ∀ n b, G^[n] b ≤ H^[n] b)
    {g g₁ : ℕ} {J : ℝ} (hg₁ : g₁ ≤ H (G^[12] g)) (hJImpl : ((H^[99] g : ℕ) : ℝ) ≤ J) :
    3 / 2 * ((G (G^[10] g₁) : ℕ) : ℝ) ≤ J / (g + 1) := by
  have ha : G (G^[10] g₁) ≤ H^[24] g := by
    rw [← Function.iterate_succ_apply' G 10 g₁]
    refine (hGH 11 g₁).trans ?_
    have h1 : g₁ ≤ H^[13] g := by
      refine hg₁.trans ?_
      rw [Function.iterate_succ_apply']
      exact hH.1 (hGH 12 g)
    have h2 := (hH.1.iterate 11) h1
    rwa [← Function.iterate_add_apply] at h2
  have hg : g + 1 ≤ H^[24] g := le_trans (by omega) (hH.addLeMax 24 g)
  have h2 : 2 ≤ H^[25] g := le_trans (by omega) (hH.addLeMax 25 g)
  have hm : (g + 1) * H^[24] g ≤ H^[25] g := hH.mulLeMax hg le_rfl
  have hm2Impl : 2 * ((g + 1) * H^[24] g) ≤ H^[99] g := hH.up (hH.mulLeMax h2 hm) (by norm_num)
  have hRealEqTrue : (2 : ℝ) * ((g + 1) * ((G (G^[10] g₁) : ℕ) : ℝ)) ≤ J := by
    have h3 : ((2 * ((g + 1) * G (G^[10] g₁)) : ℕ) : ℝ) ≤ ((H^[99] g : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (g + 1) ha)).trans hm2Impl
    push_cast at h3
    linarith
  have hg0 : (0 : ℝ) < g + 1 := by positivity
  rw [le_div_iff₀ hg0]
  have hx : (0 : ℝ) ≤ ((G (G^[10] g₁) : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

private theorem powBoundInProof_1062 {G : ℕ → ℕ} (hG : ValuationCondition G) {g r n g₁ : ℕ} (hr : r ≤ g) (hn : n ≤ g)
    (hg₁ : G^[12] g ≤ g₁) : n + n ^ r * (r * r * 2) ≤ G^[8] g₁ := by
  have hpowImpl := powBoundInProof_522 hG hr hn
  have h2 : 2 ≤ G^[1] g := by
    have := hG.addBound_4 g
    simp only [Function.iterate_one]; omega
  have hrrImpl : r * r ≤ G^[1] g := hG.mulLeMax (i := 0) (by simpa using hr) (by simpa using hr)
  have hPowEqLeSelfPow_17 : r * r * 2 ≤ G^[2] g := hG.mulLeMax hrrImpl h2
  have hp : n ^ r * (r * r * 2) ≤ G^[3] g := hG.mulLeMax (hG.up hpowImpl (by norm_num)) hPowEqLeSelfPow_17
  have hs : n + n ^ r * (r * r * 2) ≤ G^[4] g :=
    hG.add_memInProof (hG.up (i := 0) (by simpa using hn) (by norm_num)) hp
  exact (hG.up hs (by norm_num : 4 ≤ 12)).trans (hg₁.trans (hG.bLePow 8 g₁))

private theorem valuationBound_57 {G : ℕ → ℕ} (hG : ValuationCondition G) (x : ℕ) : 4 * x + 2 ≤ G x := by
  have h1 : 4 * x + 2 ≤ (x + 2) ^ 2 := by nlinarith
  have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  exact h1.trans (h2.trans (hG.2 x))

private theorem logBound_43 {Λ Λ' : ℝ} (h : Λ ≤ Λ') (w : Option Nat.Primes) : bound Λ w ≤ bound Λ' w := by
  cases w <;> [exact Real.exp_le_exp.2 h; exact le_rfl]

private theorem mulIdentity_1480 {K : Type} [Field K] (z : Arithmetic.V.PointImpl K ℚ) {r : ℕ} (M N : Matrix (Fin r) (Fin r) K)
    (hM : ∀ a k, M a k ∈ z.A) (hN : ∀ a k, N a k ∈ z.A) : (M * N).map z.val = M.map z.val * N.map z.val := by
  ext a k
  simp only [Matrix.map_apply, Matrix.mul_apply]
  rw [Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.algebraMapEqSum z _ _ fun l _ => z.A.mul_mem (hM a l) (hN l k)]
  exact Finset.sum_congr rfl fun l _ => Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.algebraMapInProof_2 z (hM a l) (hN l k)

private theorem algOfSizeGen_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (hL : SizeCalculus.ModelCondition G) {X : EtaleCoordinates}
    (hi : AlgebraicIndependent ℚ X.y) {n : ℕ} (hn : 1 ≤ n) {a b : X.K} (ha : AlgOfSize n X.y a)
    (hb : AlgOfSize n X.y b) : AlgOfSize (G^[2] n) X.y (a / b) ∧ AlgOfSize (G^[3] n) X.y (1 + a / b) := by
  have hinv : AlgOfSize (G n) X.y b⁻¹ := (algOfSizeNatAbs hL hi hb hb).2.2.2.1
  have ha' : AlgOfSize (G n) X.y a := algOfSize (hG.valuationStrictBound_2 n).le ha
  have hdivImpl : AlgOfSize (G (G n)) X.y (a / b) := by
    rw [div_eq_mul_inv]; exact (algOfSizeNatAbs hL hi ha' hinv).2.1
  exact ⟨hdivImpl, (algOfSizeNatAbs hL hi (algOfSize (hG.valuationStrictBound_2 _).le (algOfSize_82 hL hi hn).2) hdivImpl).1⟩

theorem hGHsizeScheme : BoundConditionCondition := by
  intro hGHsize schemeInProof_4 singleInProof_7 hGHsizeScheme_3 G G₁ H G' hA hGGIndep hGHsizeScheme_2 values foldrInProof_3 shortHGG_2 matrixCard matrixEqFinitePlace mvPolynomialInProof_4 adjoin
    X E Φ r g v Λ J algebraMapInProof_156 hΦ hvImpl hΛ hform
  obtain ⟨hG, hH, hPreimageIdentity, hGH, hPowBound_114⟩ := valuationConditionBound hA
  obtain ⟨hJumpIdentity_2, hJ0Impl, hJ1⟩ := powBoundInProof_1849 hH hPowBound_114 algebraMapInProof_156
  have hGG' : ∀ k ≤ 99, ∀ b, G^[k] b ≤ G' b := fun k hk b =>
    (hGH k b).trans ((hH.powLeSize hk le_rfl).trans (hPowBound_114 b))
  obtain ⟨pNat_3, -⟩ := hGHsizeLeRfl (k := 8) hGHsize values hG (fun b _ => hGG' 12 (by norm_num) b) algebraMapInProof_156
  have hsize : X.CardNatAbsCondition g := algebraMapInProof_156.1
  have hi : AlgebraicIndependent ℚ X.y := hsize.indep
  have hrs : r ≤ g := by
    have h1 := (foldrInProof_3 X g (Fin r) v hsize hvImpl.1).1
    have := hsize.card_le; rw [Fintype.card_fin] at h1; omega
  have hgen : ∀ x, AlgOfSize (G^[8] g) X.y x → x ∈ X.z.A := fun x hx =>
    pNat_3.2.2.2 x (algOfSize (hG.valuationStrictBound_2 _).le hx)
  have hAevalEqAlgebraMap_3 := (values X (G^[8] g) J).2 pNat_3
  have hNormLeX : ∀ f : X.K, f ∈ Φ → ∀ a, AlgOfSize (G^[3] g) X.y (v a f / f) := fun f hf a =>
    algOfSize_39 hG hGGIndep foldrInProof_3 hsize hvImpl.1 (hΦ.1.2 f hf) a
  have hMatrixIdentity_167 : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → ∀ a k, matrixInProof_224 v f a k ∈ X.z.A := fun f hf a k =>
    hgen _ (algOfSize (hG.powLeSize (by norm_num) le_rfl) (hNormLeX _ (hf k) a))
  have hGenEqHcard : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → matrixDet_2 v f ≠ 0 →
      ((matrixInProof_224 v f).map X.z.val).det ≠ 0 := by
    intro f hf hj
    rw [← Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.detEqMatrix X.z _ (hMatrixIdentity_167 f hf)]
    have hs : AlgOfSize (G (G^[3] g)) X.y (matrixInProof_224 v f).det :=
      (hGGIndep.2.1 (indepInProof_4 X hi) (G^[3] g) (Fin r)).2 (M := (matrixInProof_224 v f : Matrix (Fin r) (Fin r) X.K))
        (by rw [Fintype.card_fin]; exact hrs.trans (hG.bLePow 3 g)) fun a k => hNormLeX _ (hf k) a
    exact (hAevalEqAlgebraMap_3 _ (algOfSize (hG.powLeSize (i := 4) (j := 8) (by norm_num) le_rfl) hs)).1 hj
  obtain ⟨θ, hθ, hEqInProof_42⟩ := hform
  obtain ⟨f₀, hHsize_13, hHsize_12, hf₀, -⟩ := hEqInProof_42 none
  have hHsize_4 : ∀ k, f₀ k ∈ Φ := fun k => (hHsize_12 k).1
  have hMatrixDistinct_12 : ((matrixInProof_224 v f₀).map X.z.val).det ≠ 0 := hGenEqHcard f₀ hHsize_4 hf₀
  have hMatrixDistinct_10 : (matrixInProof_224 v f₀).det ≠ 0 := hf₀
  obtain ⟨c₀, hMatrix_50⟩ : ∃ c₀ : Fin r → ℚ, (matrixInProof_224 v f₀).map X.z.val *ᵥ c₀ = θ :=
    ⟨((matrixInProof_224 v f₀).map X.z.val)⁻¹ *ᵥ θ, by
      rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hMatrixDistinct_12), one_mulVec]⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, c₀ i₀ ≠ 0 := by
    by_contra h; push Not at h
    exact hθ (by rw [← hMatrix_50, show c₀ = 0 from funext h, mulVec_zero])
  have mulLeAdd : ∀ f : Fin r → X.K, ∀ c : Fin r → ℚ, (∀ a, θ a = ∑ k, c k * X.row v (f k) a) →
      (matrixInProof_224 v f).map X.z.val *ᵥ c = θ := fun f c h => funext fun a => by
    rw [h a]; simp only [mulVec, dotProduct]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have hCardEqBy_130 : ∀ k, ht (c₀ k) ≤ g * J + r + ((Φ.card ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J) := by
    have hAlgOfSizeEqBy_19 : ∀ f : Fin r → X.K, (∀ i, f i ∈ Φ) → ∀ k l,
        AlgOfSize (G^[8] g) X.y (((matrixInProof_224 v f₀)⁻¹ * matrixInProof_224 v f) k l) := by
      intro f hf k l
      have h4 := hG.bLePow 4 g
      have h1 : 1 ≤ G^[3] g := le_trans (by omega) (hG.addLeMax 3 g)
      have hc := algOfSize_82 hGGIndep hi h1
      have hs := algOfSize_83 hG hGGIndep hi (g := G^[4] g) (le_trans (by omega) (hG.addLeMax 4 g))
        (le_trans (by omega : 2 * r ≤ 4 * G^[4] g + 2) (valuationBound_57 hG _)) (matrixInProof_224 v f₀) (matrixInProof_224 v f)
        (Pi.single l 1) hMatrixDistinct_10
        (fun a i => algOfSize (hG.valuationStrictBound_2 _).le (hNormLeX _ (hHsize_4 i) a))
        (fun a i => algOfSize (hG.valuationStrictBound_2 _).le (hNormLeX _ (hf i) a))
        (fun i => by
          rcases eq_or_ne i l with rfl | h
          · rw [Pi.single_eq_same]; exact hc.2
          · rw [Pi.single_eq_of_ne h]; exact hc.1) k
      rwa [mulVec_mulVec, mulVec_single_one] at hs
    have hHsize_3 : ∀ f : Fin r → X.K, (∀ i, f i ∈ Φ) →
        ((matrixInProof_224 v f₀)⁻¹ * matrixInProof_224 v f).map X.z.val =
          ((matrixInProof_224 v f₀).map X.z.val)⁻¹ * (matrixInProof_224 v f).map X.z.val := by
      intro f hf
      have hA : ∀ a l, ((matrixInProof_224 v f₀)⁻¹ * matrixInProof_224 v f) a l ∈ X.z.A := fun a l => hgen _ (hAlgOfSizeEqBy_19 f hf a l)
      have hmul : matrixInProof_224 v f₀ * ((matrixInProof_224 v f₀)⁻¹ * matrixInProof_224 v f) = matrixInProof_224 v f :=
        mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 hMatrixDistinct_10)
      have hmapImpl := congrArg (fun M => Matrix.map M X.z.val) hmul
      rw [mulIdentity_1480 X.z _ _ (hMatrixIdentity_167 f₀ hHsize_4) hA] at hmapImpl
      rw [← hmapImpl, nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 hMatrixDistinct_12)]
    intro k
    have hCombIdentity : ∀ w, ∃ (l : Fin r → (Fin r → Φ) × Fin r) (c : Fin r → ℚ),
        (∀ i, elimPadicNorm w (c i) ≤ bound (g * J) w) ∧
        c₀ k = ∑ i, c i * (fun p : (Fin r → Φ) × Fin r =>
          X.z.val (((matrixInProof_224 v f₀)⁻¹ * matrixInProof_224 v fun i' => (p.1 i' : X.K)) k p.2)) (l i) := by
      intro w
      obtain ⟨f, c, hfc, hf, hPolynomialEqZero_3⟩ := hEqInProof_42 w
      let F : Fin r → Φ := fun i => ⟨f i, (hfc i).1⟩
      refine ⟨fun i => (F, i), c, fun i => (hfc i).2.2.trans (logBound_43 (by linarith) w), ?_⟩
      have hMulNeZeroDistinct_2 : c₀ = ((matrixInProof_224 v f₀).map X.z.val)⁻¹ *ᵥ θ := by
        rw [← hMatrix_50, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hMatrixDistinct_12), one_mulVec]
      have hMatrixIdentity_230 : c₀ = (((matrixInProof_224 v f₀)⁻¹ * matrixInProof_224 v f).map X.z.val) *ᵥ c := by
        rw [hHsize_3 f (fun i => (hfc i).1), ← mulVec_mulVec, mulLeAdd f c hPolynomialEqZero_3, hMulNeZeroDistinct_2]
      rw [hMatrixIdentity_230]
      simp only [mulVec, dotProduct, Matrix.map_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h := singleInProof_7 ((Fin r → Φ) × Fin r) r (fun p : (Fin r → Φ) × Fin r =>
      X.z.val (((matrixInProof_224 v f₀)⁻¹ * matrixInProof_224 v fun i' => (p.1 i' : X.K)) k p.2)) (c₀ k) (g * J)
      (mul_nonneg (Nat.cast_nonneg _) hJ0Impl) hCombIdentity
    have hsum : ∑ p : (Fin r → Φ) × Fin r,
        ht (X.z.val (((matrixInProof_224 v f₀)⁻¹ * matrixInProof_224 v fun i => (p.1 i : X.K)) k p.2)) ≤
          ((Φ.card ^ r * r : ℕ) : ℝ) * ((G^[9] g : ℕ) * J) := by
      calc _ ≤ ∑ _p : (Fin r → Φ) × Fin r, ((G^[9] g : ℕ) * J : ℝ) := Finset.sum_le_sum fun p _ => by
            have := (hAevalEqAlgebraMap_3 _ (hAlgOfSizeEqBy_19 _ (fun i => (p.1 i).2) k p.2)).2.1
            rwa [← Function.iterate_succ_apply' G 8 g] at this
        _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; simp [Fintype.card_prod, Fintype.card_coe]
    linarith [h, hsum]
  let ω : {k : Fin r // k ≠ i₀} → ℚ := fun k => c₀ k / c₀ i₀
  have hPowIdentity_444 : ∀ k, ht (ω k) ≤ ((G^[12] g : ℕ) : ℝ) * J := fun k => by
    linarith [hCardEqBy_130 k, hCardEqBy_130 i₀, addLePow_38 hG hJ1 hrs hΦ.1.1 (r := r), logBound_11 (c₀ k) (c₀ i₀)]
  have hPowIdentity_192 : X.DisjointSubgroupEquivCondition H (G^[12] g) J :=
    hGHsize H G' X g (G^[12] g) 12 J hH (hG.bLePow 12 g) (hGH 12 g)
      (fun b _ => (hH.powLeSize (by norm_num) le_rfl).trans (hPowBound_114 b)) algebraMapInProof_156
  have hcard : card {k : Fin r // k ≠ i₀} ≤ G^[12] g :=
    (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin]; exact hrs.trans (hG.bLePow 12 g))
  obtain ⟨X', ε, g₁, ⟨a, hAdjoinHcard_2, hAdjoinHcard⟩, hAlgebraicClosureEqBy_2, hPowIdentity_92, maxNonnegative_10⟩ := adjoin X (G^[12] g) J _ ω hcard hPowIdentity_444 hPowIdentity_192
  obtain ⟨hSizeDimIdentity, hHGHsizeValues⟩ := hGHsizeLeRfl (k := 10) hGHsize values hG
    (fun b _ => (hG.powLeSize (by norm_num) le_rfl).trans (hPreimageIdentity b)) maxNonnegative_10
  have hsize' : X'.CardNatAbsCondition g₁ := maxNonnegative_10.1
  have hi' : AlgebraicIndependent ℚ X'.y := hsize'.indep
  have hg₁ : 1 ≤ g₁ := le_trans (by have := hG.addLeMax 12 g; omega) hAlgebraicClosureEqBy_2
  have hLeTransIdentity_15 : g + 12 ≤ g₁ := (hG.addLeMax 12 g).trans hAlgebraicClosureEqBy_2
  have hgen' : ∀ x, AlgOfSize (G^[10] g₁) X'.y x → x ∈ X'.z.A := fun x hx =>
    hSizeDimIdentity.2.2.2 x (algOfSize (hG.valuationStrictBound_2 _).le hx)
  have hHsize_7 : ∀ x ∈ X.z.A, X'.z.val (ε.j x) = X.z.val x := fun x hx => (ε.val x hx).2
  let γ : Fin r → X'.K := fun k => if h : k = i₀ then 1 else X'.w (a ⟨k, h⟩)
  have hAlgOfSizeIdentity_35 : ∀ k, AlgOfSize (G g₁) X'.y (γ k) := fun k => by
    simp only [γ]; split_ifs
    exacts [(algOfSize_82 hGGIndep hi' hg₁).2, algOfSize (hG.valuationStrictBound_2 g₁).le (hsize'.size.2.1 _)]
  have hMulIdentity_204 : ∀ k, X'.z.val (γ k) * c₀ i₀ = c₀ k := fun k => by
    simp only [γ]; split_ifs with h
    · subst h; rw [Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.valuationEqOne, one_mul]
    · rw [hAdjoinHcard_2]; exact div_mul_cancel₀ _ hi₀
  obtain ⟨r', v', hHsurjScheme_2, hHsurjScheme, hsurj, hinv⟩ := schemeInProof_4 X X' ε r g v hvImpl.1
  have hA₀ := matrixNeZero_35 ε.j v f₀ hf₀
  have carrierInProof_18 : ∀ y : Fin r → X'.K, ∃ u ∈ Submodule.span X'.K (Set.range v'),
      ∀ k, u (ε.j (f₀ k)) / ε.j (f₀ k) = y k := by
    intro y
    obtain ⟨u, hu, tendstoAtTop_26⟩ := hsurj (y ᵥ* ((matrixInProof_224 v f₀).map ε.j)⁻¹)
    refine ⟨u, hu, fun k => ?_⟩
    rw [matrixIdentity_834 ε.j v u _ tendstoAtTop_26, vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hA₀), vecMul_one]
  have hsep : ∀ u ∈ Submodule.span X'.K (Set.range v'),
      (∀ k, u (ε.j (f₀ k)) / ε.j (f₀ k) = 0 ∧ u (γ k) = 0) → u = 0 := by
    intro u hu h
    obtain ⟨hkill, c, hc⟩ := (hHsurjScheme u).1 hu
    have hc0 : c = 0 := eq_zero_of_vecMul_eq_zero hA₀ (funext fun k => by
      rw [← matrixIdentity_834 ε.j v u c hc]
      exact (h k).1)
    refine hAdjoinHcard u hkill (fun x => by rw [hc x, hc0]; simp) fun t => ?_
    simpa only [γ, dite_eq_right t.2] using (h t.1).2
  have hHsize : r ≤ G g₁ := hrs.trans ((by omega : g ≤ g₁).trans (hG.valuationStrictBound_2 g₁).le)
  obtain ⟨powIdentity_6, cn, b, hruImpl, hcnImpl, hPowEqBy_272, hspanImpl, hArithmeticIdentity_5, hkerImpl, hMatrixIdentity_20, hradImpl, hdetImpl⟩ :=
    matrixCard X' (G g₁) r r' v' (fun k => ε.j (f₀ k)) γ (sizeBound_2 (hG.valuationStrictBound_2 g₁).le hsize')
      (arithmeticInProof_55 (by have := hG.valuationStrictBound_2 g₁; omega) hHsurjScheme_2) hHsize
      (fun i => ⟨algOfSize ((by omega : g ≤ g₁).trans (hG.valuationStrictBound_2 g₁).le)
        (ε.size g _ (hΦ.1.2 _ (hHsize_4 i))), hAlgOfSizeIdentity_35 i⟩)
      (hinv hvImpl) ⟨i₀, dite_eq_left rfl⟩ carrierInProof_18 hsep
  let LieSubmoduleSubmoduleCondition_2 : (Fin r → X.K) → Matrix (Fin r) (Fin r) X'.K := fun f => (matrixInProof_224 v f).map ε.j
  let finiteIndexInProof_23 : (Fin r → X.K) → Fin r → X'.K := fun f => (LieSubmoduleSubmoduleCondition_2 f)⁻¹ *ᵥ (LieSubmoduleSubmoduleCondition_2 f₀ *ᵥ γ)
  have hToSubfieldEqIntermediateField : ∀ f, matrixDet_2 v f ≠ 0 → LieSubmoduleSubmoduleCondition_2 f *ᵥ finiteIndexInProof_23 f = LieSubmoduleSubmoduleCondition_2 f₀ *ᵥ γ := fun f hf => by
    simp only [finiteIndexInProof_23]
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (matrixNeZero_35 ε.j v f hf)), one_mulVec]
  have hAlgOfSizeIdentity_33 : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → ∀ a k, AlgOfSize (G g₁) X'.y (LieSubmoduleSubmoduleCondition_2 f a k) :=
    fun f hf a k => algOfSize ((hG.powLeSize (by norm_num : 3 ≤ 12) le_rfl).trans
      (hAlgebraicClosureEqBy_2.trans (hG.valuationStrictBound_2 g₁).le)) (ε.size _ _ (hNormLeX _ (hf k) a))
  have hMatrixDetDistinct_6 : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → matrixDet_2 v f ≠ 0 →
      ∀ k, AlgOfSize (G^[5] g₁) X'.y (finiteIndexInProof_23 f k) := fun f hf castGt_2 k =>
    algOfSize_83 hG hGGIndep hi' (g := G g₁) (le_trans hg₁ (hG.valuationStrictBound_2 g₁).le)
      (le_trans (by omega) (valuationBound_57 hG (G g₁))) (LieSubmoduleSubmoduleCondition_2 f) (LieSubmoduleSubmoduleCondition_2 f₀) γ (matrixNeZero_35 ε.j v f castGt_2)
      (hAlgOfSizeIdentity_33 f hf) (hAlgOfSizeIdentity_33 f₀ hHsize_4) hAlgOfSizeIdentity_35 k
  let 𝒢 : Finset (Fin r → Φ) := by
    classical exact Finset.univ.filter fun F => matrixDet_2 v (fun k => (F k : X.K)) ≠ 0
  let q : (Fin r → Φ) → Fin r × Fin r → X'.K := fun F kl =>
    finiteIndexInProof_23 (fun k => (F k : X.K)) kl.1 / finiteIndexInProof_23 (fun k => (F k : X.K)) kl.2
  let S' : Finset X'.K := by
    classical exact Φ.image ε.j ∪ 𝒢.biUnion fun F => Finset.univ.biUnion fun kl => {q F kl, 1 + q F kl}
  have hS' : FormsNcardCondition (G^[8] g₁) X'.y S' := by
    classical
    have hSubDepLtOne : g ≤ G^[8] g₁ := (by omega : g ≤ g₁).trans (hG.bLePow 8 g₁)
    refine ⟨?_, fun x hx => ?_⟩
    · refine (Finset.card_union_le _ _).trans ?_
      refine le_trans (add_le_add Finset.card_image_le (Finset.card_biUnion_le.trans ?_))
        (powBoundInProof_1062 hG hrs hΦ.1.1 hAlgebraicClosureEqBy_2)
      refine (Finset.sum_le_card_nsmul _ _ (r * r * 2) fun F _ => ?_).trans ?_
      · refine Finset.card_biUnion_le.trans ?_
        refine (Finset.sum_le_card_nsmul _ _ 2 fun kl _ => Finset.card_le_two).trans ?_
        simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      · rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans
          (by simp [Fintype.card_coe, Fintype.card_fin]))
    · rcases Finset.mem_union.1 hx with h | h
      · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 h
        exact algOfSize hSubDepLtOne (ε.size g f (hΦ.1.2 f hf))
      · obtain ⟨F, hF, h⟩ := Finset.mem_biUnion.1 h
        obtain ⟨kl, -, h⟩ := Finset.mem_biUnion.1 h
        have hs := hMatrixDetDistinct_6 (fun k => (F k : X.K)) (fun k => (F k).2) (Finset.mem_filter.1 hF).2
        obtain ⟨h1, h2⟩ := algOfSizeGen_3 hG hGGIndep hi' (n := G^[5] g₁) (hg₁.trans (hG.bLePow 5 g₁))
          (hs kl.1) (hs kl.2)
        rcases Finset.mem_insert.1 h with rfl | h
        · exact algOfSize (hG.powLeSize (i := 7) (j := 8) (by norm_num) le_rfl) h1
        · rw [Finset.mem_singleton.1 h]; exact h2
  obtain ⟨Φ', hSizeBoundHsize, hSizeBoundHsize_2⟩ := hGHsizeScheme_3 X' (G^[8] g₁) S' (sizeBound_2 (hG.bLePow 8 g₁) hsize') hS'
  have hPowEqUnfold : X'.CharZeroCondition_2 (G^[10] g₁) Φ' := unfoldInProof_2 ((valuationBound_57 hG _).trans
    (hG.powLeSize (i := 9) (j := 10) (by norm_num) le_rfl)) hSizeBoundHsize
  have hGood : ∀ f ∈ Φ, ε.j f ∈ Φ' := fun f hf => hSizeBoundHsize_2 _ (by
    classical
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hf)) ((map_ne_zero ε.j).2 (hΦ.2.1 f hf))
  have hPowEqLtTwoPowSelf : X'.LinearIndependentCondition (G^[10] g₁) b := arithmeticInProof_55
    (hG.powLeSize (i := 2) (j := 10) (by norm_num) le_rfl) hPowEqBy_272
  have hOverBound : ∀ w, ∃ f γ' : Fin r → X'.K, (∀ x, aevalInProof_2 f γ' (b x) = aevalInProof_2 (fun k => ε.j (f₀ k)) γ (b x)) ∧
      (∀ k l, (γ' k / γ' l = 0 ∨ γ' k / γ' l ∈ Φ') ∧ (1 + γ' k / γ' l = 0 ∨ 1 + γ' k / γ' l ∈ Φ')) ∧
      ∀ k, f k ∈ Φ' ∧ X'.CharZeroCondition_4 E w (f k) ∧ AlgOfSize (G^[10] g₁) X'.y (γ' k) ∧
        elimPadicNorm w (c₀ i₀ * X'.z.val (γ' k)) ≤ bound (-Λ) w := by
    intro w
    obtain ⟨f, padicIntDistinct, hfc, hf, hPolynomialEqZero_3⟩ := hEqInProof_42 w
    have hHsize_2 : ∀ k, f k ∈ Φ := fun k => (hfc k).1
    let F : Fin r → Φ := fun k => ⟨f k, hHsize_2 k⟩
    have hF : F ∈ 𝒢 := by simpa only [𝒢, Finset.mem_filter, Finset.mem_univ, true_and] using hf
    have hHsize_6 : ∀ k, finiteIndexInProof_23 f k ∈ X'.z.A := fun k =>
      hgen' _ (algOfSize (hG.powLeSize (i := 5) (j := 10) (by norm_num) le_rfl) (hMatrixDetDistinct_6 f hHsize_2 hf k))
    have hCardIdentity_25 : ∀ k, γ k ∈ X'.z.A := fun k =>
      hgen' _ (algOfSize (hG.powLeSize (i := 1) (j := 10) (by norm_num) le_rfl) (hAlgOfSizeIdentity_35 k))
    have hHfIdentity_2 : ∀ f' : Fin r → X.K, (∀ k, f' k ∈ Φ) → ∀ a k, LieSubmoduleSubmoduleCondition_2 f' a k ∈ X'.z.A := fun f' hf' a k =>
      (ε.val _ (hMatrixIdentity_167 f' hf' a k)).1
    have hHsize_5 : ∀ f' : Fin r → X.K, (∀ k, f' k ∈ Φ) →
        (LieSubmoduleSubmoduleCondition_2 f').map X'.z.val = (matrixInProof_224 v f').map X.z.val := fun f' hf' =>
      Matrix.ext fun a k => hHsize_7 _ (hMatrixIdentity_167 f' hf' a k)
    have hsum : ∀ a, ∑ k, padicIntDistinct k * (matrixInProof_224 v f).map X.z.val a k =
        ∑ k, (matrixInProof_224 v f).map X.z.val a k * (c₀ i₀ * X'.z.val (finiteIndexInProof_23 f k)) := by
      intro a
      have h1 : ∑ k, padicIntDistinct k * (matrixInProof_224 v f).map X.z.val a k = θ a := (hPolynomialEqZero_3 a).symm
      have h4 : X'.z.val ((LieSubmoduleSubmoduleCondition_2 f *ᵥ finiteIndexInProof_23 f) a) = X'.z.val ((LieSubmoduleSubmoduleCondition_2 f₀ *ᵥ γ) a) := by rw [hToSubfieldEqIntermediateField f hf]
      rw [matrixMulVecGt_3 X'.z _ _ (hHfIdentity_2 f hHsize_2) hHsize_6, matrixMulVecGt_3 X'.z _ _ (hHfIdentity_2 f₀ hHsize_4) hCardIdentity_25,
        hHsize_5 f₀ hHsize_4, hHsize_5 f hHsize_2] at h4
      rw [h1, ← hMatrix_50]
      have h5 : ((matrixInProof_224 v f₀).map X.z.val *ᵥ c₀) a =
          c₀ i₀ * ((matrixInProof_224 v f₀).map X.z.val *ᵥ fun k => X'.z.val (γ k)) a := by
        simp only [mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [← hMulIdentity_204 k]; ring
      rw [h5, ← h4]
      simp only [mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have hcoefImpl : ∀ k, c₀ i₀ * X'.z.val (finiteIndexInProof_23 f k) = padicIntDistinct k := fun k =>
      (congrFun (cEqD _ (hGenEqHcard f hHsize_2 hf) padicIntDistinct _ hsum) k).symm
    refine ⟨fun k => ε.j (f k), finiteIndexInProof_23 f, fun x => ?_, fun k l => ?_, fun k => ⟨?_, ?_, ?_, ?_⟩⟩
    · obtain ⟨-, c, hc⟩ := (hHsurjScheme (b x)).1 (hspanImpl ▸ Submodule.subset_span ⟨x, rfl⟩)
      rw [aevalEqMatrix_3 ε.j v (b x) c hc f (finiteIndexInProof_23 f), aevalEqMatrix_3 ε.j v (b x) c hc f₀ γ]
      exact congrArg (c ⬝ᵥ ·) (hToSubfieldEqIntermediateField f hf)
    · classical
      have mem : ∀ y ∈ ({q F (k, l), 1 + q F (k, l)} : Finset X'.K), y = 0 ∨ y ∈ Φ' := fun y hy =>
        or_iff_not_imp_left.2 (hSizeBoundHsize_2 y (Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨F, hF, Finset.mem_biUnion.2 ⟨(k, l), Finset.mem_univ _, hy⟩⟩)))
      exact ⟨mem _ (Finset.mem_insert_self _ _), mem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    · exact hGood _ (hHsize_2 k)
    · intro p hp hE
      rw [hHsize_7 _ (hgen _ (algOfSize (hG.bLePow 8 g) (hΦ.1.2 _ (hHsize_2 k))))]
      exact (hfc k).2.1 p hp hE
    · exact algOfSize (hG.powLeSize (i := 5) (j := 10) (by norm_num) le_rfl) (hMatrixDetDistinct_6 f hHsize_2 hf k)
    · rw [hcoefImpl k]
      exact (hfc k).2.2
  have hSphereMembership := mvPolynomialInProof_4 X' E Φ' (G^[10] g₁) r powIdentity_6 cn (fun k => ε.j (f₀ k)) γ b (c₀ i₀) Λ J hSizeDimIdentity hPowEqUnfold hPowEqLtTwoPowSelf
    (hHsize.trans (hG.powLeSize (i := 1) (j := 10) (by norm_num) le_rfl))
    (fun i => ⟨algOfSize ((by omega : g ≤ g₁).trans (hG.bLePow 10 g₁))
        (ε.size g _ (hΦ.1.2 _ (hHsize_4 i))),
      algOfSize (hG.powLeSize (i := 1) (j := 10) (by norm_num) le_rfl) (hAlgOfSizeIdentity_35 i)⟩)
    hi₀ (by rw [hspanImpl]; exact hinv hvImpl) hkerImpl hMatrixIdentity_20 hradImpl hdetImpl hOverBound
  let e := Fintype.equivFin ((Fin powIdentity_6 ⊕ Fin cn) ⊕ Unit)
  have hspan' : Submodule.span X'.K (Set.range fun a => b (e.symm a)) = Submodule.span X'.K (Set.range b) :=
    congrArg _ (e.symm.surjective.range_comp b)
  have hPowIdentity_602 : X'.LinearIndependentCondition (G^[10] g₁) fun a => b (e.symm a) :=
    ⟨fun a => hPowEqLtTwoPowSelf.1 _, hPowEqLtTwoPowSelf.2.1.comp _ e.symm.injective, fun a i => hPowEqLtTwoPowSelf.2.2 _ i⟩
  have hMulBound_24 : G^[8] g ≤ G^[10] g₁ :=
    (hG.powLeSize (by norm_num : 8 ≤ 12) le_rfl).trans (hAlgebraicClosureEqBy_2.trans (hG.bLePow 10 g₁))
  have hValueNonneg_35 := matrixEqFinitePlace X X' ε E Φ Φ' r _ (G^[8] g) (G^[10] g₁) v (fun a => b (e.symm a)) J hMulBound_24 pNat_3 hSizeDimIdentity
    (unfoldInProof_2 (hG.bLePow 8 g) hΦ) hPowEqUnfold hGood (arithmeticInProof_55 (hG.bLePow 8 g) hvImpl.1) hPowIdentity_602
    (fun u => by rw [hspan', hspanImpl]; exact hHsurjScheme u)
  have hvol := (shortHGG_2 X' E Φ' (G^[10] g₁) _ (fun a => b (e.symm a)) J hSizeDimIdentity hPowEqUnfold hPowIdentity_602).2.2.2 _ b hPowEqLtTwoPowSelf hspan'.symm
  have hconst := powLeAdd_34 hH hGH hPowIdentity_92 hJumpIdentity_2
  refine ⟨X', Φ', powIdentity_6, G^[11] g₁, fun a => b (.inl (.inl a)), hruImpl,
    (by have := hG.bLePow 11 g₁; omega), hHGHsizeValues, unfoldInProof_2 (hG.powLeSize (by norm_num) le_rfl) hPowEqUnfold,
    ⟨⟨fun a => hPowEqLtTwoPowSelf.1 _, hPowEqLtTwoPowSelf.2.1.comp _ (Sum.inl_injective.comp Sum.inl_injective),
      fun a i => algOfSize (hG.powLeSize (by norm_num) le_rfl) (hPowEqLtTwoPowSelf.2.2 _ i)⟩,
      fun a a' => hArithmeticIdentity_5 _ (Submodule.subset_span ⟨a, rfl⟩) _ (Submodule.subset_span ⟨a', rfl⟩)⟩, ?_⟩
  have hn : ((cn : ℝ) + 2) ≤ 2 * r := by exact_mod_cast hcnImpl
  have key : 2 * min Λ (r * Λ) ≤ (cn + 2) * Λ := by
    rcases le_total 0 Λ with h | h
    · nlinarith [min_le_left Λ (r * Λ), Nat.cast_nonneg (α := ℝ) cn]
    · nlinarith [min_le_right Λ (r * Λ)]
  unfold EtaleCoordinates.integralIdentityCoeffIdentity at hValueNonneg_35 ⊢
  rw [hvol] at hSphereMembership
  linarith

end Arithmetic.V.EffectiveLogDerivatives.PlaceDeterminants
