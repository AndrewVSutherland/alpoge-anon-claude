module
public import P.EffectiveVojtaInequality.IteratedDerivatives.LiftCondition2
public import P.EffectiveVojtaInequality.IteratedDerivatives.FinsetSumDerivationApply2
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveVojtaInequality.IteratedDerivatives.MvPolynomialIdentity

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives
open AbcStatement Module Matrix Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.EffectiveLogDerivatives
open Arithmetic.V.UltrafilterLogDerivatives.SubmoduleMatrixFrameData.CommuteMvPolynomialCondition

private theorem boundedDegree {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, boundedDegree h hb, hz⟩

private theorem hXSized (X : EtaleCoordinates) {g g' : ℕ} (h : g ≤ g') (hX : X.CardNatAbsCondition g) : X.CardNatAbsCondition g' := by
  have hX' : SizedImpl g X.toFieldCharZeroCharZeroContractionData X.y X.c X.w := hX
  exact ⟨hX'.indep, hX'.base, hX'.top, hX'.card_le.trans h,
    ⟨fun j => algOfSize h (hX'.size.1 j), fun l => algOfSize h (hX'.size.2.1 l),
      fun i => algOfSize h (hX'.size.2.2 i)⟩⟩

private theorem leTransCastNonneg (X : EtaleCoordinates) {g g' e e' : ℕ} {J : ℝ} (hg : g ≤ g') (he : e' ≤ e)
    (hX : X.IntermediateFieldValMaskMaskData g e J) : X.IntermediateFieldValMaskMaskData g' e' J := by
  obtain ⟨hS, ⟨hT₁, hT₂⟩, ⟨hL₁, hL₂⟩, hG⟩ := hX
  have hJImpl : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) hL₁
  have hgg : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hg) hJImpl
  refine ⟨hXSized X hg hS, ⟨fun l => (hT₁ l).trans hgg, fun i => (hT₂ i).trans hgg⟩,
    ⟨le_trans (by exact_mod_cast he) hL₁, fun k => ?_⟩, fun f hf => hG f (algOfSize he hf)⟩
  rcases le_or_gt 0 (ht (X.z.val (X.c k))) with h0 | h0
  · exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast he) h0) (hL₂ k)
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h0.le) hJImpl

private def indepInProof_26 (X : EtaleCoordinates) (hy : AlgebraicIndependent ℚ X.y) : FieldCharZeroCharZeroQuotData :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := hy }

private theorem detIdentity_92 {K : Type} [Field K] [CharZero K] {r : ℕ} (A : Matrix (Fin r) (Fin r) K)
    (v : Fin r → Derivation ℚ K K) (b : Fin r) (x : K) :
    sumEqRange A⁻¹ v b x = (A.det)⁻¹ * (A.updateCol b fun c => v c x).det := by
  rw [sumIdentity_429, Matrix.inv_def, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Ring.inverse_eq_inv', Finset.mul_sum, mul_assoc]

private theorem algOfSize_85 {G : ℕ → ℕ} (hS : SizeCalculus.ModelCondition G) (hG : ValuationCondition G) (E : FieldCharZeroCharZeroQuotData) {r h : ℕ}
    (A : Matrix (Fin r) (Fin r) E.K) (v : Fin r → Derivation ℚ E.K E.K) (b : Fin r) (x : E.K) (hr : r ≤ h)
    (hA : ∀ c d, AlgOfSize h E.y (A c d)) (hx : ∀ c, AlgOfSize h E.y (v c x)) :
    AlgOfSize (G^[3] h) E.y (sumEqRange A⁻¹ v b x) := by
  classical
  rw [detIdentity_92]
  have hcard : Fintype.card (Fin r) ≤ h := by simpa using hr
  have hdetImpl : AlgOfSize (G h) E.y A.det := (hS.2.1 E h (Fin r)).2 A hcard hA
  have hupd : AlgOfSize (G h) E.y (A.updateCol b fun c => v c x).det := by
    refine (hS.2.1 E h (Fin r)).2 _ hcard fun c d => ?_
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact hx c
    · exact hA c d
  have hinv : AlgOfSize (G (G h)) E.y (A.det)⁻¹ := (hS.1 E (G h) _ _ hdetImpl hdetImpl).2.2.2.1
  have hAlgOfSizeIdentity_58 : AlgOfSize (G (G h)) E.y (A.updateCol b fun c => v c x).det :=
    algOfSize (hG.valuationStrictBound_2 (G h)).le hupd
  exact (hS.1 E (G (G h)) _ _ hinv hAlgOfSizeIdentity_58).2.1

theorem expansionValuationCondition : LiftProCondition := by
  intro expansion G G' hL hS hV hD X r g e v J hgeImpl hR hvImpl
  classical
  obtain ⟨⟨hκ, hli, heightLeFinrank⟩, hbrImpl⟩ := hvImpl
  have filterInProof_55 : ValuationCondition G := hL.1
  have hXs : X.CardNatAbsCondition g := hR.1
  have hElimEqZMod : SizedImpl g X.toFieldCharZeroCharZeroContractionData X.y X.c X.w := hXs
  let E : FieldCharZeroCharZeroQuotData := indepInProof_26 X hElimEqZMod.indep
  have hr : r ≤ g := by
    have h1 := (hD X g (Fin r) v hXs ⟨hκ, hli, heightLeFinrank⟩).1
    have h2 := hElimEqZMod.card_le
    rw [Fintype.card_fin] at h1
    omega
  have hSpanGtWithLp : DerivationCharZeroTheory.DetIdentityCondition X.κ X.D X.T := ⟨fun i x hx => X.vertical i x hx, X.dual⟩
  let M : Matrix (Fin X.s) (Fin r) X.K := Matrix.of fun j a => v a (X.T j)
  have hM : ∀ x, M *ᵥ x = 0 → x = 0 := by
    intro x hx
    let D : Derivation ℚ X.K X.K := ∑ a, x a • v a
    have hEval : ∀ y, D y = ∑ a, x a * v a y := fun y => by
      simp only [D, finset_sum_derivation_apply, Derivation.smul_apply, smul_eq_mul]
    have hkill : ∀ y ∈ X.κ, D y = 0 := fun y hy => by
      rw [hEval]
      exact Finset.sum_eq_zero fun a _ => by rw [hκ a y hy, mul_zero]
    have hD0 : D = 0 := by
      rw [expansion X.K X.κ X.s X.T X.D X.basis hSpanGtWithLp D hkill]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj := congrFun hx j
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hj
      rw [hEval, show ∑ a, x a * v a (X.T j) = ∑ a, v a (X.T j) * x a from
        Finset.sum_congr rfl fun a _ => mul_comm _ _, hj, zero_smul]
    funext a
    exact Fintype.linearIndependent_iff.1 hli x hD0 a
  obtain ⟨f, hf⟩ := submatrixNeZero M hM
  let A : Matrix (Fin r) (Fin r) X.K := Matrix.of fun a b => v a (X.T (f b))
  have hA : IsUnit A.det := by
    have phiInProof_4 : A = (M.submatrix f id)ᵀ := by
      ext a b
      rfl
    rw [phiInProof_4, det_transpose]
    exact isUnit_iff_ne_zero.2 hf
  have hAlgOfSizeIdentity_7 : ∀ c d, AlgOfSize g X.y (A c d) := fun c d => heightLeFinrank c (f d)
  let v' := sumEqRange A⁻¹ v
  have hHX_3 : ∀ a b, v' a (X.T (f b)) = if a = b then 1 else 0 := by
    intro a b
    rw [sumIdentity_429]
    have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul A hA) a) b
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    exact h1
  have hcoefImpl : ∀ (β : Fin r → X.K) b, (∑ c, β c • v' c) (X.T (f b)) = β b := by
    intro β b
    simp only [finset_sum_derivation_apply, Derivation.smul_apply, smul_eq_mul, hHX_3, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hspanImpl : Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) :=
    submoduleIdentity_140 A A⁻¹ (Matrix.mul_nonsing_inv A hA) v
  have hzeroImpl : ∀ D ∈ Submodule.span X.K (Set.range v'), (∀ b, D (X.T (f b)) = 0) → D = 0 := by
    intro D hD hT
    obtain ⟨β, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).1 hD
    have hβ : β = 0 := funext fun b => (hcoefImpl β b).symm.trans (hT b)
    simp [hβ]
  have hmem : ∀ a, v' a ∈ Submodule.span X.K (Set.range v) := fun a =>
    hspanImpl ▸ Submodule.subset_span ⟨a, rfl⟩
  have hback : sumEqRange A v' = v := by
    rw [mulIdentity_598, Matrix.mul_nonsing_inv A hA, vIdentity_29]
  refine ⟨v', ⟨fun a x hx => ?_, ?_, fun a i => ?_⟩, hspanImpl, fun a b => hzeroImpl _ ?_ fun d => ?_, ?_⟩
  · rw [sumIdentity_429]
    exact Finset.sum_eq_zero fun c _ => by rw [hκ c x hx, mul_zero]
  · rw [Fintype.linearIndependent_iff]
    intro β hβ b
    rw [← hcoefImpl β b, hβ, Derivation.zero_apply]
  · have h3 : AlgOfSize (G^[3] g) X.y (v' a (X.T i)) :=
      algOfSize_85 hS filterInProof_55 E A v a (X.T i) hr hAlgOfSizeIdentity_7 fun c => heightLeFinrank c i
    exact algOfSize (hL.le (i := 3) le_rfl (by norm_num)) h3
  · rw [hspanImpl]
    exact submoduleMembership_74 v hbrImpl (hmem a) (hmem b)
  · rw [Derivation.commutator_apply, hHX_3, hHX_3]
    split_ifs <;> simp
  · intro E₀ Φ Λ hΦ hEqInProof_42
    obtain ⟨e₀, he₀, hs⟩ := hEqInProof_42
    have hgen := hR.2.2.2
    have logSc : ∀ x, AlgOfSize (G^[6] e) X.y x → x ∈ X.z.A := fun x hx =>
      hgen x (algOfSize (hL.le (i := 6) le_rfl (by norm_num)) hx)
    have hAlgebraMapEqBy_11 : ∀ c d, A c d ∈ X.z.A := fun c d =>
      logSc _ (algOfSize (hgeImpl.trans (filterInProof_55.bLePow 6 e)) (hAlgOfSizeIdentity_7 c d))
    have hAlgOfSizeIdentity_16 : AlgOfSize (G g) X.y A.det :=
      (hS.2.1 E g (Fin r)).2 A (by simpa using hr) hAlgOfSizeIdentity_7
    have hRLeG : X.IntermediateFieldValMaskMaskData (G g) (G (G g)) J :=
      leTransCastNonneg X (filterInProof_55.valuationStrictBound_2 g).le (hL.le (x := G (G g)) (i := 2) (b := e)
        (filterInProof_55.powLeSize (i := 2) (j := 2) le_rfl hgeImpl) (by norm_num)) hR
    have hDetDistinct : X.z.val A.det ≠ 0 := ((hV X (G g) J).2 hRLeG A.det hAlgOfSizeIdentity_16).1 hA.ne_zero
    have hXe : X.CardNatAbsCondition e := hXSized X hgeImpl hXs
    have transcendentalAlgebraMap_9 : X.LinearIndependentCondition e v := ⟨hκ, hli, fun a i => algOfSize hgeImpl (heightLeFinrank a i)⟩
    have hq : ∀ x ∈ Φ, ∀ b, v' b x / x ∈ X.z.A := by
      intro x hx b
      have hxe : AlgOfSize e X.y x := hΦ.1.2 x hx
      have hvx : ∀ c, AlgOfSize (G e) X.y (v c x) := fun c => (hD X e (Fin r) v hXe transcendentalAlgebraMap_9).2.1 c x hxe
      have hle : e ≤ G e := (filterInProof_55.valuationStrictBound_2 e).le
      have h3 : AlgOfSize (G^[3] (G e)) X.y (v' b x) :=
        algOfSize_85 hS filterInProof_55 E A v b x (hr.trans (hgeImpl.trans hle))
          (fun c d => algOfSize (hgeImpl.trans hle) (hAlgOfSizeIdentity_7 c d)) hvx
      have h4 : e ≤ G^[3] (G e) := filterInProof_55.bLePow 4 e
      have levelInProof_20 := (hS.1 E (G^[3] (G e)) _ _ (algOfSize h4 hxe) (algOfSize h4 hxe)).2.2.2.1
      have h3Impl := algOfSize (filterInProof_55.valuationStrictBound_2 _).le h3
      have h6Impl := (hS.1 E (G (G^[3] (G e))) _ _ h3Impl levelInProof_20).2.1
      rw [div_eq_mul_inv]
      refine logSc _ (algOfSize ?_ h6Impl)
      simp only [← Function.iterate_succ_apply' G, ← Function.iterate_succ_apply G]
      exact le_rfl
    have mulLeAdd : ∀ x ∈ Φ, X.row v x = (A.map X.z.val) *ᵥ X.row v' x := by
      intro x hx
      funext c
      have hvc : v c x / x = ∑ b, A c b * (v' b x / x) := by
        rw [← hback, sumIdentity_429, Finset.sum_div]
        exact Finset.sum_congr rfl fun b _ => mul_div_assoc _ _ _
      simp only [EtaleCoordinates.row, Matrix.mulVec, dotProduct, Matrix.map_apply]
      rw [hvc, Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.algebraMapEqSum X.z _ _ fun b _ => X.z.A.mul_mem (hAlgebraMapEqBy_11 c b) (hq x hx b)]
      exact Finset.sum_congr rfl fun b _ =>
        Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.algebraMapInProof_2 X.z (hAlgebraMapEqBy_11 c b) (hq x hx b)
    refine ⟨e₀ * A.map X.z.val, ?_, fun w x hx hw a => ?_⟩
    · rw [det_mul, ← Arithmetic.Variants.LogDerivativeLemmas.WronskianSimpleTheory.detEqMatrix X.z A hAlgebraMapEqBy_11]
      exact mul_ne_zero he₀ hDetDistinct
    · rw [← Matrix.mulVec_mulVec, ← mulLeAdd x hx]
      exact hs w x hx hw a

end Arithmetic.V.EffectiveLogDerivatives.IteratedDerivatives
