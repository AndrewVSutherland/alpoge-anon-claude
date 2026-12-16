import P.EffectiveLogDerivatives.TangentVectorBounds.InfinitePlaceEqFinrank
import P.EffectiveLogDerivatives.TangentVectorBounds.ExpBound

noncomputable section

namespace Arithmetic.TangentVectorBounds.EtaleCoordinatesRowCondition

open AbcStatement Matrix Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.EffectiveLogDerivatives Arithmetic.Variants.LogDerivativeLemmas
open Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants (surjectiveIffValuation)
open Fintype (card)

theorem rangeEqIdeal {G G' : ℕ → ℕ} (hS : MatrixCastAddCondition) (hP : UltrafilterLogDerivatives.PlaceDeterminants.NumberFieldPlaceCondition) (hL : Lift G G') (hLogLeZ : SizeCalculus.ModelCondition G)
    (hV : DerivationValuationCondition G) (hC : SizedCharZeroCondition G) (X : EtaleCoordinates) (A : EtaleCoordinatesBasisDerivationData X) (Φ : Finset X.K) (g : ℕ) (J : ℝ)
    (hR : X.IntermediateFieldValMaskMaskData g (G' g) J) (hΦ : X.CharZeroCondition_2 g Φ) (k : Fin X.m) :
    ∃ t : ℚ, t ≠ 0 ∧ ∀ w, ∃ c : Fin X.s → ℚ, ∀ f ∈ Φ,
      elimPadicNorm w (t * X.row A.aevalEqPolynomial f (Fin.castAdd X.s k) + ∑ a, c a * X.row X.D f a) ≤ bound (J / (g + 1)) w := by
  classical
  have hG : ValuationCondition G := hL.1
  have heightLeFinrank : SizedImpl g X.toFieldCharZeroCharZeroContractionData X.y X.c X.w := hR.1
  have hy : AlgebraicIndependent ℚ X.y := heightLeFinrank.indep
  have hclImpl := heightLeFinrank.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at hclImpl
  have hms : X.m + X.s ≤ g := by omega
  have hγ : card X.γ ≤ g := by omega
  have phiInProof_4 := hLogLeZ.1
  have toSInProof := hLogLeZ.2.1
  have ofSymmApply := hLogLeZ.2.2.2.2.2.2.2.1
  have hDv : X.D = fun a => A.aevalEqPolynomial (Fin.natAdd X.m a) := funext fun a => (A.vertical a).symm
  have hΦs : ∀ f ∈ Φ, AlgOfSize (g + 2) X.y f := fun f hf => WronskianSimpleTheory.algOfSize (hΦ.1.2 f hf) (by omega)
  have hcs : ∀ i, AlgOfSize (g + 2) X.y (X.c (X.j i)) := fun i =>
    WronskianSimpleTheory.algOfSize (mvPolynomialMatrix.EtaleCoordinatesCharZeroCondition_2.algOfSize_3 X.y (Sum.inl i)) (by omega)
  have hfr : ∀ f ∈ Φ, ∀ I : Fin X.s → Φ, ∀ i, AlgOfSize (g + 2) X.y (fieldIdentity X k f (Subtype.val ∘ I) i) := by
    intro f hf I i
    refine Fin.addCases (motive := fun i => AlgOfSize (g + 2) X.y (fieldIdentity X k f (Subtype.val ∘ I) i))
      (fun i => ?_) (fun b => ?_) i
    · by_cases h : i = k
      · rw [h, fieldIdentityEqF]
        exact hΦs f hf
      · rw [fieldIdentityIdentity_3 h]
        exact hcs i
    · rw [fieldIdentityIdentity_2]
      exact hΦs _ (I b).2
  obtain ⟨g₁, hg₁⟩ : ∃ n, n = G (G (G (g + 2))) + (X.m + X.s) + card ((Fin X.s → Φ) × Φ) := ⟨_, rfl⟩
  have hCardIdentity_6 : card ((Fin X.s → Φ) × Φ) = Φ.card ^ X.s * Φ.card := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have h6Impl : g₁ ≤ G^[6] g := by
    rw [hg₁, hCardIdentity_6]
    exact powBoundInProof_344 hG hΦ.1.1 (by omega) hms
  have h3g : g + 2 ≤ G (G (G (g + 2))) := hG.bLePow 3 (g + 2)
  have h7 : G g₁ ≤ G^[7] g := hG.powBoundInProof_4 h6Impl
  have h8Impl : G (G g₁) ≤ G^[8] g := hG.powBoundInProof_4 h7
  have hHmonoIdentity : g₁ < G g₁ := hG.valuationStrictBound_2 g₁
  have liftInProof_38 : G g₁ < G (G g₁) := hG.valuationStrictBound_2 (G g₁)
  have nonnegativeInProof_9 : X.IntermediateFieldValMaskMaskData (G g₁) (G (G g₁)) J :=
    WronskianSimpleTheory.EtaleCoordinates.sizeDim X hR (by omega) (hL.le h8Impl (by norm_num))
  have hHinfty := (hV X (G g₁) J).2 nonnegativeInProof_9
  have hmem : ∀ x, AlgOfSize (G g₁) X.y x → x ∈ X.z.A := fun x hx =>
    nonnegativeInProof_9.2.2.2 x (WronskianSimpleTheory.algOfSize hx liftInProof_38.le)
  have hupImpl : ∀ x, AlgOfSize (G (G (G (g + 2)))) X.y x → AlgOfSize (G g₁) X.y x := fun x hx =>
    WronskianSimpleTheory.algOfSize hx (by omega)
  have hEquivEqBy : G (G (g + 2)) ≤ G (G (G (g + 2))) := (hG.valuationStrictBound_2 _).le
  have hNormLeX : ∀ r {x : X.K}, AlgOfSize (g + 2) X.y x → A.aevalEqPolynomial r x / x ∈ X.z.A := fun r x hx =>
    hmem _ (hupImpl _ (WronskianSimpleTheory.algOfSize (algOfSize_48 A phiInProof_4 ofSymmApply hy hms r hx) hEquivEqBy))
  have hAlgOfSize_8 : ∀ a {x : X.K}, AlgOfSize (g + 2) X.y x → X.D a x / x ∈ X.z.A := fun a x hx => by
    rw [← A.vertical a]
    exact hNormLeX _ hx
  let B := {p : (Fin X.s → Φ) × Φ // matrixDet_2 (⇑A.aevalEqPolynomial) (fieldIdentity X k p.2 (Subtype.val ∘ p.1)) ≠ 0}
  let u : B → Fin (X.m + X.s) → X.K := fun p => fieldIdentity X k p.1.2 (Subtype.val ∘ p.1.1)
  have hB : card B ≤ card ((Fin X.s → Φ) × Φ) := Fintype.card_subtype_le _
  have hlj : ∀ p : B, AlgOfSize g₁ X.y (matrixDet_2 (⇑A.aevalEqPolynomial) (u p)) := fun p =>
    WronskianSimpleTheory.algOfSize (algOfSizeGt_3 A hG phiInProof_4 ofSymmApply toSInProof hy hms (fun r => r) (u p)
      (by simp only [Fintype.card_fin]; exact hms) (hfr _ p.1.2.2 p.1.1)) (by omega)
  obtain ⟨ψ, S, 𝒢, valuationCondition_94, hAbsoluteValue_5, hHinfty_2, hz⟩ := hC g₁ X.toFieldCharZeroCharZeroContractionData (Fin X.m ⊕ Fin X.s) X.γ X.ι X.y X.c X.w
    (WronskianSimpleTheory.EtaleCoordinates.sizeBound_2 X hR.1 (by omega)) X.K A.intermediateFieldInProof_72 (RingHom.id X.K) (X.m + X.s) A.aevalEqPolynomial X.T rfl B u
    (by omega) (fun p i => WronskianSimpleTheory.algOfSize (hfr _ p.1.2.2 p.1.1 i) (by omega)) fun p => ⟨p.2, hlj p⟩
  obtain ⟨hψ, hbdImpl⟩ := hz ℚ X.z fun f hf => hmem f (valuationCondition_94.2 f hf)
  have hvalImpl : ∀ x, AlgOfSize (G g₁) X.y x → x ≠ 0 → X.z.val x ≠ 0 := fun x hx h0 => (hHinfty x hx).1 h0
  have hc2Impl : ∀ i, AlgOfSize (G g₁) X.y (X.c (X.j i)) := fun i => hupImpl _ (WronskianSimpleTheory.algOfSize (hcs i) h3g)
  have hcvImpl : ∀ i, X.z.val (X.c (X.j i)) ≠ 0 := fun i => hvalImpl _ (hc2Impl i) (hy.ne_zero (Sum.inl i))
  have hci : ∀ i, X.z.val (X.c (X.j i))⁻¹ ≠ 0 := fun i => by
    rw [(WronskianSimpleTheory.eqOrNeInvZeroEq X.z X.isLocal (hmem _ (hc2Impl i)) (hcvImpl i)).2]
    exact inv_ne_zero (hcvImpl i)
  obtain ⟨RangeIsAlgClosedCondition, hNatDegreeLeN⟩ : ∃ x : ℚ, x = ∏ i ∈ Finset.univ.erase k, X.z.val (X.c (X.j i))⁻¹ := ⟨_, rfl⟩
  obtain ⟨MvPolynomialIsHomogeneousCondition_2, hDn⟩ : ∃ x : ℚ, x = ∏ a ∈ S, ((X.z.val a).den : ℚ) := ⟨_, rfl⟩
  have hMapZeroDistinct_5 : RangeIsAlgClosedCondition ≠ 0 := by
    rw [hNatDegreeLeN]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hci i
  have hPosOfNeZeroIdentity_7 : MvPolynomialIsHomogeneousCondition_2 ≠ 0 := by
    rw [hDn]
    exact Finset.prod_ne_zero_iff.2 fun a _ => by exact_mod_cast (X.z.val a).den_nz
  obtain ⟨t, htdef⟩ : ∃ x : ℚ, x = X.z.val ψ * RangeIsAlgClosedCondition * MvPolynomialIsHomogeneousCondition_2 := ⟨_, rfl⟩
  have hOneBound_40 : 1 ≤ G' g := hL.le (i := 1) (show 1 ≤ G^[1] g from Nat.one_le_of_lt (hG.valuationStrictBound_2 g)) (by norm_num)
  have hP0 : (0 : ℝ) < G' g := by exact_mod_cast hOneBound_40
  have hPJ : (G' g : ℝ) ≤ J := hR.2.2.1.1
  have hDivNonnegIdentity_12 : 0 ≤ J / G' g := div_nonneg (hP0.le.trans hPJ) hP0.le
  have hcJ : ∀ c : X.γ, ht (X.z.val (X.c c)) ≤ J / G' g := fun c => by
    rw [le_div_iff₀ hP0, mul_comm]
    exact hR.2.2.1.2 c
  have hIteratedPreimageMembership : ∑ c, ht (X.z.val (X.c c)) ≤ g * (J / G' g) := by
    calc ∑ c, ht (X.z.val (X.c c)) ≤ ∑ _c : X.γ, J / G' g := Finset.sum_le_sum fun c _ => hcJ c
      _ = card X.γ * (J / G' g) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      _ ≤ g * (J / G' g) := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) hDivNonnegIdentity_12
  have hRootsIdentity : S.card ≤ G g₁ := (Finset.card_le_card hHinfty_2).trans valuationCondition_94.1
  have hσ : ∑ a ∈ S, ht (X.z.val a) ≤ G g₁ * (G (G g₁) * (1 + g * (J / G' g))) := by
    have hS1 : ∀ a ∈ S, ht (X.z.val a) ≤ G (G g₁) * (1 + g * (J / G' g)) := fun a haS =>
      ((hHinfty a (valuationCondition_94.2 a (hHinfty_2 haS))).2.2 (hAbsoluteValue_5 a haS)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
    calc ∑ a ∈ S, ht (X.z.val a) ≤ ∑ _a ∈ S, G (G g₁) * (1 + g * (J / G' g)) := Finset.sum_le_sum hS1
      _ = S.card * (G (G g₁) * (1 + g * (J / G' g))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ G g₁ * (G (G g₁) * (1 + g * (J / G' g))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hRootsIdentity)
          (mul_nonneg (Nat.cast_nonneg _) (add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) hDivNonnegIdentity_12)))
  have hSubDepLtOne : g + 1 ≤ G^[8] g := (by omega : g + 1 ≤ g + 8).trans (hG.addLeMax 8 g)
  have hNatDegreeEqLeAntisymm : (g + 1) * (G g₁ + G g₁ * G (G g₁) * (g + 1)) ≤ G' g := by
    have e7Impl := hG.up h7 (show 7 ≤ 8 by norm_num)
    have intermediateFieldIndepConditionMap := hG.mulLeMax e7Impl h8Impl
    have subNeZero := hG.mulLeMax intermediateFieldIndepConditionMap (hG.up hSubDepLtOne (show 8 ≤ 8 + 1 by norm_num))
    have e11 := hG.add_memInProof (hG.up e7Impl (show 8 ≤ 8 + 1 + 1 by norm_num)) subNeZero
    have e12Impl := hG.mulLeMax (hG.up hSubDepLtOne (show 8 ≤ 8 + 1 + 1 + 1 by norm_num)) e11
    exact hL.le e12Impl (by norm_num)
  have hQ : ((g : ℝ) + 1) * (G g₁ + G g₁ * G (G g₁) * (g + 1)) ≤ G' g := by exact_mod_cast hNatDegreeEqLeAntisymm
  have hinfty : (G g₁ : ℝ) * Real.exp (∑ a ∈ S, ht (X.z.val a)) ≤ Real.exp (J / (g + 1)) :=
    expBound_22 (G g₁) (G (G g₁)) g (G' g) J _ (by omega) hP0 hPJ hσ hQ
  refine ⟨t, by rw [htdef]; exact mul_ne_zero (mul_ne_zero hψ hMapZeroDistinct_5) hPosOfNeZeroIdentity_7, fun w => ?_⟩
  haveI : Nonempty (Fin X.s → Φ) := ⟨fun b => ⟨X.T b, (hΦ.2.2 b).1⟩⟩
  obtain ⟨submoduleInProof_146, hIm⟩ := Finite.exists_max fun I : Fin X.s → Φ => elimPadicNorm w (X.z.val (matrixDet_2 X.D (Subtype.val ∘ I)))
  obtain ⟨I, hI⟩ : ∃ I : Fin X.s → X.K, I = Subtype.val ∘ submoduleInProof_146 := ⟨_, rfl⟩
  have hIs : ∀ b, AlgOfSize (g + 2) X.y (I b) := fun b => by
    rw [hI]
    exact hΦs _ (submoduleInProof_146 b).2
  have hJvImpl : X.z.val (matrixDet_2 X.D I) = (matrixInProof_647 X I).det := matrixDetEqMatrix_3 fun a b => hAlgOfSize_8 a (hIs b)
  have hT0Impl : X.z.val (matrixDet_2 X.D X.T) ≠ 0 := by
    refine hvalImpl _ ?_ (matrixDetNeZero_5 fun b => hΦ.2.1 _ (hΦ.2.2 b).1)
    rw [hDv]
    exact hupImpl _ (algOfSizeGt_3 A hG phiInProof_4 ofSymmApply toSInProof hy hms (Fin.natAdd X.m) X.T
      (by simp only [Fintype.card_fin]; omega) fun b => hΦs _ (hΦ.2.2 b).1)
  have hJ0Impl : X.z.val (matrixDet_2 X.D I) ≠ 0 := by
    intro h0
    have h1 : elimPadicNorm w (X.z.val (matrixDet_2 X.D X.T)) ≤ elimPadicNorm w (X.z.val (matrixDet_2 X.D I)) := by
      rw [hI]
      exact hIm fun b => ⟨X.T b, (hΦ.2.2 b).1⟩
    have h2 : 0 < elimPadicNorm w (X.z.val (matrixDet_2 X.D X.T)) := by
      rw [← hP.1]
      exact (surjectiveIffValuation w).pos hT0Impl
    have h3 : elimPadicNorm w (0 : ℚ) = 0 := by
      rw [← hP.1]
      exact map_zero _
    rw [h0, h3] at h1
    linarith
  have hdetImpl : IsUnit (matrixInProof_647 X I).det := isUnit_iff_ne_zero.2 (by rw [← hJvImpl]; exact hJ0Impl)
  obtain ⟨rk, hrk⟩ : ∃ v : Fin X.s → ℚ, v = fun b => X.row A.aevalEqPolynomial (I b) (Fin.castAdd X.s k) := ⟨_, rfl⟩
  obtain ⟨c₀, expLtExp⟩ : ∃ v : Fin X.s → ℚ, v = -(rk ᵥ* (matrixInProof_647 X I)⁻¹) := ⟨_, rfl⟩
  have hvImpl : c₀ ᵥ* matrixInProof_647 X I = -rk := by
    rw [expLtExp, Matrix.neg_vecMul, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hdetImpl, Matrix.vecMul_one]
  have hc₀ : ∀ b, X.row A.aevalEqPolynomial (I b) (Fin.castAdd X.s k) + ∑ a, c₀ a * X.row X.D (I b) a = 0 := by
    intro b
    have h := congrFun hvImpl b
    simp only [Matrix.vecMul, dotProduct, Pi.neg_apply, matrixInProof_647, Matrix.of_apply, hrk] at h
    linarith
  refine ⟨fun a => t * c₀ a, fun f hf => ?_⟩
  obtain ⟨singleInProof_7, hSingleIdentity_13⟩ : ∃ x : ℚ, x = X.row A.aevalEqPolynomial f (Fin.castAdd X.s k) + ∑ a, c₀ a * X.row X.D f a :=
    ⟨_, rfl⟩
  have hexpImpl : t * X.row A.aevalEqPolynomial f (Fin.castAdd X.s k) + ∑ a, t * c₀ a * X.row X.D f a = t * singleInProof_7 := by
    rw [hSingleIdentity_13, mul_add, Finset.mul_sum]
    simp only [mul_assoc]
  beta_reduce
  rw [hexpImpl, ← hP.1]
  have hInfinitePlaceInjective : ∀ i, AlgOfSize (g + 2) X.y (fieldIdentity X k f I i) := by
    rw [hI]
    exact hfr f hf submoduleInProof_146
  have basisInProof_18 : X.z.val (matrixDet_2 (⇑A.aevalEqPolynomial) (fieldIdentity X k f I)) = RangeIsAlgClosedCondition * X.z.val (matrixDet_2 X.D I) * singleInProof_7 := by
    rw [matrixDetEqMatrix_2 A fun r i => hNormLeX r (hInfinitePlaceInjective i), matrixEqUniv_4 A hS k f I c₀ hc₀, hJvImpl, ← hSingleIdentity_13, ← hNatDegreeLeN]
  have hpos : 0 < surjectiveIffValuation w (X.z.val (matrixDet_2 X.D I)) := (surjectiveIffValuation w).pos hJ0Impl
  by_cases hB0 : matrixDet_2 (⇑A.aevalEqPolynomial) (fieldIdentity X k f I) = 0
  · have h0 : singleInProof_7 = 0 := by
      rw [hB0, WronskianSimpleTheory.valueEqZero_2] at basisInProof_18
      rcases mul_eq_zero.1 basisInProof_18.symm with h | h
      · exact absurd h (mul_ne_zero hMapZeroDistinct_5 hJ0Impl)
      · exact h
    rw [h0, mul_zero, map_zero]
    exact finrankNonneg _ w
  have hBI : matrixDet_2 (⇑A.aevalEqPolynomial) (fieldIdentity X k f (Subtype.val ∘ submoduleInProof_146)) ≠ 0 := by
    rw [← hI]
    exact hB0
  let p : B := ⟨(submoduleInProof_146, ⟨f, hf⟩), hBI⟩
  obtain ⟨toSubmoduleInProof_3, hmw⟩ : ∃ x : ℝ, x = ∏ a ∈ S, max 1 (elimPadicNorm w (X.z.val a)) := ⟨_, rfl⟩
  have honeImpl : ∀ T : Finset X.K, 1 ≤ ∏ a ∈ T, max 1 (elimPadicNorm w (X.z.val a)) := fun T =>
    Finset.prod_induction _ (fun x => 1 ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
      fun x _ => le_max_left _ _
  have hm1 : 1 ≤ toSubmoduleInProof_3 := by
    rw [hmw]
    exact honeImpl S
  have ha : ∀ a ∈ S, surjectiveIffValuation w (X.z.val a) ≤ toSubmoduleInProof_3 := by
    intro a haS
    rw [hP.1, hmw, ← Finset.mul_prod_erase S (fun x => max 1 (elimPadicNorm w (X.z.val x))) haS]
    exact (le_max_right _ _).trans (le_mul_of_one_le_right (zero_le_one.trans (le_max_left _ _)) (honeImpl _))
  obtain ⟨e, he0, hinf, hnon⟩ := hbdImpl (surjectiveIffValuation w) toSubmoduleInProof_3 hm1 ha p
  have hMatrixDetDistinct : X.z.val (matrixDet_2 X.D (fieldIdentity X k f (Subtype.val ∘ submoduleInProof_146) ∘ e)) ≠ 0 := he0
  have hLogEqBy_8 : surjectiveIffValuation w (X.z.val ψ * X.z.val (matrixDet_2 (⇑A.aevalEqPolynomial) (fieldIdentity X k f (Subtype.val ∘ submoduleInProof_146)))) ≤
      G g₁ * toSubmoduleInProof_3 * surjectiveIffValuation w (X.z.val (matrixDet_2 X.D (fieldIdentity X k f (Subtype.val ∘ submoduleInProof_146) ∘ e))) := hinf
  have hAdmissibleAbsValuesEqBy : IsNonarchimedean (surjectiveIffValuation w) →
      surjectiveIffValuation w (X.z.val ψ * X.z.val (matrixDet_2 (⇑A.aevalEqPolynomial) (fieldIdentity X k f (Subtype.val ∘ submoduleInProof_146)))) ≤
        toSubmoduleInProof_3 * surjectiveIffValuation w (X.z.val (matrixDet_2 X.D (fieldIdentity X k f (Subtype.val ∘ submoduleInProof_146) ∘ e))) := hnon
  rw [← hI] at hMatrixDetDistinct hLogEqBy_8 hAdmissibleAbsValuesEqBy
  have hcol : ∀ b, ∃ q : Φ, fieldIdentity X k f I (e b) = q := by
    intro b
    refine Fin.addCases (motive := fun i => e b = i → ∃ q : Φ, fieldIdentity X k f I i = q)
      (fun i hi => ?_) (fun b' _ => ⟨submoduleInProof_146 b', by rw [fieldIdentityIdentity_2, hI]; rfl⟩) (e b) rfl
    by_cases hik : i = k
    · rw [hik]
      exact ⟨⟨f, hf⟩, fieldIdentityEqF k f I⟩
    · refine (hMatrixDetDistinct ?_).elim
      rw [matrixDetEqZero A (fieldIdentity X k f I ∘ e) b i (by rw [Function.comp_apply, hi, fieldIdentityIdentity_3 hik]),
        WronskianSimpleTheory.valueEqZero_2]
  choose I' hI' using hcol
  have hcomp : fieldIdentity X k f I ∘ e = Subtype.val ∘ I' := funext fun b => hI' b
  have hJ' : surjectiveIffValuation w (X.z.val (matrixDet_2 X.D (fieldIdentity X k f I ∘ e))) ≤ surjectiveIffValuation w (X.z.val (matrixDet_2 X.D I)) := by
    rw [hcomp, hP.1, hP.1, hI]
    exact hIm I'
  have hidImpl : t * singleInProof_7 * X.z.val (matrixDet_2 X.D I) =
      MvPolynomialIsHomogeneousCondition_2 * (X.z.val ψ * X.z.val (matrixDet_2 (⇑A.aevalEqPolynomial) (fieldIdentity X k f I))) := by
    rw [basisInProof_18, htdef]
    ring
  have hA : surjectiveIffValuation w (t * singleInProof_7) * surjectiveIffValuation w (X.z.val (matrixDet_2 X.D I)) =
      surjectiveIffValuation w MvPolynomialIsHomogeneousCondition_2 * surjectiveIffValuation w (X.z.val ψ * X.z.val (matrixDet_2 (⇑A.aevalEqPolynomial) (fieldIdentity X k f I))) := by
    rw [← map_mul, ← map_mul, hidImpl]
  have hprodImpl : surjectiveIffValuation w MvPolynomialIsHomogeneousCondition_2 * toSubmoduleInProof_3 ≤ ∏ a ∈ S, bound (ht (X.z.val a)) w := by
    rw [hDn, hmw, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun a _ => mul_nonneg ((surjectiveIffValuation w).nonneg _) (zero_le_one.trans (le_max_left _ _)))
      fun a _ => ?_
    rw [hP.1]
    exact denLeBound w (X.z.val a)
  have hm0 : 0 ≤ toSubmoduleInProof_3 := zero_le_one.trans hm1
  rcases w with _ | q
  · have h1 : surjectiveIffValuation none (t * singleInProof_7) * surjectiveIffValuation none (X.z.val (matrixDet_2 X.D I)) ≤
        G g₁ * (surjectiveIffValuation none MvPolynomialIsHomogeneousCondition_2 * toSubmoduleInProof_3) * surjectiveIffValuation none (X.z.val (matrixDet_2 X.D I)) := by
      rw [hA]
      calc surjectiveIffValuation none MvPolynomialIsHomogeneousCondition_2 * surjectiveIffValuation none (X.z.val ψ * X.z.val (matrixDet_2 (⇑A.aevalEqPolynomial) (fieldIdentity X k f I)))
          ≤ surjectiveIffValuation none MvPolynomialIsHomogeneousCondition_2 * (G g₁ * toSubmoduleInProof_3 * surjectiveIffValuation none (X.z.val (matrixDet_2 X.D I))) :=
            mul_le_mul_of_nonneg_left (hLogEqBy_8.trans (mul_le_mul_of_nonneg_left hJ'
              (mul_nonneg (Nat.cast_nonneg _) hm0))) ((surjectiveIffValuation none).nonneg _)
        _ = G g₁ * (surjectiveIffValuation none MvPolynomialIsHomogeneousCondition_2 * toSubmoduleInProof_3) * surjectiveIffValuation none (X.z.val (matrixDet_2 X.D I)) := by ring
    calc surjectiveIffValuation none (t * singleInProof_7) ≤ G g₁ * (surjectiveIffValuation none MvPolynomialIsHomogeneousCondition_2 * toSubmoduleInProof_3) := le_of_mul_le_mul_right h1 hpos
      _ ≤ G g₁ * ∏ a ∈ S, bound (ht (X.z.val a)) none := mul_le_mul_of_nonneg_left hprodImpl (Nat.cast_nonneg _)
      _ = G g₁ * Real.exp (∑ a ∈ S, ht (X.z.val a)) := by rw [infinitePlaceEqFinrank_3]; rfl
      _ ≤ bound (J / (g + 1)) none := hinfty
  · have h1 : surjectiveIffValuation (some q) (t * singleInProof_7) * surjectiveIffValuation (some q) (X.z.val (matrixDet_2 X.D I)) ≤
        surjectiveIffValuation (some q) MvPolynomialIsHomogeneousCondition_2 * toSubmoduleInProof_3 * surjectiveIffValuation (some q) (X.z.val (matrixDet_2 X.D I)) := by
      rw [hA]
      calc surjectiveIffValuation (some q) MvPolynomialIsHomogeneousCondition_2 * surjectiveIffValuation (some q) (X.z.val ψ * X.z.val (matrixDet_2 (⇑A.aevalEqPolynomial) (fieldIdentity X k f I)))
          ≤ surjectiveIffValuation (some q) MvPolynomialIsHomogeneousCondition_2 * (toSubmoduleInProof_3 * surjectiveIffValuation (some q) (X.z.val (matrixDet_2 X.D I))) :=
            mul_le_mul_of_nonneg_left ((hAdmissibleAbsValuesEqBy (hP.2.1 q)).trans (mul_le_mul_of_nonneg_left hJ' hm0))
              ((surjectiveIffValuation (some q)).nonneg _)
        _ = surjectiveIffValuation (some q) MvPolynomialIsHomogeneousCondition_2 * toSubmoduleInProof_3 * surjectiveIffValuation (some q) (X.z.val (matrixDet_2 X.D I)) := by ring
    calc surjectiveIffValuation (some q) (t * singleInProof_7) ≤ surjectiveIffValuation (some q) MvPolynomialIsHomogeneousCondition_2 * toSubmoduleInProof_3 := le_of_mul_le_mul_right h1 hpos
      _ ≤ ∏ a ∈ S, bound (ht (X.z.val a)) (some q) := hprodImpl
      _ = bound (J / (g + 1)) (some q) := by rw [infinitePlaceEqFinrank_3]; rfl

end Arithmetic.TangentVectorBounds.EtaleCoordinatesRowCondition
