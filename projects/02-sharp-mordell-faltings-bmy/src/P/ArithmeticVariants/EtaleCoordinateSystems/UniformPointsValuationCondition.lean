module
public import P.ArithmeticVariants.EtaleCoordinateSystems.LiftConditionCondition
public import P.EffectiveVojtaInequality.UltrafilterFrames.HmainToAlgHom
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.StrictDerivationTheory
open NumberField MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field Arithmetic.V.SpaceAnalyticAtCondition Arithmetic.V.UltrafilterLogDerivatives Arithmetic.V.EffectiveLogDerivatives
  Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl Arithmetic.V.UltrafilterLogDerivatives.mvPolynomialMatrix.DualConditionLiftConditionCondition_5
open Fintype (card)

namespace LiftConditionCondition_26

theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, MvPolynomialBoundedDegreeCondition.boundedDegree h hb, he⟩

theorem arithmeticLangCondition {e e' : ℕ} {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : PointImpl K F} (h : e ≤ e')
    (hz : AlgOfSizeCondition e' y z) : AlgOfSizeCondition e y z :=
  fun f hf => hz f (algOfSize h hf)

theorem algOfSize_2 {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize 1 y 0 :=
  ⟨X none, X_ne_zero _, MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial _, by simp⟩

theorem algOfSize_5 {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize 2 y 1 := by
  refine ⟨X none + C (-1), fun h => ?_,
    MvPolynomialBoundedDegreeCondition.boundedDegree_6 (MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial _) (MvPolynomialBoundedDegreeCondition.boundedDegreeMvPolynomial_4 (by norm_num)), by simp⟩
  have := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h
  simp at this

theorem algOfSizeIff_2 {τ K L : Type} [CommRing K] [CommRing L] (ι : K →+* L) (hι : Function.Injective ι)
    {y : τ → K} {x : K} {g : ℕ} : AlgOfSize g (ι ∘ y) (ι x) ↔ AlgOfSize g y x := by
  have key : ∀ H : MvPolynomial (Option τ) ℤ,
      aeval (fun o : Option τ => o.elim (ι x) (ι ∘ y)) H = ι (aeval (fun o : Option τ => o.elim x y) H) := by
    intro H
    have hfunImpl : (fun o : Option τ => o.elim (ι x) (ι ∘ y)) = ι ∘ fun o : Option τ => o.elim x y := by
      funext o
      cases o <;> rfl
    rw [hfunImpl, aeval_def, aeval_def, eval₂_comp_left,
      show ι.comp (algebraMap ℤ K) = algebraMap ℤ L from RingHom.ext_int _ _]
  constructor
  · rintro ⟨H, hH, hb, he⟩
    exact ⟨H, hH, hb, hι (by rw [← key, map_zero]; exact he)⟩
  · rintro ⟨H, hH, hb, he⟩
    exact ⟨H, hH, hb, by rw [key, he, map_zero]⟩

theorem isAlgebraicIntermediateField {K ι : Type} [Field K] [CharZero K] {g : ℕ} {y : ι → K}
    (hy : AlgebraicIndependent ℚ y) {a : K} (ha : AlgOfSize g y a) : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) a := by
  obtain ⟨H, hH0, -, hH⟩ := ha
  by_contra hna
  have hind : AlgebraicIndependent ℚ fun o : Option ι => o.elim a y :=
    AlgebraicIndependent.option_iff.2 ⟨hy, hna⟩
  have hmapImpl : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    (algebraicIndependent_iff.1 hind) _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact hH)
  exact hH0 (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using hmapImpl))

theorem algebraMapEqX_8 {K L ι : Type} [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L] (w : ι → K)
    {x : L} (hx : x ∈ gen (algebraMap K L ∘ w)) : ∃ f ∈ gen w, algebraMap K L f = x := by
  have hmapImpl : gen (algebraMap K L ∘ w) = (gen w).map (IsScalarTower.toAlgHom ℚ K L) := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  rw [hmapImpl] at hx
  obtain ⟨f, hf, rfl⟩ := (IntermediateField.mem_map _).mp hx
  exact ⟨f, hf, rfl⟩

theorem algebraMapInProof_2 {K F : Type} [Field K] [Field F] (z : PointImpl K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  calc z.val (a * b) = z.φ (⟨a, ha⟩ * ⟨b, hb⟩) := evalIdentity_13 z (⟨a, ha⟩ * ⟨b, hb⟩)
    _ = z.φ ⟨a, ha⟩ * z.φ ⟨b, hb⟩ := map_mul _ _ _
    _ = z.val a * z.val b := by rw [← evalIdentity_13, ← evalIdentity_13]

theorem matrixDetDistinct_6 {K₁ F : Type} [Field K₁] [CharZero K₁] [Field F] {s : ℕ} (D : Fin s → Derivation ℚ K₁ K₁)
    (t : Fin s → K₁) (hSpanGtWithLp : ∀ a i, D a (t i) = if a = i then 1 else 0) (ht : ∀ i, t i ≠ 0) (z : PointImpl K₁ F)
    (hA : ∀ i, t i ∈ z.A ∧ (t i)⁻¹ ∈ z.A) : matrixDet_2 D t ≠ 0 ∧ z.val (matrixDet_2 D t) ≠ 0 := by
  have hJImpl : matrixDet_2 D t = ∏ i, (t i)⁻¹ := by
    unfold matrixDet_2
    have hM : (Matrix.of fun a i => D a (t i) / t i) = Matrix.diagonal fun i => (t i)⁻¹ := by
      ext a i
      by_cases h : a = i
      · subst h
        simp [hSpanGtWithLp]
      · simp [hSpanGtWithLp, h]
    rw [hM, Matrix.det_diagonal]
  have hP : ∏ i, (t i)⁻¹ ∈ z.A := prod_mem fun i _ => (hA i).2
  have hQ : ∏ i, t i ∈ z.A := prod_mem fun i _ => (hA i).1
  have h1 : (∏ i, (t i)⁻¹) * ∏ i, t i = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => inv_mul_cancel₀ (ht i)
  refine ⟨by rw [hJImpl]; exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (ht i), fun h0 => ?_⟩
  have hvImpl := algebraMapInProof_2 z hP hQ
  rw [h1, ← hJImpl, h0, zero_mul, evalIdentity_13 z 1 |>.trans (map_one _) |> fun h => (show z.val 1 = 1 from h)] at hvImpl
  exact one_ne_zero hvImpl

end LiftConditionCondition_26

open LiftConditionCondition_26

theorem uniformPointsValuationCondition : LiftConditionCondition_26 := by
  classical
  intro hAlgebraMapMemO injectiveAlgebraMap_27 hJSubsetIci hBA hPR _ extInProof_5 uniformPoints_4 G G' liftInProof_39 hL hC hAB hNormLeT_2
  have hG : ValuationCondition G := liftInProof_39.1
  have hJImpl : DerivationCardCondition G^[4] := hJSubsetIci G hG hL
  have finrankInProof_28 : DerivationFamCondition_2 G^[12] G := hBA uniformPoints_4 G hG hL hC hJImpl
  have hPl : DerivationFamCondition_4 G^[12] G := hPR G hG hL hC hNormLeT_2 (injectiveAlgebraMap_27 extInProof_5 G (hAlgebraMapMemO G hAB)) hJImpl
  have hL' := hL
  unfold SizeCalculus.ModelCondition at hL'
  obtain ⟨phiInProof_4, -, -, -, -, -, -, hDv, -⟩ := hL'
  intro X g K₁ _ _ _ 𝒯 hX hO
  have hinj : Function.Injective (algebraMap X.K K₁) := (algebraMap X.K K₁).injective
  have hcard := hX.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  have hDerivativeIdentity_2 : g ≤ G g := hG.bLePow 1 g
  let E : FieldCharZeroCharZeroQuotData := ⟨K₁, Fin X.m ⊕ Fin X.s, algebraMap X.K K₁ ∘ X.y,
    hX.indep.map' (f := IsScalarTower.toAlgHom ℚ X.K K₁) hinj⟩
  let w : X.γ ⊕ Fin X.s → X.K := Sum.elim X.c X.T
  let c : X.γ ⊕ Fin X.s → K₁ := algebraMap X.K K₁ ∘ w
  have hCardEqBy_117 : card E.τ ≤ g := by
    show card (Fin X.m ⊕ Fin X.s) ≤ g
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hs : X.s ≤ g := by omega
  have finInfLeD : E.FamImpl g c := by
    refine ⟨hCardEqBy_117, by simp only [Fintype.card_sum, Fintype.card_fin]; omega, ?_⟩
    rintro (j | i)
    · exact (algOfSizeIff_2 _ hinj).2 (hX.size.1 j)
    · exact (algOfSizeIff_2 _ hinj).2 (hX.size.2.2 i)
  have hD : ∀ a i, AlgOfSize g E.y (𝒯.D a (E.y i)) := by
    intro a i
    have h2 : 2 ≤ g := by have := a.2; omega
    rcases i with k | i
    · have hmem : X.c (X.j k) ∈ 𝒯.κ := by
        rw [hO.1, hX.base]
        exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
      have h0 : 𝒯.D a (E.y (Sum.inl k)) = 0 := 𝒯.vertical a _ hmem
      rw [h0]
      exact algOfSize (by omega) (algOfSize_2 _)
    · have h1 : 𝒯.D a (E.y (Sum.inr i)) = if a = i then 1 else 0 := by
        have := 𝒯.dual a i
        rw [hO.2] at this
        exact this
      rw [h1]
      split_ifs
      · exact algOfSize h2 (algOfSize_5 _)
      · exact algOfSize (by omega) (algOfSize_2 _)
  let τ₀ : Fin X.s → K₁ := fun i => algebraMap X.K K₁ (X.T i)
  have hT : ∀ i, AlgOfSize g E.y (τ₀ i) := fun i => (algOfSizeIff_2 _ hinj).2 (hX.size.2.2 i)
  have isSymmInProof_32 : ∀ a, τ₀ a ∈ gen c ∧ AlgOfSize (G g) E.y (τ₀ a) := fun a =>
    ⟨IntermediateField.subset_adjoin _ _ ⟨Sum.inr a, rfl⟩, algOfSize hDerivativeIdentity_2 (hT a)⟩
  have hPre_7 : ∀ i, τ₀ i ≠ 0 := fun i h =>
    hX.indep.ne_zero (Sum.inr i) (hinj (by rw [map_zero]; exact h))
  have hPre_6 : ∀ a i, 𝒯.D a (τ₀ i) = if a = i then 1 else 0 := fun a i => by
    have := 𝒯.dual a i
    rw [hO.2] at this
    exact this
  let E₀ : FieldCharZeroCharZeroQuotData := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hX.indep⟩
  obtain ⟨hfin, hNcardEqBy⟩ := hC E₀ (G g) (hCardEqBy_117.trans hDerivativeIdentity_2)
  let Φ : Finset X.K := hfin.toFinset.filter fun f => f ≠ 0 ∧ f ∈ gen w
  have hAlgOfSizeIff : ∀ f, f ∈ Φ ↔ AlgOfSize (G g) X.y f ∧ f ≠ 0 ∧ f ∈ gen w := by
    intro f
    simp only [Φ, Finset.mem_filter, Set.Finite.mem_toFinset]
    rfl
  let pre : K₁ → X.K := Function.invFun (algebraMap X.K K₁)
  have hpre : ∀ y ∈ gen c, algebraMap X.K K₁ (pre y) = y ∧ pre y ∈ gen w := by
    intro y hy
    obtain ⟨f, hf, rfl⟩ := algebraMapEqX_8 w hy
    have h := Function.invFun_eq (f := algebraMap X.K K₁) ⟨f, rfl⟩
    have h' : pre (algebraMap X.K K₁ f) = f := hinj h
    exact ⟨h, by rw [h']; exact hf⟩
  have hN : (G^[12] g).factorial ≤ G' g := liftInProof_39.le (hG.factorialLeExp le_rfl) (by norm_num)
  have hG' : ∀ {i}, i ≤ 99 → G^[i] g ≤ G' g := fun hi => liftInProof_39.le le_rfl hi
  refine ⟨Φ, (G^[12] g).factorial, Nat.factorial_pos _, hN, ⟨?_, fun f hf => ?_⟩, fun f hf => ((hAlgOfSizeIff f).1 hf).2.1, ?_⟩
  · calc Φ.card ≤ hfin.toFinset.card := Finset.card_filter_le _ _
      _ = {f | AlgOfSize (G g) E₀.y f}.ncard := (Set.ncard_eq_toFinset_card _ hfin).symm
      _ ≤ G (G g) := hNcardEqBy
      _ ≤ G' g := hG' (i := 2) (by norm_num)
  · exact algOfSize (hG' (i := 1) (by norm_num)) ((hAlgOfSizeIff f).1 hf).1
  intro F _ _ z hz x hx
  have hPowEqHG : AlgOfSizeCondition (G^[12] g) E.y z := arithmeticLangCondition (hG' (by norm_num)) hz
  have hIsAlgebraicEqIsIntegral : IsAlgebraic (gen c) x := by
    have hle : Algebra.adjoin ℚ (Set.range E.y) ≤ (gen c).toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨k | i, rfl⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨Sum.inl (X.j k), rfl⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨Sum.inr i, rfl⟩
    exact IsAlgebraic.tower_top_of_subalgebra_le hle (isAlgebraicIntermediateField E.indep hx)
  have hv₀ : z.val (matrixDet_2 𝒯.D τ₀) ≠ 0 :=
    (matrixDetDistinct_6 𝒯.D τ₀ hPre_6 hPre_7 z fun i => ⟨hz _ (algOfSize (hG' (i := 0) (by norm_num)) (hT i)),
      hz _ (algOfSize (hG' (i := 1) (by norm_num)) (phiInProof_4 E g _ _ (hT i) (hT i)).2.2.2.1)⟩).2
  have hOverBound : ∀ v : AbsoluteValue F ℝ, ∃ γ : Φ → F,
      (∀ a, z.val (𝒯.D a x / x) = ∑ φ : Φ, γ φ * z.val (𝒯.D a (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ)) ∧
      ∀ φ : Φ, γ φ = 0 ∨ ((∃ n : ℕ, 0 < n ∧ n ≤ G^[12] g ∧ v (n : F) * v (γ φ) ≤ evalNeTop v (G^[12] g)) ∧
        (IsNonarchimedean v → v ((G^[12] g).factorial : F) = 1 → v (z.val x) = 1 →
          v (z.val (algebraMap X.K K₁ φ)) ≠ 1 → v (γ φ) < 1)) := by
    intro v
    obtain ⟨τ, hτ, hMvPolynomialNeZero_2, hAddSubCancelRightIdentity, hbest⟩ := finrankInProof_28 E g X.s _ c 𝒯.D τ₀ finInfLeD hs hD isSymmInProof_32 F z v hPowEqHG hv₀
    have hbound := fun b => hPl E g X.s _ c 𝒯.D τ b finInfLeD hs hD hτ hMvPolynomialNeZero_2 F z v hPowEqHG hAddSubCancelRightIdentity (hbest b) x hIsAlgebraicEqIsIntegral hx
    have hInjectiveIdentity_44 := injectiveInProof_119 𝒯.D τ hMvPolynomialNeZero_2
    have hΦ : ∀ b, pre (τ b) ∈ Φ := fun b => by
      obtain ⟨h1, h2⟩ := hpre _ (hτ b).1
      refine (hAlgOfSizeIff _).2 ⟨(algOfSizeIff_2 _ hinj).1 (by rw [h1]; exact (hτ b).2), fun h0 => ?_, h2⟩
      exact valueNeZero_36 𝒯.D τ hMvPolynomialNeZero_2 b (by rw [← h1, h0, map_zero])
    have hFamIdentity_25 : ∀ a, E.FamImpl (G g) fun i => 𝒯.D a (E.y i) := fun a =>
      ⟨hCardEqBy_117.trans hDerivativeIdentity_2, hCardEqBy_117.trans hDerivativeIdentity_2, fun i => algOfSize hDerivativeIdentity_2 (hD a i)⟩
    have htermImpl : ∀ a b, matrixDetUpdate 𝒯.D τ b x ∈ z.A ∧ 𝒯.D a (τ b) / τ b ∈ z.A := by
      intro a b
      constructor
      · have hu : ∀ a', AlgOfSize (G g) E.y (Function.update τ b x a') := by
          intro a'
          by_cases h : a' = b
          · subst h
            rw [Function.update_self]
            exact algOfSize hDerivativeIdentity_2 hx
          · rw [Function.update_of_ne h]
            exact (hτ a').2
        have hD' : ∀ a i, AlgOfSize (G g) E.y (𝒯.D a (E.y i)) := fun a i => algOfSize hDerivativeIdentity_2 (hD a i)
        have h1 := (hJImpl E (G g) X.s 𝒯.D (Function.update τ b x) (hCardEqBy_117.trans hDerivativeIdentity_2) (hs.trans hDerivativeIdentity_2) hD' hu).1
        have h2 := (hJImpl E (G g) X.s 𝒯.D τ (hCardEqBy_117.trans hDerivativeIdentity_2) (hs.trans hDerivativeIdentity_2) hD' fun a => (hτ a).2).2
        have h3 := (phiInProof_4 E _ _ _ h1 h2).2.1
        refine hz _ (algOfSize ?_ (by rw [matrixDetUpdate, div_eq_mul_inv]; exact h3))
        exact hG' (i := 6) (by norm_num)
      · have h1 : AlgOfSize (G (G g)) E.y (𝒯.D a (τ b)) := hDv E (G g) (𝒯.D a) (τ b) (hFamIdentity_25 a) (hτ b).2
        have h2 : AlgOfSize (G (G g)) E.y (τ b)⁻¹ := (phiInProof_4 E _ _ _ (hτ b).2 (hτ b).2).2.2.2.1
        have h3 := (phiInProof_4 E _ _ _ h1 h2).2.1
        refine hz _ (algOfSize ?_ (by rw [div_eq_mul_inv]; exact h3))
        exact hG' (i := 3) (by norm_num)
    let ψ : Fin X.s → Φ := fun b => ⟨pre (τ b), hΦ b⟩
    have hAlgebraMapIdentity_236 : ∀ b, algebraMap X.K K₁ (ψ b) = τ b := fun b => (hpre _ (hτ b).1).1
    have hψ : Function.Injective ψ := by
      intro b b' h
      apply hInjectiveIdentity_44
      rw [← hAlgebraMapIdentity_236 b, ← hAlgebraMapIdentity_236 b', h]
    let cbImpl : Fin X.s → F := fun b => z.val (matrixDetUpdate 𝒯.D τ b x)
    refine ⟨fun φ => ∑ b, if φ = ψ b then cbImpl b else 0, fun a => ?_, fun φ => ?_⟩
    · rw [matrixDetIdentity_7 𝒯.D τ x hMvPolynomialNeZero_2 a, sumIdentity_42 z (fun b => matrixDet_2 𝒯.D (Function.update τ b x) / matrixDet_2 𝒯.D τ)
        (fun b => 𝒯.D a (τ b) / τ b) (fun b => (htermImpl a b).1) (fun b => (htermImpl a b).2)]
      simp only [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true, cbImpl, hAlgebraMapIdentity_236 b]
      rfl
    · by_cases h : ∃ b, φ = ψ b
      · obtain ⟨b, rfl⟩ := h
        right
        have hγ : (∑ b', if ψ b = ψ b' then cbImpl b' else 0) = cbImpl b := by
          rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hb'
            rw [ite_eq_right_iff]
            intro h'
            exact absurd (hψ h').symm hb'
          · simp
        beta_reduce
        rw [hγ, hAlgebraMapIdentity_236 b]
        exact ⟨(hbound b).1, fun hw hN1 hx1 hτ1 => (hbound b).2 hw hN1 hx1 hτ1⟩
      · left
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [ite_eq_right_iff]
        intro h'
        exact absurd ⟨b, h'⟩ h
  refine ⟨fun v => ?_, fun v => ?_⟩
  ·
    obtain ⟨γ, hγ, hγ'⟩ := hOverBound v.1
    refine ⟨γ, hγ, fun φ => ?_⟩
    rcases hγ' φ with h0 | ⟨⟨n, hn0Impl, -, hn⟩, -⟩
    · show v.1 (γ φ) ≤ _
      rw [h0, map_zero]
      positivity
    · show v.1 (γ φ) ≤ _
      have submoduleZMod_125 : v.1 (n : F) = n := by
        show v (n : F) = n
        rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0Impl
      have hM1 : (1 : ℝ) ≤ (G^[12] g : ℕ) := by
        have := hG.addLeMax 12 g
        exact_mod_cast (show 1 ≤ G^[12] g by omega)
      have hslImpl : evalNeTop v.1 (G^[12] g) ≤ (G^[12] g : ℕ) := by
        unfold evalNeTop
        split_ifs
        · exact hM1
        · exact le_rfl
      have hfac : ((G^[12] g : ℕ) : ℝ) ≤ ((G^[12] g).factorial : ℕ) := by
        exact_mod_cast Nat.self_le_factorial _
      rw [submoduleZMod_125] at hn
      calc v.1 (γ φ) ≤ n * v.1 (γ φ) := le_mul_of_one_le_left (v.1.nonneg _) hn1
        _ ≤ _ := hn.trans (hslImpl.trans hfac)
  ·
    have hw : IsNonarchimedean v.1 := fun a b => v.add_le a b
    obtain ⟨γ, hγ, hγ'⟩ := hOverBound v.1
    refine ⟨γ, hγ, fun φ => ?_⟩
    rcases hγ' φ with h0 | ⟨⟨n, hn0Impl, hnle, hn⟩, hstrict⟩
    · refine ⟨?_, fun _ _ => Or.inr ?_⟩
      · show v.1 (_ * γ φ) ≤ 1
        rw [h0, mul_zero, map_zero]
        exact zero_le_one
      · show v.1 (γ φ) < 1
        rw [h0, map_zero]
        exact zero_lt_one
    · have hslImpl : evalNeTop v.1 (G^[12] g) = 1 := by simp [evalNeTop, hw]
      obtain ⟨k, hk⟩ := Nat.dvd_factorial hn0Impl hnle
      have hNle : v.1 ((G^[12] g).factorial : F)    ≤ v.1 (n : F) := by
        rw [hk, Nat.cast_mul, map_mul]
        exact mul_le_of_le_one_right (v.1.nonneg       _) (hw.apply_natCast_le_one (by simp) (by simp))
      refine ⟨?_, fun hN1 hx1 => ?_⟩
      · show v.1 (_ * γ φ) ≤ 1
        rw [map_mul]
        calc v.1 _ * v.1 (γ φ) ≤ v.1 (n : F) * v.1     (γ φ) := mul_le_mul_of_nonneg_right hNle (v.1.nonneg _)
          _ ≤ 1 := hslImpl ▸ hn
      · by_cases hf : v (z.val (algebraMap X.K K₁      φ)) = 1
        · exact Or.inl hf
        · exact Or.inr (hstrict hw hN1 hx1 hf)

end Arithmetic.Variants.LogDerivativeLemmas.StrictDerivationTheory
