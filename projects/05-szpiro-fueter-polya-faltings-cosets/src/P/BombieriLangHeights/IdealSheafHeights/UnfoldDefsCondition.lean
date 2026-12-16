module
public import P.BombieriLangHeights.IdealSheafHeights.ArithmeticCondition
public import P.VarietiesOverNumberFields.RegularFunctions.LocalRing

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.IdealSheafHeights
open AlgebraicGeometry Module IsLocalRing Arithmetic.V.SchemeSetting Variety

namespace ArithmeticCondition_445

private theorem fromSpecEqZ {k : Type} [Field k] {V : Variety k} (x : V.X) :
    ∃ U : V.X.affineOpens, x ∈ U.1 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    V.X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, hxU⟩

private theorem existsDerivation_8 {A K k : Type} [CommRing A] [Field K] [CommRing k]
    [Algebra k K] (ρ : A →+* K) (hρ : Function.Injective ρ) (δ : Derivation k K K)
    (hδ : ∀ a, ∃ b, ρ b = δ (ρ a)) : ∃ δ' : Derivation ℤ A A, ∀ a, ρ (δ' a) = δ (ρ a) := by
  choose f hf using hδ
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_, map_one_eq_zero' := ?_, leibniz' := ?_ },
    hf⟩
  · intro a b
    apply hρ
    simp only [hf, map_add]
  · intro m a
    apply hρ
    simp only [hf, map_zsmul, eq_intCast, Int.cast_id]
  · apply hρ
    simp [hf]
  · intro a b
    apply hρ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, hf, map_mul, smul_eq_mul, map_add,
      Derivation.leibniz]

private theorem pderivIdentity_4 {S S' A K : Type} [CommRing S] [CommRing S'] [CommRing A] [CommRing K]
    [Algebra S A] [Algebra S' K] (ρ : A →+* K) {n : ℕ} (δ' : Fin n → Derivation S A A)
    (δ : Fin n → Derivation S' K K) (hδ : ∀ i a, ρ (δ' i a) = δ i (ρ a)) (u : Fin n → A) :
    ρ (arithmeticEqMvPolynomial δ' u) = arithmeticEqMvPolynomial δ fun i => ρ (u i) := by
  unfold arithmeticEqMvPolynomial
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [hδ]

private theorem univMembership {K : Type} [CommRing K] (S : Subring K) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (h : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  rw [Matrix.det_apply]
  exact S.sum_mem fun σ _ => by
    rw [Units.smul_def]
    exact S.zsmul_mem (S.prod_mem fun i _ => h _ _) _

private theorem detEqSubmatrix_7 {R : Type} [CommRing R] {m n : ℕ} (l : Fin m ↪ Fin n)
    (M : Matrix (Fin n) (Fin n) R)
    (hM : ∀ a ∉ Set.range l, ∀ b, M a b = if a = b then 1 else 0) :
    M.det = (M.submatrix l l).det := by
  classical
  let e : Fin m ⊕ {a // a ∉ Set.range l} ≃ Fin n :=
    (Equiv.sumCongr (Equiv.ofInjective l l.injective) (Equiv.refl _)).trans
      (Equiv.sumCompl (· ∈ Set.range l))
  have he₁ : ∀ i, e (Sum.inl i) = l i := fun i => rfl
  have he₂ : ∀ c, e (Sum.inr c) = c.1 := fun c => rfl
  have h₂₁ : (M.submatrix e e).toBlocks₂₁ = 0 := by
    ext c j
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.submatrix_apply, he₁, he₂,
      Matrix.zero_apply]
    simp only [hM c.1 c.2, ite_eq_right_iff]
    exact fun h => absurd ⟨j, h.symm⟩ c.2
  have h₂₂ : (M.submatrix e e).toBlocks₂₂ = 1 := by
    ext c c'
    simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.submatrix_apply, he₂, Matrix.one_apply,
      hM c.1 c.2, Subtype.ext_iff]
  rw [← Matrix.det_submatrix_equiv_self e, ← Matrix.fromBlocks_toBlocks (M.submatrix e e), h₂₁,
    h₂₂, Matrix.det_fromBlocks_one₂₂, Matrix.mul_zero, sub_zero]
  rfl

private theorem specializesIffForallOpenExists {X : Scheme.{0}} [IsIntegral X] {x x' : X} (U : X.affineOpens)
    (hx : x ∈ U.1) (hx' : x' ∈ U.1) {O O' : ValuationSubring X.functionField} (hle : O' ≤ O)
    (hmax : ∀ a ∈ maximalIdeal (X.presheaf.stalk x), O.valuation (algebraMap _ _ a) < 1)
    (hdom : DominatesImpl O' (algebraMap (X.presheaf.stalk x') X.functionField)) : x ⤳ x' := by
  rw [specializes_iff_forall_open]
  intro W hW hx'UInProof_5
  by_contra hxW
  obtain ⟨f, hfW, hMvPolynomialIdentity_35⟩ := U.2.exists_basicOpen_le (V := ⟨W, hW⟩) ⟨x', hx'UInProof_5⟩ hx'
  have : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  have hxf : x ∉ X.basicOpen f := fun h => hxW (hfW h)
  rw [Scheme.mem_basicOpen X f x hx] at hxf
  rw [Scheme.mem_basicOpen X f x' hx'] at hMvPolynomialIdentity_35
  obtain ⟨e, he⟩ := hMvPolynomialIdentity_35
  have hlt := hmax _ ((IsLocalRing.mem_maximalIdeal _).2 hxf)
  rw [Scheme.algebraMap_germ_eq_germToFunctionField,
    ← Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx', ← he] at hlt
  set ρ := algebraMap (X.presheaf.stalk x') X.functionField
  have h0 : ρ e ≠ 0 := fun h => by
    have h1 := congrArg ρ e.mul_inv
    rw [map_mul, h, zero_mul, map_one] at h1
    exact zero_ne_one h1
  have hinv : (ρ e)⁻¹ ∈ O := by
    rw [← map_units_inv]
    exact hle (hdom.1 _)
  have hvImpl := (O.valuation_le_one_iff _).2 hinv
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0))] at hvImpl
  exact not_le.2 hlt hvImpl

private theorem fMembership_31 {k : Type} [Field k] {V : Variety k}
    {Y : V.X.IdealSheafData} {x x' : V.X} (h : x ⤳ x') {f : V.K} (hf : f ∈ affineOpensIdeal Y x') :
    f ∈ affineOpensIdeal Y x := by
  obtain ⟨U, hx'U, a, ha, rfl⟩ := hf
  have hxU : x ∈ U.1 := h.mem_open U.1.isOpen hx'U
  have : Nonempty U.1 := ⟨⟨x, hxU⟩⟩
  refine ⟨U, hxU, a, ha, ?_⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField, Scheme.algebraMap_germ_eq_germToFunctionField]

private theorem isIntegralDistinct_2 {k : Type} [Field k] {V : Variety k}
    (hRankEqDim : Module.rank V.K Ω[V.K⁄k] = V.dim) (hx'UInProof_3 : KaehlerDifferentialAlgebraMap) {x : V.X}
    {v : Fin V.dim → V.K} (hli : LinearIndependent V.K fun l => KaehlerDifferential.D k V.K (v l))
    (hcoord : ∀ f, RegAt x f → ∃ c : Fin V.dim → V.K, (∀ l, RegAt x (c l)) ∧
      KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K (v l)) :
    ∃ d : Fin V.dim → Derivation k V.K V.K, (∀ i l, d l (v i) = if i = l then 1 else 0) ∧
      (∀ (c g : Fin V.dim → V.K) f, KaehlerDifferential.D k V.K f =
        ∑ i, c i • KaehlerDifferential.D k V.K (g i) → ∀ l, d l f = ∑ i, c i * d l (g i)) ∧
      (∀ l f, RegAt x f → RegAt x (d l f)) ∧ ∀ w, dimInProof_4 w = arithmeticEqMvPolynomial d w • dimInProof_4 v := by
  have hfin : Module.finrank V.K Ω[V.K⁄k] = V.dim := Module.finrank_eq_of_rank_eq hRankEqDim
  have : FiniteDimensional V.K Ω[V.K⁄k] := FiniteDimensional.of_rank_eq_nat hRankEqDim
  have hspanImpl : Submodule.span V.K (Set.range fun l => KaehlerDifferential.D k V.K (v l)) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hfin])
  let b : Basis (Fin V.dim) V.K Ω[V.K⁄k] := Basis.mk hli hspanImpl.ge
  have hb : ∀ l, b l = KaehlerDifferential.D k V.K (v l) := fun l => Basis.mk_apply _ _ _
  let d : Fin V.dim → Derivation k V.K V.K :=
    fun l => (b.coord l).compDer (KaehlerDifferential.D k V.K)
  have hd : ∀ l f, d l f = b.repr (KaehlerDifferential.D k V.K f) l := by
    intro l f
    simp [d, Basis.coord_apply]
  refine ⟨d, fun i l => ?_, fun c g f hf l => ?_, fun l f hf => ?_, fun w => ?_⟩
  · rw [hd, ← hb, b.repr_self, Finsupp.single_apply]
  · rw [hd, hf, map_sum]
    simp [hd]
  · obtain ⟨c, hc, hcf⟩ := hcoord f hf
    have hdc : d l f = c l := by
      rw [hd, hcf]
      simp [← hb, Finsupp.single_apply]
    exact hdc ▸ hc l
  · obtain ⟨s, hs⟩ := hx'UInProof_3 k V.K V.K V.dim v (fun a => ⟨fun l => d l a, by
      simp only [Algebra.algebraMap_self, RingHom.id_apply, hd, ← hb]
      exact (b.sum_repr _).symm⟩) 1 (fun _ => 1) (fun _ => w)
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Finset.univ_unique, Finset.sum_singleton,
      one_smul] at hs
    have hL := congrArg (exteriorPower.alternatingMapLinearEquiv b.det) hs
    rw [map_smul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] at hL
    have hvImpl : (fun i => KaehlerDifferential.D k V.K (v i)) = ⇑b := funext fun i => (hb i).symm
    rw [hvImpl, b.det_self, smul_eq_mul, mul_one] at hL
    have hjacImpl : arithmeticEqMvPolynomial d w = s := by
      rw [← hL, b.det_apply, arithmeticEqMvPolynomial, ← Matrix.det_transpose]
      congr 1
    rw [hjacImpl]
    exact hs

private theorem derivationIdentity {k : Type} [Field k] [NumberField k] {V : Variety k}
    (hx'UInProof : AffineOpensDimCondition) (hx'UInProof_4 : NumberFieldIsClosedCondition) (hx'UInProof_2 : IsLocalRingDerivationCondition)
    (hRankEqDim : RankDimCondition) (hx'UInProof_3 : KaehlerDifferentialAlgebraMap) {U : V.X.affineOpens} {s : ℕ}
    {t : Fin s → V.K} (ht : IdealMvPolynomialAevalEqZeroLinear U t) {x x' : V.X} (hxU : x ∈ U.1) (hx'U : x' ∈ U.1)
    (isClosedInProof_28 : IsClosed ({x'} : Set V.X)) {O O' : ValuationSubring V.K} (hle : O' ≤ O)
    (hdom : DominatesImpl O' (algebraMap (V.X.presheaf.stalk x') V.K))
    (hreg : ∀ f, RegAt x f → f ∈ O) {η : ⋀[V.K]^V.dim Ω[V.K⁄k]} (hη : PresheafStalkCondition_2 x η)
    {m : ℕ} {z : Fin m → V.X.presheaf.stalk x'} (hz : IsPartOfParameters z) :
    ∃ (u : Fin V.dim → V.K) (σ : V.K) (l : Fin m ↪ Fin V.dim), σ ∈ O ∧ (∀ a, u a ∈ O) ∧
      (∀ a, u a ≠ 0) ∧ η = σ • dimInProof_4 u ∧ ∀ i, u (l i) = algebraMap _ V.K (z i) := by
  set ρ := algebraMap (V.X.presheaf.stalk x') V.K with hMaxSqrtEqMax
  have hρ : Function.Injective ρ := IsFractionRing.injective (V.X.presheaf.stalk x') V.K
  have hO' : ∀ f, RegAt x' f → f ∈ O := fun f ⟨a, ha⟩ => ha ▸ hle (hdom.1 a)
  have hRegAtEqSubsetAdjoin : ∀ y ∈ U.1, ∀ j, RegAt y (t j) := fun y hy j =>
    (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) y hy
  obtain ⟨I, hli, hcoord⟩ := hx'UInProof k V U s t x ht hxU
  obtain ⟨derivationRatFunc_2, -, -, hHcoord_2, hHcoord_3⟩ := isIntegralDistinct_2 (hRankEqDim k V) hx'UInProof_3 hli hcoord
  obtain ⟨T, c, w, hc, hw, rfl⟩ := hη
  have hOneLeAlgebraMap : ∑ a, c a • dimInProof_4 (w a) = (∑ a, c a * arithmeticEqMvPolynomial derivationRatFunc_2 (w a)) • dimInProof_4 (fun l => t (I l)) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hHcoord_3 (w a), smul_smul]
  have hSumEqSumMem_2 : ∑ a, c a * arithmeticEqMvPolynomial derivationRatFunc_2 (w a) ∈ O := sum_mem fun a _ =>
    mul_mem (hreg _ (hc a)) (univMembership O.toSubring _ fun i j => hreg _ (hHcoord_2 _ _ (hw a i)))
  obtain ⟨I', linearIndependentInProof_54, hCoordEqInl⟩ := hx'UInProof k V U s t x' ht hx'U
  obtain ⟨d, hdt, hlinImpl, hHx'U, hDistBound_9⟩ := isIntegralDistinct_2 (hRankEqDim k V) hx'UInProof_3 linearIndependentInProof_54 hCoordEqInl
  have hdt' : ∀ i l, d l (t (I' i)) = if i = l then 1 else 0 := hdt
  have hJx : arithmeticEqMvPolynomial d (fun l => t (I l)) ∈ O :=
    univMembership O.toSubring _ fun i j => hO' _ (hHx'U _ _ (hRegAtEqSubsetAdjoin x' hx'U _))
  choose d' hd' using fun l => existsDerivation_8 ρ hρ (d l) fun a => hHx'U l _ ⟨a, rfl⟩
  choose y hy using fun i => hRegAtEqSubsetAdjoin x' hx'U (I' i)
  have distInProof_13 : ∀ i l, d' l (y i) = if i = l then 1 else 0 := by
    intro i l
    apply hρ
    rw [hd', hy, hdt']
    split_ifs <;> simp
  obtain ⟨p, hColHspan, hStalk_3⟩ := hx'UInProof_4 k V x' isClosedInProof_28
  have hunit : IsUnit (arithmeticEqMvPolynomial d' p) := by
    choose e he hed using fun i => hStalk_3 (t (I' i)) (hRegAtEqSubsetAdjoin x' hx'U (I' i))
    choose e' heImpl using fun i l => (he i l : ∃ a, ρ a = e i l)
    have mulLeAdd : ∀ i j, ∑ l, e i l * d j (ρ (p l)) = if i = j then 1 else 0 := by
      intro i j
      rw [← hdt' i j]
      exact (hlinImpl (e i) (fun l => ρ (p l)) _ (hed i) j).symm
    have coreInProof_94 : ρ ((Matrix.of e').det * arithmeticEqMvPolynomial d' p) = 1 := by
      unfold arithmeticEqMvPolynomial
      rw [← Matrix.det_mul, RingHom.map_det, ← Matrix.det_one (R := V.K) (n := Fin V.dim)]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.of_apply,
        map_mul, hd']
      rw [Matrix.one_apply]
      simp only [← heImpl] at mulLeAdd
      exact mulLeAdd i j
    exact IsUnit.of_mul_eq_one_right _ (hρ (coreInProof_94.trans (map_one ρ).symm))
  obtain ⟨l, hl⟩ := hx'UInProof_2 (V.X.presheaf.stalk x') V.dim m d' p z hColHspan hunit hz
  let u' : Fin V.dim → V.X.presheaf.stalk x' := Function.extend l z y
  have hInjectiveIdentity_57 : ∀ i, u' (l i) = z i := fun i => l.injective.extend_apply z y i
  have hExtendApplyIdentity_2 : ∀ a ∉ Set.range l, u' a = y a := fun a ha => Function.extend_apply' z y a ha
  have hjacImpl : arithmeticEqMvPolynomial d' u' = arithmeticEqMvPolynomial (d' ∘ l) z := by
    unfold arithmeticEqMvPolynomial
    rw [detEqSubmatrix_7 l]
    · congr 1
      ext i j
      simp [Matrix.submatrix_apply, hInjectiveIdentity_57]
    · intro a ha b
      simp only [Matrix.of_apply, hExtendApplyIdentity_2 a ha, distInProof_13]
  have hPowerSeriesDistinct : IsUnit (arithmeticEqMvPolynomial d' u') := by
    rw [hjacImpl]
    exact hl
  obtain ⟨J, hJImpl⟩ := hPowerSeriesDistinct
  have hJK : arithmeticEqMvPolynomial d (fun a => ρ (u' a)) = ρ J := by rw [hJImpl, pderivIdentity_4 ρ d' d hd' u']
  have hJ0Impl : ρ J ≠ 0 := fun h => by
    have h1 := congrArg ρ J.mul_inv
    rw [map_mul, h, zero_mul, map_one] at h1
    exact zero_ne_one h1
  have hMatrixDetIdentity_2 : (ρ J)⁻¹ ∈ O := by
    rw [← map_units_inv]
    exact hle (hdom.1 _)
  refine ⟨fun a => ρ (u' a), (∑ a, c a * arithmeticEqMvPolynomial derivationRatFunc_2 (w a)) * arithmeticEqMvPolynomial d (fun l => t (I l)) * (ρ J)⁻¹, l,
    mul_mem (mul_mem hSumEqSumMem_2 hJx) hMatrixDetIdentity_2, fun a => hle (hdom.1 _), fun a h0 => hJ0Impl ?_, ?_,
    fun i => congrArg ρ (hInjectiveIdentity_57 i)⟩
  · rw [← hJK]
    unfold arithmeticEqMvPolynomial
    exact Matrix.det_eq_zero_of_row_eq_zero a fun j => by simp only [Matrix.of_apply, h0, map_zero]
  · rw [hOneLeAlgebraMap, hDistBound_9 (fun l => t (I l)), hDistBound_9 (fun a => ρ (u' a)), hJK, smul_smul, smul_smul,
      inv_mul_cancel_right₀ hJ0Impl]

end ArithmeticCondition_445

open ArithmeticCondition_445 in
theorem unfoldDefsCondition : ArithmeticCondition_445 := by
  unfold ArithmeticCondition_445 NumberFieldIdealSheafDataCondition_11 DefsCondition ValuationSubringIsDivisorial_2
  intro existsOfLeOne hx'UInProof_4 hPBound_6 hx'UInProof hx'UInProof_3 hx'UInProof_2 hRankEqDim _ k _ _ V Y r hY
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    obtain ⟨x₀⟩ : Nonempty V.X := inferInstance
    obtain ⟨U, hUMembership_4⟩ := fromSpecEqZ x₀
    obtain ⟨x, -, hxcl, -⟩ := existsOfLeOne k V U ⊤ ⟨x₀, hUMembership_4⟩ fun _ _ => trivial
    obtain ⟨z, hz, hMap_293⟩ := hY x (by rw [Scheme.IdealSheafData.support_bot]; trivial) hxcl
    have hz0Impl : ∀ i, z i = 0 := by
      intro i
      obtain ⟨U', hxUImpl, a, ha, hfaImpl⟩ := hMap_293 i
      simp only [Scheme.IdealSheafData.ideal_bot, Pi.bot_apply, Ideal.mem_bot] at ha
      subst ha
      apply injectiveAlgebraMap_3 x
      rw [← hfaImpl]
      simp
    exact (IsLocalRing.mem_maximalIdeal _).1 (hz.2 (fun _ => 1) (by simp [hz0Impl]) 0) isUnit_one
  · intro h
    obtain ⟨x₀⟩ : Nonempty V.X := inferInstance
    have h1 := congrArg (fun I : V.X.IdealSheafData => x₀ ∈ I.support) h
    simp only [Scheme.IdealSheafData.support_top, Scheme.IdealSheafData.support_bot] at h1
    have h2 : x₀ ∈ (⊥ : TopologicalSpace.Closeds V.X) := by
      rw [h1]
      trivial
    simp [← SetLike.mem_coe] at h2
  · intro x O _ hreg hmax η hη j hj
    rw [NNRat.num_natCast, NNRat.den_natCast]
    simp only [pow_one]
    obtain ⟨U, hxU⟩ := fromSpecEqZ x
    obtain ⟨s, t, ht⟩ := hPBound_6 k V U ⟨x, hxU⟩
    obtain ⟨x', hx'U, isClosedInProof_28, O', hle, hdom⟩ :=
      existsOfLeOne k V U O ⟨x, hxU⟩ fun f hf => hreg f (hf x hxU)
    have hspImpl : x ⤳ x' := specializesIffForallOpenExists U hxU hx'U hle hmax hdom
    have hFormallyUnramified : j ∈ O := by
      obtain ⟨U', hxUImpl, a, -, rfl⟩ := hj
      exact hreg _ ⟨_, rfl⟩
    by_cases hExpEqTransLe : x ∈ Y.support
    · obtain ⟨z, hz, hMap_293⟩ := hY x' (hspImpl.mem_closed Y.support.isClosed hExpEqTransLe) isClosedInProof_28
      obtain ⟨u, σ, l, hσ, hUMemO, hu0, hByIdentity_6, hul⟩ :=
        derivationIdentity hx'UInProof hx'UInProof_4 hx'UInProof_2 hRankEqDim hx'UInProof_3 ht hxU hx'U isClosedInProof_28 hle hdom hreg hη hz
      obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => O.valuation (algebraMap _ V.K (z i))
      have listHeightLog : algebraMap _ V.K (z i₀) ≠ 0 := hul i₀ ▸ hu0 (l i₀)
      refine ⟨u, σ * ∏ a, u a, _, fMembership_31 hspImpl (hMap_293 i₀), listHeightLog, ?_, ?_⟩
      · rw [mul_div_cancel_right₀ _ (Finset.prod_ne_zero_iff.2 fun a _ => hu0 a)]
        exact hByIdentity_6
      · rw [mul_div_assoc, mul_div_assoc]
        refine mul_mem hFormallyUnramified (mul_mem hσ ?_)
        have hpos : 0 < O.valuation (algebraMap _ V.K (z i₀)) ^ (r + 1) :=
          pow_pos (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 listHeightLog)) _
        rw [← O.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ hpos, map_prod]
        calc ∏ a, O.valuation (u a) ≤ ∏ a ∈ Finset.univ.map l, O.valuation (u a) :=
              Finset.prod_le_prod_of_subset_of_le_one (Finset.subset_univ _)
                fun a _ _ => (O.valuation_le_one_iff _).2 (hUMemO a)
          _ = ∏ i, O.valuation (algebraMap _ V.K (z i)) := by
              rw [Finset.prod_map]
              exact Finset.prod_congr rfl fun i _ => by rw [hul]
          _ ≤ ∏ _i : Fin (r + 1), O.valuation (algebraMap _ V.K (z i₀)) :=
              Finset.prod_le_prod fun i _ => hi₀ i
          _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · rw [Scheme.IdealSheafData.mem_support_iff_of_mem hxU, Scheme.mem_zeroLocus_iff] at hExpEqTransLe
      push Not at hExpEqTransLe
      obtain ⟨a, ha, hxa⟩ := hExpEqTransLe
      rw [Scheme.mem_basicOpen _ _ _ hxU] at hxa
      have logHeightInProof_13 : IsUnitAt x (algebraMap _ V.K (V.X.presheaf.germ U.1 x hxU a)) :=
        algebraMapIffIsUnit.2 hxa
      obtain ⟨u, σ, -, hσ, hUMemO, hu0, hByIdentity_6, -⟩ :=
        derivationIdentity hx'UInProof hx'UInProof_4 hx'UInProof_2 hRankEqDim hx'UInProof_3 ht hxU hx'U isClosedInProof_28 hle hdom hreg hη
          (z := Fin.elim0) ⟨fun i => i.elim0, fun _ _ i => i.elim0⟩
      refine ⟨u, σ * ∏ a, u a, _, ⟨U, hxU, a, ha, rfl⟩, logHeightInProof_13.1, ?_, ?_⟩
      · rw [mul_div_cancel_right₀ _ (Finset.prod_ne_zero_iff.2 fun a _ => hu0 a)]
        exact hByIdentity_6
      · rw [div_eq_mul_inv, ← inv_pow]
        exact mul_mem (mul_mem hFormallyUnramified (mul_mem hσ (prod_mem fun a _ => hUMemO a)))
          (pow_mem (hreg _ logHeightInProof_13.2.2) _)

end Arithmetic.CompleteVarieties.IdealSheafHeights
