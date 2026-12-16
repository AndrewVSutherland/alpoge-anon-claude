module
public import P.VarietiesOverNumberFields.PlacesAndVarieties.Dominates
public import P.VarietiesOverNumberFields.RegularFunctions.LocalRing

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties
open AlgebraicGeometry NumberField Module IsLocalRing Arithmetic.V.SchemeSetting Variety

namespace ArithmeticCondition_248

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

private theorem foldrIdentity_11 {S S' A K ι : Type} [CommRing S] [CommRing S'] [CommRing A]
    [CommRing K] [Algebra S A] [Algebra S' K] (ρ : A →+* K) (δ' : ι → Derivation S A A)
    (δ : ι → Derivation S' K K) (hδ : ∀ i a, ρ (δ' i a) = δ i (ρ a)) (L : List ι) (h : A) :
    ρ (foldrInProof_2 δ' L h) = foldrInProof_2 δ L (ρ h) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [foldrInProof_2, List.foldr_cons] at ih ⊢
    rw [hδ, ih]

private theorem pderivIdentity_4 {S S' A K : Type} [CommRing S] [CommRing S'] [CommRing A] [CommRing K]
    [Algebra S A] [Algebra S' K] (ρ : A →+* K) {n : ℕ} (δ' : Fin n → Derivation S A A)
    (δ : Fin n → Derivation S' K K) (hδ : ∀ i a, ρ (δ' i a) = δ i (ρ a)) (u : Fin n → A) :
    ρ (arithmeticEqMvPolynomial δ' u) = arithmeticEqMvPolynomial δ fun i => ρ (u i) := by
  unfold arithmeticEqMvPolynomial
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [hδ]

private theorem oneLeValuation_12 {K : Type} [Field K] {O' O : ValuationSubring K}
    (hle : O' ≤ O) {f : K} (hf : 1 ≤ O'.valuation f) : 1 ≤ O.valuation f := by
  by_contra hlt
  push Not at hlt
  have hf' : f ∈ O'.nonunits :=
    ValuationSubring.nonunits_le_nonunits.2 hle ((ValuationSubring.mem_nonunits_iff _).2 hlt)
  exact not_le.2 ((ValuationSubring.mem_nonunits_iff _).1 hf') hf

private theorem algebraMapMemSubring_3 {k K : Type} [Field k] [NumberField k] [Field K] [Algebra k K]
    (O : ValuationSubring K) (hO : ∀ q : ℚ, (q : K) ∈ O) (c : k) : algebraMap k K c ∈ O := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨p, hp, hpc⟩ := (Algebra.IsIntegral.isIntegral c : IsIntegral ℚ c)
  let φ : ℚ →+* O := (Rat.castHom K).codRestrict O fun q => hO q
  have hint : IsIntegral O (algebraMap k K c) := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    have h1 : (algebraMap O K).comp φ = (algebraMap k K).comp (algebraMap ℚ k) :=
      Subsingleton.elim _ _
    rw [h1, ← Polynomial.hom_eval₂, hpc, map_zero]
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := K)).1 hint
  rw [← hy]
  exact y.2

private theorem mapMulAssociatedUnitMulLeft {A : Type} [CommRing A] [IsLocalRing A] {e h : A}
    (he : IsUnit e) (hh : HasNormalCrossings h) : HasNormalCrossings (e * h) := by
  obtain ⟨R, _, _, _, _, hfl, hsmImpl, hm, r, z, hz, ha⟩ := hh
  refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, hfl, hsmImpl, hm, r, z, hz,
    ?_⟩
  rw [map_mul, map_mul]
  exact (associated_unit_mul_left _ _ ((he.map _).map _)).trans ha

end ArithmeticCondition_248

open ArithmeticCondition_248

theorem unfoldIntermediateField_2 : ArithmeticCondition_248 := by
  unfold ArithmeticCondition_248 NumberFieldAffineOpensCondition_3
  intro iSupConstZero_2 existsOfLeOne hx'UInProof hx'UInProof_4 hRankEqDim hx'UInProof_3 k _ _ V U s t intermediateFieldInProof_6 D ω κ h O hU ht intermediateFieldInProof_134 hκ hD hh hO
  have hValuationIdentity_9 : ∀ c : k, algebraMap k V.K c ∈ O := algebraMapMemSubring_3 O hO.1
  have hUO : ∀ f, (∀ x ∈ U.1, RegAt x f) → f ∈ O := by
    intro f hf
    have hf' := (ht f).1 hf
    clear hf
    induction hf' using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact hO.2 j
    | algebraMap r => exact hValuationIdentity_9 r
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  obtain ⟨x, hxU, hxcl, O', hMinimalPeriod_15, hdom⟩ := existsOfLeOne k V U O hU hUO
  obtain ⟨I, hli, hcoord⟩ := hx'UInProof k V U s t x ht hxU
  obtain ⟨p, hColHspan, hStalk_3⟩ := hx'UInProof_4 k V x hxcl
  obtain ⟨hx0, hSuccIdentity_3, hStalk_5⟩ := hD x hxcl
  set ρ := algebraMap (V.X.presheaf.stalk x) V.K with hMaxSqrtEqMax
  have hρ : Function.Injective ρ := IsFractionRing.injective (V.X.presheaf.stalk x) V.K
  have hfin : Module.finrank V.K Ω[V.K⁄k] = V.dim := Module.finrank_eq_of_rank_eq (hRankEqDim k V)
  have : FiniteDimensional V.K Ω[V.K⁄k] := FiniteDimensional.of_rank_eq_nat (hRankEqDim k V)
  have hspanImpl : Submodule.span V.K (Set.range fun l => KaehlerDifferential.D k V.K (t (I l))) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hfin])
  let b : Basis (Fin V.dim) V.K Ω[V.K⁄k] := Basis.mk hli hspanImpl.ge
  have hb : ∀ l, b l = KaehlerDifferential.D k V.K (t (I l)) := fun l => Basis.mk_apply _ _ _
  let d : Fin V.dim → Derivation k V.K V.K :=
    fun l => (b.coord l).compDer (KaehlerDifferential.D k V.K)
  have hd : ∀ l f, d l f = b.repr (KaehlerDifferential.D k V.K f) l := by
    intro l f
    simp [d, Basis.coord_apply]
  have hdt : ∀ i l, d l (t (I i)) = if i = l then 1 else 0 := by
    intro i l
    rw [hd, ← hb, b.repr_self, Finsupp.single_apply]
  have hdc : ∀ (c : Fin V.dim → V.K) f, KaehlerDifferential.D k V.K f =
      ∑ l, c l • KaehlerDifferential.D k V.K (t (I l)) → ∀ l, d l f = c l := by
    intro c f hf l
    rw [hd, hf]
    simp [← hb, Finsupp.single_apply]
  have hreg : ∀ l (a : V.X.presheaf.stalk x), ∃ a', ρ a' = d l (ρ a) := by
    intro l a
    obtain ⟨c, hc, hca⟩ := hcoord (ρ a) ⟨a, rfl⟩
    obtain ⟨a', ha'⟩ := (hc l : ∃ a', ρ a' = c l)
    exact ⟨a', by rw [ha', hdc c _ hca l]⟩
  choose d' hd' using fun l => existsDerivation_8 ρ hρ (d l) (hreg l)
  have hRegAtEqSubsetAdjoin : ∀ j, ∃ a, ρ a = t j := fun j => (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hxU
  choose y hy using fun i => hRegAtEqSubsetAdjoin (I i)
  have distInProof_13 : ∀ i l, d' l (y i) = if i = l then 1 else 0 := by
    intro i l
    apply hρ
    rw [hd', hy, hdt]
    split_ifs <;> simp
  have hunit : IsUnit (arithmeticEqMvPolynomial d' p) := by
    choose e he hed using fun i => hStalk_3 (t (I i)) (hRegAtEqSubsetAdjoin (I i))
    choose e' heImpl using fun i l => (he i l : ∃ a, ρ a = e i l)
    have mulLeAdd : ∀ i j, ∑ l, e i l * d j (ρ (p l)) = if i = j then 1 else 0 := by
      intro i j
      rw [← hdt i j]
      simp only [hd]
      rw [hed i]
      simp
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
    have h1 := hρ (coreInProof_94.trans (map_one ρ).symm)
    exact IsUnit.of_mul_eq_one_right _ h1
  obtain ⟨hNeInProof, ⟨e, he⟩, ⟨e', heImpl⟩⟩ := hh x hxU
  obtain ⟨hAevalDistinct_3, hDivNeZeroIff⟩ := div_ne_zero_iff.1 hNeInProof
  have hIsUnitEqBy_25 : IsUnit e := by
    refine IsUnit.of_mul_eq_one e' (hρ ?_)
    rw [map_mul, he, heImpl, mul_inv_cancel₀ hNeInProof, map_one]
  have relsInProof : ρ (e * hx0) = h := by
    rw [map_mul, he, hSuccIdentity_3, div_mul_cancel₀ _ hDivNeZeroIff]
  obtain ⟨u, hu, hjacImpl, hvalImpl⟩ := iSupConstZero_2 (V.X.presheaf.stalk x) V.K ρ O' V.dim d' y p (e * hx0)
    hdom distInProof_13 hColHspan hunit (by rw [relsInProof]; exact hAevalDistinct_3) (mapMulAssociatedUnitMulLeft hIsUnitEqBy_25 hStalk_5)
  have hPderivIdentityIdentity_2 : ρ (arithmeticEqMvPolynomial d' u) = arithmeticEqMvPolynomial d fun i => ρ (u i) := pderivIdentity_4 ρ d' d hd' u
  refine ⟨I, d, fun i => ρ (u i), hdt, ?_, ?_, ?_⟩
  ·
    obtain ⟨_, -, hStalk_4⟩ := hκ x hxU
    have hform : PresheafStalkCondition_2 x (κ⁻¹ • ω) :=
      (intermediateFieldInProof_134.2 x κ⁻¹).2 (by rw [inv_mul_eq_div, ← inv_div]; exact hStalk_4)
    obtain ⟨T, c, z, hc, hz, hDimIdentityIdentity⟩ := hform
    choose c' hc' using fun a => (hc a : ∃ a', ρ a' = c a)
    choose z' hz' using fun a i => (hz a i : ∃ a', ρ a' = z a i)
    have hgen : ∀ a : V.X.presheaf.stalk x, ∃ c : Fin V.dim → V.X.presheaf.stalk x,
        KaehlerDifferential.D k V.K (ρ a) =
          ∑ i, ρ (c i) • KaehlerDifferential.D k V.K (ρ (y i)) := by
      intro a
      obtain ⟨c, hc, hca⟩ := hcoord (ρ a) ⟨a, rfl⟩
      choose c' hc' using fun l => (hc l : ∃ a', ρ a' = c l)
      simp only [← hc'] at hca
      exact ⟨c', by simp only [hy]; exact hca⟩
    obtain ⟨s0, hs0⟩ := hx'UInProof_3 k V.K (V.X.presheaf.stalk x) V.dim y hgen T c' z'
    refine ⟨ρ s0, hMinimalPeriod_15 (hdom.1 s0), ?_⟩
    rw [← hMaxSqrtEqMax] at hs0
    simp only [hy] at hs0
    rw [hDimIdentityIdentity]
    have hHzIdentity_3 : ∀ a, z a = fun i => ρ (z' a i) := fun a => funext fun i => (hz' a i).symm
    simp only [← hc', hHzIdentity_3, dimInProof_4, Function.comp_apply]
    exact hs0
  · intro i
    rcases hu i with ⟨l, hl⟩ | ⟨L, hL, hl⟩
    · exact Or.inl ⟨I l, by change ρ (u i) = _; rw [hl, hy]⟩
    · exact Or.inr ⟨L, hL, by change ρ (u i) = _; rw [hl, foldrIdentity_11 ρ d' d hd', relsInProof]⟩
  · apply oneLeValuation_12 hMinimalPeriod_15
    rw [hPderivIdentityIdentity_2] at hjacImpl hvalImpl
    rw [relsInProof] at hvalImpl
    have hu0 : ∀ i, ρ (u i) ≠ 0 := by
      intro i h0
      apply hjacImpl
      unfold arithmeticEqMvPolynomial
      exact Matrix.det_eq_zero_of_row_eq_zero i fun j => by simp [h0]
    have hP : ∏ i, O'.valuation (ρ (u i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => by simpa using hu0 i
    rw [map_div₀, map_mul, map_prod]
    calc (1 : O'.ValueGroup) = (∏ i, O'.valuation (ρ (u i))) * (∏ i, O'.valuation (ρ (u i)))⁻¹ :=
          (mul_inv_cancel₀ hP).symm
      _ ≤ _ := by rw [div_eq_mul_inv]; gcongr
end Arithmetic.CompleteVarieties
