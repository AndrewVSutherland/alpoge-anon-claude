module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.IntegralAt
public import P.EffectiveVojtaInequality.HeightBounds.DualConditionCondition
public import P.EffectiveVojtaInequality.UltrafilterFrames.LogMax
public import P.EffectiveVojtaInequality.VojtaBoundAssembly.NotAlgebraicIndependent
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Derivation2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.AbcStatementPairCondition_3
open Arithmetic Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.HeightBounds AbcStatement NumberField Height MvPolynomial Module Filter

private theorem atTopBoundedDegree {σ : Type} (H : MvPolynomial σ ℤ) :
    ∀ᶠ g in atTop, Bounded g H := by
  filter_upwards [eventually_ge_atTop H.totalDegree,
    eventually_ge_atTop (∑ a ∈ H.support, (H.coeff a).natAbs)] with g h₁ h₂
  exact ⟨h₁, h₂.trans Nat.lt_two_pow_self.le⟩

private theorem mvPolynomialBoundedDegree (σ : Type) [Finite σ] (e : ℕ) :
    {H : MvPolynomial σ ℤ | Bounded e H}.Finite := by
  classical
  let mon : (σ → Fin (e + 1)) → σ →₀ ℕ := fun v => Finsupp.equivFunOnFinite.symm fun i => v i
  have hmonImpl : ∀ H : MvPolynomial σ ℤ, Bounded e H → ∀ a ∈ H.support, ∃ v, mon v = a :=
    fun H hH a ha => ⟨fun i => ⟨a i, Nat.lt_succ_of_le
      ((Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hH.1))⟩,
      Finsupp.ext fun i => by simp [mon]⟩
  have hcoeff : ∀ H : MvPolynomial σ ℤ, Bounded e H → ∀ a, (H.coeff a).natAbs ≤ 2 ^ e :=
    fun H hH a => by
    by_cases ha : a ∈ H.support
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
    · simp [notMem_support_iff.1 ha]
  refine Set.Finite.of_injOn (f := fun H v => H.coeff (mon v))
    (t := Set.univ.pi fun _ => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e)) (fun H hH v _ => ?_)
    (fun H hH H' hHImpl h => ?_) (Set.Finite.pi fun _ => Set.finite_Icc _ _)
  · have := hcoeff H hH (mon v)
    exact abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast this)
  · ext a
    by_cases ha : a ∈ H.support
    · obtain ⟨v, rfl⟩ := hmonImpl H hH a ha
      exact congrFun h v
    by_cases ha' : a ∈ H'.support
    · obtain ⟨v, rfl⟩ := hmonImpl H' hHImpl a ha'
      exact congrFun h v
    rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']

private theorem aevalDistinct_4 {K ι : Type} [Field K] [CharZero K] {x : ι → K}
    (hx : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (y : K) :
    ∃ a b : MvPolynomial ι ℤ, aeval x b ≠ 0 ∧ aeval x b * y = aeval x a := by
  have hle : IntermediateField.adjoin ℚ (Set.range x) ≤
      (Subfield.closure (Set.range x)).toIntermediateField
        fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q :=
    IntermediateField.adjoin_le_iff.2 Subfield.subset_closure
  obtain ⟨r, hr, s, hs, rfl⟩ :=
    Subfield.mem_closure_iff.1 (hle (hx ▸ IntermediateField.mem_top (x := y)))
  have aevalEqEvalEval : ∀ w ∈ Subring.closure (Set.range x), ∃ a : MvPolynomial ι ℤ, aeval x a = w :=
    fun w hw => by
    have : w ∈ Algebra.adjoin ℤ (Set.range x) := by rw [Algebra.adjoin_int]; exact hw
    rwa [Algebra.adjoin_range_eq_range_aeval] at this
  obtain ⟨a, rfl⟩ := aevalEqEvalEval r hr
  obtain ⟨b, rfl⟩ := aevalEqEvalEval s hs
  by_cases hb : aeval x b = 0
  · exact ⟨0, 1, by simp, by simp [hb]⟩
  · exact ⟨a, b, hb, mul_div_cancel₀ _ hb⟩

private theorem valueEqZero_105 {K ι : Type} [Field K] [CharZero K]
    (D : Derivation ℚ K K) {z : ι → K} (hz : ∀ i, D (z i) = 0) {y : K}
    (hy : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range z)) y) : D y = 0 := by
  set L := IntermediateField.adjoin ℚ (Set.range z)
  have hL : ∀ c : L, D (c : K) = 0 := fun ⟨c, hc⟩ => by
    induction hc using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hz i
    | algebraMap q => exact D.map_algebraMap q
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
    | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  have key : ∀ p : Polynomial L,
      D (Polynomial.aeval y p) = Polynomial.aeval y (Polynomial.derivative p) * D y := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.derivative_add, map_add, add_mul]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow,
        IntermediateField.algebraMap_apply, hL c, Polynomial.derivative_monomial,
        Polynomial.aeval_monomial]
      simp only [smul_eq_mul, mul_zero, add_zero, map_mul, map_natCast,
        IntermediateField.algebraMap_apply]
      ring
  have h := key (minpoly L y)
  rw [minpoly.aeval, map_zero] at h
  exact (mul_eq_zero.1 h.symm).resolve_left
    ((minpoly.irreducible hy.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval L y))

private theorem monicEqZero {K ι : Type} [Field K] [CharZero K] {z : ι → K} {y : K}
    (hy : IsAlgebraic (Algebra.adjoin ℚ (Set.range z)) y) :
    ∃ H : MvPolynomial (Option ι) ℤ, H ≠ 0 ∧ aeval (fun o : Option ι => o.elim y z) H = 0 := by
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  by_contra hNeInProof
  have hZImpl : AlgebraicIndependent ℤ fun o : Option ι => o.elim y z :=
    algebraicIndependent_iff.2 fun H hH => by_contra fun h0 => hNeInProof ⟨H, h0, hH⟩
  exact (AlgebraicIndependent.option_iff.1 (hZImpl.extendScalars ℚ)).2 hy

private theorem isAlgebraicAdjoin_12 {K ι : Type} [Field K] [CharZero K] {x : ι → K}
    (hx : IntermediateField.adjoin ℚ (Set.range x) = ⊤) :
    Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range x)) K := by
  refine ⟨fun y => ?_⟩
  obtain ⟨r, hr, s, hs, rfl⟩ :=
    IntermediateField.mem_adjoin_iff_div.1 (hx ▸ IntermediateField.mem_top (x := y))
  by_cases hs0 : s = 0
  · rw [hs0, div_zero]
    exact isAlgebraic_zero
  refine ⟨Polynomial.C ⟨s, hs⟩ * Polynomial.X - Polynomial.C ⟨r, hr⟩, fun h => hs0 ?_, ?_⟩
  · have := congrArg (Polynomial.coeff · 1) h
    simpa using congrArg Subtype.val this
  · simp [mul_div_cancel₀ _ hs0]

private theorem existsAlgebraicIndependentIs (P : Pair) :
    ∃ T : Fin P.n → Fin (P.M + 1), AlgebraicIndependent ℚ (P.x ∘ T) ∧
      ∀ y : P.K, IsAlgebraic (Algebra.adjoin ℚ (Set.range (P.x ∘ T))) y := by
  classical
  have := isAlgebraicAdjoin_12 P.hIntermediateFieldEqTop
  obtain ⟨t, htsImpl, hT⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range P.x)
  have : Finite t := ((Set.finite_range P.x).subset htsImpl).to_subtype
  have := Fintype.ofFinite t
  have hcard : Nat.card t = P.n := by
    refine le_antisymm (not_lt.1 fun h => ?_) ?_
    · let emb : Fin (P.n + 1) → t := fun i => (Finite.equivFin t).symm (Fin.castLE h i)
      have hembImpl : Function.Injective emb := fun i j hij =>
        Fin.castLE_injective h ((Finite.equivFin t).symm.injective hij)
      exact LastSumUnivCastSuccTheory.notAlgebraicIndependent_2 P.aevalEqPolynomial _ (hT.1.comp emb hembImpl)
    · let ev : Derivation ℚ P.K P.K →ₗ[P.K] t → P.K :=
        { toFun := fun D u => D u, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hinj : Function.Injective ev := by
        rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
        intro D hD
        ext y
        exact valueEqZero_105 D (fun u => congrFun hD u)
          (hT.isAlgebraic_field.isAlgebraic y)
      have := Module.Finite.of_basis P.aevalEqPolynomial
      have := LinearMap.finrank_le_finrank_of_injective hinj
      rwa [Module.finrank_eq_card_basis P.aevalEqPolynomial, Fintype.card_fin, Module.finrank_fintype_fun_eq_card,
        ← Nat.card_eq_fintype_card] at this
  choose idx hidx using fun u : t => htsImpl u.2
  let e := (Finite.equivFinOfCardEq hcard).symm
  have hxTImpl : P.x ∘ (idx ∘ e) = Subtype.val ∘ e := funext fun i => hidx (e i)
  refine ⟨idx ∘ e, ?_, fun y => ?_⟩
  · rw [hxTImpl]
    exact hT.1.comp e e.injective
  · rw [hxTImpl, e.surjective.range_comp]
    exact hT.isAlgebraic.isAlgebraic y

private theorem isTranscendenceBasisIdentity (hSpanGtWithLp : DualCondition_2) (fIdentity : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3) {K : Type}
    [Field K] [CharZero K] {n : ℕ} {t : Fin n → K} (ht : IsTranscendenceBasis ℚ t) :
    ∃ b : Basis (Fin n) K (Derivation ℚ K K), ∀ i j, b j (t i) = if i = j then 1 else 0 := by
  have ht' := (DerivationCharZeroTheory.ArithmeticAbelianHeightsCondition_15.isTranscendenceBasisIff t).2 ht
  obtain ⟨D, -, hD⟩ := hSpanGtWithLp K ⊥ n t ht'
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro w hw i
    simpa [DerivationCharZeroTheory.ArithmeticAbelianHeightsCondition_15.sumIdentity_9, hD] using congrArg (fun d => d (t i)) hw
  refine ⟨Basis.mk hli fun d _ => ?_, fun i j => by simp [hD, eq_comm]⟩
  have hd : d - ∑ l, d (t l) • D l = 0 := by
    refine fIdentity K ⊥ K (Fin n) t ht' _ (fun x hx => ?_) fun i => ?_
    · obtain ⟨r, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact Derivation.map_algebraMap _ r
    · simp [hD]
  rw [sub_eq_zero.1 hd]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

private theorem matrixDetIdentity_4 (P : Pair) (b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K))
    (u : Fin P.n → P.K) :
    P.matrixDet u = { P with aevalEqPolynomial := b }.matrixDet u * (b.toMatrix P.aevalEqPolynomial).det := by
  rw [Pair.matrixDet, Pair.matrixDet, ← Matrix.det_mul]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply]
  conv_lhs => rw [← b.sum_toMatrix_smul_self P.aevalEqPolynomial j]
  rw [DerivationCharZeroTheory.ArithmeticAbelianHeightsCondition_15.sumIdentity_9, Finset.sum_div]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

private lemma mvPolynomialIdentity_3 {ι K F : Type} [Field K] [Field F] (z : PointImpl K F) (w : ι → K)
    (hw : ∀ l, w l ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun l ↦ z.val (w l)) P := by
  set hToOverEqSpecIdentity : ι → z.A := fun l ↦ ⟨w l, hw l⟩
  have h1 : (aeval hToOverEqSpecIdentity P : K) = aeval w P := comp_aeval_apply hToOverEqSpecIdentity z.A.subtype.toIntAlgHom P
  have h2 : z.φ (aeval hToOverEqSpecIdentity P) = aeval (fun l ↦ z.φ (hToOverEqSpecIdentity l)) P :=
    comp_aeval_apply hToOverEqSpecIdentity z.φ.toIntAlgHom P
  have hvImpl : ∀ x : z.A, z.val x = z.φ x := fun x ↦ by simp [PointImpl.val]
  refine ⟨h1 ▸ (aeval hToOverEqSpecIdentity P).2, ?_⟩
  rw [← h1, hvImpl, h2]
  exact congrArg (aeval · P) (funext fun l ↦ (hvImpl (hToOverEqSpecIdentity l)).symm)

private lemma algebraMapInProof_2 {K F : Type} [Field K] [Field F] (z : PointImpl K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  simp only [PointImpl.val, hx, hy, mul_mem hx hy, dite_true, ← map_mul]
  rfl

private lemma valuationEqOne {K F : Type} [Field K] [Field F] (z : PointImpl K F) : z.val 1 = 1 := by
  simp only [PointImpl.val, one_mem, dite_true, ← map_one z.φ]
  rfl

private lemma valuationNeZero {K F : Type} [Field K] [Field F] (z : PointImpl K F) {x : K} (hx : x ∈ z.A)
    (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x ≠ 0 := fun h =>
  one_ne_zero (by rw [← valuationEqOne z, ← mul_inv_cancel₀ h0, algebraMapInProof_2 z hx hx', h, zero_mul] : (1 : F) = 0)

theorem fIdentityIsTranscendenceBasisIffIs (hSpanGtWithLp : DualCondition_2) (fIdentity : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3) {G : ℕ → ℕ}
    (hF : PairCardCondition G) : AbcStatementPairCondition_3 := by
  classical
  intro d P B _ u hu hJImpl ε hε
  obtain ⟨T, hind, halg⟩ := existsAlgebraicIndependentIs P
  obtain ⟨b, hb⟩ := isTranscendenceBasisIdentity hSpanGtWithLp fIdentity (hind.isTranscendenceBasis_iff_isAlgebraic.2 ⟨halg⟩)
  let P' : Pair := { P with aevalEqPolynomial := b }
  set c := (b.toMatrix P.aevalEqPolynomial).det with hc
  have hc0 : c ≠ 0 := by
    rw [hc, ← b.det_apply]
    exact (b.isUnit_det P.aevalEqPolynomial).ne_zero
  have hJcImpl : ∀ β, P.matrixDet (u β) = P'.matrixDet (u β) * c :=
    fun β => matrixDetIdentity_4 P b (u β)
  have hJ' : ∀ β, P'.matrixDet (u β) ≠ 0 := fun β h => hJImpl β (by rw [hJcImpl β, h, zero_mul])
  have hquot : ∀ w : P.K, ∀ᶠ g in atTop, QuotOfSize g P.x w := fun w => by
    obtain ⟨a, a', ha', ha⟩ := aevalDistinct_4 P.hIntermediateFieldEqTop w
    exact ((atTopBoundedDegree a).and (atTopBoundedDegree a')).mono
      fun g h => ⟨a, a', h.1, h.2, ha', ha⟩
  have hrel : ∀ l, ∀ᶠ g in atTop, AlgOfSize g (P.x ∘ T) (P.x l) := fun l => by
    obtain ⟨H, hH0, hH⟩ := monicEqZero (halg (P.x l))
    exact (atTopBoundedDegree H).mono fun g h => ⟨H, hH0, h, hH⟩
  have hε' : ∀ᶠ g : ℕ in atTop, 1 / (g + 1 : ℝ) ≤ ε :=
    (eventually_ge_atTop ⌈ε⁻¹⌉₊).mono fun g hg => by
      rw [one_div]
      refine inv_le_of_inv_le₀ hε ?_
      have : (⌈ε⁻¹⌉₊ : ℝ) ≤ g := by exact_mod_cast hg
      linarith [Nat.le_ceil ε⁻¹]
  obtain ⟨g, ⟨hM, hHu_7, boundedDegree_141⟩, hB, hu', hLeCeilIdentity⟩ : ∃ g, (P.M + P.r ≤ g ∧
      (∀ l, AlgOfSize g (P.x ∘ T) (P.x l)) ∧ ∀ j, Bounded g (P.g j)) ∧ Fintype.card B ≤ g ∧
      (∀ β i, QuotOfSize g P.x (u β i)) ∧ 1 / (g + 1 : ℝ) ≤ ε :=
    (((eventually_ge_atTop _).and ((eventually_all.2 hrel).and
      (eventually_all.2 fun j => atTopBoundedDegree (P.g j)))).and ((eventually_ge_atTop _).and
      ((eventually_all.2 fun β => eventually_all.2 fun i => hquot _).and hε'))).exists
  obtain ⟨germInProof_17, -, hMemUnionLeftGt⟩ := hF g P' T B u ⟨hM, hind, hHu_7, boundedDegree_141⟩ (fun i j => hb i j) hB hu' hJ'
  have hS := mvPolynomialBoundedDegree (Fin P.n) (G g)
  let gen : Set P.K := Set.range P.x ∪ {c, c⁻¹} ∪ Set.range (fun β => P'.matrixDet (u β)) ∪
    Set.range (fun β => (P.matrixDet (u β))⁻¹) ∪ Set.range (fun p : B × Fin P.n => u p.1 p.2) ∪
    Set.range (fun p : B × Fin P.n => (u p.1 p.2)⁻¹) ∪
    ((fun H => (aeval (P.x ∘ T) H)⁻¹) '' {H | Bounded (G g) H})
  have hgen : gen.Finite :=
    (((((((Set.finite_range _).union (Set.toFinite _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union (Set.finite_range _)).union (Set.finite_range _)).union (hS.image _))
  refine ⟨germInProof_17 ∪ hgen.toFinset, fun d' hd' => ⟨G (g + d) + d, fun F _ _ hHcoordEachIdentity z hz _ a b' => ?_⟩⟩
  obtain rfl : d' = d := hd'
  have hmem : ∀ y ∈ gen, y ∈ z.A := fun y hy => hz y (Finset.mem_union_right _ (hgen.mem_toFinset.2 hy))
  have hx : ∀ l, P.x l ∈ z.A := fun l => hmem _ (by simp [gen])
  have hCNotMemAdjoin : c ∈ z.A := hmem _ (by simp [gen])
  have hMatrixNeHA : c⁻¹ ∈ z.A := hmem _ (by simp [gen])
  have hMatrixDetIdentity : ∀ β, P'.matrixDet (u β) ∈ z.A := fun β => hmem _
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨β, rfl⟩)))))
  have hJA : ∀ β, P.matrixDet (u β) ∈ z.A := fun β => hJcImpl β ▸ mul_mem (hMatrixDetIdentity β) hCNotMemAdjoin
  have hMatrixDetIdentity_2 : ∀ β, (P.matrixDet (u β))⁻¹ ∈ z.A := fun β => hmem _
    (Or.inl (Or.inl (Or.inl (Or.inr ⟨β, rfl⟩))))
  have hMem_23 : ∀ β i, u β i ∈ z.A := fun β i => hmem _
    (Or.inl (Or.inl (Or.inr ⟨(β, i), rfl⟩)))
  have hUnitsIdentity : ∀ β i, (u β i)⁻¹ ∈ z.A := fun β i => hmem _
    (Or.inl (Or.inr ⟨(β, i), rfl⟩))
  rcases hMemUnionLeftGt F z fun f hf => hz f (Finset.mem_union_left _ hf) with ⟨H, hH0, carrierInProof_20, hH⟩ | hineq
  · exfalso
    obtain ⟨zeroRe_2, hvImpl⟩ := mvPolynomialIdentity_3 z (P.x ∘ T) (fun i => hx (T i)) H
    have hNeInProof : aeval (P.x ∘ T) H ≠ 0 := fun h =>
      hH0 ((hind.restrictScalars (algebraMap ℤ ℚ).injective_int).eq_zero_of_aeval_eq_zero H h)
    exact valuationNeZero z zeroRe_2 (hmem _ (Or.inr ⟨H, carrierInProof_20, rfl⟩)) hNeInProof (hvImpl.trans hH)
  set γ := z.val c
  have hγ : γ ≠ 0 := valuationNeZero z hCNotMemAdjoin hMatrixNeHA hc0
  have hj : ∀ β, γ⁻¹ * z.val (P.matrixDet (u β)) = z.val (P'.matrixDet (u β)) := fun β => by
    rw [hJcImpl β, algebraMapInProof_2 z (hMatrixDetIdentity β) hCNotMemAdjoin, mul_comm, mul_assoc, mul_inv_cancel₀ hγ, mul_one]
  obtain ⟨a', b'', hle⟩ := Arithmetic.V.CharZeroCondition.absoluteValueLogMax F B B (Fin P.n) (Fin P.n) Empty
    (fun β => z.val (P.matrixDet (u β))) (fun β i => z.val (u β i))
    (fun β => z.val (P'.matrixDet (u β))) (fun β i => z.val (u β i)) Empty.elim γ⁻¹ 1 (inv_ne_zero hγ)
    (fun β => valuationNeZero z (hJA β) (hMatrixDetIdentity_2 β) (hJImpl β)) (fun β i => valuationNeZero z (hMem_23 β i) (hUnitsIdentity β i) (hu β i))
    (fun w μ hμ _ β => ⟨β, fun i' => ⟨i', rfl⟩, by
      rw [hj β, Nat.cast_one, one_mul]
      exact le_mul_of_one_le_left (w.nonneg _) hμ, fun _ => by
      rw [hj β]
      exact le_mul_of_one_le_left (w.nonneg _) hμ⟩) a b'
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Nat.cast_one, mul_one] at hle
  have hHeightBound := hineq a' b''
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by
    have := NumberField.discr_ne_zero F
    exact_mod_cast Int.one_le_abs this)
  have hH : 0 ≤ logHeight fun i => z.val (P.x i) := logHeight_nonneg _
  have hLogHeightEqMulNonneg : 1 / (g + 1 : ℝ) * logHeight (fun i => z.val (P.x i)) ≤ ε * logHeight fun i => z.val (P.x i) :=
    mul_le_mul_of_nonneg_right hLeCeilIdentity hH
  subst hHcoordEachIdentity
  show _ ≤ _ + (_ + _) * _
  nlinarith [hle, hHeightBound, hLogHeightEqMulNonneg, hL, (Nat.cast_nonneg (finrank ℚ F) : (0 : ℝ) ≤ _)]

end Corollaries.LogCotangent.AbcStatementPairCondition_3
