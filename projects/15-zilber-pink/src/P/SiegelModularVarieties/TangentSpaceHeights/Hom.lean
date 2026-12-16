import P.SiegelModularVarieties.TangentSpaceHeights.ArtinLSeries

set_option autoImplicit false
noncomputable section
namespace MixedSiegelBounds.ThetaHeightBounds
open SiegelModularVarieties.IntegralClosureBounds MvPolynomial
open SiegelOptimalBounds (ContainsSpecialLinearImpl iteratedTower Le)
variable {ι σ F : Type} [Fintype ι]

theorem cardBound_8 {f : MvPolynomial ι ℤ} {D : ℕ} (h : f.totalDegree ≤ D) : f.support.card ≤ (D + 1) ^ Fintype.card ι := by
  classical
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (D + 1)) (fun μ : ι →₀ ℕ => ⇑μ)
    (fun μ hμ => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le
      (((monomial_le_degreeOf i hμ).trans (degreeOf_le_totalDegree f i)).trans h))))
    fun _ _ _ _ e => DFunLike.coe_injective e).trans_eq (by simp)
theorem degreeEqN_2 {f : MvPolynomial ι ℤ} {D : ℕ} (h : f.totalDegree ≤ D) {μ} (hμ : μ ∈ f.support) : ∑ i, μ i ≤ D :=
  ((Finsupp.sum_fintype μ (fun _ e => e) fun _ => rfl).ge.trans (le_totalDegree hμ)).trans h
def hom (D : ℕ) (f : MvPolynomial ι ℤ) : MvPolynomial (Option ι) ℤ :=
  ∑ μ ∈ f.support, C (f.coeff μ) * (X none ^ (D - ∑ i, μ i) * ∏ i, X (some i) ^ μ i)
theorem mvPolynomialIdentity_38 [Field F] (l : F) (x : ι → F) {f : MvPolynomial ι ℤ} {D : ℕ} (h : f.totalDegree ≤ D) :
    aeval (fun o : Option ι => o.elim l fun i => l * x i) (hom D f) = l ^ D * aeval x f := by
  conv_rhs => rw [f.as_sum]
  rw [hom, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (degreeEqN_2 h hμ)
  simp only [aevalEqAlgebraMap_8, map_mul, map_pow, map_prod, aeval_C, aeval_X, Option.elim, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Nat.add_sub_cancel_left]
  ring
theorem submoduleCard_19 {f : MvPolynomial ι ℤ} {D : ℕ} {B : ℝ} (h : submoduleInProof_10 f D B) :
    submoduleInProof_10 (hom D f) D (((D + 1) ^ Fintype.card ι : ℕ) * B) := by
  obtain ⟨h1, h2⟩ := subgroupInProof_6.valuationEqOne_3 _ f D B h
  refine (submoduleInProof_10.mprInProof _ (B := B) fun μ hμ t ρ r1 r2 => ?_).mono le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (cardBound_8 h1)) h.valueNonneg_3)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (degreeEqN_2 h1 hμ)
  simp only [map_mul, map_pow, map_prod, aeval_X, norm_mul, norm_pow, norm_prod, Nat.add_sub_cancel_left, eq_intCast,
    map_intCast, Complex.norm_intCast]
  rw [add_comm, pow_add, ← Finset.prod_pow_eq_pow_sum]
  have := h.valueNonneg_3
  gcongr
  exacts [h2 μ, r2 _, r2 _]

omit [Fintype ι] in
theorem finrankLeCard_3 {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (a : ι → L) {n : ℕ}
    (h : ∀ j, ∃ p : Polynomial L, p ≠ 0 ∧ p.natDegree ≤ n ∧ (∀ k, p.coeff k ∈ Set.range (algebraMap K L)) ∧ p.eval (a j) = 0)
    (s : Finset ι) : Module.finrank K (IntermediateField.adjoin K (a '' s)) ≤ n ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty]; simp
  | insert j s hj ih =>
    obtain ⟨p, p0, d, c, e⟩ := h j
    obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts p).1 ((Polynomial.lifts_iff_coeff_lifts p).2 c)
    rw [Polynomial.eval_map_algebraMap] at e
    rw [Polynomial.natDegree_map] at d
    rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, IntermediateField.adjoin_union,
      Finset.card_insert_of_notMem hj, pow_succ']
    refine (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ ih)
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ e) (by rintro rfl; simp at p0)).trans d

variable [Fintype σ] [Field F] [CharZero F] {Y Z : ℕ} {z : ι → F} {I : σ → ι} {P : ι → MvPolynomial (Option σ) ℤ}

theorem aevalEqZero_8 [IsAlgClosed F] (h : HasDerivAtCondition Y Z z I P) (hY : ContainsSpecialLinearImpl Y) (m : Fintype.card ι ≤ Y) (hZImpl : iteratedTower 20 Y ≤ Z) :
    ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ζ : ι → L), IsTranscendenceBasis ℚ (ζ ∘ I) ∧
      (∀ f : MvPolynomial ι ℤ, aeval ζ f = 0 → aeval z f = 0) ∧ ∀ f, subringInProof_5 Y f → aeval z f = 0 → aeval ζ f = 0 := by
  classical
  obtain ⟨L, _, _, _, T, hT⟩ : ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : σ → L),
      IsTranscendenceBasis ℚ T := by
    obtain ⟨L, _, _, i, T, h⟩ := hMap_9.nMembership_2 ℚ (Fintype.card σ)
    exact ⟨L, _, algebraRat.charZero L, i, _, by convert h.comp_equiv (Fintype.equivFin σ); exact Subsingleton.elim _ _⟩
  obtain ⟨ev, logHeightLeFinrank⟩ := (submoduleInProof_66.canonicalHeights_2 _ L T hT F).1 (z ∘ I)
  have vj : ∀ f, val ev (mvPolynomialInProof_8 T f) = mvPolynomialInProof_8 (z ∘ I) f := fun f => by
    rw [aevalIdentity_32, mvPolynomialIdentity_3 ev (aMembershipSubringMembershipMem T), funext logHeightLeFinrank]; rfl
  have d1 : ∀ j, 1 ≤ (U (P j)).natDegree := fun j => Nat.pos_of_ne_zero fun e => h.sep j (by
    rw [aevalEqEval_15, pderivEqPolynomial_2, Polynomial.derivative_of_natDegree_zero e, Polynomial.eval₂_zero])
  have LatticeSubmoduleCondition : ∀ j, U (P j) ≠ 0 := fun j e => by have := d1 j; simp [e] at this
  let l : ι → MvPolynomial σ ℤ := fun j => (U (P j)).leadingCoeff
  have sl : ∀ j, subringInProof_5 Y (l j) := fun j => submoduleCoeff (h.sz j) _
  have mvPolynomialInProof_15 : ∀ j, mvPolynomialInProof_8 (z ∘ I) (l j) ≠ 0 := fun j e => Polynomial.leadingCoeff_ne_zero.2 (LatticeSubmoduleCondition j)
    (h.ind _ ((sl j).mono ((SiegelOptimalBounds.xBound 20 Y).trans hZImpl)) e)
  have locInProof_64 : ∀ j, mvPolynomialInProof_8 T (l j) ≠ 0 := fun j e => mvPolynomialInProof_15 j (by rw [← vj, e, valueEqZero_2])
  have finsuppAntidiagIffDegree := fun j => Polynomial.monic_integralNormalization (LatticeSubmoduleCondition j)
  have sumSubDistribSubEqAddNegGt : ∀ j, ((U (P j)).integralNormalization.map (mvPolynomialInProof_8 T)).natDegree = (U (P j)).natDegree := fun j =>
    ((finsuppAntidiagIffDegree j).natDegree_map _).trans Polynomial.natDegree_integralNormalization
  choose a monotoneIterateOfIdLeAckLe a1 a2 using fun j => (submoduleInProof_66.canonicalHeights_2 _ L T hT F).2 ev _ (mvPolynomialInProof_8 (z ∘ I) (l j) * z j) ((finsuppAntidiagIffDegree j).map (mvPolynomialInProof_8 T))
    (fun k => hMap_9.coeffEqSupport_3 _ (aMembershipSubringMembershipMem T) _ k) (by
      simp only [Polynomial.coeff_map, vj, (finsuppAntidiagIffDegree j).natDegree_map]
      rw [← Polynomial.eval₂_eq_sum_range, Polynomial.integralNormalization_eval₂_leadingCoeff_mul (d1 j)]
      exact mul_eq_zero_of_right _ ((aevalEqEval_15 (z ∘ elimIdentity_3 I j) _).symm.trans (h.root j)))
  have ha : ∀ j, HsImpl T (a j) Y (2 ^ (Y + Y * Y)) := fun j => (natDegreeInProof_9 (powBoundInProof (Y * Y)) ((finsuppAntidiagIffDegree j).map (mvPolynomialInProof_8 T)) (a1 j) fun k hk => by
    rw [sumSubDistribSubEqAddNegGt] at hk ⊢
    have := natDegreeLeD (h.sz j)
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_lt hk
    rw [Polynomial.coeff_map, Polynomial.integralNormalization_coeff_ne_natDegree hk.ne,
      show (U (P j)).natDegree - 1 - k = i by omega, show (U (P j)).natDegree - k = i + 1 by omega]
    exact HsImpl.starRingEndEqPadicAlgCl (((submoduleCoeff (h.sz j) k).mul ((sl j).pow i)).mono (le_of_eq (by ring)) (by
      rw [← pow_succ']; exact ((Bd.evalEqSuccAbove Y).pow (by omega)).2))).mono le_rfl
    ((Bd.contDiffAtEqFderiv_2 ((sumSubDistribSubEqAddNegGt j).trans_le (natDegreeLeD (h.sz j)))).mul (Bd.evalEqSuccAbove _)).2
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ι → L, ∀ j, a j = mvPolynomialInProof_8 T (l j) * ζ j := ⟨fun j => a j / mvPolynomialInProof_8 T (l j), fun j =>
    (mul_div_cancel₀ _ (locInProof_64 j)).symm⟩
  have eT : ζ ∘ I = T := funext fun s => by
    have := a1 (I s)
    rw [Polynomial.eval_map, hζ, Polynomial.integralNormalization_eval₂_leadingCoeff_mul (d1 _)] at this
    have := (aevalEqEval_15 (fun o => o.elim (ζ (I s)) T) _).trans ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (locInProof_64 _)))
    rw [h.free, map_sub, aeval_X, aeval_X] at this
    exact sub_eq_zero.1 this
  have evalIdentity : ∀ j, mvPolynomialInProof_8 T (∏ i, l i) * ζ j = mvPolynomialInProof_8 T (∏ i ∈ Finset.univ.erase j, l i) * a j := fun j => by
    rw [hζ, ← mul_assoc, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  have hl : ∀ s : Finset ι, HsImpl T (mvPolynomialInProof_8 T (∏ i ∈ s, l i)) (Y * Y) (2 ^ (Y * Y)) := fun s => by
    rw [map_prod]
    exact (HsImpl.inlMemInr s fun i _ => HsImpl.starRingEndEqPadicAlgCl (sl i)).mono (Nat.mul_le_mul_right Y (s.card_le_univ.trans m))
      ((Bd.evalEqSuccAbove Y).pow (s.card_le_univ.trans m)).2
  let b : Option ι → L := fun o => o.elim (mvPolynomialInProof_8 T (∏ i, l i)) fun j => mvPolynomialInProof_8 T (∏ i, l i) * ζ j
  have hb : ∀ o, HsImpl T (b o) (Y * Y + Y) (2 ^ (Y * Y + (Y + Y * Y))) := Option.rec ((hl _).mono (by omega)
    ((Bd.evalEqSuccAbove _).le (by omega))) fun j => (show b (some j) = _ from evalIdentity j) ▸ ((hl _).mul (ha j)).mono le_rfl (pow_add _ _ _).ge
  have key : ∀ (f : MvPolynomial ι ℤ) D, f.totalDegree ≤ D →
      val ev (aeval b (hom D f)) = mvPolynomialInProof_8 (z ∘ I) (∏ i, l i) ^ D * aeval z f := fun f D d => by
    rw [mvPolynomialIdentity_3 ev fun o => (hb o).aMembership, ← mvPolynomialIdentity_38 _ _ d]
    congr 2
    refine funext (Option.rec (vj _) fun j => (congrArg _ (evalIdentity j)).trans ?_)
    rw [algebraMapInProof_2 ev (hl _).aMembership (monotoneIterateOfIdLeAckLe j), vj, a2, ← mul_assoc, ← map_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    rfl
  refine ⟨L, _, ‹_›, ‹_›, ζ, eT ▸ hT, fun f e => ?_, fun f s e => ?_⟩
  · have := key f _ le_rfl
    rw [mvPolynomialIdentity_38 _ _ le_rfl, e, mul_zero, valueEqZero_2, map_prod] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => mvPolynomialInProof_15 i))
  have d := (subgroupInProof_6.valuationEqOne_3 _ _ _ _ s).1
  have := hT.isAlgebraic_field
  have : FiniteDimensional (submoduleMatrix_5 T) (IntermediateField.adjoin (submoduleMatrix_5 T) (a '' (Finset.univ : Finset ι))) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have castRingHomIdentity_4 : ∀ f, mvPolynomialInProof_8 T f ∈ IntermediateField.adjoin (submoduleMatrix_5 T) (a '' (Finset.univ : Finset ι)) := fun f =>
    IntermediateField.algebraMap_mem _ (⟨_, aevalMemAdjoin _ (intermediateFieldSubsetAdjoinMem T) f⟩ : submoduleMatrix_5 T)
  have b1Impl : Le 20 Y (Y ^ Fintype.card ι * ((Y * Y + Y) * Y)) := by with_reducible_and_instances repeat' first | exact .subInProof_2 le_rfl | exact .subInProof_2 ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .lit (by omega)
  have b2Impl : Le 20 Y (Y ^ Fintype.card ι * ((Y + 1) * Y + Y + (Y * Y + (Y + Y * Y)) * Y + 1)) := by with_reducible_and_instances repeat' first | exact .subInProof_2 le_rfl | exact .subInProof_2 ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .mvPolynomialOfNat (by omega)
  have := ForAllDataInProof.star _ L T hT F ev _ _ ((Y + 1) * Y + Y + (Y * Y + (Y + Y * Y)) * Y) (Y ^ Fintype.card ι) Z
    (indepInProof_5 h.ind logHeightLeFinrank) ((HsImpl.comp (submoduleCard_19 s) (powBoundInProof _) hb).mono le_rfl (by
      rw [Nat.cast_pow]; exact ((((Bd.contDiffAtEqFderiv_2 le_rfl).pow m).mul (Bd.evalEqSuccAbove Y)).mul ((Bd.evalEqSuccAbove _).pow le_rfl)).2))
    ((minpolyLeFinrank (aevalMemAdjoin _ (Option.rec (castRingHomIdentity_4 _) fun j => (show b (some j) = _ from evalIdentity j) ▸ mul_mem (castRingHomIdentity_4 _)
      (IntermediateField.subset_adjoin _ _ (Set.mem_image_of_mem a (Finset.mem_univ j)))) _)).trans
      (finrankLeCard_3 a (fun j => ⟨_, ((finsuppAntidiagIffDegree j).map (mvPolynomialInProof_8 T)).ne_zero, (sumSubDistribSubEqAddNegGt j).trans_le (natDegreeLeD (h.sz j)),
        fun k => ⟨⟨_, hMap_9.coeffEqSupport_3 (submoduleMatrix_5 T) (intermediateFieldSubsetAdjoinMem T) _ k⟩, rfl⟩, a1 j⟩) _))
    ((b1Impl hY).trans hZImpl) ((b2Impl hY).trans hZImpl) (by rw [key f Y d, e, mul_zero])
  rw [mvPolynomialIdentity_38 _ _ d, map_prod] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => locInProof_64 i))

end MixedSiegelBounds.ThetaHeightBounds
