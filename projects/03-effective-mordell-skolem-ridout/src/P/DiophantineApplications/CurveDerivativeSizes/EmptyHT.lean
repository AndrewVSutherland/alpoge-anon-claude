module
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition7

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement

private lemma unfoldPointEq_3 {L F : Type} [Field L] [Field F] (z : PointImpl L F) (a : z.A) :
    z.val a = z.φ a := by
  unfold PointImpl.val
  split_ifs with h
  · rfl
  · exact absurd a.2 h

private lemma mvPolynomialIdentity_361 {F L E σ : Type} [Field F] [Field L] [Field E]
    [Algebra F E] (z : PointImpl L F) (v : σ → E) (p : MvPolynomial σ z.A) :
    MvPolynomial.aeval v (onePointZMod_6 z (MvPolynomial.map z.A.subtype p)) =
      MvPolynomial.eval₂ ((algebraMap F E).comp z.φ) v p := by
  rw [onePointZMod_6, MvPolynomial.support_map_of_injective _ Subtype.val_injective, map_sum,
    MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.coeff_map]
  erw [unfoldPointEq_3 z]
  rfl

private lemma laurentSeriesIdentity_5 {R R' : Type} [CommSemiring R] [CommSemiring R'] (φ : R →+* R')
    (g : PowerSeries R) :
    PowerSeries.map φ (PowerSeries.derivative (R := R) g) =
      PowerSeries.derivative (R := R') (PowerSeries.map φ g) := by
  ext n
  simp [PowerSeries.coeff_derivative, PowerSeries.coeff_map]

private lemma finset_sum_derivation_apply {k L ι : Type} [Field k] [Field L] [Algebra k L]
    (d : ι → Derivation k L L) (s : Finset ι) (f : L) :
    (∑ j ∈ s, d j) f = ∑ j ∈ s, d j f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, Derivation.add_apply, ih]

section Flow
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {𝓑 : MatrixIsSymmHermiteHermiteData F K}
  {y : K} {H : ℝ} {q : 𝓑.CardCarrier → pointsImpl F K} {P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ Empty)}
  {z : PointImpl P.L F}

private lemma unfoldMulMemMem {j : 𝓑.CardCarrier} (hq : MvPolynomialLenData 𝓑 y H (q j)) (b : 𝓑.CardCarrier) :
    𝓑.s b ∈ (q j).1 := by
  have ht := (hq.2.2 𝓑.t (Or.inl rfl)).1
  have hd := (hq.2.2 (𝓑.dual b.1) (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  exact mul_mem (pow_mem ht _) hd

private lemma aevalIffMemSubring (hq : ∀ j, MvPolynomialLenData 𝓑 y H (q j)) (hn : ConstAlgebraMapClosedNData 𝓑 q)
    (hz : DerivationPointPointsErrData P z (Sum.elim q Empty.elim)) (a : 𝓑.CardCarrier) {f : P.L} (hf : f ∈ z.A) :
    aevalIff_8 P a f ∈ z.A := by
  have hmem : ∀ j b, P.x (.inl j) (𝓑.s b) ∈ z.A ∧
      z.val (P.x (.inl j) (𝓑.s b)) = valueImpl (q j) (𝓑.s b) :=
    fun j b => hz.mem (.inl j) _ (unfoldMulMemMem (hq j) b)
  let MA : Matrix 𝓑.CardCarrier 𝓑.CardCarrier z.A := Matrix.of fun j b => ⟨_, (hmem j b).1⟩
  have hM : (Matrix.of fun j b => inlIdentity P (.inl j) b) = z.A.subtype.mapMatrix MA := by
    ext j b
    rfl
  have hdetImpl : (Matrix.of fun j b => inlIdentity P (.inl j) b).det = (MA.det : P.L) := by
    rw [hM, ← RingHom.map_det]
    rfl
  have hvalImpl : z.val (MA.det : P.L) ≠ 0 := by
    rw [unfoldPointEq_3, RingHom.map_det]
    convert hn.2.2 using 2
    ext j b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, MA]
    rw [← unfoldPointEq_3 z]
    exact (hmem j b).2
  have hinv : ((MA.det : P.L))⁻¹ ∈ z.A := hz.inv _ MA.det.2 hvalImpl
  have hentry : ∀ a' j, (Matrix.of fun j b => inlIdentity P (.inl j) b)⁻¹ a' j ∈ z.A := by
    intro a' j
    rw [Matrix.inv_def, hdetImpl, Ring.inverse_eq_inv', hM, ← RingHom.map_adjugate]
    exact mul_mem hinv (MA.adjugate a' j).2
  rw [aevalIff_8, finset_sum_derivation_apply]
  refine sum_mem fun j _ => ?_
  rw [Derivation.smul_apply, smul_eq_mul]
  exact mul_mem (hentry a j) (hz.intermediateFieldAlgebraicNumbers _ f hf)

private abbrev subringMvPolynomial_22 (z : PointImpl P.L F) : Subring (MvPolynomial 𝓑.CardCarrier P.L) :=
  (MvPolynomial.map (σ := 𝓑.CardCarrier) z.A.subtype).range

omit [NumberField F] in
private lemma coeffMembership_16 {p : MvPolynomial 𝓑.CardCarrier P.L} (hp : p ∈ subringMvPolynomial_22 z)
    (β : 𝓑.CardCarrier →₀ ℕ) : p.coeff β ∈ z.A := by
  obtain ⟨r, rfl⟩ := hp
  rw [MvPolynomial.coeff_map]
  exact (r.coeff β).2

omit [NumberField F] in
private lemma mvPolynomialMembership_60 {c : P.L} (hc : c ∈ z.A) :
    (MvPolynomial.C c : MvPolynomial 𝓑.CardCarrier P.L) ∈ subringMvPolynomial_22 z :=
  ⟨MvPolynomial.C ⟨c, hc⟩, by rw [MvPolynomial.map_C]; rfl⟩

private lemma mvPolynomialMembership_25 (hq : ∀ j, MvPolynomialLenData 𝓑 y H (q j)) (hn : ConstAlgebraMapClosedNData 𝓑 q)
    (hz : DerivationPointPointsErrData P z (Sum.elim q Empty.elim)) {p : MvPolynomial 𝓑.CardCarrier P.L}
    (hp : p ∈ subringMvPolynomial_22 z) : mvPolynomialCardCarrier_2 P p ∈ subringMvPolynomial_22 z := by
  rw [mvPolynomialCardCarrier_2]
  refine sum_mem fun a _ => mul_mem ⟨MvPolynomial.X a, MvPolynomial.map_X _ _⟩ ?_
  refine sum_mem fun β _ => ?_
  have hc := aevalIffMemSubring hq hn hz a (coeffMembership_16 hp β)
  exact ⟨MvPolynomial.monomial β ⟨_, hc⟩, by rw [MvPolynomial.map_monomial]; rfl⟩

private lemma coeffMemMvPolynomial (hq : ∀ j, MvPolynomialLenData 𝓑 y H (q j)) (hn : ConstAlgebraMapClosedNData 𝓑 q)
    (hz : DerivationPointPointsErrData P z (Sum.elim q Empty.elim)) {f : P.L} (hf : f ∈ z.A) (m : ℕ) :
    coeffImpl P f m ∈ subringMvPolynomial_22 z := by
  have hiterImpl : ∀ n, (mvPolynomialCardCarrier_2 P)^[n] (MvPolynomial.C f) ∈ subringMvPolynomial_22 z := by
    intro n
    induction n with
    | zero => exact mvPolynomialMembership_60 hf
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact mvPolynomialMembership_25 hq hn hz ih
  have hfac : ((m.factorial : P.L))⁻¹ ∈ z.A := by
    have h := (hz.const ((m.factorial : F))⁻¹).1
    rwa [map_inv₀, map_natCast] at h
  rw [coeffImpl, MvPolynomial.smul_eq_C_mul]
  exact mul_mem (mvPolynomialMembership_60 hfac) (hiterImpl m)

private lemma powerSeriesIdentity_2 (hq : ∀ j, MvPolynomialLenData 𝓑 y H (q j)) (hn : ConstAlgebraMapClosedNData 𝓑 q)
    (hz : DerivationPointPointsErrData P z (Sum.elim q Empty.elim))
    (T : P.L →+* PowerSeries (MvPolynomial 𝓑.CardCarrier P.L))
    (hT : ∀ f m, PowerSeries.coeff m (T f) = coeffImpl P f m) :
    ∃ T' : z.A →+* PowerSeries (MvPolynomial 𝓑.CardCarrier z.A), ∀ f : z.A,
      PowerSeries.map (MvPolynomial.map z.A.subtype) (T' f) = T f := by
  classical
  set Φ : PowerSeries (MvPolynomial 𝓑.CardCarrier z.A) →+* PowerSeries (MvPolynomial 𝓑.CardCarrier P.L) :=
    PowerSeries.map (MvPolynomial.map z.A.subtype)
  have hinj : Function.Injective Φ :=
    PowerSeries.map_injective _ (MvPolynomial.map_injective _ Subtype.val_injective)
  have hrange : ∀ f : z.A, (T.comp z.A.subtype) f ∈ Φ.range := by
    intro f
    have hm : ∀ m, coeffImpl P f m ∈ subringMvPolynomial_22 z := coeffMemMvPolynomial hq hn hz f.2
    refine ⟨PowerSeries.mk fun m => (hm m).choose, ?_⟩
    ext m : 1
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, (hm m).choose_spec]
    exact (hT f m).symm
  let e := RingEquiv.ofLeftInverse (Function.leftInverse_invFun hinj)
  refine ⟨e.symm.toRingHom.comp ((T.comp z.A.subtype).codRestrict Φ.range hrange), fun f => ?_⟩
  have h := congrArg Subtype.val (e.apply_symm_apply ⟨_, hrange f⟩)
  rw [RingEquiv.ofLeftInverse_apply] at h
  exact h

end Flow

theorem emptyHT : NumberFieldCardCarrierCondition_13 := by
  intro hT F K _ _ _ _ 𝓑 y H q P z hq hn hz v
  obtain ⟨⟨T, isPreconnectedInProof_12, argumentInProof⟩, -⟩ := hT F K 𝓑 Empty P
  obtain ⟨T', hT'⟩ := powerSeriesIdentity_2 hq hn hz T isPreconnectedInProof_12
  set ev : MvPolynomial 𝓑.CardCarrier z.A →+* AlgebraicClosure F :=
    MvPolynomial.eval₂Hom ((algebraMap F (AlgebraicClosure F)).comp z.φ) v
  refine ⟨(PowerSeries.map ev).comp T', fun f m => ?_, fun f => ?_⟩
  · rw [RingHom.comp_apply, PowerSeries.coeff_map, ← isPreconnectedInProof_12, ← hT', PowerSeries.coeff_map,
      mvPolynomialIdentity_361]
    rfl
  · have hfl : ∀ a, aevalIff_8 P a (f : P.L) ∈ z.A := fun a => aevalIffMemSubring hq hn hz a f.2
    refine ⟨hfl, ?_⟩
    have hPowerSeriesIdentity_28 : ∀ g, PowerSeries.derivative (R := MvPolynomial 𝓑.CardCarrier P.L) (T g) =
        ∑ a, PowerSeries.C (MvPolynomial.X a) * T (aevalIff_8 P a g) := argumentInProof
    have hinj : Function.Injective (PowerSeries.map
        (MvPolynomial.map (σ := 𝓑.CardCarrier) z.A.subtype)) :=
      PowerSeries.map_injective _ (MvPolynomial.map_injective _ Subtype.val_injective)
    have hpre : PowerSeries.derivative (R := MvPolynomial 𝓑.CardCarrier z.A) (T' f) =
        ∑ a, PowerSeries.C (MvPolynomial.X a) * T' ⟨_, hfl a⟩ := by
      apply hinj
      rw [laurentSeriesIdentity_5, hT', hPowerSeriesIdentity_28, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, PowerSeries.map_C, MvPolynomial.map_X, hT']
    rw [RingHom.comp_apply, ← laurentSeriesIdentity_5, hpre, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, PowerSeries.map_C, RingHom.comp_apply]
    simp [ev]

end Corollaries.Curves
