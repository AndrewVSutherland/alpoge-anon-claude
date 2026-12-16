module
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.LamMatrixDetCondition
public import P.EffectiveFaltingsCosets.IntegralSpecialisations.GenGenIdentity
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.CoeffConditionMemSubmodule
public import P.EffectiveVojtaInequality.SizeCalculusRules.GenEqAeval
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.ExistsLogHeightMvPolynomial

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.GCondition_4.FramesImpl
open NumberField Height Module MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm GPointConditionCondition

variable {γ k : Type} [Fintype γ] [Field k] [CharZero k] {r : ℕ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {Y : Type} [Fintype Y] {n : ℕ}

abbrev CardCarrier (γ : Type) (r : ℕ) (Y : Type) (n : ℕ) : Type := (γ ⊕ Fin (r + 1)) ⊕ (Y × Fin n)

def finrankEqLogHeight (c : γ → k) (ξ : Fin (r + 1) → K) (y : Y → Fin n → K) : CardCarrier γ r Y n → K :=
  Sum.elim (Sum.elim (fun j => algebraMap k K (c j)) ξ) fun p => y p.1 p.2

def vEqAlgebraicIndependent (U : Finset γ) (T : Finset (Fin (r + 1))) (Y : Type) (n : ℕ) : Finset (CardCarrier γ r Y n) :=
  (U.disjSum T).map ⟨Sum.inl, Sum.inl_injective⟩

def cardLead (U : Finset γ) (T : Finset (Fin (r + 1))) (Y : Type) (n : ℕ) : U ⊕ T ≃ vEqAlgebraicIndependent U T Y n :=
  Equiv.ofBijective (fun a => ⟨.inl (Sum.map Subtype.val Subtype.val a), by cases a <;> simp [vEqAlgebraicIndependent]⟩) (by
    constructor
    · intro a b h
      have h' := congrArg Subtype.val h
      cases a <;> cases b <;>
        simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h' <;>
        first | exact absurd h' id | (congr 1; exact Subtype.ext h')
    · rintro ⟨x, hx⟩
      simp only [vEqAlgebraicIndependent, Finset.mem_map, Finset.mem_disjSum, Function.Embedding.coeFn_mk] at hx
      obtain ⟨x, (⟨j, hj, rfl⟩ | ⟨t, ht, rfl⟩), rfl⟩ := hx
      · exact ⟨.inl ⟨j, hj⟩, rfl⟩
      · exact ⟨.inr ⟨t, ht⟩, rfl⟩)

variable {c : γ → k} {ξ : Fin (r + 1) → K} {U : Finset γ} {T : Finset (Fin (r + 1))}

theorem cardLeadEqDep (y : Y → Fin n → K) (a : U ⊕ T) :
    finrankEqLogHeight c ξ y (cardLead U T Y n a) = depInProof_14 c U ξ T a := by
  cases a <;> rfl

theorem depIdentity_92 (y : Y → Fin n → K) :
    (fun t : vEqAlgebraicIndependent U T Y n => finrankEqLogHeight c ξ y t) = depInProof_14 c U ξ T ∘ (cardLead U T Y n).symm := by
  funext t
  obtain ⟨a, rfl⟩ := (cardLead U T Y n).surjective t
  simp [cardLeadEqDep]

private theorem boundedDegreeRename {g : ℕ} {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ} (h : Bounded g P) : Bounded g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa [coeff_rename_mapDomain f hf] using h.2

theorem algOfSizeIff {g : ℕ} {τ τ' R : Type} [CommRing R] {v : τ → R} (e : τ' ≃ τ) {x : R}
    (h : AlgOfSize g v x) : AlgOfSize g (v ∘ e) x := by
  obtain ⟨H, h0, hb, he⟩ := h
  have hf : Function.Injective (Option.map e.symm) := Option.map_injective e.symm.injective
  refine ⟨rename (Option.map e.symm) H, fun h => h0 (rename_injective _ hf (by simpa using h)),
    boundedDegreeRename hf hb, ?_⟩
  have hc : (fun o : Option τ' => o.elim x (v ∘ e)) ∘ Option.map e.symm = fun o => o.elim x v := by
    funext o
    cases o <;> simp
  rw [aeval_rename, hc, he]

theorem isAlgebraicIntermediateField_13 {τ : Type} {v : τ → K} (hvImpl : AlgebraicIndependent ℚ v) {e : ℕ} {x : K}
    (hx : AlgOfSize e v x) : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range v)) x := by
  obtain ⟨mNePolynomial, hp0, hpx⟩ := SizeCalculus.SumAlgEquivComapDomainInlSumElimTheory.isAlgebraicIntermediateField hvImpl hx
  let f : Algebra.adjoin ℚ (Set.range v) →+* IntermediateField.adjoin ℚ (Set.range v) :=
    (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range v))).toRingHom
  have hf : Function.Injective f := Subalgebra.inclusion_injective _
  refine ⟨mNePolynomial.map f, (Polynomial.map_ne_zero_iff hf).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hpx
  convert hpx using 2
  exact RingHom.ext fun _ => rfl

private theorem sumIdentity_9 {β : Type} (d : β → Derivation ℚ K K) (s : Finset β) (a : β → K) (x : K) :
    (∑ b ∈ s, a b • d b) x = ∑ b ∈ s, a b * d b x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, ih, Derivation.smul_apply, smul_eq_mul]

private theorem valuationEqOne {F : Type} [Field F] (z : PointImpl K F) : z.val 1 = 1 := by
  rw [PointImpl.val, dif_pos z.A.one_mem]
  exact map_one z.φ

variable {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : LogForms ρ} {o : Fin (r + 1)}

theorem algebraMapEqMatrixDependent {G : ℕ → ℕ} (hL : SizeCalculus.ModelCondition G) (hG : ValuationCondition G) {Φ : ω.DerivDerivationVolumeMinorData o ξ}
    (hT : Φ.n = T.card) (hind : AlgebraicIndependent ℚ (depInProof_14 c U ξ T)) (y : Y → Fin Φ.n → K)
    (hy0 : ∀ f m, y f m ≠ 0) {m : ℕ}
    (hm : Fintype.card (CardCarrier γ r Y Φ.n) + 2 ≤ m)
    (heightLeFinrank : ∀ i, AlgOfSize m (depInProof_14 c U ξ T) (finrankEqLogHeight c ξ y i)) :
    ∃ (P : AbcStatement.Pair) (submoduleSize : Fin P.n → Fin (P.M + 1)) (emb : P.K →+* K) (e : Fin P.n ≃ U ⊕ T)
      (u : Y → Fin P.n → P.K) (σ : T ≃ Fin Φ.n),
      Function.Injective emb ∧ AlgebraicIndependentAlgOfSize (G m) P submoduleSize ∧ HeightBounds.ArithmeticEffectiveFormCondition P submoduleSize ∧
      (∀ i, emb (P.x (submoduleSize i)) = depInProof_14 c U ξ T (e i)) ∧
      (∀ (F : Type) [Field F] [NumberField F] (z : PointImpl K F),
        logHeight (fun b => z.val (emb (P.x b))) ≤ ∑ i, logHeight₁ (z.val (finrankEqLogHeight c ξ y i))) ∧
      (∀ f s, QuotOfSize 1 P.x (u f s)) ∧
      (∀ f s, (∃ j : U, emb (u f s) = algebraMap k K (c j)) ∨ ∃ m, emb (u f s) = y f m) ∧
      ∀ f, matrixDet_9 Φ (y f) = (Matrix.of fun i' i => Φ.D i (ξ (σ.symm i'))).det *
        (∏ j : U, algebraMap k K (c j)) * emb (P.matrixDet (u f)) := by
  classical
  haveI := UnivConditionCondition.ofAlgebraMapEq (k := k) (K := K)
  have hrange : Set.range (fun t : vEqAlgebraicIndependent U T Y Φ.n => finrankEqLogHeight c ξ y t) = Set.range (depInProof_14 c U ξ T) := by
    rw [depIdentity_92, Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
  have hAlgebraicIndependentEqBy_12 : AlgebraicIndependent ℚ fun t : vEqAlgebraicIndependent U T Y Φ.n => finrankEqLogHeight c ξ y t := by
    rw [depIdentity_92]
    exact hind.comp _ (cardLead U T Y Φ.n).symm.injective
  have hIsAlgebraicEqBy_2 : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (depInProof_14 c U ξ T))) (finrankEqLogHeight c ξ y i) :=
    fun i => isAlgebraicIntermediateField_13 hind (heightLeFinrank i)
  have halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : vEqAlgebraicIndependent U T Y Φ.n => finrankEqLogHeight c ξ y t))
      (finrankEqLogHeight c ξ y i) := by
    rw [hrange]
    exact hIsAlgebraicEqBy_2
  obtain ⟨aevalEqPolynomial, hSpanGtWithLp⟩ := isIntegralDistinct_2 (finrankEqLogHeight c ξ y) (vEqAlgebraicIndependent U T Y Φ.n) hAlgebraicIndependentEqBy_12 halg
  have hSqrtIdentity_17 : ∀ i, AlgOfSize m (fun t : vEqAlgebraicIndependent U T Y Φ.n => finrankEqLogHeight c ξ y t) (finrankEqLogHeight c ξ y i) := fun i => by
    rw [depIdentity_92]
    exact algOfSizeIff (cardLead U T Y Φ.n).symm (heightLeFinrank i)
  have logHeightInProof_8 := genGenIdentity hL hG (finrankEqLogHeight c ξ y) (vEqAlgebraicIndependent U T Y Φ.n) aevalEqPolynomial m hm hAlgebraicIndependentEqBy_12 hSqrtIdentity_17
  have hcoord : ∀ i, finrankEqLogHeight c ξ y i ≠ 0 →
      ((imLmEqReLm (finrankEqLogHeight c ξ y) ((Fintype.equivFin (CardCarrier γ r Y Φ.n) i).succ) : _) : K) = finrankEqLogHeight c ξ y i := by
    intro i hi
    simp [imLmEqReLm, cardInProof_20, corollariesLogCotangent_2, hi]
  have transcendentalAlgebraMap_9 : ∀ s, finrankEqLogHeight c ξ y ((vEqAlgebraicIndependent U T Y Φ.n).equivFin.symm s) =
      depInProof_14 c U ξ T ((cardLead U T Y Φ.n).symm ((vEqAlgebraicIndependent U T Y Φ.n).equivFin.symm s)) :=
    fun s => congrFun (depIdentity_92 y) _
  have hValuationIdentity_21 : ∀ s, finrankEqLogHeight c ξ y ((vEqAlgebraicIndependent U T Y Φ.n).equivFin.symm s) ≠ 0 := fun s => by
    rw [transcendentalAlgebraMap_9]; exact hind.ne_zero _
  have fIdentity : ∀ s, ∃ D : Derivation ℚ K K, ∀ x : gen (finrankEqLogHeight c ξ y),
      D (algebraMap (gen (finrankEqLogHeight c ξ y)) K x) = algebraMap (gen (finrankEqLogHeight c ξ y)) K (aevalEqPolynomial s x) :=
    fun s => FiniteOfAlgebraicIndependentOreTheory.algebraMapIdentity_16 (aevalEqPolynomial s)
  choose Dt hDt using fIdentity
  have hEquivFinIdentity_7 : ∀ s' s, Dt s (finrankEqLogHeight c ξ y ((vEqAlgebraicIndependent U T Y Φ.n).equivFin.symm s')) = if s' = s then 1 else 0 := by
    intro s' s
    have h := congrArg (algebraMap (gen (finrankEqLogHeight c ξ y)) K) (hSpanGtWithLp s' s)
    have hx : algebraMap (gen (finrankEqLogHeight c ξ y)) K ((rootSharpMordellConjecture_2 (finrankEqLogHeight c ξ y) aevalEqPolynomial).x (cardInProof_19 (vEqAlgebraicIndependent U T Y Φ.n) s')) =
        finrankEqLogHeight c ξ y ((vEqAlgebraicIndependent U T Y Φ.n).equivFin.symm s') := hcoord _ (hValuationIdentity_21 s')
    have h2 := (hDt s ((rootSharpMordellConjecture_2 (finrankEqLogHeight c ξ y) aevalEqPolynomial).x (cardInProof_19 (vEqAlgebraicIndependent U T Y Φ.n) s'))).trans h
    rw [hx] at h2
    rw [h2]
    by_cases hs : s' = s
    · rw [if_pos hs]
      exact (congrArg (algebraMap (gen (finrankEqLogHeight c ξ y)) K) (if_pos hs)).trans (map_one _)
    · rw [if_neg hs]
      exact (congrArg (algebraMap (gen (finrankEqLogHeight c ξ y)) K) (if_neg hs)).trans (map_zero _)
  set e : Fin (vEqAlgebraicIndependent U T Y Φ.n).card ≃ U ⊕ T := (vEqAlgebraicIndependent U T Y Φ.n).equivFin.symm.trans (cardLead U T Y Φ.n).symm
    with he
  have hEquivFinEqDep : ∀ s, finrankEqLogHeight c ξ y ((vEqAlgebraicIndependent U T Y Φ.n).equivFin.symm s) = depInProof_14 c U ξ T (e s) := transcendentalAlgebraMap_9
  have hDepIdentity_25 : ∀ a b, Dt (e.symm b) (depInProof_14 c U ξ T a) = if a = b then 1 else 0 := by
    intro a b
    have h := hEquivFinIdentity_7 (e.symm a) (e.symm b)
    rw [hEquivFinEqDep, Equiv.apply_symm_apply] at h
    rw [h]
    exact if_congr e.symm.injective.eq_iff rfl rfl
  have hchain : ∀ i (x : K), IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (depInProof_14 c U ξ T))) x →
      Φ.D i x = ∑ t : T, Φ.D i (ξ t) * Dt (e.symm (.inr t)) x := by
    intro i x hx
    let Dd : Derivation ℚ K K := (Φ.D i).restrictScalars ℚ - ∑ a : U ⊕ T, Φ.D i (depInProof_14 c U ξ T a) • Dt (e.symm a)
    have hDd : Dd x = 0 := by
      refine FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 (E := ℚ) (C := K) (K := K) Dd ?_ hx
      rintro _ ⟨a, rfl⟩
      simp only [Dd, Derivation.sub_apply, sumIdentity_9, hDepIdentity_25, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, Derivation.coe_restrictScalars, sub_self]
    have h : Φ.D i x - ∑ a, Φ.D i (depInProof_14 c U ξ T a) * Dt (e.symm a) x = 0 := by
      rw [← sumIdentity_9]
      exact hDd
    rw [sub_eq_zero.1 h, Fintype.sum_sum_type]
    simp [depInProof_14]
  obtain ⟨σ₀⟩ : Nonempty (T ≃ Fin Φ.n) := ⟨Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hT])⟩
  obtain ⟨u, starProjectionInProof⟩ : ∃ u : Y → Fin (vEqAlgebraicIndependent U T Y Φ.n).card → gen (finrankEqLogHeight c ξ y), u = fun f s =>
      imLmEqReLm (finrankEqLogHeight c ξ y) ((Fintype.equivFin (CardCarrier γ r Y Φ.n)
        (Sum.elim (fun j : U => Sum.inl (Sum.inl j.1)) (fun t : T => Sum.inr (f, σ₀ t)) (e s))).succ) := ⟨_, rfl⟩
  have hc0 : ∀ j : U, algebraMap k K (c j) ≠ 0 := fun j => hind.ne_zero (.inl j)
  have hu : ∀ f s, algebraMap (gen (finrankEqLogHeight c ξ y)) K (u f s) =
      Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) (e s) := by
    intro f s
    obtain ⟨a, ha⟩ : ∃ a, e s = a := ⟨_, rfl⟩
    rw [starProjectionInProof]
    dsimp only
    rw [ha]
    cases a with
    | inl j =>
      simp only [Sum.elim_inl, IntermediateField.algebraMap_apply]
      exact hcoord (Sum.inl (Sum.inl j.1)) (hc0 j)
    | inr t =>
      simp only [Sum.elim_inr, IntermediateField.algebraMap_apply]
      exact hcoord (Sum.inr (f, σ₀ t)) (show y f (σ₀ t) ≠ 0 from hy0 f (σ₀ t))
  refine ⟨rootSharpMordellConjecture_2 (finrankEqLogHeight c ξ y) aevalEqPolynomial, cardInProof_19 (vEqAlgebraicIndependent U T Y Φ.n), algebraMap (gen (finrankEqLogHeight c ξ y)) K, e, u, σ₀,
    (algebraMap (gen (finrankEqLogHeight c ξ y)) K).injective, logHeightInProof_8, hSpanGtWithLp, fun i => (hcoord _ (hValuationIdentity_21 i)).trans (hEquivFinEqDep i),
    ?_, ?_, ?_, ?_⟩
  ·
    intro F _ _ z
    refine (Arithmetic.V.LastSumUnivCastSuccTheory.heightBound_2 _).trans ?_
    rw [Fin.sum_univ_succ]
    have h0 : algebraMap (gen (finrankEqLogHeight c ξ y)) K ((rootSharpMordellConjecture_2 (finrankEqLogHeight c ξ y) aevalEqPolynomial).x 0) = 1 := by
      show cardInProof_20 (finrankEqLogHeight c ξ y) 0 = 1
      simp [cardInProof_20]
    erw [h0]
    rw [valuationEqOne, logHeight₁_one, zero_add]
    refine le_of_eq_of_le (Equiv.sum_comp (Fintype.equivFin (CardCarrier γ r Y Φ.n)) (fun b =>
      logHeight₁ (z.val (algebraMap (gen (finrankEqLogHeight c ξ y)) K ((rootSharpMordellConjecture_2 (finrankEqLogHeight c ξ y) aevalEqPolynomial).x b.succ))))).symm
      (Finset.sum_le_sum fun i _ => ?_)
    by_cases hi : finrankEqLogHeight c ξ y i = 0
    · have h1 : algebraMap (gen (finrankEqLogHeight c ξ y)) K
          ((rootSharpMordellConjecture_2 (finrankEqLogHeight c ξ y) aevalEqPolynomial).x ((Fintype.equivFin (CardCarrier γ r Y Φ.n)) i).succ) = 1 := by
        show cardInProof_20 (finrankEqLogHeight c ξ y) ((Fintype.equivFin (CardCarrier γ r Y Φ.n)) i).succ = 1
        simp [cardInProof_20, corollariesLogCotangent_2, hi]
      rw [h1, valuationEqOne, logHeight₁_one]
      exact zero_le_logHeight₁ _
    · exact le_of_eq (congrArg (fun x => logHeight₁ (z.val x)) (hcoord i hi))
  ·
    intro f s
    obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Fin ((rootSharpMordellConjecture_2 (finrankEqLogHeight c ξ y) aevalEqPolynomial).M + 1), u f s = (rootSharpMordellConjecture_2 (finrankEqLogHeight c ξ y) aevalEqPolynomial).x b₀ :=
      ⟨(Fintype.equivFin (CardCarrier γ r Y Φ.n)
        (Sum.elim (fun j : U => Sum.inl (Sum.inl j.1)) (fun t : T => Sum.inr (f, σ₀ t)) (e s))).succ,
        by rw [starProjectionInProof]; rfl⟩
    refine ⟨X b₀, 1, ⟨by simp, by rw [support_X]; simp⟩, ⟨by simp, by simp⟩, by simp, ?_⟩
    rw [hb₀, map_one, one_mul, aeval_X]
  ·
    intro f s
    have h := hu f s
    obtain ⟨a, ha⟩ : ∃ a, e s = a := ⟨_, rfl⟩
    rw [ha] at h
    cases a with
    | inl j => exact .inl ⟨j, h⟩
    | inr t => exact .inr ⟨σ₀ t, h⟩
  ·
    intro f
    have differentiableOnEqExp : algebraMap (gen (finrankEqLogHeight c ξ y)) K ((rootSharpMordellConjecture_2 (finrankEqLogHeight c ξ y) aevalEqPolynomial).matrixDet (u f)) =
        (Matrix.of fun a b : U ⊕ T => Dt (e.symm b)
          (Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a) /
          Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a).det := by
      show algebraMap (gen (finrankEqLogHeight c ξ y)) K (Matrix.of fun i j => aevalEqPolynomial j (u f i) / u f i).det = _
      rw [RingHom.map_det]
      conv_lhs => rw [← Matrix.det_submatrix_equiv_self e.symm]
      congr 1
      ext a b
      have h1 := hu f (e.symm a)
      rw [Equiv.apply_symm_apply] at h1
      simp only [Matrix.submatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_div₀]
      rw [← h1]
      exact congrArg (· / _) (hDt (e.symm b) (u f (e.symm a))).symm
    have hSumEqZero : (Matrix.of fun a b : U ⊕ T => Dt (e.symm b)
          (Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a) /
          Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a).det =
        (∏ j : U, (algebraMap k K (c j))⁻¹) *
          (Matrix.of fun t t' : T => Dt (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).det := by
      set N := Matrix.of fun a b : U ⊕ T => Dt (e.symm b)
          (Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a) /
          Sum.elim (fun j : U => algebraMap k K (c j)) (fun t : T => y f (σ₀ t)) a with hN
      have h12 : N.toBlocks₁₂ = 0 := by
        ext j t
        have h := hDepIdentity_25 (.inl j) (.inr t)
        simp only [depInProof_14, Sum.elim_inl] at h
        simp [N, Matrix.toBlocks₁₂, h]
      have h11Impl : N.toBlocks₁₁ = Matrix.diagonal fun j : U => (algebraMap k K (c j))⁻¹ := by
        ext j j'
        have h := hDepIdentity_25 (.inl j) (.inl j')
        simp only [depInProof_14, Sum.elim_inl] at h
        by_cases hj : j = j'
        · subst hj
          simp [N, Matrix.toBlocks₁₁, h]
        · simp [N, Matrix.toBlocks₁₁, h, hj]
      have memComplSingletonIff_2 : N.toBlocks₂₂ = Matrix.of fun t t' : T => Dt (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t) := by
        ext t t'
        simp [N, Matrix.toBlocks₂₂]
      rw [← Matrix.fromBlocks_toBlocks N, h12, Matrix.det_fromBlocks_zero₁₂, h11Impl, memComplSingletonIff_2, Matrix.det_diagonal]
    have hMulEqAlgebraMap : matrixDet_9 Φ (y f) =
        (Matrix.of fun t t' : T => Dt (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).det *
          (Matrix.of fun i' i => Φ.D i (ξ (σ₀.symm i'))).det := by
      have hB : (Matrix.of fun m i' : Fin Φ.n => Dt (e.symm (.inr (σ₀.symm i'))) (y f m) / y f m) =
          (Matrix.of fun t t' : T => Dt (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).submatrix σ₀.symm σ₀.symm := by
        ext m i'
        simp
      rw [← Matrix.det_submatrix_equiv_self σ₀.symm
        (Matrix.of fun t t' : T => Dt (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)), ← hB, ← Matrix.det_mul]
      unfold matrixDet_9
      congr 1
      ext m i
      simp only [Matrix.mul_apply, Matrix.of_apply]
      rw [hchain i (y f m) (hIsAlgebraicEqBy_2 (.inr (f, m))), Finset.sum_div, ← σ₀.symm.sum_comp]
      refine Finset.sum_congr rfl fun i' _ => ?_
      ring
    have hprodImpl : (∏ j : U, algebraMap k K (c j)) * ∏ j : U, (algebraMap k K (c j))⁻¹ = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun j _ => mul_inv_cancel₀ (hc0 j)
    have key : matrixDet_9 Φ (y f) = (Matrix.of fun i' i => Φ.D i (ξ (σ₀.symm i'))).det *
        (∏ j : U, algebraMap k K (c j)) * ((∏ j : U, (algebraMap k K (c j))⁻¹) *
          (Matrix.of fun t t' : T => Dt (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).det) := by
      rw [hMulEqAlgebraMap]
      calc _ = (Matrix.of fun i' i => Φ.D i (ξ (σ₀.symm i'))).det *
            (((∏ j : U, algebraMap k K (c j)) * ∏ j : U, (algebraMap k K (c j))⁻¹) *
              (Matrix.of fun t t' : T => Dt (e.symm (.inr t')) (y f (σ₀ t)) / y f (σ₀ t)).det) := by
            rw [hprodImpl]; ring
        _ = _ := by ring
    rw [← hSumEqZero, ← differentiableOnEqExp] at key
    exact key

end Corollaries.LogCotangent.GCondition_4.FramesImpl
