import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
import P.EffectiveFunctionFields.DivisorialForms.DegreeOfLeE
import P.EffectiveFunctionFields.DivisorialForms.TraceMemAdjoin
import P.EffectiveFunctionFields.DivisorialForms.IntermediateFieldIdentity
import P.EffectiveFunctionFields.DivisorialForms.ValuationConditionLiftCondition

noncomputable section

namespace Arithmetic.MilnorWood.TupleHeightInequality

open NumberField Height Module Arithmetic.V Arithmetic.V.EffectiveForm CoversAndRothBounds
open NumberField Height Module Arithmetic.V Arithmetic.V.EffectiveForm CoversAndRothBounds

namespace hboundEqn
open MvPolynomial

section
variable {σ : Type}

theorem boundedDegree {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  (boundedDegree_2 σ σ g g' P P).1 h hP

theorem boundedDegreeMvPolynomial_5 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (i : σ) :
    Bounded (2 * g) (pderiv i P) :=
  (boundedDegree_2 σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem boundedDegreeRename {τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (f : σ → τ) :
    Bounded g (rename f P) :=
  (boundedDegree_2 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem pderivEqZero (i : σ) (p : MvPolynomial σ ℤ) (k : ℕ)
    (hp : p.totalDegree ≤ k + 1) : (pderiv i p).totalDegree ≤ k := by
  classical
  unfold totalDegree
  refine Finset.sup_le fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hm
  have h1 : m + Finsupp.single i 1 ∈ p.support := by
    rw [MvPolynomial.mem_support_iff]; intro h; exact hm (by rw [h, zero_mul])
  have h2 := (le_totalDegree h1).trans hp
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at h2
  omega

theorem pderivNeZero {i : σ} {p : MvPolynomial σ ℤ} (hi : i ∈ p.vars) : pderiv i p ≠ 0 := by
  classical
  obtain ⟨m, hm, hmi⟩ := (mem_vars_iff_mem_support i).mp hi
  intro h
  have hc := congrArg (fun q : MvPolynomial σ ℤ => q.coeff (m - Finsupp.single i 1)) h
  have hle : Finsupp.single i 1 ≤ m := by
    rw [Finsupp.single_le_iff]
    have := Finsupp.mem_support_iff.mp hmi
    omega
  rw [coeff_pderiv, tsub_add_cancel_of_le hle] at hc
  have hc0 : p.coeff m * (((m - Finsupp.single i 1 : σ →₀ ℕ) i : ℤ) + 1) = 0 := hc.trans (by simp)
  rcases mul_eq_zero.mp hc0 with h' | h'
  · exact (MvPolynomial.mem_support_iff.mp hm) h'
  · have : (0 : ℤ) ≤ ((m - Finsupp.single i 1 : σ →₀ ℕ) i : ℤ) := Int.natCast_nonneg _
    omega

theorem aevalNeZero_75 {F : Type} [Field F] [CharZero F] (z : σ → F)
    {P : MvPolynomial σ ℤ} (hP : P ≠ 0) (h : P.totalDegree = 0) : aeval z P ≠ 0 := by
  have hC := totalDegree_eq_zero_iff_eq_C.mp h
  intro hz
  rw [hC, aeval_C, eq_intCast, Int.cast_eq_zero] at hz
  exact hP (by rw [hC, hz, C_0])

theorem valuationEqOne_21 {F : Type} [Field F] [CharZero F] (z : σ → F) :
    ∀ (k c : ℕ) (P : MvPolynomial σ ℤ), P ≠ 0 → P.totalDegree ≤ k → Bounded c P →
      aeval z P = 0 → ∃ Q : MvPolynomial σ ℤ, Bounded (2 ^ k * c) Q ∧ aeval z Q = 0 ∧
        ∃ j, aeval z (pderiv j Q) ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro c P hP hdegImpl _ hz
    exact absurd hz (aevalNeZero_75 z hP (Nat.le_zero.mp hdegImpl))
  | succ k ih =>
    intro c P hP hdegImpl hb hz
    by_cases h : ∃ j, aeval z (pderiv j P) ≠ 0
    · exact ⟨P, boundedDegree (Nat.le_mul_of_pos_left c (by positivity)) hb, hz, h⟩
    · push Not at h
      by_cases h0 : P.totalDegree = 0
      · exact absurd hz (aevalNeZero_75 z hP h0)
      · have h0Impl := (totalDegree_eq_zero_iff σ P).not.mp h0
        push Not at h0Impl
        obtain ⟨m, hm, i, hmi⟩ := h0Impl
        have hi : i ∈ P.vars :=
          (mem_vars_iff_mem_support i).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hmi⟩
        obtain ⟨Q, hQ, hQz, hQj⟩ := ih (2 * c) (pderiv i P) (pderivNeZero hi)
          (pderivEqZero i P k hdegImpl) (boundedDegreeMvPolynomial_5 hb i) (h i)
        refine ⟨Q, ?_, hQz, hQj⟩
        rw [pow_succ, mul_assoc]
        exact hQ
end

theorem hEqZero_2 {ι K : Type} [Field K] [CharZero K] {x : ι → K}
    (hx : AlgebraicIndependent ℚ x) {H : MvPolynomial ι ℤ} (hz : aeval x H = 0) : H = 0 := by
  have h1 : aeval x (map (algebraMap ℤ ℚ) H) = 0 := by rw [aeval_map_algebraMap]; exact hz
  have h2 : map (algebraMap ℤ ℚ) H = 0 := hx (h1.trans (map_zero _).symm)
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

theorem algOfSizeIff {ι κ K : Type} [CommRing K] {g : ℕ} (e : κ ≃ ι) {y : ι → K} {x : K}
    (h : AlgOfSize g y x) : AlgOfSize g (y ∘ e) x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  have hi : Function.Injective (Option.map e.symm) := Option.map_injective e.symm.injective
  refine ⟨rename (Option.map e.symm) H, fun h0 => hH (rename_injective _ hi (by rw [h0, map_zero])),
    boundedDegreeRename hb _, ?_⟩
  have hc : ((fun o => o.elim x (y ∘ e)) ∘ Option.map e.symm) = fun o => o.elim x y := by
    funext o
    cases o <;> simp
  rw [aeval_rename, hc]
  exact hz


theorem famMemInjective (lift : CharZeroMvPolynomialCondition_5) (hszInProof : MvPolynomialSpecialisesCondition) (dual : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5)
    (ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3) {G : ℕ → ℕ} (hG : ValuationCondition G) (bGt : SizeCalculus.ModelCondition G) {d b : ℕ}
    {F : Type} [Field F] [CharZero F] {y : Fin (d + 2) → F} (hy : Function.Injective y)
    {T : Finset (Fin (d + 2))} {ρ : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ}
    (kInProof : ρ 0 = X 0) (algebraMapInProof_148 : ρ 1 = X 1 - 1) (h0 : (0 : Fin (d + 2)) ∉ T)
    (h1 : (1 : Fin (d + 2)) ∉ T) (hb : ∀ i ∉ T, Bounded b (ρ i)) (het : AevalPderivCondition T ρ y)
    (hdb : d + 2 ≤ b) :
    ∃ X : LocMeasureCondition d, X.FamImpl (G b) X.y ∧ Specialises X.y y ∧ (∀ j, X.T j ∈ T) ∧
      Function.Injective X.T := by
  obtain ⟨K, _, _, w, htop, hspec, hzeroImpl, hind⟩ := lift (Fin (d + 2)) F T ρ y het
  have hHspecIdentity_2 := hszInProof (Fin (d + 2)) K F T ρ w y hspec hzeroImpl het
  have heightLeFinrank := bGt.2.2.2.2.2.2.2.2.2.1 b (Fin (d + 2)) K T ρ w (by simpa using hdb) hb hHspecIdentity_2
  obtain ⟨e⟩ : Nonempty (Fin T.card ≃ T) := ⟨T.equivFin.symm⟩
  let AddSubgroupMatrixWIdentityData : Fin T.card → Fin (d + 2) := fun j => (e j : Fin (d + 2))
  have supportInProof_11 : Function.Injective AddSubgroupMatrixWIdentityData := fun a b h => e.injective (Subtype.ext h)
  have hAlgebraicIndependentGt_2 : AlgebraicIndependent ℚ ((fun t : T => w t) ∘ e) := hind.comp e e.injective
  have linearIndependentInProof_55 : AlgebraicIndependent ℚ (w ∘ AddSubgroupMatrixWIdentityData) := hAlgebraicIndependentGt_2
  have hUnfoldIdentity_4 : ∀ l, AlgOfSize (G b) ((fun t : T => w t) ∘ e) (w l) :=
    fun l => algOfSizeIff (y := fun t : T => w t) e (heightLeFinrank l)
  have hsz' : ∀ l, AlgOfSize (G b) (w ∘ AddSubgroupMatrixWIdentityData) (w l) := hUnfoldIdentity_4
  have hinj : Function.Injective w := by
    intro a c hac
    apply hy
    have := hspec (X a - X c) (by simp [hac])
    simpa [sub_eq_zero] using this
  have hw0 : w 0 = 0 := by simpa [kInProof] using hzeroImpl 0 h0
  have hw1 : w 1 = 1 := by
    have := hzeroImpl 1 h1
    rw [algebraMapInProof_148] at this
    simpa [sub_eq_zero] using this
  have halg : ∀ l, IsAlgebraic (Algebra.adjoin ℚ (Set.range (w ∘ AddSubgroupMatrixWIdentityData))) (w l) := by
    intro l
    obtain ⟨H, hH, _, hz⟩ := hsz' l
    by_contra hna
    have hI : AlgebraicIndependent ℚ (fun o : Option (Fin T.card) => o.elim (w l) (w ∘ AddSubgroupMatrixWIdentityData)) :=
      AlgebraicIndependent.option_iff.mpr ⟨linearIndependentInProof_55, hna⟩
    exact hH (hEqZero_2 hI hz)
  have hbasis : IsTranscendenceBasis ℚ (w ∘ AddSubgroupMatrixWIdentityData) := by
    rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨linearIndependentInProof_55, ?_⟩
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    set L := IntermediateField.adjoin ℚ (Set.range (w ∘ AddSubgroupMatrixWIdentityData))
    have hL : ∀ l, IsAlgebraic L (w l) := fun l =>
      IntermediateField.isAlgebraic_adjoin_iff.mpr (halg l)
    have hA : Algebra.IsAlgebraic L (IntermediateField.adjoin L (Set.range w)) :=
      (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic L K).mpr
        (by rintro _ ⟨l, rfl⟩; exact hL l)
    have hle : IntermediateField.adjoin ℚ (Set.range w) ≤
        (IntermediateField.adjoin L (Set.range w)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr fun z hz => IntermediateField.subset_adjoin L _ hz
    refine ⟨fun x => ?_⟩
    have hx : x ∈ IntermediateField.adjoin L (Set.range w) := by
      have : x ∈ gen w := by rw [htop]; trivial
      exact hle this
    exact IntermediateField.isAlgebraic_iff.mp
      (Algebra.IsAlgebraic.isAlgebraic (⟨x, hx⟩ : IntermediateField.adjoin L (Set.range w)))
  have hbot : IsTranscendenceBasis (⊥ : IntermediateField ℚ K) (w ∘ AddSubgroupMatrixWIdentityData) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ (⊥ : IntermediateField ℚ K)).mp hbasis
  obtain ⟨D, _, hDualCard⟩ := dual K ⊥ (Fin T.card) (w ∘ AddSubgroupMatrixWIdentityData) hbot
  have hHsz_2 : ∀ i j, D i (w (AddSubgroupMatrixWIdentityData j)) = if i = j then 1 else 0 := hDualCard
  have hli : LinearIndependent K D := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have := congrArg (fun δ : Derivation ℚ K K => δ ((w ∘ AddSubgroupMatrixWIdentityData) j)) hc
    simpa [hHsz_2] using this
  have hspImpl : ⊤ ≤ Submodule.span K (Set.range D) := by
    intro δ _
    have hδ : δ = ∑ i, δ ((w ∘ AddSubgroupMatrixWIdentityData) i) • D i := by
      refine sub_eq_zero.mp (ext K ⊥ K (Fin T.card) (w ∘ AddSubgroupMatrixWIdentityData) hbot _ ?_ ?_)
      · intro x hx
        obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.mp hx
        exact Derivation.map_algebraMap _ q
      · intro j
        simp [hHsz_2]
    rw [hδ]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hBasisEqBy : ArithmeticCondition_11 (Module.Basis.mk hli hspImpl) (w ∘ AddSubgroupMatrixWIdentityData) := by
    intro i j
    rw [Module.Basis.mk_apply]
    exact hDualCard i j
  let X : LocMeasureCondition d := LocMeasureCondition.mk K T.card w AddSubgroupMatrixWIdentityData (Module.Basis.mk hli hspImpl) hinj hw0 hw1 htop hbasis hBasisEqBy
  refine ⟨X, ?_, hspec, fun j => (e j).2, supportInProof_11⟩
  show d + 2 ≤ G b ∧ ∀ i, AlgOfSize (G b) (w ∘ AddSubgroupMatrixWIdentityData) (w i)
  exact ⟨hdb.trans (hG.valuationStrictBound_2 b).le, hsz'⟩


theorem isRatGtDist_4 (lift : CharZeroMvPolynomialCondition_5) (hszInProof : MvPolynomialSpecialisesCondition) (dual : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5)
    (ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3) {G : ℕ → ℕ} (hG : ValuationCondition G) (bGt : SizeCalculus.ModelCondition G) {g d b : ℕ}
    {F : Type} [Field F] [CharZero F] {y : Fin (d + 2) → F} (hy : Function.Injective y)
    (torsionPoints : d + 2 ≤ g) {T : Finset (Fin (d + 2))} {ρ : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ}
    (kInProof : ρ 0 = X 0) (algebraMapInProof_148 : ρ 1 = X 1 - 1) (h0 : (0 : Fin (d + 2)) ∉ T)
    (h1 : (1 : Fin (d + 2)) ∉ T) (hb : ∀ i ∉ T, Bounded b (ρ i)) (het : AevalPderivCondition T ρ y)
    (hgb : g ≤ b) :
    (∃ (s : ℕ) (X : LocMeasureCondition d), g ≤ s ∧ G^[9] s ≤ G^[10] b ∧ X.FamImpl s X.y ∧ Specialises X.y y ∧
      ¬ Exceptional (G^[9] s) (y ∘ X.T)) ∨
    ∃ (t : Fin (d + 2)) (ρ' : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ), t ∈ T ∧
      ρ' 0 = X 0 ∧ ρ' 1 = X 1 - 1 ∧ (∀ i ∉ T.erase t, Bounded (G^[12] b) (ρ' i)) ∧
        AevalPderivCondition (T.erase t) ρ' y := by
  obtain ⟨X, hfam, hspec, hT, hTi⟩ :=
    famMemInjective lift hszInProof dual ext hG bGt hy kInProof algebraMapInProof_148 h0 h1 hb het (torsionPoints.trans hgb)
  have h9Impl : G^[9] (G b) = G^[10] b := (Function.iterate_succ_apply G 9 b).symm
  by_cases hex : Exceptional (G^[10] b) (y ∘ X.T)
  · right
    obtain ⟨H, hH, boundedDegree_138, cardFinset⟩ := hex
    obtain ⟨Q, hQb, hQz, j, hj⟩ :=
      valuationEqOne_21 (y ∘ X.T) (G^[10] b) (G^[10] b) H hH boundedDegree_138.1 boundedDegree_138 cardFinset
    have hbig : 2 ^ G^[10] b * G^[10] b ≤ G^[12] b :=
      hG.mulLeMax (hG.powLeExp le_rfl) (hG.up le_rfl (by norm_num))
    have hne0 : (0 : Fin (d + 2)) ≠ X.T j := fun h => h0 (h ▸ hT j)
    have hne1 : (1 : Fin (d + 2)) ≠ X.T j := fun h => h1 (h ▸ hT j)
    refine ⟨X.T j, Function.update ρ (X.T j) (rename X.T Q), hT j, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne hne0, kInProof]
    · rw [Function.update_of_ne hne1, algebraMapInProof_148]
    · intro i hi
      by_cases hitImpl : i = X.T j
      · subst hitImpl
        rw [Function.update_self]
        exact boundedDegree hbig (boundedDegreeRename hQb _)
      · rw [Function.update_of_ne hitImpl]
        exact boundedDegree (hG.bLePow 12 b)
          (hb i fun hiTImpl => hi (Finset.mem_erase.mpr ⟨hitImpl, hiTImpl⟩))
    · constructor
      · intro i hi
        by_cases hitImpl : i = X.T j
        · subst hitImpl
          rw [Function.update_self, aeval_rename]
          exact hQz
        · rw [Function.update_of_ne hitImpl]
          exact het.1 i fun hiTImpl => hi (Finset.mem_erase.mpr ⟨hitImpl, hiTImpl⟩)
      · intro v hvImpl hsum
        have hInfinitePlaceEqLog_2 := hsum (X.T j) (Finset.notMem_erase _ _)
        rw [Function.update_self] at hInfinitePlaceEqLog_2
        have htermImpl : ∀ l, l ≠ X.T j → v l * aeval y (pderiv l (rename X.T Q)) = 0 := by
          intro l hl
          by_cases hLogBound_42 : l ∈ T
          · rw [hvImpl l (Finset.mem_erase.mpr ⟨hl, hLogBound_42⟩), zero_mul]
          · rw [pderiv_eq_zero_of_notMem_vars, map_zero, mul_zero]
            intro hlv
            obtain ⟨j', _, rfl⟩ := Finset.mem_image.mp (vars_rename X.T Q hlv)
            exact hLogBound_42 (hT j')
        rw [Finset.sum_eq_single (X.T j) (fun l _ hl => htermImpl l hl)
          (fun h => absurd (Finset.mem_univ _) h), pderiv_rename hTi, aeval_rename] at hInfinitePlaceEqLog_2
        have hvt : v (X.T j) = 0 := by
          rcases mul_eq_zero.mp hInfinitePlaceEqLog_2 with h | h
          · exact h
          · exact absurd h hj
        have hvT : ∀ l ∈ T, v l = 0 := by
          intro l hl
          by_cases hlt : l = X.T j
          · rw [hlt]
            exact hvt
          · exact hvImpl l (Finset.mem_erase.mpr ⟨hlt, hl⟩)
        refine het.2 v hvT fun i hi => ?_
        have hitImpl : i ≠ X.T j := fun h => hi (h ▸ hT j)
        have := hsum i fun h => hi (Finset.mem_of_mem_erase h)
        rwa [Function.update_of_ne hitImpl] at this
  · left
    refine ⟨G b, X, hgb.trans (hG.valuationStrictBound_2 b).le, h9Impl.le, hfam, hspec, ?_⟩
    rwa [h9Impl]

theorem binaryPolynomialLam (lift : CharZeroMvPolynomialCondition_5) (hszInProof : MvPolynomialSpecialisesCondition) (dual : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_5)
    (ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3) {G : ℕ → ℕ} (hG : ValuationCondition G) (bGt : SizeCalculus.ModelCondition G) {g d : ℕ}
    {F : Type} [Field F] [CharZero F] {y : Fin (d + 2) → F} (hy : Function.Injective y)
    (torsionPoints : d + 2 ≤ g) : ∀ (m b : ℕ) (T : Finset (Fin (d + 2)))
      (ρ : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ), T.card ≤ m → ρ 0 = X 0 →
      ρ 1 = X 1 - 1 → (0 : Fin (d + 2)) ∉ T → (1 : Fin (d + 2)) ∉ T →
      (∀ i ∉ T, Bounded b (ρ i)) → AevalPderivCondition T ρ y → g ≤ b →
      ∃ (s : ℕ) (X : LocMeasureCondition d), g ≤ s ∧ G^[9] s ≤ G^[12 * m + 10] b ∧ X.FamImpl s X.y ∧
        Specialises X.y y ∧ ¬ Exceptional (G^[9] s) (y ∘ X.T) := by
  intro m
  induction m with
  | zero =>
    intro b T ρ hm kInProof algebraMapInProof_148 h0 h1 hb het hgb
    rcases isRatGtDist_4 lift hszInProof dual ext hG bGt hy torsionPoints kInProof algebraMapInProof_148 h0 h1 hb het hgb with
      ⟨s, X, h1Impl, h2', h3Impl, h4Impl, h5'⟩ | ⟨t, _, ht, _⟩
    · exact ⟨s, X, h1Impl, h2', h3Impl, h4Impl, h5'⟩
    · have := Finset.card_pos.mpr ⟨t, ht⟩
      omega
  | succ m ih =>
    intro b T ρ hm kInProof algebraMapInProof_148 h0 h1 hb het hgb
    rcases isRatGtDist_4 lift hszInProof dual ext hG bGt hy torsionPoints kInProof algebraMapInProof_148 h0 h1 hb het hgb with
      ⟨s, X, h1Impl, h2', h3Impl, h4Impl, h5'⟩ | ⟨t, ρ', ht, hCoeffNeHX, hBMembershipIdentity, hb', hEmptyGtFinrank⟩
    · exact ⟨s, X, h1Impl, h2'.trans (hG.powLeSize (by omega) le_rfl), h3Impl, h4Impl, h5'⟩
    · have hcard : (T.erase t).card ≤ m := by
        rw [Finset.card_erase_of_mem ht]
        omega
      obtain ⟨s, X, h1Impl, h2', h3Impl, h4Impl, h5'⟩ := ih (G^[12] b) (T.erase t) ρ' hcard hCoeffNeHX hBMembershipIdentity
        (fun h => h0 (Finset.mem_of_mem_erase h)) (fun h => h1 (Finset.mem_of_mem_erase h)) hb'
        hEmptyGtFinrank (hgb.trans (hG.bLePow 12 b))
      refine ⟨s, X, h1Impl, h2'.trans ?_, h3Impl, h4Impl, h5'⟩
      rw [← Function.iterate_add_apply]
      exact hG.powLeSize (by omega) le_rfl

end hboundEqn

theorem hboundEqn : AbcRelativeFixedDegreeCondition := by
  intro lift hszInProof dual ext G hG bGt g d F _ _ y torsionPoints hy hy0 hy1
  have h01Impl : (0 : Fin (d + 2)) ≠ 1 := by
    intro h
    have := congrArg Fin.val h
    simp at this
  let powerSeries : Finset (Fin (d + 2)) := Finset.univ.filter fun i => i ≠ 0 ∧ i ≠ 1
  let ackBound_4 : Fin (d + 2) → MvPolynomial (Fin (d + 2)) ℤ := fun i =>
    if i = 0 then MvPolynomial.X 0 else MvPolynomial.X 1 - 1
  have hT0Impl : ∀ i, i ∉ powerSeries ↔ i = 0 ∨ i = 1 := by
    intro i
    simp only [powerSeries, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hAckBoundEqMvPolynomial : ackBound_4 0 = MvPolynomial.X 0 := by simp [ackBound_4]
  have hMinLeLeftIdentity_2 : ackBound_4 1 = MvPolynomial.X 1 - 1 := by simp [ackBound_4, h01Impl.symm]
  have hX1 : (MvPolynomial.X 1 - 1 : MvPolynomial (Fin (d + 2)) ℤ) =
      MvPolynomial.X 1 + MvPolynomial.C (-1) := by
    rw [map_neg, MvPolynomial.C_1, sub_eq_add_neg]
  have hb0Impl : ∀ i ∉ powerSeries, Bounded g (ackBound_4 i) := by
    intro i hi
    have L := boundedDegree_2 (Fin (d + 2)) (Fin (d + 2)) 1 1 0 0
    rcases (hT0Impl i).mp hi with rfl | rfl
    · rw [hAckBoundEqMvPolynomial]
      exact hboundEqn.boundedDegree (by omega) (L.2.2.1 0)
    · rw [hMinLeLeftIdentity_2, hX1]
      have L2 := boundedDegree_2 (Fin (d + 2)) (Fin (d + 2)) 1 1 (MvPolynomial.X 1)
        (MvPolynomial.C (-1))
      exact hboundEqn.boundedDegree (by omega)
        (L2.2.2.2.2.2.1 (L.2.2.1 1) (L.2.2.2.1 (-1) (by norm_num)))
  have hPowerSeriesEqBy_4 : AevalPderivCondition powerSeries ackBound_4 y := by
    constructor
    · intro i hi
      rcases (hT0Impl i).mp hi with rfl | rfl
      · rw [hAckBoundEqMvPolynomial, MvPolynomial.aeval_X]
        exact hy0
      · rw [hMinLeLeftIdentity_2]
        simp [hy1]
    · intro v hvImpl hsum
      have e0 := hsum 0 ((hT0Impl 0).mpr (Or.inl rfl))
      have e1 := hsum 1 ((hT0Impl 1).mpr (Or.inr rfl))
      rw [hAckBoundEqMvPolynomial] at e0
      rw [hMinLeLeftIdentity_2] at e1
      simp [MvPolynomial.pderiv_X, Pi.single_apply] at e0 e1
      funext l
      by_cases hAlgebraMapNeZero : l = 0
      · rw [hAlgebraMapNeZero]
        exact e0
      · by_cases hl1Impl : l = 1
        · rw [hl1Impl]
          exact e1
        · exact hvImpl l ((Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAlgebraMapNeZero, hl1Impl⟩))
  have hcard : powerSeries.card ≤ d + 2 := by
    simpa using Finset.card_le_univ powerSeries
  obtain ⟨s, X, h1, h2, h3, h4, h5⟩ := hboundEqn.binaryPolynomialLam lift hszInProof dual ext hG bGt hy torsionPoints
    (d + 2) g powerSeries ackBound_4 hcard hAckBoundEqMvPolynomial hMinLeLeftIdentity_2 (fun h => ((hT0Impl 0).mpr (Or.inl rfl)) h)
    (fun h => ((hT0Impl 1).mpr (Or.inr rfl)) h) hb0Impl hPowerSeriesEqBy_4 le_rfl
  refine ⟨s, X, h1, h2.trans (hG.powLeJump_2 ?_), h3, h4, h5⟩
  have a : d + 2 ≤ G^[3] g := torsionPoints.trans (hG.bLePow 3 g)
  have c : 12 ≤ G^[3] g := le_trans (by norm_num) (hG.powBoundInProof_54 g)
  have p : 12 * (d + 2) ≤ G^[4] g := hG.mulLeMax c a
  have q : 12 * (d + 2) + 10 ≤ G^[5] g :=
    hG.add_memInProof p (hG.up c (by norm_num) |>.trans' (by norm_num))
  exact hG.up q (by norm_num)

end Arithmetic.MilnorWood.TupleHeightInequality
