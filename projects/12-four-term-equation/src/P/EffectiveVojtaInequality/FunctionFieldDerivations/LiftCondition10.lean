module
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Sized

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.Field
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.MvPolynomialPolynomialRootClsData

private theorem powBoundInProof_49 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem mulLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b + 2 ≤ G b := by
  have := powBoundInProof_49 hG b; nlinarith

private theorem powBoundInProof_132 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) :
    G^[i] b ≤ G^[j] b := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((Nat.le_add_right _ 2).trans (mulLePow_3 hG _))

private theorem algOfSize {g g' : ℕ} (hg : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, he⟩ := h
  exact ⟨H, hH, ⟨hd.trans hg, hc.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, he⟩

private theorem algOfSize_2 {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize 1 y 0 := by
  refine ⟨X none, X_ne_zero _, ⟨by simp [totalDegree_X], ?_⟩, by simp⟩
  simp [support_X]

private theorem algOfSize_5 {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize 1 y 1 := by
  refine ⟨X none - C 1, fun h => ?_, ⟨(totalDegree_sub _ _).trans (by simp [totalDegree_X]), ?_⟩, by simp⟩
  · have := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h
    simp at this
  · classical
    have hsub : (X none - C 1 : MvPolynomial (Option τ) ℤ).support ⊆
        {(Finsupp.single (none : Option τ) 1 : Option τ →₀ ℕ), 0} := by
      refine (MvPolynomial.support_sub (Option τ) _ _).trans ?_
      intro a ha
      rcases Finset.mem_union.mp ha with h | h
      · simp_all [support_X]
      · have h' := mem_support_iff.mp h
        rw [coeff_C] at h'
        split_ifs at h' with h''
        · simp [← h'']
        · exact absurd rfl h'
    refine (Finset.sum_le_sum_of_subset hsub).trans ?_
    rw [Finset.sum_pair (Finsupp.single_ne_zero.mpr one_ne_zero), coeff_sub, coeff_sub, coeff_C, coeff_C,
      coeff_X, coeff_X]
    simp [eq_comm (a := (0 : Option τ →₀ ℕ))]

private theorem sizedInProof {g g' : ℕ} (hg : g ≤ g') {X : FieldCharZeroCharZeroContractionData} {τ γ ι : Type} [Fintype τ] [Fintype γ]
    [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (hS : SizedImpl g X y c w) : SizedImpl g' X y c w :=
  ⟨hS.indep, hS.base, hS.top, hS.card_le.trans hg, fun j => algOfSize hg (hS.size.1 j),
    fun l => algOfSize hg (hS.size.2.1 l), fun i => algOfSize hg (hS.size.2.2 i)⟩

private theorem pointEq {K F : Type} [Field K] [Field F] (z : PointImpl K F) {x : K} (hx : x ∈ z.A) :
    z.val x = z.φ ⟨x, hx⟩ := by simp [PointImpl.val, hx]

private theorem algebraMapInProof_2 {K F : Type} [Field K] [Field F] (z : PointImpl K F) {x x' : K} (hx : x ∈ z.A)
    (hx' : x' ∈ z.A) : z.val (x * x') = z.val x * z.val x' := by
  rw [pointEq z hx, pointEq z hx', pointEq z (z.A.mul_mem hx hx'), ← map_mul]; rfl

private theorem valuationEqOne {K F : Type} [Field K] [Field F] (z : PointImpl K F) : z.val 1 = 1 := by
  rw [pointEq z z.A.one_mem]; exact map_one z.φ

private theorem valueEqZero_2 {K F : Type} [Field K] [Field F] (z : PointImpl K F) : z.val 0 = 0 := by
  rw [pointEq z z.A.zero_mem]; exact map_zero z.φ

private theorem valuationNeZero {K F : Type} [Field K] [Field F] (z : PointImpl K F) {x : K} (hx : x ∈ z.A)
    (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x ≠ 0 := by
  intro h
  have := algebraMapInProof_2 z hx hx'
  rw [mul_inv_cancel₀ h0, valuationEqOne, h, zero_mul] at this
  exact one_ne_zero this

private theorem matrixIdentity_251 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    (d : ι → Derivation ℚ K K) (u : ι → K) : matrixDet_2 d u = DerivationCharZeroTheory.matrixDet d u := by
  unfold matrixDet_2 DerivationCharZeroTheory.matrixDet
  rw [← Matrix.det_transpose]; rfl


private theorem isTranscendenceBasisGen {K : Type} [Field K] [CharZero K] {m s : ℕ} (a : Fin m → K) (T : Fin s → K)
    (h : IsTranscendenceBasis ℚ (Sum.elim a T)) : IsTranscendenceBasis (gen a) T := by
  rw [IntermediateField.isTranscendenceBasis_adjoin_iff]
  have hi : AlgebraicIndependent ℚ (Sum.elim T a) := by
    have := h.1.comp (Equiv.sumComm _ _) (Equiv.injective _)
    convert this using 1
    funext x; cases x <;> rfl
  have hind := (AlgebraicIndependent.sumElim_iff.mp hi).2
  rw [hind.isTranscendenceBasis_iff_isAlgebraic]
  have halg := h.isAlgebraic
  rw [Set.Sum.elim_range, Algebra.adjoin_union_eq_adjoin_adjoin] at halg
  exact halg

private theorem intermediateFieldInProof_103 {K : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K) {ι : Type} [Fintype ι]
    (v : ι → K) (hvImpl : gen v = ⊤) : (⊤ : IntermediateField κ K).FG := by
  classical
  refine ⟨Finset.univ.image v, eq_top_iff.mpr fun x _ => ?_⟩
  have hle : gen v ≤ (IntermediateField.adjoin κ (↑(Finset.univ.image v) : Set K)).restrictScalars ℚ := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨l, rfl⟩
    exact IntermediateField.subset_adjoin κ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem v (Finset.mem_univ l)))
  have hx : x ∈ gen v := hvImpl ▸ IntermediateField.mem_top
  exact (IntermediateField.mem_restrictScalars _).mp (hle hx)

private theorem eMemSubmodule (ext : DerivationCharZeroTheory.CharZeroIntermediateFieldCondition_3) (X : FieldCharZeroCharZeroContractionData) (E : Derivation ℚ X.K X.K)
    (hE : DerivationCharZeroTheory.ArithmeticCondition_24 X.κ E) : E ∈ Submodule.span X.K (Set.range X.D) := by
  have hsum : E = ∑ i, E (X.T i) • X.D i := by
    refine sub_eq_zero.mp (ext X.K X.κ X.K (Fin X.s) X.T X.basis _ ?_ ?_)
    · intro x hx
      simp [hE x hx, fun i => X.vertical i x hx]
    · intro i
      simp [X.dual]
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private theorem algOfSize_88 {G : ℕ → ℕ} (hD : DerivationSizedCondition G) {g h : ℕ} {X : FieldCharZeroCharZeroContractionData} {τ γ ι : Type} [Fintype τ]
    [Fintype γ] [Fintype ι] {y : τ → X.K} {c : γ → X.K} {w : ι → X.K} (hS : SizedImpl g X y c w) (hgh : 2 * g ≤ h)
    {m : ℕ} (j : Fin m → γ) (hj : IsTranscendenceBasis ℚ (Sum.elim (c ∘ j) X.T)) (d : Derivation ℚ X.K X.K)
    (hdc : ∀ b, AlgOfSize h y (d (c (j b)))) (hdT : ∀ i, AlgOfSize h y (d (X.T i))) (x : X.K)
    (hx : AlgOfSize h y x) : AlgOfSize (G h) y (d x) := by
  classical
  have hm : m ≤ Fintype.card γ := by
    have hinj : Function.Injective (c ∘ j) := hj.1.injective.comp Sum.inl_injective
    simpa using Fintype.card_le_of_injective j (Function.Injective.of_comp hinj)
  have hle : gen (c ∘ j) ≤ X.κ := by
    rw [hS.base]; exact IntermediateField.adjoin.mono _ _ _ (Set.range_comp_subset_range _ _)
  let X' : FieldCharZeroCharZeroContractionData :=
    { K := X.K, κ := gen (c ∘ j),
      contractionInProof := ⟨Finset.univ.image (c ∘ j), by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩,
      fg := intermediateFieldInProof_103 _ _ hS.top, s := X.s, T := X.T, basis := isTranscendenceBasisGen _ _ hj, D := X.D,
      vertical := fun i x hx => X.vertical i x (hle hx), dual := X.dual }
  have hS' : SizedImpl h X' y (c ∘ j) (Sum.elim c w) :=
    { indep := hS.indep
      base := rfl
      top := by
        refine eq_top_iff.mpr ?_
        show ⊤ ≤ gen (Sum.elim (c ∘ j) (Sum.elim c w))
        rw [← hS.top]
        exact IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨l, rfl⟩; exact ⟨.inr l, rfl⟩)
      card_le := by
        have := hS.card_le
        show Fintype.card τ + Fintype.card (Fin m) + Fintype.card (γ ⊕ ι) + X.s ≤ h
        simp only [Fintype.card_fin, Fintype.card_sum]
        omega
      size := ⟨fun b => algOfSize (by omega) (hS.size.1 _),
        fun l => by
          rcases l with l | l
          exacts [algOfSize (by omega) (hS.size.1 l), algOfSize (by omega) (hS.size.2.1 l)],
        fun i => algOfSize (by omega) (hS.size.2.2 i)⟩ }
  exact hD h X' τ (Fin m) (γ ⊕ ι) y (c ∘ j) (Sum.elim c w) d hS' hdc hdT x hx

set_option maxHeartbeats 1000000 in
theorem liftCondition_7 : LiftCondition_56 := by
  intro choice arithmeticCondition_172 minor ext G G' hL bGt hD hR g X τ γ μ _ _ _ y c w hS K₀ _ _ hK₀ ι n aevalEqPolynomial T₀ hT B _ u hnB hu hlj
  classical
  have hG := hL.1
  have hDetEqBy : ∀ b, b ≤ G b := fun b => (Nat.le_add_right _ 2).trans (mulLePow_3 hG b)
  have hfin : ∀ i ≤ 98, G^[i] (g + 2) ≤ G' g := fun i hi =>
    (hG.1.iterate i (mulLePow_3 hG g)).trans <| by
      rw [← Function.iterate_succ_apply]
      exact (powBoundInProof_132 hG g (by omega : i + 1 ≤ 99)).trans (hL.2 g)
  have hs := hS.card_le
  rcases isEmpty_or_nonempty B with hB | ⟨⟨a₀⟩⟩
  · have h1 : 1 ≤ G' g := le_trans (by rw [Function.iterate_zero_apply]; omega) (hfin 0 (by omega))
    refine ⟨1, ∅, {1}, ⟨?_, ?_⟩, by simp, by simp,
      fun F _ z _ => ⟨by rw [valuationEqOne]; exact one_ne_zero, fun _ _ _ _ a => isEmptyElim a⟩⟩
    · rw [Finset.card_singleton]; exact h1
    · intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact algOfSize h1 (algOfSize_5 y)
  obtain ⟨k, m, e, δ, ψ, j, hψ, hbasis, hδ, hcon⟩ := choice X γ c hS.base K₀ hK₀ ι n aevalEqPolynomial T₀ hT
  obtain ⟨phiInProof_4, toSInProof, -⟩ := bGt
  let E : FieldCharZeroCharZeroQuotData := ⟨X.K, τ, y, hS.indep⟩
  have hmul : ∀ {h : ℕ} {a b : X.K}, AlgOfSize h y a → AlgOfSize h y b → AlgOfSize (G h) y (a * b) :=
    fun ha hb => (phiInProof_4 E _ _ _ ha hb).2.1
  have hinv : ∀ {h : ℕ} {a : X.K}, AlgOfSize h y a → AlgOfSize (G h) y a⁻¹ :=
    fun ha => (phiInProof_4 E _ _ _ ha ha).2.2.2.1
  have hdetImpl : ∀ {h : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ X.K), Fintype.card κ ≤ h →
      (∀ a b, AlgOfSize h y (M a b)) → AlgOfSize (G h) y M.det :=
    fun M hc hM => (toSInProof E _ _).2 M hc hM
  have hupImpl : ∀ {h h' : ℕ} {a : X.K}, h ≤ h' → AlgOfSize h y a → AlgOfSize h' y a :=
    fun hh ha => algOfSize hh ha
  have h0 : ∀ {h : ℕ}, 1 ≤ h → AlgOfSize h y (0 : X.K) := fun hh => algOfSize hh (algOfSize_2 y)
  have h1 : ∀ {h : ℕ}, 1 ≤ h → AlgOfSize h y (1 : X.K) := fun hh => algOfSize hh (algOfSize_5 y)
  have c1 := hDetEqBy (g + 2)
  have c2 := hDetEqBy (G (g + 2))
  have c3Impl := hDetEqBy (G (G (g + 2)))
  have ofNatCond := hDetEqBy (G (G (G (g + 2))))
  have ofNatCond_2 := hDetEqBy (G (G (G (G (g + 2)))))
  have dvdRflAlg := hDetEqBy (G (G (G (G (G (g + 2))))))
  have dvdRflMk := hDetEqBy (G (G (G (G (G (G (g + 2)))))))
  have htFinrankBound := hDetEqBy (G (G (G (G (G (G (G (g + 2))))))))
  have hS₁ : SizedImpl (g + 2) X y c w := sizedInProof (by omega) hS
  have hDx : ∀ i x, AlgOfSize (g + 2) y x → AlgOfSize (G (g + 2)) y (X.D i x) := by
    intro i x hx
    refine hD (g + 2) X τ γ μ y c w (X.D i) hS₁ (fun j' => ?_) (fun i' => ?_) x hx
    · rw [X.vertical i _ (by rw [hS.base]; exact IntermediateField.subset_adjoin _ _ ⟨j', rfl⟩)]
      exact h0 (by omega)
    · rw [X.dual]; split_ifs
      exacts [h1 (by omega), h0 (by omega)]
  have h2g : 2 * (g + 2) ≤ G (g + 2) := by have := powBoundInProof_49 hG (g + 2); nlinarith
  have hdmemInProof : ∀ a x, AlgOfSize (G (g + 2)) y x → AlgOfSize (G (G (g + 2))) y (δ a x) := by
    intro a x hx
    refine algOfSize_88 hD hS₁ h2g j hbasis (δ a) (fun b => ?_) (fun i => ?_) x hx
    · rcases (hδ a).2.2 b with h | h <;> rw [h]
      exacts [h0 (by omega), h1 (by omega)]
    · rw [(hδ a).2.1 i]; exact h0 (by omega)
  have hderImpl : ∀ (q : Fin k ⊕ Fin X.s) x, AlgOfSize (g + 2) y x →
      AlgOfSize (G (G (g + 2))) y (Sum.elim δ X.D q x) := by
    rintro (q | q) x hx
    · exact hdmemInProof q x (hupImpl (by omega) hx)
    · exact hupImpl (by omega) (hDx q x hx)
  have hvImpl : ∀ a i, AlgOfSize (g + 2) y (ι (u a i)) := fun a i => hupImpl (by omega) (hu a i)
  have hNormLeX : ∀ q a i, AlgOfSize (G (G (G (G (g + 2))))) y (Sum.elim δ X.D q (ι (u a i)) / ι (u a i)) := by
    intro q a i
    rw [div_eq_mul_inv]
    exact hmul (hupImpl (by omega) (hderImpl q _ (hvImpl a i))) (hinv (hupImpl (by omega) (hvImpl a i)))
  have hn : k + X.s = n := by simpa using Fintype.card_congr e
  have hMatrixGt : ∀ a (B' : Fin X.s → Fin k ⊕ Fin X.s),
      AlgOfSize (G (G (G (G (G (g + 2)))))) y (DerivationCharZeroTheory.matrixDet X.D (ι ∘ u a ∘ e ∘ B')) :=
    fun a B' => hdetImpl _ (by simp; omega) fun i i' => hNormLeX (.inr i') a (e (B' i))
  have hfull : ∀ a, AlgOfSize (G (G (G (G (G (g + 2)))))) y (DerivationCharZeroTheory.matrixDet (Sum.elim δ X.D) (ι ∘ u a ∘ e)) :=
    fun a => hdetImpl _ (by simp; omega) fun i i' => hNormLeX i' a (e i)
  have hcon' : ∀ a, DerivationCharZeroTheory.matrixDet (Sum.elim δ X.D) (ι ∘ u a ∘ e) = ψ * ι (matrixDet_2 aevalEqPolynomial (u a)) :=
    fun a => by rw [matrixIdentity_251]; exact hcon (u a)
  have infinitePlaceInProof_41 : ∀ a B' B₀, AlgOfSize (G (G (G (G (G (G (G (g + 2)))))))) y
      (DerivationCharZeroTheory.matrixDet X.D (ι ∘ u a ∘ e ∘ B') / DerivationCharZeroTheory.matrixDet X.D (ι ∘ u a ∘ e ∘ B₀)) := by
    intro a B' B₀
    rw [div_eq_mul_inv]; exact hmul (hupImpl (by omega) (hMatrixGt a B')) (hinv (hMatrixGt a B₀))
  have hρ : ∀ a B₀, AlgOfSize (G (G (G (G (G (G (G (g + 2)))))))) y
      (DerivationCharZeroTheory.matrixDet (Sum.elim δ X.D) (ι ∘ u a ∘ e) / DerivationCharZeroTheory.matrixDet X.D (ι ∘ u a ∘ e ∘ B₀)) := by
    intro a B₀
    rw [div_eq_mul_inv]; exact hmul (hupImpl (by omega) (hfull a)) (hinv (hMatrixGt a B₀))
  have hψs : AlgOfSize (G (G (G (G (G (G (G (g + 2)))))))) y ψ := by
    have hMatrixDetIdentity_17 : ψ = DerivationCharZeroTheory.matrixDet (Sum.elim δ X.D) (ι ∘ u a₀ ∘ e) * (ι (matrixDet_2 aevalEqPolynomial (u a₀)))⁻¹ := by
      rw [hcon', mul_assoc, mul_inv_cancel₀ ((map_ne_zero ι).mpr (hlj a₀).1), mul_one]
    rw [hMatrixDetIdentity_17]; exact hmul (hupImpl (by omega) (hfull a₀)) (hinv (hupImpl (by omega) (hlj a₀).2))
  have hpowImpl : n ^ X.s ≤ G (g + 2) :=
    (Nat.pow_le_pow_left (show n ≤ g + 2 by omega) _).trans
      (((Nat.pow_le_pow_right (by omega) (show X.s ≤ g + 2 by omega)).trans (hG.2 g)).trans
        (hG.1 (show g ≤ g + 2 by omega)))
  have hAlgebraMapMemO : ∀ p : B × (Fin X.s → Fin k ⊕ Fin X.s), ∃ S : Finset X.K, FormsNcardCondition (G (G (G (G (G (G (G (G (g + 2))))))))) y S ∧ (∀ x ∈ S, x ∈ X.κ) ∧
      (DerivationCharZeroTheory.matrixDet X.D (ι ∘ u p.1 ∘ e ∘ p.2) ≠ 0 → ∀ (F : Type) [Field F] (z : PointImpl X.K F),
        (∀ x ∈ S, x ∈ z.A) →
        (∀ B', DerivationCharZeroTheory.matrixDet X.D (ι ∘ u p.1 ∘ e ∘ B') / DerivationCharZeroTheory.matrixDet X.D (ι ∘ u p.1 ∘ e ∘ p.2) ∈ z.A) →
        DerivationCharZeroTheory.matrixDet (Sum.elim δ X.D) (ι ∘ u p.1 ∘ e) / DerivationCharZeroTheory.matrixDet X.D (ι ∘ u p.1 ∘ e ∘ p.2) ∈ z.A →
        ∀ (v : AbsoluteValue F ℝ) (r : ℝ), 1 ≤ r → (∀ x ∈ S, v (z.val x) ≤ r) →
        (∀ B', v (z.val (DerivationCharZeroTheory.matrixDet X.D (ι ∘ u p.1 ∘ e ∘ B') /
          DerivationCharZeroTheory.matrixDet X.D (ι ∘ u p.1 ∘ e ∘ p.2))) ≤ 1) →
        v (z.val (DerivationCharZeroTheory.matrixDet (Sum.elim δ X.D) (ι ∘ u p.1 ∘ e) /
          DerivationCharZeroTheory.matrixDet X.D (ι ∘ u p.1 ∘ e ∘ p.2))) ≤ (G (G (G (G (G (G (G (G (g + 2))))))))) * r ∧
        (IsNonarchimedean v → v (z.val (DerivationCharZeroTheory.matrixDet (Sum.elim δ X.D) (ι ∘ u p.1 ∘ e) /
          DerivationCharZeroTheory.matrixDet X.D (ι ∘ u p.1 ∘ e ∘ p.2))) ≤ r)) := by
    rintro ⟨a, B₀⟩
    by_cases h0 : DerivationCharZeroTheory.matrixDet X.D (ι ∘ u a ∘ e ∘ B₀) = 0
    · exact ⟨∅, ⟨by simp, by simp⟩, by simp, fun h => absurd h0 h⟩
    have hint := arithmeticCondition_172 X.K X.κ X.fg k X.s δ X.D (fun q => (hδ q).1) (fun E' hEImpl => eMemSubmodule ext X E' hEImpl)
      (ι ∘ u a ∘ e) B₀ h0
    rw [hS.base] at hint
    have hcf : Fintype.card (Fin X.s → Fin k ⊕ Fin X.s) ≤ G (G (G (G (G (G (G (g + 2))))))) := by
      simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, hn]; omega
    obtain ⟨S, hSfLeMul, hAbsoluteValue_5, hSb⟩ := hR E (G (G (G (G (G (G (G (g + 2)))))))) γ (Fin X.s → Fin k ⊕ Fin X.s) c
      (fun B' => DerivationCharZeroTheory.matrixDet X.D (ι ∘ u a ∘ e ∘ B') / DerivationCharZeroTheory.matrixDet X.D (ι ∘ u a ∘ e ∘ B₀))
      (DerivationCharZeroTheory.matrixDet (Sum.elim δ X.D) (ι ∘ u a ∘ e) / DerivationCharZeroTheory.matrixDet X.D (ι ∘ u a ∘ e ∘ B₀))
      ⟨show Fintype.card τ ≤ _ by omega, by omega, fun l => hupImpl (by omega) (hS.size.1 l)⟩
      ⟨show Fintype.card τ ≤ _ by omega, hcf, fun B' => infinitePlaceInProof_41 a B' B₀⟩ (hρ a B₀) hint
    refine ⟨S, hSfLeMul, fun x hx => hS.base ▸ hAbsoluteValue_5 x hx, ?_⟩
    intro _ F _ z hSA hyA hMem_27 v r hr hCNeAdd hyv
    exact hSb F z hSA hyA hMem_27 v r hr hCNeAdd hyv
  choose Sf hSfLeMul hAbsoluteValue_5 hSb using hAlgebraMapMemO
  have hP : Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) ≤ G (G (g + 2)) := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, hn]
    have hsq := powBoundInProof_49 hG (G (g + 2))
    have : Fintype.card B * n ^ X.s ≤ G (g + 2) * G (g + 2) := Nat.mul_le_mul (by omega) hpowImpl
    nlinarith
  let S := Finset.univ.biUnion Sf
  let I₀ : Finset X.K := {ψ, ψ⁻¹} ∪ Finset.univ.image fun a => ι (matrixDet_2 aevalEqPolynomial (u a))
  let I₁ := Finset.univ.image fun p : B × (Fin X.s → Fin k ⊕ Fin X.s) =>
    DerivationCharZeroTheory.matrixDet X.D (ι ∘ u p.1 ∘ e ∘ p.2)
  let I₂ := Finset.univ.image fun p : B × (Fin X.s → Fin k ⊕ Fin X.s) =>
    (DerivationCharZeroTheory.matrixDet X.D (ι ∘ u p.1 ∘ e ∘ p.2))⁻¹
  have hRootsIdentity : S.card ≤ Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) * (G (G (G (G (G (G (G (G (g + 2))))))))) :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ _ fun p _ => (hSfLeMul p).1).trans (by simp))
  have hI₀ : I₀.card ≤ 2 + Fintype.card B :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_insert_le _ _).trans (by simp))
      (Finset.card_image_le.trans (by simp)))
  have hI₁ : I₁.card ≤ Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) := Finset.card_image_le.trans (by simp)
  have hI₂ : I₂.card ≤ Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) := Finset.card_image_le.trans (by simp)
  have hcard : (S ∪ I₀ ∪ I₁ ∪ I₂).card ≤ G (G (G (G (G (G (G (G (G (g + 2))))))))) := by
    have e1 := Finset.card_union_le (S ∪ I₀ ∪ I₁) I₂
    have e2 := Finset.card_union_le (S ∪ I₀) I₁
    have e3Impl := Finset.card_union_le S I₀
    have hsq := powBoundInProof_49 hG (G (G (G (G (G (G (G (G (g + 2)))))))))
    have hPowBound_76 : Fintype.card (B × (Fin X.s → Fin k ⊕ Fin X.s)) ≤ G (G (G (G (G (G (G (G (g + 2)))))))) := by omega
    have hMBound_8 : Fintype.card B ≤ G (G (G (G (G (G (G (G (g + 2)))))))) := by omega
    have := Nat.mul_le_mul_right (G (G (G (G (G (G (G (G (g + 2))))))))) hPowBound_76
    nlinarith
  have mkHu := hDetEqBy (G (G (G (G (G (G (G (G (g + 2)))))))))
  have hsize : ∀ x ∈ S ∪ I₀ ∪ I₁ ∪ I₂, AlgOfSize (G (G (G (G (G (G (G (G (G (g + 2)))))))))) y x := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_union.mp hx with hx | hx
        · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx
          exact hupImpl (by omega) ((hSfLeMul p).2 x hp)
        · rcases Finset.mem_union.mp hx with hx | hx
          · rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hupImpl (by omega) hψs
            · rw [Finset.mem_singleton.mp hx]; exact hupImpl (by omega) (hinv hψs)
          · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
            exact hupImpl (by omega) (hlj a).2
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
        exact hupImpl (by omega) (hMatrixGt p.1 p.2)
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
      exact hupImpl (by omega) (hinv (hMatrixGt p.1 p.2))
  have encodeInProof_9 : G (G (G (G (G (G (G (G (G (g + 2))))))))) ≤ G' g := hfin 9 (by norm_num)
  have hMN : (G (G (G (G (G (G (G (G (g + 2)))))))) : ℕ) ≤ G' g := hfin 8 (by norm_num)
  refine ⟨ψ, S, S ∪ I₀ ∪ I₁ ∪ I₂, ⟨hcard.trans encodeInProof_9, fun x hx => hupImpl encodeInProof_9 (hsize x hx)⟩, fun x hx => ?_,
    fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx)), fun F _ z h𝒢 => ?_⟩
  · obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx
    exact hAbsoluteValue_5 p x hp
  have hpEq : ψ ∈ z.A := h𝒢 _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_insert_self _ _)))))
  have hInrIdentity_39 : ψ⁻¹ ∈ z.A := h𝒢 _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))))
  have hMatrixDetEqMemUnionLeft : ∀ a, ι (matrixDet_2 aevalEqPolynomial (u a)) ∈ z.A := fun a => h𝒢 _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))))))
  have hmAImpl : ∀ a B', DerivationCharZeroTheory.matrixDet X.D (ι ∘ u a ∘ e ∘ B') ∈ z.A := fun a B' => h𝒢 _
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (a, B')))))
  have hMatrixDetIdentity_13 : ∀ a B', (DerivationCharZeroTheory.matrixDet X.D (ι ∘ u a ∘ e ∘ B'))⁻¹ ∈ z.A := fun a B' => h𝒢 _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (a, B'))))
  refine ⟨valuationNeZero z hpEq hInrIdentity_39 hψ, fun v r hr hCNeAdd a => ?_⟩
  have hfne : DerivationCharZeroTheory.matrixDet (Sum.elim δ X.D) (ι ∘ u a ∘ e) ≠ 0 := by
    rw [hcon']; exact mul_ne_zero hψ ((map_ne_zero ι).mpr (hlj a).1)
  obtain ⟨B₁, hB₁⟩ := minor X.K k X.s δ X.D (ι ∘ u a ∘ e) hfne
  obtain ⟨B₀, hB₀, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun B' => DerivationCharZeroTheory.matrixDet X.D (ι ∘ u a ∘ e ∘ B') ≠ 0)
    (fun B' => v (z.val (DerivationCharZeroTheory.matrixDet X.D (ι ∘ u a ∘ e ∘ B')))) ⟨B₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB₁⟩⟩
  replace hB₀ := (Finset.mem_filter.mp hB₀).2
  have hz0Impl : z.val (DerivationCharZeroTheory.matrixDet X.D (ι ∘ u a ∘ e ∘ B₀)) ≠ 0 := valuationNeZero z (hmAImpl a B₀) (hMatrixDetIdentity_13 a B₀) hB₀
  have hpos : 0 < v (z.val (DerivationCharZeroTheory.matrixDet X.D (ι ∘ u a ∘ e ∘ B₀))) := v.pos hz0Impl
  have hABound_2 : ∀ B', DerivationCharZeroTheory.matrixDet X.D (ι ∘ u a ∘ e ∘ B') / DerivationCharZeroTheory.matrixDet X.D (ι ∘ u a ∘ e ∘ B₀) ∈ z.A :=
    fun B' => by rw [div_eq_mul_inv]; exact z.A.mul_mem (hmAImpl a B') (hMatrixDetIdentity_13 a B₀)
  have hfA : DerivationCharZeroTheory.matrixDet (Sum.elim δ X.D) (ι ∘ u a ∘ e) ∈ z.A := by
    rw [hcon']; exact z.A.mul_mem hpEq (hMatrixDetEqMemUnionLeft a)
  have hMem_27 : DerivationCharZeroTheory.matrixDet (Sum.elim δ X.D) (ι ∘ u a ∘ e) / DerivationCharZeroTheory.matrixDet X.D (ι ∘ u a ∘ e ∘ B₀) ∈ z.A := by
    rw [div_eq_mul_inv]; exact z.A.mul_mem hfA (hMatrixDetIdentity_13 a B₀)
  have hrv : ∀ B', v (z.val (DerivationCharZeroTheory.matrixDet X.D (ι ∘ u a ∘ e ∘ B') /
      DerivationCharZeroTheory.matrixDet X.D (ι ∘ u a ∘ e ∘ B₀))) ≤ 1 := by
    intro B'
    by_cases hB' : DerivationCharZeroTheory.matrixDet X.D (ι ∘ u a ∘ e ∘ B') = 0
    · rw [hB', zero_div, valueEqZero_2, map_zero]; exact zero_le_one
    · have hmul' : DerivationCharZeroTheory.matrixDet X.D (ι ∘ u a ∘ e ∘ B') / DerivationCharZeroTheory.matrixDet X.D (ι ∘ u a ∘ e ∘ B₀) *
          DerivationCharZeroTheory.matrixDet X.D (ι ∘ u a ∘ e ∘ B₀) = DerivationCharZeroTheory.matrixDet X.D (ι ∘ u a ∘ e ∘ B') :=
        div_mul_cancel₀ _ hB₀
      have h1 : v (z.val (DerivationCharZeroTheory.matrixDet X.D (ι ∘ u a ∘ e ∘ B'))) ≤
          v (z.val (DerivationCharZeroTheory.matrixDet X.D (ι ∘ u a ∘ e ∘ B₀))) :=
        hmax B' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB'⟩)
      rw [← hmul', algebraMapInProof_2 z (hABound_2 B') (hmAImpl a B₀), map_mul] at h1
      exact (mul_le_iff_le_one_left hpos).mp h1
  obtain ⟨hb, hb'⟩ := hSb (a, B₀) hB₀ F z
    (fun x hx => h𝒢 x (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨(a, B₀), Finset.mem_univ _, hx⟩))))) hABound_2 hMem_27 v r hr
    (fun x hx => hCNeAdd x (Finset.mem_biUnion.mpr ⟨(a, B₀), Finset.mem_univ _, hx⟩)) hrv
  have hkeyImpl : z.val ψ * z.val (ι (matrixDet_2 aevalEqPolynomial (u a))) =
      z.val (DerivationCharZeroTheory.matrixDet (Sum.elim δ X.D) (ι ∘ u a ∘ e) / DerivationCharZeroTheory.matrixDet X.D (ι ∘ u a ∘ e ∘ B₀)) *
        z.val (DerivationCharZeroTheory.matrixDet X.D (ι ∘ u a ∘ e ∘ B₀)) := by
    rw [← algebraMapInProof_2 z hpEq (hMatrixDetEqMemUnionLeft a), ← algebraMapInProof_2 z hMem_27 (hmAImpl a B₀), div_mul_cancel₀ _ hB₀, hcon']
  have hcast : ((G (G (G (G (G (G (G (G (g + 2)))))))) : ℕ) : ℝ) ≤ (G' g : ℝ) := by exact_mod_cast hMN
  refine ⟨e ∘ B₀, ?_, ?_, ?_⟩
  · rw [matrixIdentity_251]; exact hz0Impl
  · rw [hkeyImpl, map_mul, matrixIdentity_251]
    exact mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_right hcast (by linarith))) (v.nonneg _)
  · intro hna
    rw [hkeyImpl, map_mul, matrixIdentity_251]
    exact mul_le_mul_of_nonneg_right (hb' hna) (v.nonneg _)

end Arithmetic.V.EffectiveForm.Field
