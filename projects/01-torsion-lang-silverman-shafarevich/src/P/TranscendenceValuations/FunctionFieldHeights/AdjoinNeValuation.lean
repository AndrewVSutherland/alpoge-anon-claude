import P.TranscendenceValuations.UltraproductPlaces.Chart
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit.RingExpCharExpCharTheory
open MvPolynomial IntermediateField
noncomputable section
variable {k Ω Ω' ι : Type} [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']

theorem valuationIdentity_11 [Fintype ι] [IsAlgClosed k] (E : IntermediateField k Ω) (y : ι → Ω) (n : ℕ)
    (hn : algebraicIndependentEqZero k ((E : Set Ω) ∪ Set.range y) = (n + 1 : ℕ)) : ∃ s : Finset Ω, (∀ a ∈ s, a ∈ E ∧ a ≠ 0) ∧
    ∀ (y' : ι → Ω) (O : ValuationSubring Ω) (D), colLeSpan E y' = colLeSpan E y → OverValuationCondition O y' D →
      Algebra.trdeg k (MvPolynomial ι k ⧸ D) = n → (∀ a ∈ s, O.valuation a = 1) →
      (∃ a ∈ E, a ≠ 0 ∧ O.valuation a ≠ 1) → ∀ a ∈ E ⊔ adjoin k (Set.range y'),
        ∃ (r : ℕ) (b : Ω), b ∈ E ∧ O.valuation a ^ ringExpChar k ^ r = O.valuation b := by
  obtain ⟨Ω₀, _, _, y₀, -, -, h⟩ := mvPolynomialIdentity_8 (colLeSpan E y) (RingHom.ker_isPrime _)
  letI : Algebra k Ω₀ := ((algebraMap E Ω₀).comp (algebraMap k E)).toAlgebra
  haveI : IsScalarTower k E Ω₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hm : ∀ (φ : Ω₀ →ₐ[E] Ω) (a : Ω), a ∈ E ⊔ adjoin k (Set.range (φ ∘ y₀)) ↔ ∃ b ∈ adjoin E (Set.range y₀), φ b = a :=
    fun φ a => by
      rw [← restrictScalars_adjoin_eq_sup, Set.range_comp]
      exact adjoinIff_3 φ _ a
  obtain ⟨φ, hφ⟩ := h Ω y rfl
  obtain ⟨s, s1, s2, s3Impl⟩ := sMemEval (k := k) (E := E) y₀ n ((submatrixLeTrace ((φ.comp (adjoin E (Set.range y₀)).val).restrictScalars k)
    (φ.comp (adjoin E (Set.range y₀)).val).toRingHom.injective _ fun a => isAlgebraic_algebraMap (⟨φ a, by
      rw [adjoin_union, adjoin_self, hφ]
      exact (hm φ _).2 ⟨a, a.2, rfl⟩⟩ : adjoin k ((E : Set Ω) ∪ Set.range y))).trans hn.le)
  refine ⟨(s1.image Subtype.val).toFinset, fun a ha => ?_, ?_⟩
  · obtain ⟨a, h1, rfl⟩ := (Set.Finite.mem_toFinset _).1 ha
    exact ⟨a.2, fun e => s2 ((Subtype.ext e : a = 0) ▸ h1)⟩
  rintro y' O I h1 hc hI hs ⟨a₀, ha₀, h0, h2⟩ a ha
  obtain ⟨ψ, rfl⟩ := h Ω y' h1
  obtain ⟨b, hb, rfl⟩ := (hm ψ a).1 ha
  have hcmImpl : ∀ c : E, ψ.toRingHom (algebraMap E Ω₀ c) = c := ψ.commutes
  obtain ⟨r, c, e⟩ := s3Impl (O.comap ψ.toRingHom) I (comapToRingHom_3 (ψ.restrictScalars k) hc) hI.ge (fun a ha => by
    rw [comapIffValuation_4, hcmImpl]
    exact hs _ ((Set.Finite.mem_toFinset _).2 ⟨a, ha, rfl⟩)) ⟨a₀, ha₀⟩ (fun e => h0 (congrArg Subtype.val e))
    (by rw [Ne, comapIffValuation_4, hcmImpl]; exact h2) b hb
  rw [comapIffValuation_7, hcmImpl, map_pow, map_pow] at e
  exact ⟨r, c, c.2, e⟩

theorem comapIdentity_7 {σ : Type} (z : ι → Ω) (f : σ → ι) : colLeSpan k (z ∘ f) = (colLeSpan k z).comap (rename f) := Ideal.ext fun P => by
  rw [Ideal.mem_comap, colLeSpan, colLeSpan, RingHom.mem_ker, RingHom.mem_ker, aeval_rename]
theorem aevalEqU (φ : Ω →+* Ω) (h : ∀ c : k, φ (algebraMap k Ω c) = algebraMap k Ω c) {s : Set Ω} (hs : ∀ a ∈ s, φ a = a) {a : Ω}
    (ha : a ∈ adjoin k s) : φ a = a := by
  induction ha using adjoin_induction with
  | mem z hz => exact hs z hz
  | algebraMap c => exact h c
  | add _ _ _ _ p q => rw [map_add, p, q]
  | inv _ _ p => rw [map_inv₀, p]
  | mul _ _ _ _ p q => rw [map_mul, p, q]
theorem mapDivEq_3 (φ : Ω →ₐ[k] Ω') (q : ι → Ω) : totalDegreeEqAeval (φ ∘ q) = φ '' totalDegreeEqAeval q := Set.ext fun _ =>
  ⟨fun ⟨i, j, e⟩ => ⟨_, ⟨i, j, rfl⟩, (map_div₀ φ _ _).trans e.symm⟩, fun ⟨_, ⟨i, j, e⟩, e'⟩ => ⟨i, j, by
    rw [← e', e]
    exact map_div₀ φ _ _⟩⟩

theorem isAlgebraicInProof_123 {F L : Type} [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra F Ω] [Algebra L Ω] [CharZero Ω]
    [IsScalarTower F L Ω] (h0 : ∀ c, algebraMap k Ω c = algebraMap F Ω (algebraMap k F c)) {n : ℕ}
    (h1 : Algebra.trdeg k F = n) (h2 : Algebra.trdeg k Ω = n + 1) {x : Ω}
    (hx : x ≠ 0) (h : ∀ m : ℕ, ∃ φ : Ω →ₐ[L] Ω, φ x = (m + 1 : ℕ) * x) : Algebra.IsAlgebraic F L := by
  haveI := IsScalarTower.of_algebraMap_eq h0
  haveI : Algebra.Transcendental L Ω := by
    refine ⟨x, ?_⟩
    rintro ⟨p, hp, h0⟩
    have e1 : ∀ m : ℕ, ((m + 1 : ℕ) : Ω) * x ∈ p.rootSet Ω := fun m => by
      obtain ⟨φ, hφ⟩ := h m
      rw [Polynomial.mem_rootSet_of_ne hp, ← hφ, Polynomial.aeval_algHom_apply, h0, map_zero]
    refine Set.infinite_of_injective_forall_mem (fun m m' e => ?_) e1 (p.rootSet_finite Ω)
    have e2 : m + 1 = m' + 1 := Nat.cast_injective (mul_right_cancel₀ hx e)
    omega
  refine trdeg_eq_zero_iff.1 (by_contra fun h => ?_)
  have := add_le_add h1.ge (add_le_add (Cardinal.one_le_iff_ne_zero.2 h) (Cardinal.one_le_iff_pos.2 (trdeg_pos L Ω)))
  rw [trdeg_add_eq F L (A := Ω), trdeg_add_eq k F (A := Ω), h2] at this
  norm_cast at this
  omega

variable [IsAlgClosed k] [CharZero k] {S : EvenAevalIdentityValuationData k} (Q : Quot S)
theorem elimIdentity_98 : ∃ (Ω₀ : Type) (_ : Field Ω₀) (_ : Algebra k Ω₀) (y₀ : S.ι → Ω₀) (q₀ : Q.T.ι → Ω₀),
    colLeSpan k (Sum.elim y₀ q₀) = Q.D ∧ S.GeneralPositionImpl y₀ ∧ Q.T.GeneralPositionImpl q₀ ∧ (∀ a ∈ adjoin k (totalDegreeEqAeval q₀), IsAlgebraic (S.detIdentity_2 y₀) a) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : Q.T.ι → Ω), colLeSpan k (Sum.elim y q) = Q.D →
      ∃ φ : Ω₀ →ₐ[k] Ω, y = φ ∘ y₀ ∧ q = φ ∘ q₀ := by
  obtain ⟨K, _, _, z, h1, h2, h3⟩ := mvPolynomialIdentity_8 Q.D Q.prime
  obtain ⟨y, q, rfl⟩ : ∃ y q, z = Sum.elim y q := ⟨_, _, (Sum.elim_comp_inl_inr z).symm⟩
  have h4 : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y' : S.ι → Ω) (q' : Q.T.ι → Ω), colLeSpan k (Sum.elim y' q') = Q.D →
      ∃ φ : K →ₐ[k] Ω, y' = φ ∘ y ∧ q' = φ ∘ q := fun Ω _ _ y' q' h => (h3 Ω _ h).imp fun φ e =>
    ⟨funext fun i => congrFun e (.inl i), funext fun i => congrFun e (.inr i)⟩
  have hy : S.GeneralPositionImpl y := (comapIdentity_7 (Sum.elim y q) Sum.inl).trans (h1 ▸ Q.left)
  have hq : Q.T.GeneralPositionImpl q := (comapIdentity_7 (Sum.elim y q) Sum.inr).trans (h1 ▸ Q.right)
  refine ⟨K, inferInstance, inferInstance, y, q, h1, hy, hq, fun a ha => ?_, h4⟩
  have hj : q (.inl ⟨0, Q.T.pos⟩) ≠ 0 := fun e => X_ne_zero (R := k) (⟨0, Q.T.pos⟩ : Fin Q.T.n) (Q.T.indep _ (by
    rw [← show colLeSpan k q = Q.T.I from hq, rename_X, colLeSpan, RingHom.mem_ker, aeval_X, e]))
  have hs : ∀ c : K, Q.D ≤ colLeSpan k (Sum.elim y (c • q)) := fun c => by
    have := Q.scale K y q 1 c h1.ge
    rwa [one_smul] at this
  obtain ⟨L, hL⟩ : ∃ L, L = adjoin (S.detIdentity_2 y) (totalDegreeEqAeval q) := ⟨_, rfl⟩
  have h5 : ∀ c : k, c ≠ 0 → ∃ φ : K →ₐ[L] K, ∀ j, φ (q j) = algebraMap k K c * q j := fun c hc => by
    have hc' : algebraMap k K c ≠ 0 := (map_ne_zero _).2 hc
    obtain ⟨φ, e1, e2⟩ := h4 K y (algebraMap k K c • q) (le_antisymm (fun P hP => by
      have hb : ∀ q' : Q.T.ι → K, aeval (Sum.elim y q') (bind₁ (Sum.elim (fun i => X (.inl i)) fun j => C c * X (.inr j)) P) =
          aeval (Sum.elim y (algebraMap k K c • q')) P := fun q' => by
        rw [aeval_bind₁]
        congr 2
        funext o
        cases o <;> simp [Algebra.smul_def]
      have := hs (algebraMap k K c)⁻¹ (h1.le ((hb q).trans hP))
      rw [colLeSpan, RingHom.mem_ker, hb, smul_inv_smul₀ hc'] at this
      exact h1.le this) (hs _))
    have e3Impl : ∀ j, φ (q j) = algebraMap k K c * q j := fun j => (congrFun e2 j).symm
    have e4 : ∀ b ∈ S.detIdentity_2 y, φ.toRingHom b = b := fun b hb =>
      aevalEqU φ.toRingHom φ.commutes (Set.forall_mem_range.2 fun i => (congrFun e1 i).symm) hb
    have e5 : ∀ b ∈ totalDegreeEqAeval q, φ.toRingHom b = b := by
      rintro _ ⟨i, j, rfl⟩
      exact (map_div₀ φ _ _).trans (by rw [e3Impl, e3Impl, mul_div_mul_left _ _ hc'])
    have e6 : ∀ b : L, φ.toRingHom b = b := fun b => aevalEqU (k := S.detIdentity_2 y) φ.toRingHom (fun b => e4 b b.2) e5 (hL.le b.2)
    exact ⟨⟨φ.toRingHom, e6⟩, e3Impl⟩
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have e1 : Algebra.trdeg k (S.detIdentity_2 y) = S.n := (S.gEqZero hy.ge).1 hy
  have h6Impl : Algebra.IsAlgebraic (S.detIdentity_2 y) L := isAlgebraicInProof_123 (k := k) (fun _ => rfl) e1 (h2.trans Q.trdeg) hj fun m =>
    (h5 (m + 1 : ℕ) (Nat.cast_ne_zero.2 m.succ_ne_zero)).imp fun φ hφ => by rw [hφ, map_natCast]
  have h7 : adjoin k (totalDegreeEqAeval q) ≤ L.restrictScalars k := adjoin_le_iff.2 fun z hz => hL.ge (subset_adjoin _ _ hz)
  exact (h6Impl.1 ⟨a, h7 ha⟩).algHom L.val

theorem adjoinNeValuation : ∃ C : Set (Ideal S.R), C.Finite ∧ ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) (q : Q.T.ι → Ω)
    (O : ValuationSubring Ω) (D), colLeSpan k (Sum.elim y q) = Q.D → S.IsPrimeTrdegCondition D → D ∉ C → OverValuationCondition O y D →
    (∃ a ∈ adjoin k (totalDegreeEqAeval q), a ≠ 0 ∧ O.valuation a ≠ 1) →
      ValuationCondition_18 O (S.detIdentity_2 y) (adjoin k (totalDegreeEqAeval q)) ∧ ValuationCondition_18 O (adjoin k (totalDegreeEqAeval q)) (S.detIdentity_2 y) := by
  obtain ⟨K, _, _, y, q, -, hy, -, h1, h2⟩ := elimIdentity_98 Q
  obtain ⟨n, hn⟩ : ∃ n, S.n = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos S.pos).symm⟩
  have h3 : ∀ a ∈ adjoin (adjoin k (totalDegreeEqAeval q)) (Set.range y), a ∈ algebraicClosure (S.detIdentity_2 y) K := fun a ha => by
    induction ha using adjoin_induction with
    | mem z hz => exact (algebraicClosure (S.detIdentity_2 y) K).algebraMap_mem ⟨z, subset_adjoin _ _ hz⟩
    | algebraMap c => exact mem_algebraicClosure_iff.2 (h1 c c.2)
    | add _ _ _ _ p q => exact add_mem p q
    | inv _ _ p => exact inv_mem p
    | mul _ _ _ _ p q => exact mul_mem p q
  obtain ⟨s, s1, s2, s3Impl⟩ := sMemEval (k := k) (E := adjoin k (totalDegreeEqAeval q)) y n
    ((submatrixLeTrace ((adjoin (adjoin k (totalDegreeEqAeval q)) (Set.range y)).val.restrictScalars k) Subtype.val_injective (Set.range y)
      fun a => mem_algebraicClosure_iff.1 (h3 a a.2)).trans (((S.gEqZero hy.ge).1 hy).trans (congrArg _ hn)).le)
  haveI : CharZero (S.detIdentity_2 y) := charZero_of_injective_algebraMap (algebraMap k (S.detIdentity_2 y)).injective
  obtain ⟨W, w1Impl, w2Impl⟩ := adjoinEqValuation (k := k) (F := S.detIdentity_2 y) (fun c => ⟨algebraMap k _ c, rfl⟩)
    (totalDegreeEqAeval q ∪ (Subtype.val '' s ∪ (fun a : adjoin k (totalDegreeEqAeval q) => (a : K)⁻¹) '' s))
    (((Set.finite_range fun p : Q.T.ι × Q.T.ι => q p.1 / q p.2).subset (by rintro _ ⟨i, j, rfl⟩; exact ⟨(i, j), rfl⟩)).union
      ((s1.image _).union (s1.image _))) fun a ha => (minpoly.irreducible (h1 a (by
        rcases ha with ha | ⟨b, -, rfl⟩ | ⟨b, -, rfl⟩
        exacts [subset_adjoin _ _ ha, b.2, inv_mem b.2])).isIntegral).separable
  have hf : ∀ w : S.detIdentity_2 y, ∃ P R : S.R, R ∉ S.I ∧ (w : K) = aeval y P / aeval y R := fun w => by
    obtain ⟨P, R, e⟩ := (mem_adjoin_range_iff k y w).1 w.2
    by_cases h0 : aeval y R = 0
    · exact ⟨0, 1, (Ideal.ne_top_iff_one _).1 S.prime.ne_top, by rw [e, h0, div_zero, map_zero, zero_div]⟩
    · exact ⟨P, R, fun h => h0 (hy.ge h), e⟩
  choose P R r1 r2 using hf
  refine ⟨⋃ w ∈ W, {D | S.IsPrimeTrdegCondition D ∧ R w ∈ D}, w1Impl.biUnion fun w _ => S.appIdentityIntermediateFieldMem (r1 w), ?_⟩
  rintro Ω _ _ y' q' O I h hI hC hc ⟨a₀, ha₀, h0, h4⟩
  obtain ⟨φ, rfl, rfl⟩ := h2 Ω y' q' h
  have hc' := comapToRingHom_3 φ hc
  obtain ⟨u1, primrecGtUnpair⟩ := w2Impl _ hc'.1 fun w hw => by
    show (w : K) ∈ O.comap φ.toRingHom
    rw [r2, div_eq_mul_inv]
    exact mul_mem (aevalMemAdjoin hc'.1 hc'.2.1 _) (xMemO_3 (le_antisymm (finitePlaceLeOne (aevalMemAdjoin hc'.1 hc'.2.1 _))
      (not_lt.1 fun e => hC (Set.mem_biUnion hw ⟨hI, (hc'.2.2 _).2 e⟩)))).2
  have m1 : ∀ a, a ∈ adjoin k (totalDegreeEqAeval (φ ∘ q)) ↔ ∃ b ∈ adjoin k (totalDegreeEqAeval q), φ b = a := fun a => by rw [mapDivEq_3, adjoinIff_3]
  have prodEqMul : ∀ a, a ∈ S.detIdentity_2 (φ ∘ y) ↔ ∃ b ∈ S.detIdentity_2 y, φ b = a := fun a => by
    rw [TwoLeIdealMvPolynomialTrdegData.detIdentity_2, Set.range_comp, adjoinIff_3]
    rfl
  obtain ⟨a₁, ha₁, rfl⟩ := (m1 a₀).1 ha₀
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := (prodEqMul a).1 ha
    have h5 := hI.2.2
    rw [show (S.n : Cardinal) = (n : Cardinal) + 1 by rw [hn, Nat.cast_succ], Cardinal.add_one_inj] at h5
    have h6Impl : S.detIdentity_2 y ≤ (adjoin (adjoin k (totalDegreeEqAeval q)) (Set.range y)).restrictScalars k :=
      adjoin_le_iff.2 (subset_adjoin (adjoin k (totalDegreeEqAeval q)) (Set.range y))
    obtain ⟨r, c, e⟩ := s3Impl _ I hc' h5.ge (fun a ha => isUnitIdentity (fun e => s2 ((Subtype.ext e : a = 0) ▸ ha))
      (u1 _ (Or.inr (Or.inl ⟨a, ha, rfl⟩))) (u1 _ (Or.inr (Or.inr ⟨a, ha, rfl⟩)))) ⟨a₁, ha₁⟩
      (fun e => h0 (by rw [show a₁ = 0 from congrArg Subtype.val e, map_zero])) (fun e => h4 ((comapIffValuation_4 _ _ _).1 e)) b (h6Impl hb)
    rw [ringExpChar.eq_one k, one_pow, pow_one, comapIffValuation_7] at e
    exact ⟨φ c, (m1 _).2 ⟨c, c.2, rfl⟩, e⟩
  · obtain ⟨b, hb, rfl⟩ := (m1 a).1 ha
    obtain ⟨c, e⟩ := primrecGtUnpair b ((adjoin_le_iff (T := (adjoin (S.detIdentity_2 y) _).restrictScalars k)).2
      (Set.subset_union_left.trans (subset_adjoin (S.detIdentity_2 y) _)) hb)
    exact ⟨φ c, (prodEqMul _).2 ⟨c, c.2, rfl⟩, (comapIffValuation_7 _ _ _ _).1 e⟩

end
end ValuationHeightToolkit.RingExpCharExpCharTheory
