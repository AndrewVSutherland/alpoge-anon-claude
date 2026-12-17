import P.TranscendenceValuations.SmoothHypersurfaceCharts.DetEqFromCols

set_option autoImplicit false
noncomputable section
namespace UniformBounds.CompEquivIsTranscendenceBasisTheory
open IntermediateField GT ValuationHeightToolkit UniformBoundedness.ReductionModP.J Submodule Set
variable {k Ω R L τ κ : Type} [Field k] [CharZero k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R]
  [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] {t : τ → Ω} {D₀ : τ → Derivation k Ω Ω} {y : κ → R} {D : κ → Derivation Ω R R}
  {D' : τ ⊕ κ → Derivation k R R}

theorem evalMemMul (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (uniformBounds : UniformBounds.UpdateSubringCondition) (rel : UniformBounds.MvPolynomialCardCondition) (pow : UniformBounds.NumberFieldSubfieldCondition) (diag : UniformBounds.ValuationSubringElimCondition) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
    (permInProof_13 : subringInProof_4 t D₀) (submoduleZMod_10 : subringInProof_4 y D) (aMemIntermediateField : NumberFieldHeightOneSpectrum Ω R) (gt : GeneralType Ω R) {O : ValuationSubring R} {u : τ → Ω} {w : κ → R} {i₀ : τ}
    (hd : IsTranscendenceBasisValuation k O (Sum.elim (algebraMap Ω R ∘ u) w) (.inl i₀)) (submoduleInProof_36 : IsTranscendenceBasis k u) (mapDomainEqDegree : IsTranscendenceBasis Ω w) {n : ℕ}
    {ι : Fin (n + 1) → R →ₐ[Ω] L} (P : PadicAlgClCondition ι) {A : Type} [Fintype A] {a : A → Ω} {φ : A → Fin (n + 1) → R} {m c l : ℕ} {b : Fin l → Ω}
    (good : ValuationCondition k t y ι m c b (∑ J, a J • ∏ i, ι i (φ J i))) {β p : Ω}
    (hβ : ht b (O.comap (algebraMap Ω R)) ≤ (O.comap (algebraMap Ω R)).valuation β) (hp : p = u i₀ ∨ p = 1 ∧ IooCarrierCondition O (algebraMap Ω R (u i₀))) :
    (∑ J, a J • ∏ i, φ J i) * algebraMap Ω R p ^ m / (algebraMap Ω R β ^ c * (algebraMap Ω R (evalInProof D₀ u) * evalInProof D w ^ (n + 1)) ^ m) ∈ O := by
  have := zeroLocusGt k Ω
  obtain ⟨AddSubgroupCondition, primeInProof⟩ := finrankIdentity vEqZero permInProof_13.fg submoduleInProof_36
  obtain ⟨arithmeticInProof_3, submoduleInProof_37⟩ := finrankIdentity vEqZero submoduleZMod_10.fg mapDomainEqDegree
  have j0Impl := (matrixMvPolynomial vEqZero permInProof_13 primeInProof).1
  have j1Impl := (matrixMvPolynomial vEqZero submoduleZMod_10 submoduleInProof_37).1
  obtain ⟨fL, -, -, tb, -⟩ := pow.2 Ω R submoduleZMod_10.fg aMemIntermediateField L _ ι P
  have fkImpl := IntermediateFieldCharZeroCondition.trans permInProof_13.fg fL
  obtain ⟨E, submoduleZMod⟩ := finrankIdentity vEqZero fL (tb κ y submoduleZMod_10.tb)
  obtain ⟨idealInProof_7, mvPolynomialLam⟩ := finrankIdentity vEqZero fkImpl (isTranscendenceBasisElim permInProof_13.tb submoduleZMod.tb)
  obtain ⟨D₁, f₁⟩ := finrankIdentity vEqZero fkImpl (isTranscendenceBasisElim submoduleInProof_36 (tb κ w mapDomainEqDegree))
  obtain ⟨d1, d2⟩ := diag k Ω R τ κ u w arithmeticInProof_3 permInProof_13.fg submoduleInProof_36 submoduleInProof_37 aMemIntermediateField gt O i₀ hd n L ι P
  have e := oneLtLog (fun _ => AlgHom.id Ω R) a φ p β (evalInProof D₀ u) (evalInProof D w) m c
  simp only [AlgHom.id_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  rw [← e]
  refine d1 A _ fun O' hO' => ?_
  obtain ⟨comapInProof, -, -, -, le, -⟩ := uniformBounds k L fkImpl _ O' _ _ hO'.1
  obtain ⟨x, hx, q⟩ := good idealInProof_7 mvPolynomialLam O' comapInProof
  have hb := valuationBound_48 (algebraMap Ω L) (O' := O') (by
    ext s
    rw [← hO'.2 0]
    simp) hβ
  have b0Impl : algebraMap Ω L β ≠ 0 := O'.valuation.pos_iff.1 ((valuePos_14 _ _).trans_le hb)
  have hx1 : O'.valuation (evalInProof D₁ x * algebraMap Ω L p) ≤ 1 := by
    rcases hp with rfl | ⟨rfl, un⟩
    · exact ((le D₁ f₁ x).2 hx).le
    · rw [map_one, mul_one]
      exact evalBoundInProof_6 x fun _ => Finset.prod_le_one' fun _ _ => (O'.valuation_le_one_iff _).2 (d2 un O' hO' D₁ f₁ _ _ trivial (hx _))
  rw [(matrixMvPolynomial vEqZero mvPolynomialLam f₁).2 x, detEqFromCols rel permInProof_13 submoduleZMod mvPolynomialLam, finrankEqSubmodule submoduleZMod_10 ι submoduleZMod] at q
  rw [oneLtLog, valuationIff_4 _ (mul_ne_zero (pow_ne_zero _ b0Impl) (pow_ne_zero _ (mul_ne_zero ((map_ne_zero _).2 j0Impl)
    (Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero _).2 j1Impl)))), map_mul, map_mul, map_pow, map_pow, map_pow]
  refine (mul_le_mul' (q.trans (mul_le_mul' (pow_le_pow_left' hb c) le_rfl)) le_rfl).trans ?_
  rw [mul_assoc, ← mul_pow, ← map_mul, mul_assoc, map_mul]
  exact mul_le_mul' le_rfl (pow_le_pow_left' (mul_le_of_le_one_right' hx1) m)

theorem valuationBound_4 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (uniformBounds : UniformBounds.UpdateSubringCondition) (valuationIff : UniformBounds.RelativeInequalityAtValuation) (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) (rel : UniformBounds.MvPolynomialCardCondition) (factorialBound : UniformBounds.NumberFieldFinrankCondition_2) (pow : UniformBounds.NumberFieldSubfieldCondition) (uniformBounds_20 : UniformBounds.IsTranscendenceBasisOverCondition) (diag : UniformBounds.ValuationSubringElimCondition)
    (wp : SubmoduleCondition_47 k) (permInProof_13 : subringInProof_4 t D₀) (submoduleZMod_10 : subringInProof_4 y D) (aMemIntermediateField : NumberFieldHeightOneSpectrum Ω R) (gt : GeneralType Ω R) (g₀ : GeneralType k Ω)
    (f' : subringInProof_4 (Sum.elim (algebraMap Ω R ∘ t) y) D') {ι' : Type} [Fintype ι'] (b' : ι' → Ω) (N : ℕ) :
    ∃ M, ∃ G ≠ 0, TwoFamGenSymData D' M (fun O => (ht (algebraMap Ω R ∘ b') O ^ N)⁻¹) G := by
  have := zeroLocusGt k Ω
  obtain ⟨m, m0, c, l, r, b, ψ, hψ, H⟩ := wp Ω R τ κ t y D permInProof_13.fg permInProof_13.tb submoduleZMod_10 aMemIntermediateField gt
  obtain ⟨m₁, m1, s, s0, hs⟩ := (factorialBound k Ω permInProof_13.fg τ t D₀ permInProof_13 _ (Sum.elim b b')).1 g₀
  obtain ⟨n, hn⟩ : ∃ n, c * m₁ + N ≤ (n + 1) * m := ⟨_, (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ m0)⟩
  obtain ⟨L, _, _, ι, P⟩ := pow.1 Ω R submoduleZMod_10.fg (Fin (n + 1 + 1))
  letI : Algebra k L := ((algebraMap Ω L).comp (algebraMap k Ω)).toAlgebra
  have : IsScalarTower k Ω L := .of_algebraMap_eq' rfl
  obtain ⟨a, good, ne⟩ := H _ L ι P
  refine ⟨m₁ * ((n + 1 + 1) * m), _, mul_ne_zero (pow_ne_zero m₁ ne) (pow_ne_zero ((n + 1) * m) ((map_ne_zero (algebraMap Ω R)).2 s0)), fun O comapInProof => ?_⟩
  obtain ⟨β, -, b0Impl, eβ⟩ := valuationDistinct (Sum.elim b b') (O.comap (algebraMap Ω R))
  have b1Impl : algebraMap Ω R β ≠ 0 := (map_ne_zero _).2 b0Impl
  have hb : ht (algebraMap Ω R ∘ b') O ≤ O.valuation (algebraMap Ω R β) :=
    valuationBound_48 _ rfl ((logHeightBound_2 (by rintro _ ⟨i, rfl⟩; exact ⟨.inr i, rfl⟩)).trans eβ.ge)
  refine relativeInequalityAtIff_3 (β := algebraMap Ω R β ^ N) ?_ (pow_pos (valuePos_14 _ _) _) ((pow_le_pow_left' hb N).trans_eq (map_pow _ _ _).symm)
  rcases valuationIff k R f'.fg _ _ D' f' O comapInProof with h | ⟨v, i, hvImpl, -⟩
  · exact relativeInequalityAt_11 h (by positivity) _
  rcases uniformBounds_20 k Ω R f'.fg τ κ t v O i permInProof_13.tb hvImpl with o | ⟨u, w, i₀, hd, hd₀, hUniformBoundsResolveLeft, mapDomainEqDegree⟩
  · have hComapIdentity_4 : KillKillData Ω O := ⟨comapInProof.1, o⟩
    refine ((pderivGt rel submoduleZMod_10 f').2 O hComapIdentity_4 _ _ _).2 ?_
    have h : ∑ J, a J • ∏ i, ψ (J i) ∈ submoduleInProof_104 D ((n + 1 + 1) * m) 1 Ω o := sum_mem fun J _ => smul_mem _ _ (show BoundedByJacobianPower D O _ _ 1 by
      simpa using relativeInequalityAtMemProd Finset.univ (m := fun _ => m) (γ := fun _ => 1) fun i _ => hψ (J i) O hComapIdentity_4)
    rw [mul_assoc, mul_comm (_ ^ m₁), ← map_pow, ← map_pow, ← map_mul]
    exact (BoundedByJacobianPower.pow h m₁).smul (by rw [one_pow, mul_one]; exact (O.valuation_le_one_iff _).2 (o _))
  obtain ⟨AddSubgroupCondition, primeInProof⟩ := finrankIdentity vEqZero permInProof_13.fg hd₀.1
  obtain ⟨arithmeticInProof_3, submoduleInProof_37⟩ := finrankIdentity vEqZero submoduleZMod_10.fg mapDomainEqDegree
  have j0Impl := (matrixMvPolynomial vEqZero permInProof_13 primeInProof).1
  have hAlgebraMapNeMapNeZero_4 : algebraMap Ω R (evalInProof D₀ u) ≠ 0 := (map_ne_zero _).2 j0Impl
  have j1Impl := (matrixMvPolynomial vEqZero submoduleZMod_10 submoduleInProof_37).1
  have comapInProof_12 := (uniformBounds k Ω permInProof_13.fg τ _ u i₀ hd₀).1
  have h2 : algebraMap Ω R β * algebraMap Ω R s / algebraMap Ω R (evalInProof D₀ u) ^ m₁ ∈ O := by
    have := ((uniformBounds_2 k Ω permInProof_13.fg τ t D₀ permInProof_13 _ comapInProof_12).2.1 u i₀ m₁ s _ hd₀ hUniformBoundsResolveLeft).1 (hs _ comapInProof_12)
    rw [le_inv_mul_iff₀ (valuePos_14 _ _), ← eβ, ← map_pow, ← map_mul] at this
    simpa only [map_mul, map_pow, valuationIff_4 _ (pow_ne_zero m₁ hAlgebraMapNeMapNeZero_4)] using comapIffValuation_2 (algebraMap Ω R) rfl this
  have h4 : 1 / algebraMap Ω R β ∈ O := (valuationIff_4 _ b1Impl).2 ((map_one _).trans_le ((oneBound_2 _ _).trans hb))
  have h1 := fun p => evalMemMul vEqZero uniformBounds rel pow diag permInProof_13 submoduleZMod_10 aMemIntermediateField gt hd hd₀.1 mapDomainEqDegree P good (β := β) (p := p)
    ((logHeightBound_2 (by rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩)).trans eβ.ge)
  have e := detEqFromCols rel permInProof_13 submoduleZMod_10 f' u w
  by_cases un : IooCarrierCondition O (algebraMap Ω R (u i₀))
  · have jjImpl := mul_ne_zero hAlgebraMapNeMapNeZero_4 j1Impl
    refine relativeInequalityAt (uniformBounds k R f'.fg _ O _ _ hd).2.1 (e ▸ jjImpl) (elimEqMonomial O b1Impl (by simp) hAlgebraMapNeMapNeZero_4 j1Impl (e ▸ jjImpl) (h1 1 (.inr ⟨rfl, un⟩)) h2 ?_ h4 hn)
    rw [e, map_one, mul_one, div_self (pow_ne_zero _ jjImpl)]
    exact O.one_mem
  · obtain ⟨u', p, q, h3⟩ := hasDerivAtEqEta vEqZero uniformBounds f' hd un n
    exact relativeInequalityAt p q (elimEqMonomial O b1Impl (hd.1.1.ne_zero (.inl i₀)) hAlgebraMapNeMapNeZero_4 j1Impl q (h1 _ (.inl rfl)) h2 (e ▸ h3) h4 hn)

theorem ackMembership (model : UniformBounds.GeneralTypeCardCondition) (init : UniformBounds.CardAevalIdentityCondition) (permInProof_13 : subringInProof_4 t D₀) (submoduleZMod_10 : subringInProof_4 y D) (aMemIntermediateField : NumberFieldHeightOneSpectrum Ω R) (gt : GeneralType Ω R)
    (f' : subringInProof_4 (Sum.elim (algebraMap Ω R ∘ t) y) D') : ∃ (ι' : Type) (_ : Fintype ι') (b' : ι' → Ω) (e c : ℕ) (θ : R), 0 < e ∧ θ ≠ 0 ∧ range t ⊆ range b' ∧
      ∀ f ∈ insert 1 (range y), TwoFamGenSymData D' e (fun O => ht (algebraMap Ω R ∘ b') O ^ c) (θ * f) := by
  have := zeroLocusGt k Ω
  obtain ⟨M, x, θ, e, N, minpolyIdentity⟩ := model Ω R submoduleZMod_10.fg κ y D submoduleZMod_10 gt
  obtain ⟨l, b, n, g, hg, tb, H⟩ := init k Ω R τ κ t y D permInProof_13.fg permInProof_13.tb submoduleZMod_10 aMemIntermediateField gt M x θ e N minpolyIdentity 1 0 (by simp) _ le_rfl
  obtain ⟨c, hc⟩ := H Unit
  have P : PadicAlgClCondition fun _ : Unit => AlgHom.id Ω R :=
    ⟨top_unique fun a _ => le_iSup (fun _ : Unit => (AlgHom.id Ω R).fieldRange) () (AlgHom.mem_fieldRange.2 ⟨a, rfl⟩), by simp⟩
  have hx : ∀ j, ∃ a : Fin n → Ω, ∑ i, a i • g i = θ * x j := fun j => (mem_span_range_iff_exists_fun Ω).1 (show _ ∈ aevalIdentity_2 Ω g by
    rw [hg, submoduleAddSubmonoid, pow_one, pow_zero, mul_one, zero_mul, Nat.sub_zero, pow_one]
    exact mul_mem_mul (mem_span_singleton_self θ) (subset_span ⟨j, rfl⟩))
  choose a ha using hx
  let ε : τ ⊕ Unit × κ ≃ τ ⊕ κ := .sumCongr (.refl τ) (.uniqueProd κ Unit)
  have subringInProof_8 : subringInProof_4 (k := k) (Z t y fun _ : Unit => AlgHom.id Ω R) (D' ∘ ε) := by
    convert compEquivDual f' ε using 1
    ext (i | i) <;> rfl
  refine ⟨Fin l ⊕ Fin M × Fin n, inferInstance, Sum.elim b fun p => a p.1 p.2, e, c + 1, θ, minpolyIdentity.pos, minpolyIdentity.ne,
    tb.trans (by rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩), fun f hf O comapInProof => ?_⟩
  obtain ⟨j, rfl⟩ := minpolyIdentity.mem hf
  rw [← ha]
  refine sum_mem (S := submoduleInProof_104 D' e _ k comapInProof.2) fun i _ => ?_
  have h := relativeInequalityAt_16 ε (hc R _ P (fun _ => i) _ subringInProof_8 O comapInProof)
  simp only [mul_one, add_zero, Finset.univ_unique, Finset.prod_singleton, AlgHom.id_apply] at h
  rw [Algebra.smul_def]
  refine h.smul ((mul_le_mul' ?_ (pow_le_pow_left' (logHeightBound_2 ?_) c)).trans_eq (pow_succ' _ _).symm)
  · exact heightBound (algebraMap Ω R ∘ Sum.elim b fun p : Fin M × Fin n => a p.1 p.2) O (.inr (j, i))
  · rintro _ ⟨i, rfl⟩
    exact ⟨.inl i, rfl⟩

theorem uniformBounds_35 (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (uniformBounds : UniformBounds.UpdateSubringCondition) (valuationIff : UniformBounds.RelativeInequalityAtValuation) (uniformBounds_2 : UniformBounds.RelativeInequalityAtCardCondition) (rel : UniformBounds.MvPolynomialCardCondition) (factorialBound : UniformBounds.NumberFieldFinrankCondition_2) (pow : UniformBounds.NumberFieldSubfieldCondition) (uniformBounds_20 : UniformBounds.IsTranscendenceBasisOverCondition)
    (model : UniformBounds.GeneralTypeCardCondition) (init : UniformBounds.CardAevalIdentityCondition) (diag : UniformBounds.ValuationSubringElimCondition) : UniformBounds.SubmoduleConditionGeneralType := by
  intro k _ _ wp Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D fg tb submoduleZMod_10 aMemIntermediateField gt g₀
  obtain ⟨D₀, permInProof_13⟩ := finrankIdentity vEqZero fg tb
  obtain ⟨D', f'⟩ := finrankIdentity vEqZero (IntermediateFieldCharZeroCondition.trans fg submoduleZMod_10.fg) (isTranscendenceBasisElim tb submoduleZMod_10.tb)
  obtain ⟨ι', _, b', e, c, θ, e0, t0, sub, hθ⟩ := ackMembership model init permInProof_13 submoduleZMod_10 aMemIntermediateField gt f'
  obtain ⟨M, G, EvalEvalCondition, hG⟩ := valuationBound_4 vEqZero uniformBounds valuationIff uniformBounds_2 rel factorialBound pow uniformBounds_20 diag wp permInProof_13 submoduleZMod_10 aMemIntermediateField gt g₀ f' b' (c + 1)
  refine (factorialBound k R f'.fg _ _ D' f' _ _).2 f'.tb.isAlgebraic_field (M + e) (Nat.add_pos_right _ e0) _ (mul_ne_zero EvalEvalCondition t0) fun O comapInProof => ?_
  obtain ⟨β, mem, -, eβ⟩ := valuationDistinct (Sum.elim (algebraMap Ω R ∘ t) y) O
  refine relativeInequalityAtIff_3 ?_ (valuePos_14 _ _) eβ.ge
  have h : ∀ a, O.valuation a ≤ ht (algebraMap Ω R ∘ b') O → ∀ f ∈ insert 1 (range y), BoundedByJacobianPower D' O (M + e) (G * θ * (a * f)) 1 := fun a p f q => by
    rw [show G * θ * (a * f) = a * (G * (θ * f)) by ring]
    refine ((hG O comapInProof).mul (hθ f q O comapInProof)).smul ((mul_le_mul' p le_rfl).trans_eq ?_)
    rw [mul_left_comm, ← pow_succ', inv_mul_cancel₀ (pow_pos (valuePos_14 _ _) _).ne']
  have o := (map_one O.valuation).trans_le (oneBound_2 (algebraMap Ω R ∘ b') O)
  rcases mem with rfl | ⟨i | i, rfl⟩
  · simpa only [mul_one] using h 1 o 1 (.inl rfl)
  · obtain ⟨j, hj⟩ := sub ⟨i, rfl⟩
    simpa only [mul_one, Function.comp, hj, Sum.elim_inl] using h _ (heightBound _ O j) 1 (.inl rfl)
  · simpa only [one_mul, Sum.elim_inr] using h 1 o _ (.inr ⟨i, rfl⟩)
end UniformBounds.CompEquivIsTranscendenceBasisTheory
