import P.TranscendenceValuations.NumberFieldDescent.UncurryAck
import P.TranscendenceValuations.DescentDegreeBounds.PowLePowLeftIterateSuccApply
import P.TranscendenceValuations.DescentDegreeBounds.HomMkOption
import P.TranscendenceValuations.DescentDegreeBounds.FinZeroElimCompAevalApply

set_option autoImplicit false
namespace SmallPointsDescent.P
end SmallPointsDescent.P
namespace SmallPointsDescentNumberField.P
open SmallPointsDescent SmallPointsDescent.P SmallPointsDescent.P.CardLeOfEmbeddingProdUnivOneTheory
variable [matrixInProof_40]
open MvPolynomial IntermediateField ValuationHeightToolkit FunctionFieldHeights Matrix UniformBoundedness EffectiveElimination Arithmetic.V.EffectiveForm
open Fintype (card)
attribute [local irreducible] EffectiveElimination.iteratedTower
noncomputable section
namespace CardLeOfEmbeddingProdUnivOneTheory
variable {L τ τ' : Type} [Field L] {g : ℕ}
theorem impInjective {k : Type} [Field k] [Algebra k L] {y : τ → L} {a : L} {g' : ℕ} (h : MvPolynomialTotalDegreeCondition_5 k g y a) (l : g ≤ g') : MvPolynomialTotalDegreeCondition_5 k g' y a :=
  h.imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩
theorem impCharZero {k : Type} [Field k] [Algebra k L] {y : τ → L} {y' : τ' → L} {a : L} (f : τ → τ') (i : f.Injective) (e : ∀ t, y' (f t) = y t)
    (h : MvPolynomialTotalDegreeCondition_5 k g y a) : MvPolynomialTotalDegreeCondition_5 k g y' a :=
  let ⟨_, p, d, z⟩ := h
  (qNeTotalDegree i e p z).imp fun _ u => ⟨u.1, u.2.1.trans d, u.2.2⟩
theorem mvPolynomialAlgebraMap_3 [CharZero L] {y : τ → L} {a : L} (h : AlgOfSize g y a) : MvPolynomialTotalDegreeCondition_5 ℚ g y a :=
  let ⟨P, p, b, z⟩ := h
  ⟨MvPolynomial.map (algebraMap ℤ ℚ) P, (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int)).2 p,
    (Finset.sup_mono (support_map_subset _ _)).trans b.1, (MvPolynomial.aeval_map_algebraMap ℚ _ P).trans z⟩
theorem aevalInProof_16 (al : CharZeroFamCondition) [CharZero L] [Fintype τ] [Fintype τ'] {y : τ → L} {w : τ' → L} (F : AlgebraicIndependentCardCondition ℚ g y w) (l : 1 ≤ g) {p : MvPolynomial τ' ℚ}
    (d : p.totalDegree ≤ g) : MvPolynomialTotalDegreeCondition_5 ℚ (T 8 g) y (aeval w p) :=
  let ⟨P, a, b, c, e⟩ := natDegreeNeEval_2 d l w
  (al ℚ L τ τ' g y w F).1 P _ a b c e

variable {M κ δ k j G m : ℕ} {U : ℝ} {D : IsSymmSubCondition M κ δ} (R : LowGenExceptionalUncurryData D k j G U) [Algebra R.Ω L]
theorem mvPolynomialIdentity_8 {x : τ → Fin (M + 1) → L} (h : AlgebraicIndependentIntermediate R.I κ x) (i : τ) (n : ℕ) (H : subringInProof_4 M R.Ω) (p : H.IsHomogeneous n) : aeval (x i) H = 0 ↔ H ∈ R.I := by
  refine ⟨fun z => ?_, fun u => (h.1 i).1 u⟩
  have : R.I.IsPrime := by
    have := R.aMemIntermediateField R.Ω
    rwa [show MvPolynomial.map (algebraMap R.Ω R.Ω) = RingHom.id (subringInProof_4 M R.Ω) from RingHom.ext MvPolynomial.map_id, Ideal.map_id] at this
  obtain ⟨l, e⟩ := (h.1 i).2
  have t := h.2 {i}
  rw [Finset.card_singleton, one_mul, show {a | ∃ k ∈ ({i} : Finset _), ∃ j, a = x k j} = Set.range (x i) from Set.ext fun a => by
    simp [eq_comm]] at t
  have q : ∀ {n} {H : subringInProof_4 M R.Ω}, H.IsHomogeneous n → aeval (x i) H = 0 →
      aeval ((.X : Polynomial L) • (Polynomial.CAlgHom (R := R.Ω) ∘ x i)) H = 0 := fun p z => by
    rw [ReductionModP.N.hsmImpl p, ReductionModP.N.polynomialIdentity_3, z, map_zero, mul_zero]
  refine existsInjectiveTrdeg R.dim t _ (fun P u => ?_) (fun P => ?_) (j := l) (by simp [e]) (q p z)
  · rw [← sum_homogeneousComponent P, map_sum]
    exact Finset.sum_eq_zero fun d _ => q (homogeneousComponent_isHomogeneous d P) ((h.1 i).1 (R.hom P u d))
  · exact (comp_aeval_apply _ ((Polynomial.aeval (1 : L) : Polynomial L →ₐ[L] L).restrictScalars R.Ω) P).trans
      (congrArg (aeval · P) (funext fun _ => by simp))
theorem mvPolynomialEqEval_2 {e : ℕ} (O : ValuationSubring L) (h : ∀ i, algebraMap R.Ω L (R.β i) ∈ O) (c : (Fin (M + 1) → Fin (e + 1)) → Fin R.s)
    (x : Fin (M + 1) → L) : O.valuation (aeval x (C.vEqZero (R.β ∘ c))) ≤ valueGroupInProof O x ^ e := (aevalEqAlgebraMap_6 (R.β ∘ c) x).symm ▸ valuationLeValueGroup O (fun _ => h _) x
omit [Algebra R.Ω L] in
def evalEqZero_3 : UniformBoundedness.S.FamImpl ℚ R.Ω := ⟨R.s, M, κ, δ, R.β, R.top, D.two, D.pos, R.I, R.hom, R.aMemIntermediateField, R.dim, fun i => C.vEqZero (R.β ∘ R.f i),
  fun _ => isHomogeneousInProof_10 _, R.maps, fun L _ _ O x _ hO hx => by
    have δ0 := D.two
    refine le_antisymm (Finset.sup_le fun l _ => mvPolynomialEqEval_2 R O hO _ x) ?_
    rcases eq_or_ne (valueGroupInProof O x) 0 with h0 | h0
    · rw [h0, zero_pow (by omega)]; exact zero_le
    refine le_of_mul_le_mul_left ?_ (pow_pos (zero_lt_iff.2 h0) R.t)
    rw [← pow_add]
    refine UltrafilterTendstoAtTopRepData.dBound O x (· ^ (R.t + δ)) (zero_pow (by omega)) fun i => ?_
    have e : aeval x (X i ^ (R.t + δ) - ∑ l, C.vEqZero (R.β ∘ R.c i l) * C.vEqZero (R.β ∘ R.f l)) = 0 := hx (R.submoduleFgSpanIffFgSpanFinset i)
    rw [map_sub, map_pow, aeval_X, sub_eq_zero, map_sum] at e
    rw [← map_pow, e]
    refine Valuation.map_sum_le _ fun l _ => ?_
    rw [map_mul, map_mul]
    exact mul_le_mul' (mvPolynomialEqEval_2 R O hO _ x) (UltrafilterTendstoAtTopRepData.valuationBound_26 O (eNNRealIdentity (fun i => C.vEqZero (R.β ∘ R.f i)) x) l)⟩
theorem wt (w ν : ℕ) (x : Fin m → Fin (M + 1) → L) : (fun O => max 1 (valueGroupInProof O (algebraMap R.Ω L ∘ R.β)) ^ ((R.s + 1) * δ ^ ν) *
    ∏ i, valueGroupInProof O ((eNNRealIdentity (evalEqZero_3 R).F)^[ν] (x i)) ^ w) = (valueGroupInProof · (mulEqDiagonal R w ν (Sum.elim (algebraMap R.Ω L ∘ R.β) x.uncurry))) := funext fun O => by
  rw [valueGroupEqMax, show eNNRealIdentity (evalEqZero_3 R).F = fun (x : Fin (M + 1) → L) l => subringInProof_8 ((algebraMap R.Ω L ∘ R.β) ∘ R.f l) x from
    funext fun x => funext fun l => aevalEqAlgebraMap_6 _ x]
  rfl
omit [Algebra R.Ω L] in
def PosSubmoduleEquivTendstoLocallyData {r : ℕ} (P : Fin r → subringInProof_4 M R.Ω) (w m ν : ℕ) : Prop := ∃ C : Matrix (Fin m → Fin r) (Fin m → Fin r) R.Ω, C.det ≠ 0 ∧
  ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra R.Ω L] [CharZero L] n Dv (y : Fin (n + 1) → L) (x : Fin m → Fin (M + 1) → L), DerivationIsTranscendenceBasisDual ℚ Dv y →
    AlgebraicIndependentIntermediate R.I κ x → (∀ i, y i ∈ adjoin R.Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin R.Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      CoeffEvalCondition Dv (η * (C.map (algebraMap R.Ω L) *ᵥ evalEqSum P x) J) (δ ^ ν) (valueGroupInProof · (mulEqDiagonal R w ν (Sum.elim (algebraMap R.Ω L ∘ R.β) x.uncurry)))
omit [Algebra R.Ω L] [Field L]
variable {r w ν : ℕ} {P Q : Fin r → subringInProof_4 M R.Ω}
theorem differentiableAtEqToP {N N' : subringInProof_4 M R.Ω} {e e' : ℕ} (n : N ∉ R.I) (n' : N' ∉ R.I) (h : N.IsHomogeneous e) (h' : N'.IsHomogeneous e')
    {B : Matrix (Fin r) (Fin r) R.Ω} (d : B.det ≠ 0) (b : ∀ u, N' * P u - N * ∑ l, B u l • Q l ∈ R.I) (f : PosSubmoduleEquivTendstoLocallyData R P w m ν) : PosSubmoduleEquivTendstoLocallyData R Q w m ν := by
  obtain ⟨C, modularFormDiscriminant_2, f⟩ := f
  refine ⟨C * matrixInProof_26 m B, by rw [det_mul]; exact mul_ne_zero modularFormDiscriminant_2 (matrixNeZero_26 d), fun L _ _ _ _ n₀ Dv y x c i u => ?_⟩
  obtain ⟨η, a, z, f⟩ := f L n₀ Dv y x c i u
  have inlInProof : ∀ s H, aeval (x s) H ∈ adjoin R.Ω (Set.range x.uncurry) := fun s => subIff.aevalMemAdjoin _ fun l => subset_adjoin _ _ ⟨(s, l), rfl⟩
  have z' := fun s => mt (mvPolynomialIdentity_8 R i s _ _ h').1 n'
  refine ⟨η * ∏ s, aeval (x s) N / aeval (x s) N', mul_mem a (prod_mem fun s _ => div_mem (inlInProof s N) (inlInProof s N')),
    mul_ne_zero z (Finset.prod_ne_zero_iff.2 fun s _ => div_ne_zero (mt (mvPolynomialIdentity_8 R i s _ _ h).1 n) (z' s)), fun J => ?_⟩
  have := algebraMapIdentity_3 (p := fun s u => aeval (x s) (P u)) (q := fun s u => aeval (x s) (Q u)) (N := fun s => aeval (x s) N) (B := B) z' (fun s u => by
    have : aeval (x s) _ = 0 := (i.1 s).1 (b u)
    simpa only [map_sub, map_mul, map_sum, map_smul, sub_eq_zero] using this) C η J
  exact (congrArg (CoeffEvalCondition Dv · _ _) this).mpr (f J)
theorem ackMembership (al : CharZeroFamCondition) (coeffIffRange : IsOfFinAddOrderLinearIndependent) (l1 : M + δ ≤ k) (l2Impl : k ≤ j) (lw : w ≤ (M + 1) * (R.t + δ + 3)) (f : PosSubmoduleEquivTendstoLocallyData R P w 1 0) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra R.Ω L) (x : Fin 1 → Fin (M + 1) → L) (h : L) (C : Matrix (Fin r) (Fin r) R.Ω) (P' : Fin r → subringInProof_4 M R.Ω),
      AlgebraicIndependentIntermediate R.I κ x ∧ h ≠ 0 ∧ C.det ≠ 0 ∧ ∀ u, (P' u).IsHomogeneous (T 43 j + 1) ∧ (∀ α, ∃ q : MvPolynomial (Fin R.s) ℚ,
        q.totalDegree ≤ T 43 j + 1 ∧ (P' u).coeff α = aeval R.β q) ∧ aeval (x 0) (P' u) = h * ∑ l, C u l • aeval (x 0) (P l) := by
  classical
  obtain ⟨C, modularFormDiscriminant_2, f⟩ := f
  obtain ⟨L, _, _, _, _, x, i, x1, tb, as, -⟩ := R.pts 1
  obtain ⟨n, hn⟩ : ∃ n, R.q + κ = n + 1 := ⟨R.q + κ - 1, by have := D.pos; omega⟩
  have ε : Fin (n + 1) ≃ Fin R.q ⊕ Fin κ := Fintype.equivOfCardEq (by simp [hn])
  have t1 := (isTranscendenceBasis_equiv ε).2 (linearIndependentMemSubmodule R.top R.evalEqZero_3.1 (fun l => (mvPolynomialAlgebraMap_3 (R.evalEqZero_3.2.2 l)).imp fun _ u => ⟨u.1, u.2.2⟩) tb)
  obtain ⟨y, t1, y1Impl⟩ : ∃ y : Fin (n + 1) → L, IsTranscendenceBasis ℚ y ∧ ∀ t, y (ε.symm t) =
      Sum.elim (algebraMap R.Ω L ∘ R.β ∘ R.S) (fun p : Fin κ => x 0 (R.e p.succ)) t := ⟨_, t1, fun t => congrArg _ (ε.apply_symm_apply t)⟩
  have hRLeY : ∀ p : L → Prop, (∀ l, p (x 0 l)) → (∀ l, p (algebraMap R.Ω L (R.β l))) → ∀ a, p (y a) := fun p u v a => by
    rw [← ε.symm_apply_apply a, y1Impl]
    cases ε a
    exacts [v _, u _]
  have inlInProof : ∀ s l, x s l ∈ adjoin R.Ω (Set.range x.uncurry) := fun s l => subset_adjoin _ _ ⟨(s, l), rfl⟩
  choose Dv hD using fun a => subIff.existsDerivation_3 t1 fun b => if a = b then 1 else 0
  obtain ⟨η, a, z, f⟩ := f L n Dv y x ⟨t1, hD⟩ i (hRLeY (· ∈ adjoin R.Ω (Set.range x.uncurry)) (inlInProof 0) fun _ => IntermediateField.algebraMap_mem _ _)
  have s1 := R.le
  have s2 : R.q ≤ R.s := by simpa using Fintype.card_le_of_embedding R.S
  have s3Impl : κ + 1 ≤ M + 1 := by simpa using Fintype.card_le_of_embedding R.e
  have u : ∀ i, ∀ a ≤ j + 9, a ≤ T i j := fun i a _ => SmallPointsDescentNumberField.P.tendstoAtTop
  have n1 : card (Fin (n + 1)) ≤ T 2 j := ((Fintype.card_fin _).trans hn.symm).trans_le (addLePow_7 (u 1 _ (by omega)) (u 1 _ (by omega)))
  have n2Impl : card (Fin R.s ⊕ Fin (M + 1)) ≤ T 2 j := sumEqCard_3 tSubsetS tSubsetS
  have toNNRealSubmodule : card (Option (Fin R.s) × (Fin 1 → Fin (M + 1))) ≤ T 2 j := cardLeAdd_3 (cardLeAdd_2 tSubsetS) (u 1 _ (by simp; omega))
  have powBoundInProof_3 : (R.s + 1) * δ ^ 0 + w ≤ T 3 j := addLePow_7 (u 2 _ (by rw [pow_zero]; omega)) (lw.trans (transcendentalAlgebraMap (u 1 _ (by omega))
    ((add_assoc _ _ _).trans_le (addLePow_7 (u 0 _ (by omega)) (u 0 _ (by omega))))))
  have F : ∀ g, T 3 j ≤ g → AlgebraicIndependentCardCondition ℚ g y (Sum.elim (algebraMap R.Ω L ∘ R.β) (x 0)) := fun g l => by
    have l' := (xBound_2 3 j).trans l
    refine ⟨t1.1, (addLePow_7 n1 n2Impl).trans l, fun b => impCharZero ε.symm ε.symm.injective y1Impl ?_⟩
    rcases b with b | b
    · obtain ⟨p, n, d, e⟩ := mvPolynomialAlgebraMap_3 (R.evalEqZero_3.2.2 b)
      obtain ⟨q, n', d', e'⟩ := SmallPointsDescent.CardLeOfEmbeddingProdUnivOneTheory.shift (y' := algebraMap R.Ω L ∘ R.β ∘ R.S) (algebraMap R.Ω L).toRatAlgHom (fun _ => ⟨0, by simp⟩) n e
      exact impCharZero (y := algebraMap R.Ω L ∘ R.β ∘ R.S) .inl Sum.inl_injective (fun _ => rfl) ⟨q, n', d'.trans (d.trans l'), e'⟩
    · exact impInjective (mvPolynomialAlgebraMap_3 (as 0 b)) l'
  have ρ := (Fintype.equivFin (Option (Fin R.s) × (Fin 1 → Fin (M + 1)))).symm
  have F' : AlgebraicIndependentCardCondition ℚ (T 8 (T 3 j)) y (mulEqDiagonal R w 0 (Sum.elim (algebraMap R.Ω L ∘ R.β) x.uncurry) ∘ ρ) := by
    refine ⟨t1.1, (addLePow_7 n1 ((Fintype.card_fin _).trans_le toNNRealSubmodule)).trans (xBound_2 _ _), fun l => ?_⟩
    obtain ⟨p, d, e⟩ := totalDegreeEqElim (Ω := ℚ) (ρ l).1 ((ρ l).2 0) ((R.s + 1) * δ ^ 0) w (algebraMap R.Ω L ∘ R.β) (x 0)
    have := aevalInProof_16 al (F _ le_rfl) (u 3 1 (by omega)) (d.trans powBoundInProof_3)
    rw [e] at this
    rw [Function.comp_apply, mulEqDiagonal, Fin.prod_univ_one]
    exact this
  obtain ⟨q, -, q0, k⟩ := coeffIffRange ℚ L n Dv y ⟨t1, hD⟩ _ _ _ _ _ (F _ (xBound_2 _ _)) F' (Set.range_subset_iff.2
    (hRLeY (· ∈ Set.range (Sum.elim (algebraMap R.Ω L ∘ R.β) (x 0))) (fun l => ⟨.inr l, rfl⟩) fun l => ⟨.inl l, rfl⟩))
  simp only [subIff.valueGroupIdentity] at k
  have mm : ∀ J, η * (C.map (algebraMap R.Ω L) *ᵥ evalEqSum P x) J ∈ adjoin R.Ω (Set.range x.uncurry) := fun J => mul_mem a (sum_mem fun T _ =>
    mul_mem (IntermediateField.algebraMap_mem _ (C J T)) (prod_mem fun s _ => subIff.aevalMemAdjoin _ (inlInProof s) (P (T s))))
  choose p dp epImpl using fun u => k _ (aMemIntermediateField_2 R.top x (mm fun _ => u)) (δ ^ 0) Nat.one_pos (f _)
  have addLePow : T 30 (T 8 (T 3 j)) ≤ T 43 j + 1 := (addBound_16 (k := 12) (addBound_16 (k := 3) le_rfl)).trans (Nat.le_succ _)
  choose P' h1 h2 h3 using fun u => hmgImpl R.β (x1 0) ((dp u).trans addLePow)
  obtain ⟨C', hAeval_4, e⟩ := detNeAlgebraMap modularFormDiscriminant_2 fun s l => aeval (x s) (P l)
  refine ⟨L, _, _, x, _, C', P', i, mul_ne_zero q0 z, hAeval_4, fun u => ⟨h1 u, h2 u, ?_⟩⟩
  rw [h3, ← epImpl, mul_assoc, ← e]
  rfl
end CardLeOfEmbeddingProdUnivOneTheory
open CardLeOfEmbeddingProdUnivOneTheory

theorem subgroupCondition (ne : CharZeroFamCondition_3) (al : CharZeroFamCondition) (coeffIffRange : IsOfFinAddOrderLinearIndependent) : SubgroupCondition_2 := fun M κ δ k j G U D R l1 l2Impl => by
  classical
  obtain ⟨A, w, lw, f⟩ : ∃ (A : InrInlCondition_2 R.I) (w : Fin 2 → ℕ), (∀ a, w a ≤ (M + 1) * (R.t + δ + 3)) ∧ ∀ a m ν, PosSubmoduleEquivTendstoLocallyData R (A.P a) (w a) m ν := by
    obtain ⟨A, w, lw, f⟩ := ne R.Ω (evalEqZero_3 R) R.t (fun i l => C.vEqZero (R.β ∘ R.c i l)) fun i => ⟨R.submoduleFgSpanIffFgSpanFinset i, fun _ => isHomogeneousInProof_10 _⟩
    refine ⟨A, w, lw, fun a m ν => (f a m ν).imp fun C h => ⟨h.1, fun L _ _ _ _ n Dv y x c i u => ?_⟩⟩
    rw [← CardLeOfEmbeddingProdUnivOneTheory.wt]
    exact h.2 L n Dv y x c i u
  obtain ⟨L, _, _, x, h, C, P', i, h0, modularFormDiscriminant_2, p⟩ := ackMembership R al coeffIffRange l1 l2Impl (lw 0) (f 0 1 0)
  obtain ⟨Q, hom, ind, mul, rfl, selImpl, N, n, N', n', hN, hN', b⟩ := swap (mvPolynomialIdentity_8 R i 0) A.hom A.ind A.mul A.ne (fun u => (p u).1) h0 modularFormDiscriminant_2
    fun u => (p u).2.2
  have c : ∀ a, A.r a ≤ T 46 j := fun a => ((Fintype.card_fin _).ge.trans (logLeFinrank (hom a) (ind a))).trans (powBoundInProof_80 (j := 44)
    ((show _ ≤ T 43 j + 3 by have := a.2; omega).trans (addLePow_7 le_rfl SmallPointsDescentNumberField.P.tendstoAtTop)) tSubsetS)
  have d : T 43 j + 1 ≤ T 50 j := boxInProof (addLePow_7 le_rfl SmallPointsDescentNumberField.P.tendstoAtTop)
  have q := fun l α => ((p l).2.1 α).imp fun _ u => And.intro (u.1.trans d) u.2
  refine ⟨⟨T 43 j, A.r, Q, hom, ind, mul, A.ne⟩, w, boxInProof (addLePow_7 (addLePow_7 (boxInProof le_rfl) (c 0)) (boxInProof (c 1))), lw, Fin.forall_fin_two.2 ⟨q, fun l α => ?_⟩,
    selImpl, fun a m ν => let ⟨_, d, e⟩ := b a; differentiableAtEqToP R n n' hN hN' d e (f a m ν)⟩
  obtain ⟨s, l', e⟩ := selImpl l
  change ∃ p : MvPolynomial (Fin R.s) ℚ, _ ∧ (Q 1 l).coeff α = _
  rw [e, coeff_X_mul']
  split_ifs
  exacts [q _ _, ⟨0, Nat.zero_le _, (map_zero _).symm⟩]

end
end SmallPointsDescentNumberField.P
