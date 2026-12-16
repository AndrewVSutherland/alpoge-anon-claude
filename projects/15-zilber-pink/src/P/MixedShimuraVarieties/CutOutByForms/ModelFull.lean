import P.MixedShimuraVarieties.CutOutByForms.SubmoduleCompletion
import P.MixedShimuraVarieties.CutOutByForms.Noeth
import P.MixedShimuraVarieties.CutOutByForms.Solve

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.P
open SiegelModularVarieties OptimalSubvarieties MvPolynomial MixedSiegelBounds MixedSiegelBounds.P MixedShimura MixedShimura.FinModelModelPData
open SiegelOptimalBounds (ContainsSpecialLinearImpl E Le)
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast ht rtImpl submoduleField)
open PureShimuraBounds (submoduleCompletion casesZero mvPolynomialPolynomial IsAlgebraicSubringCondition)
attribute [local irreducible] SiegelOptimalBounds.E
variable {R : ℕ}

structure SubringGenEvalCanData (R : ℕ) where
  (S S' : FinModelModelPData)
  subalgebraInProof_9 : S.ValuationSubmonoidCondition S'
  p : S.A
  q : S'.A
  (m m' : ℕ)
  𝒢 : Set (MvPolynomial (Fin m ⊕ S.κ) ℤ)
  a : Fin m' → ℂ
  e₁ : Fin m → Fin m'
  e₃ : Fin m'
  i : S.κ
  i' : S'.κ
  G : DomIntegralIdentityFinFaceData
  k : ConjData
  pos : 1 ≤ R
  pr : PrImpl subalgebraInProof_9 (a e₃) R
  h𝒢 : MatrixAttributeFromColsData R 𝒢
  natDegreeEqEval : subalgebraInProof_9.R p q
  full : S'.sd q + subalgebraInProof_9.lam ≤ S.sd p
  alg : ∀ i, a i ∈ F.AlgebraicNumbersImpl
  mem : p ∈ ZModTailDistSigData S.X S.θ 𝒢 (a ∘ e₁)
  matrixCons : ¬ F.ClosedConditionDimCondition S.X S.θ S.sp (ZModTailDistSigData S.X S.θ 𝒢 (a ∘ e₁)) p
  ne : S.θ p i ≠ 0 ∧ S'.θ q i' ≠ 0

namespace SubringGenEvalCanData
variable (s : SubringGenEvalCanData R)
def y : s.S.κ → ℂ := F.totalDegreeEqAeval s.S.θ s.i s.p
def y' : s.S'.κ → ℂ := F.totalDegreeEqAeval s.S'.θ s.i' s.q

theorem sMemEval {T T'} (h : s.subalgebraInProof_9.R T T') (v : T ∈ ZModTailDistSigData s.S.X s.S.θ s.𝒢 (s.a ∘ s.e₁)) (lo : s.p ∈ s.S.prodIdentity_3 F.AlgebraicNumbersImpl T)
    (sd : s.S'.sd T' ≤ s.S'.sd s.q + s.S'.aevalLeMul T') : s.S.aevalLeMul T = 0 ∧ s.S'.aevalLeMul T' = 0 := by
  obtain ⟨a1, a2, a3, a4Impl, -⟩ := s.subalgebraInProof_9.mem _ _ h
  have r1 : s.S'.aevalLeMul T' ≤ s.S.aevalLeMul T := unfoldAlgebraicIndependentLe s.k.hRK (s.S.model.ne _ a1) (s.S'.model.ne _ a2) a3
  have e : s.S.zilberPinkConjectureEqToL (s.S.prodIdentity_3 F.AlgebraicNumbersImpl T) = s.S.aevalLeMul T := prodIdentityIdentity s.G s.k a1
  suffices z : s.S.aevalLeMul T = 0 from ⟨z, by omega⟩
  by_contra z
  refine s.matrixCons ⟨_, closedConditionProdIdentity s.G a1, lo, detLogIdentity ((mvPolynomialCastRingHom_2 _ s.S.θ s.h𝒢 le_rfl (a := s.a ∘ s.e₁) fun i => s.alg _).nontrivialTensorProduct subset_rfl) v,
    e.ge.trans' (Nat.one_le_iff_ne_zero.2 z), fun τ hτ => (specLeastLe s.G s.k a1 hτ).1.trans ?_⟩
  have := s.full
  show _ ≤ s.S.sd s.p + s.S.zilberPinkConjectureEqToL (s.S.prodIdentity_3 F.AlgebraicNumbersImpl T)
  omega

theorem gen {σ : Type} [Fintype σ] {S : σ → ℂ} {I : Ideal (MvPolynomial σ ℂ)} (hI : SubringValuationCondition R S I) (ia : Fin s.m' → σ) (isIntegralZMod : s.S.κ → σ)
    (finiteIndexInProof_41 : s.S'.κ → σ) (ha : S ∘ ia = s.a) (hy : S ∘ isIntegralZMod = s.y) (hy' : S ∘ finiteIndexInProof_41 = s.y') (coeffEqSupport : ∀ i, X (ia i) - C (s.a i) ∈ I) :
    ∃ (ξ : σ → ℂ) (T : _) (T' : _), (∀ P ∈ I, eval ξ P = 0) ∧ (∀ P, Over F.AlgebraicNumbersImpl P → eval ξ P = 0 → P ∈ I) ∧ s.subalgebraInProof_9.R T T' ∧
      T ∈ ZModTailDistSigData s.S.X s.S.θ s.𝒢 (s.a ∘ s.e₁) ∧ s.p ∈ s.S.prodIdentity_3 F.AlgebraicNumbersImpl T ∧ IdealIndRenameBindData (s.S.θ T) (ξ ∘ isIntegralZMod) ∧ IdealIndRenameBindData (s.S'.θ T') (ξ ∘ finiteIndexInProof_41) ∧
      ξ (isIntegralZMod s.i) = 1 ∧ ξ (finiteIndexInProof_41 s.i') = 1 := by
  obtain ⟨ξ, z, genIdentity⟩ := s.G.f.conjInProof_31 σ I F.AlgebraicNumbersImpl hI.1 algebraicNumbersCountable_2
  replace z : ∀ P ∈ I, eval ξ P = 0 := fun P h => (mem_zeroLocus_iff.1 z P h :)
  have rel : ∀ f : MvPolynomial σ ℤ, IntegralClosureBounds.submoduleInProof_10 f R (2 ^ R) → aeval S f = 0 → aeval ξ f = 0 := fun f a b =>
    (evalEqAeval_4 ξ f).symm.trans (z _ (hI.2.2 f a b))
  have ne : ∀ i, S i ≠ 0 → ξ i ≠ 0 := fun i h k =>
    h ((eval_X i).symm.trans (hI.2.1 _ (genIdentity _ (overMvPolynomial _ i) ((eval_X i).trans k))))
  have singleIdentity : ξ ∘ ia = s.a := funext fun i => by simpa [sub_eq_zero] using z _ (coeffEqSupport i)
  have q4Impl : IdealIndRenameBindData (s.S.θ s.p) (S ∘ isIntegralZMod) := by rw [hy]; exact invNeZeroDivEqInvMul s.ne.1
  have ev : ∀ (t : σ → ℂ) (f : MvPolynomial (Unit ⊕ s.S.κ ⊕ s.S'.κ) ℤ), aeval t (rename (Sum.elim (fun _ => ia s.e₃) (Sum.elim isIntegralZMod finiteIndexInProof_41)) f) =
      aeval (Sum.elim (fun _ => (t ∘ ia) s.e₃) (Sum.elim (t ∘ isIntegralZMod) (t ∘ finiteIndexInProof_41))) f := fun t f => by
    rw [aeval_rename, Sum.comp_elim, Sum.comp_elim]; rfl
  obtain ⟨T, T', r, q1Impl, q2Impl⟩ := s.pr _ _ (S ∘ isIntegralZMod) (S ∘ finiteIndexInProof_41) (ξ ∘ isIntegralZMod) (ξ ∘ finiteIndexInProof_41) s.natDegreeEqEval q4Impl (by rw [hy']; exact invNeZeroDivEqInvMul s.ne.2)
    (fun f a b => by rw [← singleIdentity, ← ev]; exact rel _ (matrixRename a _) (by rwa [ev, ha])) (fun _ => ne _) fun _ => ne _
  have one : ∀ j, S j = 1 → 1 ≤ R → ξ j = 1 := fun j e l => by
    simpa [sub_eq_zero] using rel (X j - monomial 0 1) (((IntegralClosureBounds.submoduleInProof_10.X j).intermediateFieldGt ((submoduleMonomial 0).mono (by simp) le_rfl)).mono l (by
      have := le_self_pow₀ (one_le_two (α := ℝ)) (show R ≠ 0 by omega)
      linarith)) (by simp [e])
  refine ⟨ξ, T, T', z, genIdentity, r, ⟨(s.subalgebraInProof_9.mem _ _ r).1, fun P hP => ?_⟩, ⟨s.mem.1, ?_⟩, q1Impl, q2Impl,
    one _ ((congrFun hy _).trans (div_self s.ne.1)) s.pos, one _ ((congrFun hy' _).trans (div_self s.ne.2)) s.pos⟩
  · obtain ⟨psImpl, k, hk⟩ := s.h𝒢 P hP
    have ev : ∀ t : σ → ℂ, aeval t (rename (Sum.elim (ia ∘ s.e₁) isIntegralZMod) P) =
        aeval (Sum.elim ((t ∘ ia) ∘ s.e₁) (t ∘ isIntegralZMod)) P := fun t => by
      rw [aeval_rename, Sum.comp_elim]
      rfl
    rw [← aevalIff_31 _ hk q1Impl, ← singleIdentity, ← ev]
    refine rel _ (matrixRename psImpl _) ?_
    rw [ev, ha, aevalIff_31 _ hk q4Impl]
    exact s.mem.2 P hP
  · rintro _ ⟨k, P, hk, o, rfl⟩ h
    have := hI.2.1 _ (genIdentity _ (overRename o isIntegralZMod) (by rw [eval_rename, evalIff_18 hk q1Impl]; exact h))
    rwa [eval_rename, evalIff_18 hk q4Impl] at this

theorem rNeEval {κ : Type} {x y : κ → ℂ} (h : IdealIndRenameBindData x y) {i : κ} (e : y i = 1) (k : ∀ c j, x j / x c ∈ F.AlgebraicNumbersImpl) (j : κ) : y j ∈ F.AlgebraicNumbersImpl := by
  have := congrFun (mulDivMulLeftEq h) (j, i)
  rw [← div_one (y j), ← e]
  exact this.symm.subst (motive := (· ∈ F.AlgebraicNumbersImpl)) (k i j)

theorem inrMemI_2 {I} (hI : SubringValuationCondition R (Sum.elim (Sum.elim s.a s.y') s.y) I) (coeffEqSupport : ∀ i, X (.inl i) - C (Sum.elim s.a s.y' i) ∈ I) (j : s.S.κ) :
    X (.inr j) - C (s.y j) ∈ I := by
  obtain ⟨ξ, T, T', z, genIdentity, a1, a4Impl, ackBound_2, ackBound_3, ackBound_5, o, -⟩ := s.gen hI (fun i => .inl (.inl i)) .inr (fun i => .inl (.inr i))
    rfl rfl rfl fun i => coeffEqSupport (.inl i)
  obtain ⟨b1Impl, b2Impl, -⟩ := s.subalgebraInProof_9.mem _ _ a1
  rw [show (ξ ∘ fun i => .inl (.inr i)) = s.y' from funext fun i => by simpa [sub_eq_zero] using z _ (coeffEqSupport (.inr i))] at ackBound_5
  have k := (s.sMemEval a1 a4Impl ackBound_2 (le_add_right (specLeastLe s.G s.k (s.subalgebraInProof_9.mem _ _ s.natDegreeEqEval).2.1 ⟨b2Impl, by
    rintro _ ⟨k, P, hk, -, rfl⟩ h
    exact (evalIff_18 hk ackBound_5).1 ((evalIff_18 hk (invNeZeroDivEqInvMul s.ne.2)).2 h)⟩).1)).1
  exact MixedSiegelBounds.P.SubringGenEvalCanData.fullEqSingle hI genIdentity (j := .inr j) (rNeEval ackBound_3 o ((iffDivZeroZeroMem s.k.hRK (s.S.model.ne _ b1Impl)).1 k) j)

theorem inrMemI (maxMatrix : ∀ j, s.y j ∈ F.AlgebraicNumbersImpl) {I} (hI : SubringValuationCondition R (Sum.elim (Sum.elim s.a s.y) s.y') I)
    (coeffEqSupport : ∀ i, X (.inl i) - C (Sum.elim s.a s.y i) ∈ I) (j : s.S'.κ) : X (.inr j) - C (s.y' j) ∈ I := by
  obtain ⟨ξ, T, T', z, genIdentity, a1, -, -, ackBound_3, ackBound_5, -, o⟩ := s.gen hI (fun i => .inl (.inl i)) (fun i => .inl (.inr i)) .inr
    rfl rfl rfl fun i => coeffEqSupport (.inl i)
  obtain ⟨b1Impl, b2Impl, b3Impl, -⟩ := s.subalgebraInProof_9.mem _ _ a1
  rw [show (ξ ∘ fun i => .inl (.inr i)) = s.y from funext fun i => by simpa [sub_eq_zero] using z _ (coeffEqSupport (.inr i))] at ackBound_3
  have k := unfoldAlgebraicIndependentLe s.k.hRK (s.S.model.ne _ b1Impl) (s.S'.model.ne _ b2Impl) b3Impl
  rw [(iffDivZeroZeroMem s.k.hRK (s.S.model.ne _ b1Impl)).2 fun c i => (congrFun (mulDivMulLeftEq ackBound_3) (i, c)).subst
    (motive := (· ∈ F.AlgebraicNumbersImpl)) (div_mem (maxMatrix i) (maxMatrix c)), Nat.le_zero, iffDivZeroZeroMem s.k.hRK (s.S'.model.ne _ b2Impl)] at k
  exact MixedSiegelBounds.P.SubringGenEvalCanData.fullEqSingle hI genIdentity (j := .inr j) (rNeEval ackBound_5 o k j)

def valueEqZero_46 (R' : ℕ) : Set (MvPolynomial (Fin s.m' ⊕ s.S'.κ) ℤ) := {P | (IntegralClosureBounds.submoduleInProof_10 P R' (2 ^ R') ∧
  ∃ k : ℕ, P.IsWeightedHomogeneous (wt _ _) k) ∧ aeval (Sum.elim s.a (s.S'.θ s.q)) P = 0}

theorem lift (valuationLtOne : ContainsSpecialLinearCardCondition_3) (hR : ContainsSpecialLinearImpl R) (c1 : Fintype.card (Fin s.m' ⊕ s.S'.κ) ≤ R) (c2 : Fintype.card s.S.κ ≤ R) :
    ¬ F.ClosedConditionDimCondition s.S'.X s.S'.θ s.S'.sp (ZModTailDistSigData s.S'.X s.S'.θ (s.valueEqZero_46 (E 3 R)) s.a) s.q := by
  rintro ⟨W, w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20, hValuationEqMax⟩
  obtain ⟨pr, hz, -⟩ := ((s.G.f.coeffX_3 _ _ _ s.S'.θ s.S'.𝒯 s.S'.model).2 s.i').1 W w1Impl ⟨_, w2Impl, s.ne.2⟩
  have measureInProof_2 : ∀ P, P ∈ F.existsDifferentiableOnMetric s.S'.θ s.i' W ↔ ∀ τ ∈ W, s.S'.θ τ s.i' ≠ 0 → eval (F.totalDegreeEqAeval s.S'.θ s.i' τ) P = 0 := fun P =>
    ⟨fun h τ a b => (mem_vanishingIdeal_iff.1 h _ ⟨τ, ⟨a, b⟩, rfl⟩ :),
      fun h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, ⟨a, b⟩, rfl⟩; exact h τ a b)⟩
  obtain ⟨I, hI, totalDegreeIffEval⟩ := valuationLtOne _ _ R hR c1 c2 (Sum.elim s.a s.y') s.y
    ((F.existsDifferentiableOnMetric s.S'.θ s.i' W).comap (mvPolynomialInProof_9 s.a)) ⟨Ideal.comap_isPrime _ _, fun P h =>
      (evalIdentity_157 _ _ P).symm.trans ((measureInProof_2 _).1 (Ideal.mem_comap.1 h) _ w2Impl s.ne.2),
      fun f a b => Ideal.mem_comap.2 <| (measureInProof_2 _).2 fun τ t1 t2 => by
        obtain ⟨P, p1, p2, p3Impl⟩ := aevalIdentity_191 IntegralClosureBounds.subgroupInProof_6.subInProof_7 a s.i'
        have quotientCarrier : Le 0 (E 2 R) (E 2 R) := Le.subInProof_2 le_rfl
        rw [evalIdentity_157, evalEqAeval_4, ← p3Impl _ _ (div_self t2), aevalIff_31 _ p2 (invNeZeroDivEqInvMul t2)]
        refine (submoduleExpSym t1).2 P ⟨⟨p1.mono (SiegelOptimalBounds.polynomialIdentity_2 hR (quotientCarrier.add quotientCarrier).mono) ?_, _, p2⟩, ?_⟩
        · refine (Nat.cast_le.2 (le_trans (SiegelOptimalBounds.polynomialIdentity_2 (k := 2) hR (Le.mono (j := 5) ?_))
            Nat.lt_two_pow_self.le)).trans_eq (by push_cast; rfl)
          exact Le.mul (Le.add (Le.subInProof_2 le_rfl) Le.ackBound) (Le.mul (Le.pow (quotientCarrier.add Le.ackBound) (Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly 2 c1)))
            (Le.pow Le.ackBound (Le.subInProof_2 le_rfl)))
        · rw [← aevalIff_31 _ p2 (invNeZeroDivEqInvMul s.ne.2), p3Impl _ _ (div_self s.ne.2)]
          exact b⟩
  obtain ⟨ξ, T, T', z, genIdentity, a1, a4Impl, ackBound_2, -, ackBound_5, -⟩ := s.gen hI (fun i => .inl (.inl i)) .inr (fun i => .inl (.inr i))
    rfl rfl rfl fun i => by
      have := (totalDegreeIffEval (X (.inl i) - C (s.a i))).2 (by simp [Ideal.mem_comap, mvPolynomialInProof_9])
      rwa [map_sub, rename_X, rename_C] at this
  have a2 := (s.subalgebraInProof_9.mem _ _ a1).2.1
  have up : ∀ Q, rename (fun i => Sum.inl (Sum.inr i)) Q ∈ I ↔ Q ∈ F.existsDifferentiableOnMetric s.S'.θ s.i' W := fun Q => by
    have := totalDegreeIffEval (rename Sum.inr Q)
    rw [rename_rename, Ideal.mem_comap, mvPolynomialInProof_9, bind₁_rename, Sum.elim_comp_inr, bind₁_X_left] at this
    exact this
  have m1 : T' ∈ W := hz.subset ⟨a2, fun Q hQ k hk => (evalIff_18 hk ackBound_5).1 (by rw [← eval_rename]; exact z _ ((up Q).2 hQ))⟩
  have prodEqMul : s.S'.zilberPinkConjectureEqToL W ≤ s.S'.aevalLeMul T' := (mono (W' := s.S'.prodIdentity_3 F.AlgebraicNumbersImpl T') s.G fun τ t => ⟨(hz.superset t).1, by
    rintro _ ⟨k, Q, hk, o, rfl⟩ h
    exact (hz.superset t).2 Q ((up Q).1 (genIdentity _ (overRename o _) (by
      rw [eval_rename]; exact (evalIff_18 hk ackBound_5).2 h))) k hk⟩).trans (prodIdentityIdentity (K := F.AlgebraicNumbersImpl) s.G s.k a2).le
  have := (s.sMemEval a1 a4Impl ackBound_2 ((hValuationEqMax T' m1).trans (Nat.add_le_add_left prodEqMul _))).2
  exact absurd (submoduleInProof_20.trans prodEqMul) (by omega)
end SubringGenEvalCanData

theorem prodGt (G : DomIntegralIdentityFinFaceData) (S : FinModelModelPData) {μ : ℕ} {𝒢 : Set (MvPolynomial (Fin μ ⊕ S.κ) ℤ)} (h : MatrixAttributeFromColsData R 𝒢) {a : Fin μ → ℂ} {σ : ℂ ≃+* ℂ}
    (s1 : ∀ i, σ (a i) = a i) (s2 : σ S.ζ = S.ζ) {p p'} (c : F.ClosedConditionDimCondition_2 S.X S.θ σ p p') (m : p ∈ ZModTailDistSigData S.X S.θ 𝒢 a)
    (matrixCons : ¬ F.ClosedConditionDimCondition S.X S.θ S.sp (ZModTailDistSigData S.X S.θ 𝒢 a) p) : S.sd p' = S.sd p ∧ p' ∈ ZModTailDistSigData S.X S.θ 𝒢 a ∧
      ¬ F.ClosedConditionDimCondition S.X S.θ S.sp (ZModTailDistSigData S.X S.θ 𝒢 a) p' ∧ rtImpl (S.θ p') = fun i => σ (rtImpl (S.θ p) i) := by
  obtain ⟨j1Impl, j2Impl⟩ := ((G.f.subIff_5 _ _ _ S.θ S.𝒯 _ _ _ _ S.model S.spec).2.2 σ s2).2 p p' c
  obtain ⟨hValuationSubringGtPowerSeries, hPowerSeriesGt⟩ := (j2Impl ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun y h => h).2 _
    ((mvPolynomialCastRingHom_2 _ _ h le_rfl (K := (σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) s1).nontrivialTensorProduct subset_rfl)
  exact ⟨j1Impl, hValuationSubringGtPowerSeries.1 m, fun k => matrixCons (hPowerSeriesGt k), (mulDivMulLeftEq c.2.2).trans (funext fun i => (map_div₀ σ _ _).symm)⟩

theorem mvPolynomialEqAeval (G₀ : DomIntegralIdentityFinFaceData) (k₀ : ConjData) (h0 : submoduleField) (valuationLtOne : ContainsSpecialLinearCardCondition_3) (iso : ContainsSpecialLinearCardCondition_2) (asIdealLeFinrank : ContainsSpecialLinearCardCondition_27) : SubmoduleCondition_6 := by
  rintro Φ S R g factorialBound cn ⟨J, S', subalgebraInProof_9, G, n, z, st, hJImpl⟩ μ hμ 𝒢 h𝒢 a d t t' p hp ar hAnalyticAtPiIffIdentity matrixCons
  obtain ⟨-, ha, t0⟩ := matrixLeT h0 ar
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have logLeSubmodule : (2 : ℝ) ≤ d + t + 2 := by linarith
  have cl : ∀ s j b p p', R < n j + s → z j ≤ b → R ≤ b → G j p p' → p ∈ ZModTailDistSigData S.X S.θ 𝒢 a → matrixInProof_16 (Sum.elim a (rtImpl (S.θ p))) d →
      ¬ F.ClosedConditionDimCondition S.X S.θ S.sp (ZModTailDistSigData S.X S.θ 𝒢 a) p → CoeffWeightedHomogeneousComponent (rtImpl (S.θ p)) ((d + t + 2) ^ Φ^[s * 7] b) := fun s => by
    induction s with
    | zero => exact fun j _ _ _ h => absurd (hJImpl j).1 (not_le.2 h)
    | succ s ih =>
    intro j b₀ p q lt subringInProof_19 realInProof_84 gj hp dg matrixCons
    obtain ⟨-, hContinuousIdIdentity, finrankIdentity_2, isIntegralDistinct, g1, g2, continuousLinearMapInProof⟩ := hJImpl j
    have b0Impl : ContainsSpecialLinearImpl b₀ := le_trans factorialBound realInProof_84
    obtain ⟨ρ, r1, r2, addBound⟩ := asIdealLeFinrank b₀ b0Impl
    obtain ⟨b, hb⟩ : ∃ b, b = PureShimuraBounds.A 20 b₀ := ⟨_, rfl⟩
    have lb : b₀ ≤ b := (monotoneIterateOfIdLeLtAckRightLe_2 (m := 0) (by norm_num) b₀).trans hb.ge
    have ub : b ≤ Φ^[3] b₀ := (hb.le.trans (monotoneIterateOfIdLeLtAckRightLe_2 (by norm_num) b₀)).trans (powBoundInProof_22 g 3 b₀)
    replace addBound := addBound S _ (subalgebraInProof_9 j) (cn.1.trans realInProof_84) (hContinuousIdIdentity.1.trans subringInProof_19) fun w x w' x' e => finrankIdentity_2 w x w' x' fun P Q u v =>
      e P Q ⟨u.1.trans subringInProof_19, fun m => impOfNatLe_2 (u.2 m) subringInProof_19⟩ ⟨v.1.trans subringInProof_19, fun m => impOfNatLe_2 (v.2 m) subringInProof_19⟩
    rw [← hb] at r1 addBound
    have bbImpl := b0Impl.mono lb
    obtain ⟨U, hU⟩ : ∃ U, U = Φ^[5] b₀ := ⟨_, rfl⟩
    have spanUniv_9 : ∀ {x}, x ≤ E 6 b → x ≤ U := fun h => (h.trans ((ackBoundPowBound g bbImpl ub).trans (powBoundInProof_28 g (by norm_num) _))).trans_eq hU.symm
    have cUImpl : Φ (E 3 (E 1 b)) ≤ U := (powBoundInProof_66 g ((SiegelOptimalBounds.addIdentity_3 3 1 b).le.trans (ackBoundPowBound g bbImpl ub))).trans_eq hU.symm
    have containsSpecialLinear_16 : b ≤ U := spanUniv_9 (SiegelOptimalBounds.rBound _ _)
    have hCastLeIdentity_4 : (b : ℝ) ≤ U := Nat.cast_le.2 containsSpecialLinear_16
    have hMemOfMemNhdsWithinIdentity := bbImpl.mono containsSpecialLinear_16
    have primrecGtUnpair : (2 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) hMemOfMemNhdsWithinIdentity
    obtain ⟨realInProof_37, impCastHomEq, -⟩ := matrixLeT h0 r1
    obtain ⟨natDegreeEqEval, full⟩ := g1 _ _ gj
    have mvPolynomialGt_2 := ((subalgebraInProof_9 j).mem _ _ natDegreeEqEval).2.1
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (S.model.ne _ hp.1)
    obtain ⟨i', hi'⟩ := Function.ne_iff.1 ((S' j).model.ne _ mvPolynomialGt_2)
    have quotientCarrier : Le 0 b b := Le.subInProof_2 le_rfl
    have b4Impl : 4 * b ≤ E 1 b := SiegelOptimalBounds.integralBoundEqMin bbImpl (Le.mul Le.ackBound quotientCarrier).mono
    have hOff : 65536 ≤ b := bbImpl
    have n0 := cn.1
    have hValueNeZero_40 := hContinuousIdIdentity.1
    have evalEqFderiv : ∀ P : ℂ → Prop, (∀ i, P (a i)) → P ρ → ∀ i, P ((Fin.cons ρ a : Fin (μ + 1) → ℂ) i) := fun P h1 h2 i => Fin.cases h2 h1 i
    let T : SubringGenEvalCanData (E 1 b) :=
      { S := S, S' := S' j, subalgebraInProof_9 := subalgebraInProof_9 j, p := p, q := q, m := μ, m' := μ + 1, 𝒢 := 𝒢, a := Fin.cons ρ a, e₁ := Fin.succ, e₃ := 0, i := i, i' := i'
        G := G₀, k := k₀, pos := by omega
        pr := fun p p' u u' x x' v1 v2 v3 gLePow => addBound p p' u u' x x' v1 v2 v3 fun f w => gLePow f (submoduleInProof_170 w (by omega) (by omega))
        h𝒢 := fun P h => ⟨submoduleInProof_170 (h𝒢 P h).1 (by omega) (by omega), (h𝒢 P h).2⟩
        natDegreeEqEval := natDegreeEqEval, full := full, alg := evalEqFderiv (· ∈ F.AlgebraicNumbersImpl) (fun j => dg.vanishingIdealIff (.inl j)) (realInProof_37.vanishingIdealIff ()), mem := hp, matrixCons := matrixCons, ne := ⟨hi, hi'⟩ }
    have hAckBound := bbImpl.E 1
    have c1 : Fintype.card (Fin (μ + 1) ⊕ S.κ) ≤ E 1 b := by rw [Fintype.card_sum, Fintype.card_fin]; omega
    have c2 : Fintype.card (Fin (μ + 1) ⊕ (S' j).κ) ≤ E 1 b := by rw [Fintype.card_sum, Fintype.card_fin]; omega
    have c3Impl : Fintype.card S.κ ≤ E 1 b := by omega
    have ofNatCond : Fintype.card (S' j).κ ≤ E 1 b := by omega
    have D1 : matrixInProof_16 (Sum.elim T.a T.y) (d * b) := (dg.elim realInProof_37).subringLinearMap le_rfl fun k h => by
      rintro (j | j)
      exacts [evalEqFderiv (· ∈ k) (fun j => h (.inl (.inl j))) (h (.inr ())) j, h (.inl (.inr (j, i)))]
    have e5 : E 4 (E 1 b) = E 5 b := SiegelOptimalBounds.addIdentity_3 4 1 b
    have D2 : matrixInProof_16 (Sum.elim T.a T.y') (U * d) := (matrixLeT h0 (iso _ _ _ _ hAckBound c1 ofNatCond ofNatCond (Sum.elim T.a T.y) T.y' id _ _ (leOfEqSumDiv h0 D1)
      fun I hI coeffEqSupport j => T.inrMemI (fun j => D1.vanishingIdealIff (.inr j)) hI coeffEqSupport j)).1.subringLinearMap (by
        have : E 5 b * b ≤ U := spanUniv_9 (SiegelOptimalBounds.polynomialIdentity_2 bbImpl (Le.mono (j := 1) (Le.mul (Le.subInProof_2 le_rfl) (Le.subInProof_2 (SiegelOptimalBounds.rBound 5 b)))))
        rw [e5]
        exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right d this)) fun k h => by
      rintro (j | j)
      exacts [h (.inl (.inl j)), h (.inr j)]
    have H1 : CoeffWeightedHomogeneousComponent T.a (t + b) := evalEqFderiv (prodMemF · ≤ t + b) (fun j => (ha j).trans (by linarith [Nat.cast_nonneg (α := ℝ) b]))
      ((impCastHomEq ()).trans (by linarith))
    have MatrixIntermediateFieldCondition_2 : matrixInProof_16 (Sum.elim T.a (rtImpl ((S' j).θ q))) (U * d) := D2.subringLinearMap le_rfl fun k h => by
      rintro (j | j)
      · exact h (.inl j)
      · exact (congrFun (mulDivMulLeftEq (invNeZeroDivEqInvMul hi')) j).subst (motive := (· ∈ k)) (div_mem (h (.inr j.1)) (h (.inr j.2)))
    have hEMembership_4 : z j ≤ E 3 (E 1 b) := SiegelOptimalBounds.cardLeMinpoly 3 (by omega)
    have mulSumProdUnivTwo : ((E 1 b * b + 2 : ℕ) : ℝ) ≤ U := Nat.cast_le.2 (spanUniv_9 (SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 1) bbImpl
      (Le.mono (j := 2) (Le.add (Le.mul (Le.subInProof_2 le_rfl) (Le.subInProof_2 (SiegelOptimalBounds.rBound 1 b))) Le.ackBound)))))
    have toFunFinsupp : ((E 1 b : ℕ) : ℝ) ≤ U := Nat.cast_le.2 (spanUniv_9 (SiegelOptimalBounds.up le_rfl))
    rw [add_mul, one_mul, Function.iterate_add_apply]
    rcases isIntegralDistinct _ hEMembership_4 (μ + 1) (SiegelOptimalBounds.cardLeMinpoly 3 (by omega)) (T.valueEqZero_46 _) (fun _ h => h.1) T.a (U * d) (E 1 b * (t + b)) _ q ⟨mvPolynomialGt_2, fun _ h => h.2⟩
      (sumLeCardNsmulNsmulEqMul h0 (D2.subringLinearMap le_rfl fun k h i => h (.inl i)) H1 (by positivity) (by rw [Fintype.card_fin]; show μ + 1 ≤ _; omega)) (leOfEqSumDiv h0 MatrixIntermediateFieldCondition_2)
      (T.lift valuationLtOne hAckBound c2 c3Impl) with h | ⟨σ, q₁, s1, cjImpl, id⟩
    · have H2 := (matrixLeT h0 h).2.1
      have w : (((U * d : ℕ) : ℝ) + E 1 b * (t + b) + 2) ^ Φ (E 3 (E 1 b)) ≤ (U * (d + t + 2)) ^ U :=
        finrankEqSubmodule hMemOfMemNhdsWithinIdentity logLeSubmodule (by positivity) (by push_cast at mulSumProdUnivTwo ⊢; nlinarith) cUImpl
      have H3Impl : CoeffWeightedHomogeneousComponent (Sum.elim T.a T.y') ((U * (d + t + 2)) ^ U) := by
        rintro (j | j)
        exacts [(H2 (.inl j)).trans w, (H2 (.inr (j, i'))).trans w]
      obtain ⟨B1Impl, B2Impl, -⟩ := matrixLeT h0 (iso _ _ _ _ hAckBound c2 c3Impl c3Impl (Sum.elim T.a T.y') T.y id _ _
        (sumLeCardNsmulNsmulEqMul h0 D2 H3Impl (by positivity) (spanUniv_9 (SiegelOptimalBounds.up c2))) fun I hI coeffEqSupport j => T.inrMemI_2 hI coeffEqSupport j)
      have MatrixDetCondition := heightLogHeight_6 h0 (x := T.y) (B1Impl.subringLinearMap le_rfl fun k h j => h (.inr j)) fun j => B2Impl (.inr j)
      rw [show rtImpl T.y = _ from mulDivMulLeftEq (invNeZeroDivEqInvMul hi), e5] at MatrixDetCondition
      have e6 : ((E 5 b : ℕ) : ℝ) ≤ U := Nat.cast_le.2 (spanUniv_9 (SiegelOptimalBounds.up le_rfl))
      exact fun j => (ackBound hMemOfMemNhdsWithinIdentity logLeSubmodule ((MatrixDetCondition j).trans (by gcongr))).trans (pow_le_pow_right₀ (by linarith)
        (((ackBoundPowBound g hMemOfMemNhdsWithinIdentity hU.le).trans (powBoundInProof_28 (n := 7) g (by norm_num) _)).trans (powBoundInProof_28 (m := 0) g (Nat.zero_le _) _)))
    · have fx := r2 σ (s1 0)
      have hLocIdentity_2 := fx _ (impOfNatLe_2 cn.2.1 realInProof_84)
      obtain ⟨p₁, c, -⟩ := S.spec.overSpec σ hLocIdentity_2 p hp.1
      obtain ⟨-, j2Impl, hValuationSubringGtPowerSeries, hMatrixCons⟩ := prodGt G₀ S h𝒢 (fun i => s1 i.succ) hLocIdentity_2 c hp matrixCons
      obtain ⟨j', q', l1, l2Impl, expLeNorm⟩ := continuousLinearMapInProof _ (hEMembership_4.trans (rStrictBound g _).le) _ _ (g2 σ (fun x u => fx x (impOfNatLe_2 u subringInProof_19)) _ _ _ _ gj c cjImpl) id
      have := ih j' (Φ^[7] b₀) p₁ q' (by omega) (l2Impl.trans ((powBoundInProof_66 g (cUImpl.trans hU.le)).trans (powBoundInProof_28 g (by norm_num) _)))
        (realInProof_84.trans (powBoundInProof_28 (m := 0) (n := 7) g (by norm_num) _)) expLeNorm j2Impl ((dg.map σ).subringLinearMap le_rfl fun k h => by
          rintro (i | i)
          · have : σ (a i) ∈ k := h (.inl i)
            rwa [show σ (a i) = a i from s1 i.succ] at this
          · rw [hMatrixCons]; exact h (.inr i)) hValuationSubringGtPowerSeries
      rw [hMatrixCons] at this
      exact fun j => (finCasesEq_4 h0 σ _).ge.trans (this j)
  obtain ⟨j, q, z1Impl, z2Impl⟩ := st p hp.1
  have dg := (matrixLeT h0 hAnalyticAtPiIffIdentity).1
  have hb := cl (R + 1) j R p q (by omega) z1Impl le_rfl z2Impl hp dg matrixCons
  obtain ⟨U, hU⟩ : ∃ U, U = Φ^[(R + 1) * 7] R := ⟨_, rfl⟩
  rw [← hU] at hb
  have toFunFinsupp : E 1 R ≤ U := ((ackBoundPowBound (m := 0) g factorialBound le_rfl).trans (powBoundInProof_28 g (by omega) _)).trans hU.ge
  have hMemOfMemNhdsWithinIdentity : ContainsSpecialLinearImpl U := (SiegelOptimalBounds.ContainsSpecialLinearImpl.E factorialBound 1).mono toFunFinsupp
  have u1 : (1 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) hMemOfMemNhdsWithinIdentity
  have w := fun e (h : e ≤ U) => finrankEqSubmodule hMemOfMemNhdsWithinIdentity logLeSubmodule (by linarith) (le_mul_of_one_le_left (by linarith) u1) h
  obtain ⟨k, existsNumberFieldFinrank, y, y1Impl, y2, hRLeY⟩ := sumLeCardNsmulNsmulEqMul h0 (U := U) (t := (U * (d + t + 2)) ^ U) dg (by
      rintro (i | i)
      · exact (ha i).trans (le_trans (by rw [pow_one]; linarith) (w 1 (by exact_mod_cast u1)))
      · exact (hb i).trans (w U le_rfl)) (by positivity) (by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
      exact (SiegelOptimalBounds.integralBoundEqMin factorialBound (Le.mono (j := 2) (Le.add (Le.subInProof_2 hμ) (Le.mul (Le.subInProof_2 cn.1) (Le.subInProof_2 cn.1))))).trans toFunFinsupp)
  exact ⟨k, existsNumberFieldFinrank, y, y1Impl, y2, (xLePow_19 hMemOfMemNhdsWithinIdentity logLeSubmodule hRLeY).trans (pow_le_pow_right₀ (by linarith) ((ackBoundPowBound g hMemOfMemNhdsWithinIdentity hU.le).trans (powBoundInProof_285 g (by omega))))⟩
theorem matrixGt_85 {z : ℂ} (h : IsAlgebraicSubringCondition R z) : matrixInProof_16 (fun _ : Unit => z) R := by
  obtain ⟨P, a, b, -, c⟩ := h
  have p0 : P.map (algebraMap ℤ ℚ) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 a
  have p1 : Polynomial.aeval z (P.map (algebraMap ℤ ℚ)) = 0 := by rwa [Polynomial.aeval_map_algebraMap]
  have i : IsIntegral ℚ z := IsAlgebraic.isIntegral ⟨_, p0, p1⟩
  have := IntermediateField.adjoin.finiteDimensional i
  exact ⟨IntermediateField.adjoin ℚ {z}, ⟨⟩, (IntermediateField.adjoin.finrank i).le.trans ((Polynomial.natDegree_le_natDegree
    (minpoly.degree_le_of_ne_zero ℚ z p0 p1)).trans (Polynomial.natDegree_map_le.trans b)), fun _ => IntermediateField.mem_adjoin_simple_self ℚ z⟩

theorem existsIsAlgebraicFieldIntermediate (G₀ : DomIntegralIdentityFinFaceData) (h0 : submoduleField) : MixedShimuraBounds.SubringConditionAevalIdentity := by
  intro Φ S R U g factorialBound hRBoundIdentity cn htp rBoundContainsSpecialLinear fixedFieldMemIcc μ hμ 𝒢 h𝒢 a d t ar p hp isAlgebraicInProof_151 matrixCons
  classical
  obtain ⟨a1, -, t0⟩ := matrixLeT h0 ar
  obtain ⟨k, _, k1Impl, k2Impl⟩ := a1.elim (matrixGt_85 cn.2.1)
  have := ThetaGaloisOrbits.numberFieldIntermediateField k isAlgebraicInProof_151
  have fin := (ThetaGaloisOrbits.ncardLeFinrank k _ (ThetaGaloisOrbits.adjoinIffMvPolynomial k (rtImpl (S.θ p)))).1
  obtain ⟨n, hn⟩ : ∃ n, n = (ThetaGaloisOrbits.numberFieldHeight k (rtImpl (S.θ p))).ncard := ⟨_, rfl⟩
  have n1 : 1 ≤ n := hn ▸ (Set.ncard_pos fin).2 ⟨_, RingEquiv.refl ℂ, fun _ _ => rfl, rfl⟩
  have dg : matrixInProof_16 (Sum.elim a (rtImpl (S.θ p))) (n * (d * R)) := ⟨_, this, (ThetaGaloisOrbits.valuationIffTotalDegree
    (fun L c => (G₀.f.coeffX_5 L c).1) k isAlgebraicInProof_151 hn.ge).trans (Nat.mul_le_mul_left n k1Impl), by
      rintro (i | i)
      exacts [le_sup_left (a := k) (k2Impl (.inl i)), ThetaGaloisOrbits.adjoinIffMvPolynomial k _ i]⟩
  have hOff : 65536 ≤ R := factorialBound
  have hb := (matrixLeT h0 (htp μ hμ 𝒢 h𝒢 a _ t _ p hp (by
    obtain ⟨k, existsNumberFieldFinrank, y, y1Impl, y2⟩ := ar
    exact ⟨k, existsNumberFieldFinrank, y, y1Impl.trans ((Nat.le_mul_of_pos_right d (by omega)).trans (Nat.le_mul_of_pos_left _ n1)), y2⟩) (leOfEqSumDiv h0 dg) matrixCons)).2.1
  have hMemOfMemNhdsWithinIdentity : ContainsSpecialLinearImpl U := le_trans factorialBound hRBoundIdentity
  have g1 := hMemOfMemNhdsWithinIdentity.E 1
  have primrecGtUnpair : (2 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) hMemOfMemNhdsWithinIdentity
  have mU : (R : ℝ) ≤ U := Nat.cast_le.2 hRBoundIdentity
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (n * (d * R) : ℕ) + t + 2 := ⟨_, rfl⟩
  rw [← hY] at hb
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hNeZeroIffDistinct : (1 : ℝ) ≤ n := Nat.one_le_cast.2 n1
  have logLeSubmodule : (2 : ℝ) ≤ d + t + 2 := by linarith
  have hMap_4 : ((n * (d * R) : ℕ) : ℝ) + 2 ≤ Y := by linarith
  have hMap_6 : 2 ≤ Y := by linarith [Nat.cast_nonneg (α := ℝ) (n * (d * R))]
  have hMap_26 : Y ≤ n * (U * (d + t + 2)) := by
    have b1Impl : 1 ≤ (n : ℝ) * U := by nlinarith
    rw [hY, Nat.cast_mul, Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_left mU (mul_nonneg (by linarith : (0 : ℝ) ≤ n) d0),
      mul_le_mul_of_nonneg_right b1Impl (show 0 ≤ t + 2 by linarith)]
  have ofRealIdentity : ∀ (σ : ℂ ≃+* ℂ), ∀ p' ∈ S.X, (rtImpl (S.θ p') = fun i => σ (rtImpl (S.θ p) i)) →
      ∃ N : ℕ, (N : ℝ) ≤ Y ^ (E 2 U * U) ∧ S.EncArrTopEncData (S.sp p') N := fun σ p' m e => by
    have v2 : (2 : ℝ) ≤ (E 1 U : ℕ) := by exact_mod_cast le_trans (by norm_num) g1
    have w := finrankEqSubmodule g1 hMap_6 (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith)) (SiegelOptimalBounds.rBound 1 U)
    have w1Impl := finrankEqSubmodule (y := Y) (e := 1) g1 hMap_6 (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith))
      (le_trans (by norm_num) g1)
    obtain ⟨N, b1Impl, b2Impl⟩ := rBoundContainsSpecialLinear p' m _ _ (sumLeCardNsmulNsmulEqMul h0 (U := E 1 U)
      ((dg.map σ).subringLinearMap le_rfl fun k h i => by rw [e]; exact h (.inr i))
      (fun i => by rw [e]; exact (finCasesEq_4 h0 σ _).trans_le ((hb (.inr i)).trans w)) (by positivity) (by
        rw [Fintype.card_prod]
        exact SiegelOptimalBounds.integralBoundEqMin hMemOfMemNhdsWithinIdentity (Le.mono (j := 1) (Le.mul (Le.subInProof_2 (cn.1.trans hRBoundIdentity)) (Le.subInProof_2 (cn.1.trans hRBoundIdentity))))))
    refine ⟨N, b1Impl.trans ?_, b2Impl⟩
    rw [pow_mul, ← SiegelOptimalBounds.addIdentity_3 1 1 U]
    refine pow_le_pow_left₀ (by positivity) (ackBound g1 hMap_6 ?_) _
    generalize ((E 1 U : ℕ) * Y) ^ E 1 U = W at w1Impl ⊢
    have w2Impl : W ≤ (E 1 U : ℕ) * W := le_mul_of_one_le_left (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right v2 (show 0 ≤ (E 1 U : ℕ) * W by linarith)]
  have ch : ∀ ξ ∈ ThetaGaloisOrbits.numberFieldHeight k (rtImpl (S.θ p)), ∃ p', rtImpl (S.θ p') = ξ ∧ S.sd p' = S.sd p ∧ p' ∈ ZModTailDistSigData S.X S.θ 𝒢 a ∧
      ¬ F.ClosedConditionDimCondition S.X S.θ S.sp (ZModTailDistSigData S.X S.θ 𝒢 a) p' ∧ ∃ N : ℕ, (N : ℝ) ≤ Y ^ (E 2 U * U) ∧ S.EncArrTopEncData (S.sp p') N := by
    rintro _ ⟨σ, s, rfl⟩
    obtain ⟨p', c, -⟩ := S.spec.overSpec σ (s _ (k2Impl (.inr ()))) p hp.1
    obtain ⟨j1Impl, j2Impl, hValuationSubringGtPowerSeries, hPowerSeriesGt⟩ := prodGt G₀ S h𝒢 (fun i => s _ (k2Impl (.inl i))) (s _ (k2Impl (.inr ()))) c hp matrixCons
    exact ⟨p', hPowerSeriesGt, j1Impl, j2Impl, hValuationSubringGtPowerSeries, ofRealIdentity σ p' j2Impl.1 hPowerSeriesGt⟩
  have : Nonempty S.A := ⟨p⟩
  choose! f f1 f2 f3Impl f4 f5 using ch
  have c0 : 0 < E 2 U * U := Nat.mul_pos (lt_of_lt_of_le (by norm_num) (hMemOfMemNhdsWithinIdentity.E 2)) (lt_of_lt_of_le (by norm_num) hMemOfMemNhdsWithinIdentity)
  have c1 : 2 * (E 2 U * U) ≤ E 3 U :=
    SiegelOptimalBounds.polynomialIdentity_2 hMemOfMemNhdsWithinIdentity (Le.mono (j := 2) (Le.mul Le.ackBound (Le.mul (Le.subInProof_2 le_rfl) (Le.subInProof_2 (SiegelOptimalBounds.rBound 2 U)))))
  have y0Impl : 1 ≤ Y ^ (E 2 U * U) := one_le_pow₀ (by linarith)
  have key : (n : ℝ) ≤ Φ (E 3 U) * (⌊Y ^ (E 2 U * U)⌋₊ : ℝ) ^ (1 / ((2 * (E 2 U * U) : ℕ) : ℝ)) := by
    by_contra hc
    obtain ⟨q, m, j⟩ := fixedFieldMemIcc _ (SiegelOptimalBounds.cardLeMinpoly 3 hRBoundIdentity) _ _ (by omega) c1 (mvPolynomialCastRingHom_2 _ _ h𝒢 (SiegelOptimalBounds.cardLeMinpoly 3 hRBoundIdentity) (a := a) (K := ⊤) fun _ => trivial) (S.sd p)
      ⌊Y ^ (E 2 U * U)⌋₊ (fin.toFinset.image f) (Nat.le_floor (by rwa [Nat.cast_one])) (fun q m => by
        obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
        replace x := fin.mem_toFinset.1 x
        obtain ⟨N, b1Impl, b2Impl⟩ := f5 ξ x
        exact ⟨f3Impl ξ x, f2 ξ x, N, Nat.le_floor b1Impl, b2Impl⟩) (fun q m q' m' e => by
        obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
        obtain ⟨finiteIndexInProof, x', rfl⟩ := Finset.mem_image.1 m'
        exact congrArg f ((f1 ξ (fin.mem_toFinset.1 x)).symm.trans ((mulDivMulLeftEq e).symm.trans
          (f1 finiteIndexInProof (fin.mem_toFinset.1 x'))))) (by
        rw [Finset.card_image_of_injOn (f := f) fun ξ x finiteIndexInProof x' e => (f1 ξ (fin.mem_toFinset.1 x)).symm.trans
          (by rw [e]; exact f1 finiteIndexInProof (fin.mem_toFinset.1 x')), ← Set.ncard_eq_toFinset_card _ fin, ← hn]
        exact lt_of_not_ge hc)
    obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
    exact f4 ξ (fin.mem_toFinset.1 x) j
  have bindEqAdd := solve c0 hNeZeroIffDistinct (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith) (Nat.floor_le (by linarith)) key hMap_26
  obtain ⟨N, b1Impl, b2Impl⟩ := ofRealIdentity (RingEquiv.refl ℂ) p hp.1 rfl
  have expLeNorm := (rStrictBound g (E 3 U)).le
  have hContainsSpecialLinearEqMono : ContainsSpecialLinearImpl (Φ (E 3 U)) := (hMemOfMemNhdsWithinIdentity.E 3).mono expLeNorm
  have hSolve := hContainsSpecialLinearEqMono.E 1
  have c2 : ((Φ (E 3 U) : ℕ) : ℝ) * U ≤ E 1 (Φ (E 3 U)) := by
    exact_mod_cast SiegelOptimalBounds.integralBoundEqMin hContainsSpecialLinearEqMono (Le.mono (j := 1) (Le.mul (Le.subInProof_2 le_rfl) (Le.subInProof_2 ((SiegelOptimalBounds.rBound 3 U).trans expLeNorm))))
  have c3Impl : Y ≤ (E 1 (Φ (E 3 U)) * (d + t + 2)) ^ 2 := (hMap_26.trans (mul_le_mul_of_nonneg_right bindEqAdd (by positivity))).trans
    (le_trans (le_of_eq (by ring)) (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right c2 (show 0 ≤ d + t + 2 by linarith)) 2))
  refine ⟨N, (xLePow_19 hSolve logLeSubmodule ?_).trans (pow_le_pow_right₀ (by linarith) ?_), b2Impl⟩
  · refine ((b1Impl.trans (pow_le_pow_left₀ (by linarith) c3Impl _)).trans ((pow_mul _ _ _).ge.trans
      (finrankEqSubmodule hSolve logLeSubmodule (by positivity) le_rfl (SiegelOptimalBounds.cardLeMinpoly 1 (c1.trans expLeNorm))))).trans (le_mul_of_one_le_left (by positivity) ?_)
    exact Nat.one_le_cast.2 (le_trans (by norm_num) hSolve)
  · exact (ackBoundPowBound g hSolve (ackBoundPowBound g hContainsSpecialLinearEqMono (powBoundInProof_66 g (ackBoundPowBound (m := 0) g hMemOfMemNhdsWithinIdentity le_rfl)))).trans (powBoundInProof_28 g (by norm_num) _)
end MixedShimuraBounds.P
