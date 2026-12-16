import P.MixedShimuraVarieties.MixedSiegelBounds.DistLeAddSpec

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex SiegelModularVarieties Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

def ContainsSpecialLinearNumberField (cls : MvPolynomialSubringCondition) (g r M n : ℕ) : Prop := ∀ 𝔲 (D : distLeAdd g r M 𝔲) 𝔮 T₀, IntegralIdentityLogCondition 𝔮 T₀ → detNeAlgebraMap g 𝔲 ≤ 𝔮 →
  cls g r M 𝔲 (fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔮 T₀)) → minpolyIdentity 𝔮 T₀ < n + Module.finrank ℚ 𝔲 →
  ∀ (𝒰 : Ultrafilter ℕ) (p : ℕ → Pt (g + r)) q, (∀ m, p m ∈ detEqUniv g r) →
    (∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔮 T₀)) → D.subfieldInProof_3 F.AlgebraicNumbersImpl 𝒰 p q →
    ∀ᶠ m in (𝒰 : Filter ℕ), D.aevalIdentitySubfield (D.detLog F.AlgebraicNumbersImpl q) ≤ D.aevalIdentitySubfield (D.detLog F.AlgebraicNumbersImpl (p m))

theorem isSymmInProof_9 (l : submoduleFrame) {𝔲 : Sub r} {𝔥 : Lie (g + r)} (h : detNeAlgebraMap g 𝔲 ≤ 𝔥) (hp : ∀ A ∈ 𝔥, LowLieCondition A) :
    ∀ S ∈ 𝔲, S.IsSymm := fun S hS => by
  obtain ⟨h1, c, hc⟩ := hp _ (h (((l.extInProof_7 g r).2.2.1 𝔲 _).2 ⟨S, hS, rfl⟩))
  obtain ⟨a, v, S', -, hs, e⟩ := ((l.extInProof_7 g r).2.1 ℚ _ (-c)).1 ⟨h1, by simpa using hc⟩
  rw [(((l.extInProof_7 g r).1 ℚ 0 (-c) 0 0 a 0 v S S').2.1.1 e).2.2.2]; exact hs

theorem detLogEqMinpolyIdentity (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) {M : ℕ} {𝔲 : Sub r} {D : distLeAdd g r M 𝔲} (ha : D.AlgImpl) {T : Pt (g + r)}
    (hT : T ∈ detEqUniv g r) : D.aevalIdentitySubfield (D.detLog F.AlgebraicNumbersImpl T) = (minpolyIdentity (lieInProof_2 𝔲 T) T : ℤ) - Module.finrank ℚ 𝔲 - D.aevalLeMul T := by
  have e : D.aevalLeMul T = D.zilberPinkConjectureEqToL (D.detLog F.AlgebraicNumbersImpl T) := rfl
  rw [distLeAdd.dimIdentity_4 G ha.1 F.AlgebraicNumbersImpl hT, ← distLeAdd.aevalIdentityEqMinpolyIdentity l ha hT, e]; push_cast; ring

theorem polynomialIdentity_2 (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) {cls : MvPolynomialSubringCondition} (st : DerivationIntermediateFieldCondition cls) {M n : ℕ} (alg : ∀ 𝔲 (D : distLeAdd g r M 𝔲), D.AlgImpl)
    (ih : ContainsSpecialLinearNumberField cls g r M n) {𝔲 subInProof_23 : Sub r} {D : distLeAdd g r M 𝔲} {D₁ : distLeAdd g r M subInProof_23} {𝔮 subgroupSubmoduleSubmodule 𝔟 lieInProof_139 : Lie (g + r)}
    {T₀ q q' : Pt (g + r)} (h₀ : IntegralIdentityLogCondition 𝔮 T₀) (hn : minpolyIdentity 𝔮 T₀ < n + 1 + Module.finrank ℚ 𝔲) (le : subgroupSubmoduleSubmodule ≤ 𝔮)
    (s : LieSubNormalizerClsData subgroupSubmoduleSubmodule 𝔟 lieInProof_139 subInProof_23) (hu : detNeAlgebraMap g 𝔲 ≤ 𝔟) (hc : cls g r M subInProof_23 (fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔮 T₀))) (hq : IntegralIdentityLogCondition subgroupSubmoduleSubmodule q)
    (hb : Module.finrank ℚ 𝔲 < minpolyIdentity 𝔟 q) (w : q' ∈ submoduleSubmodule 𝔟 q) (aMembership : IntegralIdentityLogCondition lieInProof_139 q') {𝒰 : Ultrafilter ℕ} {a a' : ℕ → Pt (g + r)}
    (lim : D₁.subfieldInProof_3 F.AlgebraicNumbersImpl 𝒰 a' q') (ev : ∀ᶠ m in (𝒰 : Filter ℕ), a' m ∈ submoduleSubmodule 𝔟 (a m) ∧ a m ∈ detEqUniv g r ∧ IntegralIdentityLogCondition lieInProof_139 (a' m) ∧
      D₁.aevalLeMul (a' m) = 0 ∧ minpolyIdentity 𝔟 q + D₁.aevalLeMul q' + D.aevalLeMul (a m) ≤ minpolyIdentity (𝔟 ⊓ lieInProof_2 𝔲 (a m)) (a m) + D.aevalLeMul q) :
    ∀ᶠ m in (𝒰 : Filter ℕ), D.aevalIdentitySubfield (D.detLog F.AlgebraicNumbersImpl q) ≤ D.aevalIdentitySubfield (D.detLog F.AlgebraicNumbersImpl (a m)) := by
  obtain ⟨a'', h1, h2⟩ := existsFilter_4 (P := fun x => IntegralIdentityLogCondition lieInProof_139 x) (Q := fun m x => x = a' m)
    (ev.mono fun m h => ⟨_, h.2.2.1, rfl⟩)
  have lim' : D₁.subfieldInProof_3 F.AlgebraicNumbersImpl 𝒰 a'' q' := lim.congr (h2.mono fun m h => by
    rw [← h]; exact ⟨aMemDetLog _ _ (h1 m).1, aMemDetLog _ _ (h1 m).1⟩)
  obtain ⟨m1, prodEqMul, -⟩ := l.conjInProof_7 g r _ _ _ 𝔲 subInProof_23 q q' s hu hq w aMembership
  have e1 := h₀.minpolyIdentityIdentity l (hq.up le h₀.2.1)
  have e2 := minpolyIdentityBound le q
  have e3Impl := minpolyIdentityBound (inf_le_left : 𝔟 ⊓ lieInProof_2 𝔲 q ≤ 𝔟) q
  have := ih subInProof_23 D₁ lieInProof_139 q' aMembership (s.le.2.2.2.trans inf_le_left)
    ((st _ _ _ _ _ hc D₁.symm).1 _ (lieSubset _ fun T h => h₀.submoduleSubmoduleIff.2
      ((aMembership.submoduleSubmoduleIff.1 h).up (s.le.2.2.1.trans le) h₀.2.1))) (by omega) 𝒰 a'' q' (fun m => (h1 m).1)
    (Eventually.of_forall fun m => xMembership _ (aMembership.submoduleSubmoduleIff.2 (h1 m))) lim'
  filter_upwards [this, h2, ev] with m hm e h
  obtain ⟨x1, x2Impl, powBoundInProof_2, powBoundInProof_8, valuePos_6⟩ := h
  have am : IntegralIdentityLogCondition subgroupSubmoduleSubmodule (a m) := ⟨x2Impl, hq.2.1, by
    simpa using (integralBound subgroupSubmoduleSubmodule).sub_mem (integralBoundBound_2 s.le.2.2.1 powBoundInProof_2.2.2) (integralBoundBound_2 s.le.1 x1.2)⟩
  obtain ⟨maxLeMaxRightMap, -⟩ := l.conjInProof_7 g r _ _ _ 𝔲 subInProof_23 _ _ s hu am x1 powBoundInProof_2
  rw [e, detLogEqMinpolyIdentity G l (alg _ _) aMembership.1, detLogEqMinpolyIdentity G l (alg _ _) powBoundInProof_2.1] at hm
  rw [detLogEqMinpolyIdentity G l (alg _ _) hq.1, detLogEqMinpolyIdentity G l (alg _ _) x2Impl]
  omega

theorem algebraicIndependentGt (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (k : ConjData) (b : MvPolynomialSubringCondition_2) (tendstoGtAtTop_22 : ValuationConditionSubfieldCondition) (wz : IntermediateFieldDisjointCondition) (rangeLeStar : NumberFieldSubmoduleCondition) : BallAlgebraicIndependentCondition := by
  intro cls st ar g
  refine PrimesPminLogPminData.mono (PrimesPminLogPminData.depGt (b.extInProof_13 g) (PrimesPminLogPminData.depGt (b.conjInProof_8 g) (PrimesPminLogPminData.depGt (b.conjInProof_13 g) (PrimesPminLogPminData.depGt (wz g) (PrimesPminLogPminData.depGt (rangeLeStar g)
    (PrimesPminLogPminData.depGt (b.conjInProof_33 g) (ar g))))))) ?_
  rintro M hM ⟨⟨c, 𝒯, hg⟩, mu, al, wz, rangeLeStar, pr, ar⟩ r
  have alg : ∀ 𝔲 (D : distLeAdd g r M 𝔲), D.AlgImpl := al r
  have submoduleInProof_8 := b.extInProof_2 g r M c 𝒯 hg
  have pl := fun (𝒰 : Ultrafilter ℕ) (p : ℕ → Pt (g + r)) => tendstoGtAtTop_22 g r M c 𝒯 hg F.AlgebraicNumbersImpl 𝒰 p inferInstance le_rfl
  have hAlgebraicNumbersIdentity_7 : ∀ 𝔲 (D : distLeAdd g r M 𝔲), ∀ T ∈ detEqUniv g r, D.aevalLeMul T = finrankLeMinpoly F.AlgebraicNumbersImpl (D.θ T) := fun 𝔲 D T hT =>
    (((b.conjInProof_4 g r M c 𝒯 hg 𝔲 D).2.1 F.AlgebraicNumbersImpl).2.2 T hT).2.2.1 inferInstance
  have main : ∀ n, ContainsSpecialLinearNumberField cls g r M n := by
    intro n
    induction n with
    | zero =>
      intro 𝔲 D 𝔮 T₀ h₀ hu _ hn
      have := (((l.extInProof_3 g r).2.2 T₀ h₀.1).2.2.2.2.2 𝔲 D.symm).2.2.1
      have := minpolyIdentityBound hu T₀
      omega
    | succ n ih =>
      intro 𝔲 D 𝔮 T₀ h₀ hu hc hn 𝒰
      have hs := (alg 𝔲 D).1
      have sl : ∀ 𝔟 T, IntegralIdentityLogCondition (𝔮 ⊓ 𝔟.normalizer) T → 𝔟 ≤ 𝔮 → detNeAlgebraMap g 𝔲 ≤ 𝔟 → ∃ lieInProof_139 subInProof_23, LieSubNormalizerClsData (𝔮 ⊓ 𝔟.normalizer) 𝔟 lieInProof_139 subInProof_23 ∧
          cls g r M subInProof_23 (fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔮 T₀)) ∧ Nonempty (distLeAdd g r M subInProof_23) := fun 𝔟 T hT h1 h2 => by
        have tMembership := hT.up inf_le_left h₀.2.1
        obtain ⟨lieInProof_139, subInProof_23, s, c'⟩ := (st _ _ _ _ _ hc D.symm).2.2.1 𝔮 _ 𝔟 T hT inf_le_left tMembership (by rw [h₀.matrixIdentity_28 tMembership])
          (le_inf h1 𝔟.le_normalizer) inf_le_right h2
        exact ⟨lieInProof_139, subInProof_23, s, c', mu r subInProof_23 (isSymmInProof_9 l ((s.le.2.2.2.trans inf_le_right).trans h1) h₀.2.1)⟩
      have pos : ∀ (p : ℕ → Pt (g + r)) q, (∀ m, p m ∈ detEqUniv g r) →
          (∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔮 T₀) ∧ 0 < D.aevalLeMul (p m)) → D.subfieldInProof_3 F.AlgebraicNumbersImpl 𝒰 p q →
          ∀ᶠ m in (𝒰 : Filter ℕ), D.aevalIdentitySubfield (D.detLog F.AlgebraicNumbersImpl q) ≤ D.aevalIdentitySubfield (D.detLog F.AlgebraicNumbersImpl (p m)) := by
        intro p q hp ev lim
        have hl := (((pl 𝒰 p hp).2 𝔲 D).2 q lim).1
        obtain ⟨z, -, hz⟩ := (Ultrafilter.eventually_exists_mem_iff (P := fun z m => D.aevalLeMul (p m) = z)
          (Set.finite_Iic (D.aevalLeMul q))).1 (hl.mono fun m h => ⟨_, D.submoduleMatrixNoethLe G (detLogIdentity (xMemDetLog _ _ _ _) h), rfl⟩)
        obtain ⟨a₀, h1, h2⟩ := existsFilter_4 (P := fun x => IntegralIdentityLogCondition 𝔮 x ∧ D.aevalLeMul x = z)
          (Q := fun m x => D.detLog F.AlgebraicNumbersImpl x = D.detLog F.AlgebraicNumbersImpl (p m)) ((ev.and hz).mono fun m h => by
            obtain ⟨⟨⟨γ, hγ, T, hT, e⟩, -⟩, ez⟩ := h
            have : D.detLog F.AlgebraicNumbersImpl (p m) = D.detLog F.AlgebraicNumbersImpl T := by rw [e]; exact detLogIdentity_2 _ (D.coeffMembershipIdentity_2 G l hγ hT.1)
            exact ⟨T, ⟨h₀.submoduleSubmoduleIff.1 hT, by rw [← ez]; unfold distLeAdd.aevalLeMul; rw [this]⟩, this.symm⟩)
        have z0 : 0 < z := by
          obtain ⟨m, ⟨-, h⟩, e⟩ := (ev.and hz).exists
          omega
        obtain ⟨𝔟, q₁, b1Impl, b2Impl, b3Impl, b4Impl, pointSubmoduleLePow, phiInProof⟩ := wz r 𝔲 D 𝔮 𝒰 a₀ z hu z0 h1
        obtain ⟨lieInProof_139, subInProof_23, s, c', ⟨D₁⟩⟩ := sl 𝔟 q₁ b3Impl b2Impl b1Impl
        obtain ⟨a, a', q', w, aMembership, lim', evalEqZero_5⟩ := phiInProof lieInProof_139 subInProof_23 D₁ s
        have tendstoGtEval_2 : D.subfieldInProof_3 F.AlgebraicNumbersImpl 𝒰 a₀ q := lim.congr (h2.mono fun m h =>
          ⟨by rw [← h]; exact aMemDetLog _ _ (h1 m).1.1, by rw [h]; exact aMemDetLog _ _ (hp m)⟩)
        have := polynomialIdentity_2 G l st alg ih (D := D) h₀ hn inf_le_left s b1Impl c' b3Impl pointSubmoduleLePow w aMembership lim' (a := a) (evalEqZero_5.mono fun m h =>
          ⟨h.2.1, h.2.2.1.1, h.2.2.2.1, h.2.2.2.2.1, by
            have : D.aevalLeMul (a m) = z := by rw [← (h1 m).2]; unfold distLeAdd.aevalLeMul; rw [h.1]
            rw [this]; exact h.2.2.2.2.2⟩)
        rw [b4Impl.detLogEqUniv tendstoGtEval_2]
        filter_upwards [this, evalEqZero_5, h2] with m x y e
        rwa [y.1, e] at x
      intro p q hp ev lim
      rcases 𝒰.em fun m => 0 < D.aevalLeMul (p m) with h | h
      · exact pos p q hp (ev.and h) lim
      have hl := (((pl 𝒰 p hp).2 𝔲 D).2 q lim).1
      have cS := distLeAdd.closedAlgebraicNumbers G hs (⟨𝔮, T₀, h₀, hu, rfl⟩ : D.subMembershipSubalgebra _)
      have sinInProof : D.detLog F.AlgebraicNumbersImpl q ⊆ fixedFieldMemIcc (subgroupInProof_5 g r M) (submoduleSubmodule 𝔮 T₀) := detLogIdentity cS (lim.zModIff cS ev)
      have BinaryPolynomialImpl := G.f.binaryPolynomial _ _ _ D.θ D.𝒯 D.model
      rcases 𝒰.em fun m => D.ClosedConditionDimCondition (D.detLog F.AlgebraicNumbersImpl q) (p m) with hj | hj
      · obtain ⟨a, h1, h2⟩ := existsFilter_4 (P := fun x => x ∈ D.detLog F.AlgebraicNumbersImpl q ∧ 0 < D.aevalLeMul x)
          (Q := fun m x => p m ∈ D.detLog F.AlgebraicNumbersImpl x ∧ D.aevalIdentitySubfield (D.detLog F.AlgebraicNumbersImpl x) ≤ D.aevalIdentitySubfield (D.detLog F.AlgebraicNumbersImpl (p m)))
          ((hj.and h).mono fun m hm => by
            obtain ⟨⟨W, w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20, hValuationEqMax⟩, h0⟩ := hm
            obtain ⟨x, x1, x2Impl⟩ := BinaryPolynomialImpl.1 W F.AlgebraicNumbersImpl w1Impl algebraicNumbersCountable_2
            have e : D.zilberPinkConjectureEqToL W ≤ D.zilberPinkConjectureEqToL (D.detLog F.AlgebraicNumbersImpl x) := D.submoduleMatrixNoethLe G x2Impl
            have e5 : D.zilberPinkConjectureEqToL (D.aevalIdentity_2 x) ≤ D.zilberPinkConjectureEqToL (D.aevalIdentity_2 (p m)) + D.zilberPinkConjectureEqToL W := hValuationEqMax x x1
            have e0 : D.zilberPinkConjectureEqToL (D.detLog F.AlgebraicNumbersImpl (p m)) = 0 := Nat.eq_zero_of_not_pos h0
            refine ⟨x, ⟨submoduleExpSym x1, lt_of_lt_of_le submoduleInProof_20 e⟩, x2Impl w2Impl, ?_⟩
            rw [distLeAdd.dimIdentity_4 G hs F.AlgebraicNumbersImpl (submoduleExpSym x1).1, distLeAdd.dimIdentity_4 G hs F.AlgebraicNumbersImpl (hp m)]
            omega)
        have := pos a q (fun m => (h1 m).1.1) (Eventually.of_forall fun m => ⟨sinInProof (h1 m).1, (h1 m).2⟩)
          (lim.up (h2.mono fun m y => ⟨(h1 m).1, y.1⟩))
        filter_upwards [this, h2] with m x y using x.trans y.2
      obtain ⟨t, t1, t2, t3Impl⟩ := closedInclusion (D.noeth G) (xMemDetLog (detEqUniv g r) D.θ F.AlgebraicNumbersImpl q) F.AlgebraicNumbersImpl.zero_mem
      obtain ⟨E, E1Impl, E2, E3⟩ := finiteDimensionalLeAlgebraic (t1.insert _) (Set.insert_subset (powMemAlgebraicNumbers hM) t2)
      have cVImpl : F.ClosedImpl (detEqUniv g r) (F.mvPolynomialIsHomogeneous_3 D.θ E) (D.detLog F.AlgebraicNumbersImpl q) :=
        closedInProof ((Set.subset_insert _ _).trans E2) t3Impl
      have hEMembership_4 := E2 (Set.mem_insert _ _)
      obtain ⟨c₁, k₁, hA⟩ := ar r 𝔲 D E _ E1Impl hEMembership_4 cVImpl ((st _ _ _ _ _ hc D.symm).1 _ sinInProof)
      have isAlgebraicInProof_16 : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ c₀ i, D.θ (p m) i / D.θ (p m) c₀ ∈ F.AlgebraicNumbersImpl := h.mono fun m h0 =>
        (iffDivZeroZeroMem k.hRK (D.evalIffFilter (hp m))).1 (by rw [← hAlgebraicNumbersIdentity_7 _ _ _ (hp m)]; omega)
      have subIff := G.f.subIff_5 _ _ _ D.θ D.𝒯 _ _ _ _ D.model hs
      rcases 𝒰.em fun m => ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) → ∀ p', F.ClosedConditionDimCondition_2 (detEqUniv g r) D.θ σ (p m) p' →
        ∀ d, F.IntermediateFieldFiniteDimensional E d (D.θ p') → D.EncArrTopEncData (D.aevalIdentity_2 p') (c₁ * d ^ k₁) with hx | hx
      · have fin := k.conjInProof_44 _ _ _ D.θ D.𝒯 _ _ _ _ D.model hs (rangeLeStar r 𝔲 D) E (algebraicNumbersCountable_2.mono E3).to_subtype hEMembership_4 _ cVImpl c₁ k₁
        obtain ⟨S, -, hS⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun S m => S = D.aevalIdentity_2 (p m)) fin).1 (by
          filter_upwards [hl, isAlgebraicInProof_16, hj, hx] with m x1 x2Impl powBoundInProof_2 powBoundInProof_8
          exact ⟨_, ⟨p m, x1, fun c₀ i => isAlgebraicInProof_34 E (x2Impl c₀ i), powBoundInProof_2, rfl, powBoundInProof_8⟩, rfl⟩)
        obtain ⟨m₀, e₀⟩ := hS.exists
        have modularFormEta : D.subMembershipSubalgebra S := by rw [e₀]; exact (hs.least _ (hp m₀)).1.1
        have lamInProof_6 : q ∈ S := lim.zModIff (distLeAdd.closedAlgebraicNumbers G hs modularFormEta) (hS.mono fun m e => by rw [e]; exact (hs.least _ (hp m)).1.2)
        have e1 : D.zilberPinkConjectureEqToL (D.aevalIdentity_2 q) ≤ D.zilberPinkConjectureEqToL S := D.submoduleMatrixNoethLe G ((hs.least q lim.1).2 ⟨modularFormEta, lamInProof_6⟩)
        filter_upwards [hS, h] with m e h0
        have e0 : D.zilberPinkConjectureEqToL (D.detLog F.AlgebraicNumbersImpl (p m)) = 0 := Nat.eq_zero_of_not_pos h0
        rw [distLeAdd.dimIdentity_4 G hs F.AlgebraicNumbersImpl lim.1, distLeAdd.dimIdentity_4 G hs F.AlgebraicNumbersImpl (hp m), ← e]
        omega
      obtain ⟨𝒩, memPts_5, subringInProof_503⟩ := algebraMapIffIntegralClosure G l hg submoduleInProof_8 h₀ c₁
      have optionEquivLeftEqAeval_2 : ∀ᶠ m in (𝒰 : Filter ℕ), ∃ hAckBound_7 ∈ 𝒩, ∃ x, (IntegralIdentityLogCondition 𝔮 x ∧ SubSubmoduleCondition hAckBound_7 x ∧ detNeAlgebraMap g 𝔲 ≤ hAckBound_7 ∧
          submoduleSubmodule hAckBound_7 x ⊆ submoduleSubmodule (lieInProof_2 𝔲 x) x ∧ Module.finrank ℚ 𝔲 < minpolyIdentity hAckBound_7 x ∧ D.aevalLeMul x = 0 ∧ x ∈ D.detLog F.AlgebraicNumbersImpl q) ∧
          D.detLog E x = D.detLog E (p m) ∧ D.zilberPinkConjectureEqToL (D.aevalIdentity_2 x) = D.zilberPinkConjectureEqToL (D.aevalIdentity_2 (p m)) := by
        filter_upwards [hl, isAlgebraicInProof_16, hj, hx] with m x1 x2Impl powBoundInProof_2 powBoundInProof_8
        simp only [not_forall] at powBoundInProof_8
        obtain ⟨σ, hσ, p', c1, d, hd, notBallCountable⟩ := powBoundInProof_8
        obtain ⟨d1, d2⟩ := (subIff.2.2 σ (hσ _ hEMembership_4)).2 _ _ c1
        obtain ⟨d3, mulLePow⟩ := d2 E hσ
        obtain ⟨valuationIdentity_8, valueEqZero_18⟩ := mulLePow _ cVImpl
        obtain ⟨σ', p'', 𝔫, hσ', c2, n1, n2Impl, toNNRealSubmodule, powBoundInProof_3, addLePow⟩ := (hA d p' (valuationIdentity_8.1 x1) hd fun j => powBoundInProof_2 (valueEqZero_18 j)).resolve_left notBallCountable
        obtain ⟨e1, e2⟩ := (subIff.2.2 σ' (hσ' _ hEMembership_4)).2 _ _ c2
        obtain ⟨e3Impl, e4⟩ := e2 E hσ'
        have v'' := (e4 _ cVImpl).1.1 (valuationIdentity_8.1 x1)
        obtain ⟨hAckBound_7, m', γ, hγ, g1, g2, continuousLinearMapInProof, subgroupInProof_2⟩ := subringInProof_503 p'' (sinInProof v'') 𝔫 n1 addLePow
        have rootChainTop := baseVarInProof_2 l hγ
        have par := D.coeffMembershipIdentity_2 G l hγ n1.1
        obtain ⟨hExistsDerivation_3, hExistsDerivation_2⟩ := existsDerivation G γ 𝔫
        obtain ⟨t1, -, t2, t3Impl⟩ := (traceDivisibility G l rootChainTop hExistsDerivation_2).2.2 _ n1.1
        obtain ⟨-, -, univPiFinset, ltOfLeOfNeSubAddCancel⟩ := (traceDivisibility G l rootChainTop (derivationLie G l rootChainTop 𝔲 n1.1)).2.2 _ n1.1
        have lq : D.detLog F.AlgebraicNumbersImpl (arithmeticActionImpl γ.1 p'') = D.detLog F.AlgebraicNumbersImpl p'' := detLogIdentity_2 _ par
        refine ⟨hAckBound_7, m', _, ⟨g1, g2, subgroupInProof_2 𝔲 n2Impl, by rw [continuousLinearMapInProof, ← univPiFinset]; exact Set.image_mono toNNRealSubmodule, ?_, ?_, ?_⟩, ?_, ?_⟩
        · have := (minpolyIdentityBound_3 l (t1 n1) g2 (by rw [continuousLinearMapInProof, t2])).trans (minpolyIdentityBound inf_le_right _)
          omega
        · have : D.aevalLeMul p'' = 0 := by
            rw [hAlgebraicNumbersIdentity_7 _ _ _ n1.1]; exact (iffDivZeroZeroMem k.hRK (D.evalIffFilter n1.1)).2 (algebraicNumbersMembership_3 c2 (algebraicNumbersMembership_3 c1 x2Impl))
          rw [← this]; unfold distLeAdd.aevalLeMul; rw [lq]
        · have y : arithmeticActionImpl γ.1 p'' ∈ D.detLog F.AlgebraicNumbersImpl p'' := by rw [← lq]; exact aMemDetLog _ _ g1.1
          exact detLogIdentity (xMemDetLog _ _ _ _) v'' y
        · exact (detLogIdentity_2 _ par).trans (e3Impl.trans d3)
        · have a1 := distLeAdd.aevalIdentityEqMinpolyIdentity l (alg 𝔲 D) g1.1
          have a2 := distLeAdd.aevalIdentityEqMinpolyIdentity l (alg 𝔲 D) n1.1
          have a3 : D.zilberPinkConjectureEqToL (D.aevalIdentity_2 p'') = D.zilberPinkConjectureEqToL (D.aevalIdentity_2 (p m)) := e1.trans d1
          omega
      obtain ⟨hAckBound_7, -, subringGt_3⟩ := (Ultrafilter.eventually_exists_mem_iff memPts_5).1 optionEquivLeftEqAeval_2
      obtain ⟨a, h1, h2⟩ := existsFilter_4 subringGt_3
      have nb : ∀ m, SubSubmoduleCondition (hAckBound_7 ⊓ 𝔮) (a m) := fun m => ((l.extInProof_12 g r hAckBound_7 _ (h1 m).2.1).2.2.2.1 𝔮 ((h1 m).1.inlEqMvPolynomial l)).1
      have a1 : ∀ m, IntegralIdentityLogCondition (𝔮 ⊓ (hAckBound_7 ⊓ 𝔮).normalizer) (a m) := fun m => (h1 m).1.normalizerInProof l (nb m)
      have ub : detNeAlgebraMap g 𝔲 ≤ hAckBound_7 ⊓ 𝔮 := le_inf (h1 0).2.2.1 hu
      obtain ⟨lieInProof_139, subInProof_23, s, c', ⟨D₁⟩⟩ := sl _ (a 0) (a1 0) inf_le_right ub
      choose a' w' pInProof_2 _ using fun m => s.ex (a m) (a1 m)
      obtain ⟨q₁, hq₁, q₁', realInProof_85, c₀, tagInProof_10, n0, hValueNeZero_40, hPInProof_7⟩ := (pl 𝒰 a fun m => (a1 m).1).1 a' fun m => (pInProof_2 m).1
      obtain ⟨-, 𝒬, IsNoetherianRingIsAlgebraicCondition, valuationSubringInProof_4⟩ := pr r _ _ lieInProof_139 subInProof_23 _ _ s (a1 0) (w' 0) (pInProof_2 0)
      obtain ⟨γ, hγ, γ', hγ', r1, r2, addBound⟩ := (valuationSubringInProof_4 q₁ hq₁ q₁' realInProof_85).1 fun P hP => by
        obtain ⟨o, e, he⟩ := IsNoetherianRingIsAlgebraicCondition P hP
        have := (mulGt_49 hPInProof_7 P o).2 (Eventually.of_forall fun m => by
          have z := (valuationSubringInProof_4 _ (a1 m).1 _ (pInProof_2 m).1).2 ⟨1, one_mem _, 1, one_mem _, by rw [arithmeticActionEqEval]; exact a1 m,
            by rw [arithmeticActionEqEval]; exact pInProof_2 m, by rw [arithmeticActionEqEval, arithmeticActionEqEval]; exact w' m⟩ P hP
          exact (evalIdentity_150 he _ _ _ _).trans (by rw [z, mul_zero]))
        exact (mul_eq_zero.1 ((evalIdentity_150 he _ _ _ _).symm.trans this)).resolve_left
          (pow_ne_zero _ (inv_ne_zero (mul_ne_zero n0 hValueNeZero_40)))
      have L1 : D.subfieldInProof_3 F.AlgebraicNumbersImpl 𝒰 a (arithmeticActionImpl γ.1 q₁) :=
        (((pl 𝒰 a fun m => (a1 m).1).2 𝔲 D).1 q₁ hq₁ c₀ n0 (hPInProof_7.comp Sum.inl)).evalIffAeval r1.1 (D.coeffMembershipIdentity_2 G l hγ hq₁)
      have L2 : D₁.subfieldInProof_3 F.AlgebraicNumbersImpl 𝒰 a' (arithmeticActionImpl γ'.1 q₁') :=
        (((pl 𝒰 a' fun m => (pInProof_2 m).1).2 subInProof_23 D₁).1 q₁' realInProof_85 tagInProof_10 hValueNeZero_40 (hPInProof_7.comp Sum.inr)).evalIffAeval r2.1 (D₁.coeffMembershipIdentity_2 G l hγ' realInProof_85)
      have cardBound_132 : ∀ x x', IntegralIdentityLogCondition (𝔮 ⊓ (hAckBound_7 ⊓ 𝔮).normalizer) x → x' ∈ submoduleSubmodule (hAckBound_7 ⊓ 𝔮) x → IntegralIdentityLogCondition lieInProof_139 x' → D₁.aevalLeMul x' ≤ D.aevalLeMul x :=
        fun x x' y1Impl y2 hRLeY => by
          rw [hAlgebraicNumbersIdentity_7 _ _ _ y1Impl.1, hAlgebraicNumbersIdentity_7 _ _ _ hRLeY.1]
          exact unfoldAlgebraicIndependentLe k.hRK (D.evalIffFilter y1Impl.1) (D₁.evalIffFilter hRLeY.1) ((pr r _ _ lieInProof_139 subInProof_23 _ _ s y1Impl y2 hRLeY).1 𝔲 D D₁ ub)
      have uniformPoints_17 : ∀ m, minpolyIdentity (hAckBound_7 ⊓ 𝔮) (arithmeticActionImpl γ.1 q₁) = minpolyIdentity (hAckBound_7 ⊓ 𝔮) (a m) := fun m => by
        have y1Impl := (l.conjInProof_7 g r _ _ _ 𝔲 subInProof_23 _ _ s ub r1 addBound r2).2.1
        have y2 := (l.conjInProof_7 g r _ _ _ 𝔲 subInProof_23 _ _ s ub (a1 m) (w' m) (pInProof_2 m)).2.1
        have hRLeY := r1.minpolyIdentityIdentity l (a1 m)
        have maxInProof := r2.minpolyIdentityIdentity l (pInProof_2 m)
        omega
      have hMinpolyIdentityIdentity_2 : ∀ m, minpolyIdentity hAckBound_7 (a m) ≤ minpolyIdentity (hAckBound_7 ⊓ 𝔮 ⊓ lieInProof_2 𝔲 (a m)) (a m) := fun m =>
        (minpolyIdentityBound_3 l (h1 m).2.1 ((((l.extInProof_3 g r).2.2 _ (h1 m).1.1).2.2.2.2.2 𝔲 D.symm).1.inlEqMvPolynomial l) (h1 m).2.2.2.1).trans
          (minpolyIdentityBound (le_inf (le_inf inf_le_left (inf_le_right.trans (sup_le ((h1 m).1.subDepLeU l) hu))) inf_le_right) _)
      have key := polynomialIdentity_2 G l st alg ih (D := D) h₀ hn inf_le_left s ub c' r1 (by
          have y1Impl := hMinpolyIdentityIdentity_2 0
          have y2 := minpolyIdentityBound (inf_le_left : hAckBound_7 ⊓ 𝔮 ⊓ lieInProof_2 𝔲 (a 0) ≤ _) (a 0)
          have hRLeY := (h1 0).2.2.2.2.1
          have maxInProof := uniformPoints_17 0
          omega) addBound r2 L2 (a := a) (Eventually.of_forall fun m => ⟨w' m, (a1 m).1, pInProof_2 m, by
          have y1Impl := cardBound_132 _ _ (a1 m) (w' m) (pInProof_2 m)
          have y2 := (h1 m).2.2.2.2.2.1
          omega, by
          have y1Impl := cardBound_132 _ _ r1 addBound r2
          have y2 := uniformPoints_17 m
          have hRLeY := hMinpolyIdentityIdentity_2 m
          have maxInProof := minpolyIdentityBound (inf_le_left : hAckBound_7 ⊓ 𝔮 ≤ hAckBound_7) (a m)
          have ofRealInv := (h1 m).2.2.2.2.2.1
          omega⟩)
      have sub : D.detLog F.AlgebraicNumbersImpl (arithmeticActionImpl γ.1 q₁) ⊆ D.detLog F.AlgebraicNumbersImpl q := detLogIdentity (xMemDetLog _ _ _ _)
        (L1.zModIff (xMemDetLog _ _ _ _) (Eventually.of_forall fun m => (h1 m).2.2.2.2.2.2))
      have limsupENNReal : D.subfieldInProof_3 E 𝒰 a q := (lim.transitionMapImpl E3).congr (h2.mono fun m y =>
        ⟨by rw [← y.1]; exact aMemDetLog _ _ (a1 m).1, by rw [y.1]; exact aMemDetLog _ _ (hp m)⟩)
      have rangeNatDegree_23 : q ∈ D.detLog E (arithmeticActionImpl γ.1 q₁) := by rw [limsupENNReal.detLogEqUniv (L1.transitionMapImpl E3)]; exact aMemDetLog _ _ lim.1
      have hboundaryEq := neIffMvPolynomialLe k.hRK (D.evalIffFilter lim.1) rangeNatDegree_23
      have matrixZModEqEval : ∀ T ∈ detEqUniv g r, D.aevalLeMul T = finrankLeMinpoly E (D.θ T) := fun T hT => by
        rw [hAlgebraicNumbersIdentity_7 _ _ _ hT]
        exact ((k.hRK _ _ E _ _ (D.evalIffFilter hT) (D.evalIffFilter hT)).2.2.2 F.AlgebraicNumbersImpl E3).2 fun t ht => isAlgebraicInProof_34 E ht
      have eq : D.detLog F.AlgebraicNumbersImpl (arithmeticActionImpl γ.1 q₁) = D.detLog F.AlgebraicNumbersImpl q := by
        by_contra hNeInProof
        have dq := (b.conjInProof_4 g r M c 𝒯 hg 𝔲 D).1
        have : D.aevalLeMul (arithmeticActionImpl γ.1 q₁) < D.aevalLeMul q := ((G.f.submoduleMatrix_13 _ _ _ (D.noeth G)).2.2.2.2 _
          (BinaryPolynomialImpl.2 dq F.AlgebraicNumbersImpl inferInstance _ r1.1).1).2 _ (BinaryPolynomialImpl.2 dq F.AlgebraicNumbersImpl inferInstance _ lim.1).1 (sub.ssubset_of_ne hNeInProof)
        rw [matrixZModEqEval _ r1.1, matrixZModEqEval _ lim.1] at this
        omega
      rw [← eq]
      filter_upwards [key, h2, h] with m x y h0
      have e0 : D.zilberPinkConjectureEqToL (D.detLog F.AlgebraicNumbersImpl (p m)) = 0 := Nat.eq_zero_of_not_pos h0
      have e1 : D.zilberPinkConjectureEqToL (D.detLog F.AlgebraicNumbersImpl (a m)) = 0 := (h1 m).2.2.2.2.2.1
      have e2 := y.2
      rw [distLeAdd.dimIdentity_4 G hs F.AlgebraicNumbersImpl (a1 m).1] at x
      rw [distLeAdd.dimIdentity_4 G hs F.AlgebraicNumbersImpl (hp m)]
      omega
  intro 𝔲 D 𝒰 p q hp lim hc
  obtain ⟨𝔮, T, h1, h2, h3, h4⟩ := (st _ _ _ _ _ hc D.symm).2.1
  exact main (minpolyIdentity 𝔮 T + 1) 𝔲 D 𝔮 T h1 h2 h4 (by omega) 𝒰 p q hp
    ((((pl 𝒰 p hp).2 𝔲 D).2 q lim).1.mono fun m h => h3 ⟨h, hp m⟩) lim
end OptimalSubvarieties
