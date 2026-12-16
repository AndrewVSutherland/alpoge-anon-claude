import P.MixedShimuraVarieties.MixedShimuraData.PUltrafilter
import P.MixedShimuraVarieties.MixedCaseAssembly.ClsCondition

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura
open MvPolynomial Filter SiegelModularVarieties.F
open OptimalSubvarieties (DomIntegralIdentityFinFaceData ConjData finrankLeMinpoly detIdentity_2 IsAlgebraicDetIdentityCondition OverEvalCondition aMemDetLog xMemDetLog detLogIdentity closedInProof existsFilter_4)
namespace FinModelModelPData
variable {S S' : FinModelModelPData} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {p a : ℕ → S.A} {q q' x : S.A}
abbrev prodIdentity_3 (S : FinModelModelPData) (K : Subfield ℂ) (p : S.A) : Set S.A := detLog S.X S.θ K p
theorem derivLogDeriv (S : FinModelModelPData) : MvPolynomialIsHomogeneousCondition_9 S.θ AlgebraicNumbersImpl S.X := (S.spec.sub _ S.spec.top).2
theorem subfieldInProof_3.zModIff (h : S.subfieldInProof_3 K 𝒰 p q) {V : Set S.A} (hV : ClosedImpl S.X (mvPolynomialIsHomogeneous_3 S.θ K) V)
    (e : ∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ V) : q ∈ V := by
  obtain ⟨T, hT, rfl⟩ := hV
  exact ⟨h.1, fun f hf => (h.2 f (hT hf)).2 (e.mono fun _ y => y.2 f hf)⟩
theorem subfieldInProof_3.prodIdentity_3 (h : S.subfieldInProof_3 K 𝒰 p q) (h' : S.subfieldInProof_3 K 𝒰 p q') : q' ∈ S.prodIdentity_3 K q := ⟨h'.1, fun f hf e => (h'.2 f hf).2 ((h.2 f hf).1 e)⟩
theorem aevalIffFilter_2 {σ : Type} {x : ℕ → σ → ℂ} {ξ : σ → ℂ} (h : OverEvalCondition K 𝒰 x ξ) (P : MvPolynomial σ K) :
    aeval ξ P = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), aeval (x m) P = 0 := by
  have := h _ (OptimalSubvarieties.specIff.2 ⟨P, rfl⟩)
  simp only [eval_map] at this
  exact this
theorem algebraicIndependentElim_2 {σ τ : Type} {x : ℕ → σ → ℂ} {y : ℕ → τ → ℂ} {ξ : σ → ℂ} {η : τ → ℂ}
    (h : OverEvalCondition K 𝒰 (fun m => Sum.elim (x m) (y m)) (Sum.elim ξ η)) (hη : AlgebraicIndependent K η)
    (e : ∀ᶠ m in (𝒰 : Filter ℕ), AlgebraicIndependent K (x m) ∧ ∀ i, y m i ∈ K) : AlgebraicIndependent K (Sum.elim ξ η) := by
  have inv : ∀ P, iterToSum K σ τ (sumToIter K σ τ P) = P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => rw [sumToIter_C, iterToSum_C_C]
    | add _ _ a b => simp only [map_add, a, b]
    | mul_X _ i a => rcases i with i | i <;> simp only [map_mul, a, sumToIter_Xl, sumToIter_Xr, iterToSum_X, iterToSum_C_X]
  refine algebraicIndependent_iff.2 fun P hP => Function.LeftInverse.injective inv ?_
  rw [map_zero]
  ext α : 1
  refine algebraicIndependent_iff.1 hη _ ((aevalIffFilter_2 (h.comp Sum.inr) _).2 ?_)
  filter_upwards [(aevalIffFilter_2 h P).1 hP, e] with m u v
  have id : ∀ P : MvPolynomial (σ ⊕ τ) K, aeval (x m) (map (eval fun i => (⟨y m i, v.2 i⟩ : K)) (sumToIter K σ τ P)) =
      aeval (Sum.elim (x m) (y m)) P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => simp [sumToIter_C]
    | add _ _ a b => simp only [map_add, a, b]
    | mul_X _ i a => rcases i with i | i <;> simp [a, sumToIter_Xl, sumToIter_Xr] <;> exact Or.inl rfl
  have z := congrArg (fun P => P.coeff α) (algebraicIndependent_iff.1 v.1 _ ((id P).trans u))
  simp only [coeff_map] at z
  have z' : aeval (fun i => (⟨y m i, v.2 i⟩ : K)) ((sumToIter K σ τ P).coeff α) = 0 := z.trans (by simp)
  have := aeval_algebraMap_apply ℂ (fun i => (⟨y m i, v.2 i⟩ : K)) ((sumToIter K σ τ P).coeff α)
  rw [z', map_zero] at this
  exact this
variable (G : DomIntegralIdentityFinFaceData) (k : ConjData)
include G
theorem noeth (S : FinModelModelPData) : EmptyClosedUnionDimData S.X (isHomogeneousIdentity S.θ) := (G.f.coeffX_2 _ _ _ S.θ S.𝒯 S.model).1
theorem mono {W W' : Set S.A} (h : W ⊆ W') : S.zilberPinkConjectureEqToL W ≤ S.zilberPinkConjectureEqToL W' := (G.f.submoduleMatrix_13 _ _ _ (noeth G S)).2.2.2.1 W W' h
theorem closedAlgebraicNumbers_2 (h : x ∈ S.X) : ClosedImpl S.X (mvPolynomialIsHomogeneous_3 S.θ AlgebraicNumbersImpl) (S.sp x) :=
  have h := S.spec.sub _ (S.spec.least x h).1.1
  ((G.f.subgroupInProof_21 _ _ S.X S.θ).1 _ h.1.1).2.1 _ h.2
theorem closedConditionProdIdentity [i : IsAlgClosed K] (h : x ∈ S.X) : Subvariety S.X (isHomogeneousIdentity S.θ) (S.prodIdentity_3 K x) :=
  ((G.f.binaryPolynomial _ _ _ S.θ S.𝒯 S.model).2 S.derivLogDeriv K i x h).1
theorem monoSpecLe (h : q ∈ S.X) (h' : x ∈ S.X) (e : x ∈ S.sp q) : S.sd x ≤ S.sd q :=
  mono G ((S.spec.least x h').2 ⟨(S.spec.least q h).1.1, e⟩)
theorem subfieldInProof_3.ev (h : S.subfieldInProof_3 K 𝒰 p q) (hp : ∀ m, p m ∈ S.X) : ∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ S.prodIdentity_3 K q := by
  obtain ⟨s, s1, s2, s3Impl⟩ := OptimalSubvarieties.evalIff_12 (noeth G S) (T := {f ∈ mvPolynomialIsHomogeneous_3 S.θ K | f q = 0})
    fun f hf => OptimalSubvarieties.closedClosedSubset _ (Set.subset_univ _) hf.1
  exact ((eventually_all_finite s2).2 fun f hf => (h.2 f (s1 hf).1).1 (s1 hf).2).mono fun m y =>
    ⟨hp m, fun f hf h0 => s3Impl _ (hp m) y f ⟨hf, h0⟩⟩
include k
theorem prodIdentityIdentity [i : IsAlgClosed K] (h : x ∈ S.X) : S.zilberPinkConjectureEqToL (S.prodIdentity_3 K x) = finrankLeMinpoly K (S.θ x) := by
  have n := S.model.ne x h
  obtain ⟨c, hc⟩ := Function.ne_iff.1 n
  exact eq_of_forall_le_iff fun r => ((((G.f.binaryPolynomial _ _ _ S.θ S.𝒯 S.model).2 S.derivLogDeriv K i x h).2 c hc).2 r).trans
    ((k.hRK _ _ K _ _ n n).1 c hc r).symm
theorem specLeastLe (h : q ∈ S.X) (e : x ∈ S.prodIdentity_3 AlgebraicNumbersImpl q) : S.sd x ≤ S.sd q ∧ S.aevalLeMul x ≤ S.aevalLeMul q :=
  ⟨monoSpecLe G h e.1 (detLogIdentity (closedAlgebraicNumbers_2 G h) (S.spec.least q h).1.2 e), OptimalSubvarieties.neIffMvPolynomialLe k.hRK (S.model.ne x e.1) e⟩
omit G in
theorem addBound_87 (R : S.ValuationSubmonoidCondition S') (𝒰 : Ultrafilter ℕ) {p' : ℕ → S'.A} (hp : ∀ m, p m ∈ S.X) (hp' : ∀ m, p' m ∈ S'.X)
    (e : ∀ᶠ m in (𝒰 : Filter ℕ), R.R (p m) (p' m)) : ∃ q q', S.subfieldInProof_3 AlgebraicNumbersImpl 𝒰 p q ∧ S'.subfieldInProof_3 AlgebraicNumbersImpl 𝒰 p' q' ∧ R.R q q' ∧
      ∀ n, (∀ᶠ m in (𝒰 : Filter ℕ), n ≤ S.aevalLeMul (p m) ∧ S'.aevalLeMul (p' m) = 0) → S'.aevalLeMul q' + n ≤ S.aevalLeMul q ∧ S'.sd q' + n ≤ S.sd q := by
  obtain ⟨c₀, T, hT, ev⟩ := OptimalSubvarieties.filterNeProd S.model 𝒰 hp
  obtain ⟨tagInProof_10, T', hT', evalEqZero_5⟩ := OptimalSubvarieties.filterNeProd S'.model 𝒰 hp'
  obtain ⟨ξ, hξ⟩ := (k.conjInProof_10 _ AlgebraicNumbersImpl 𝒰 (fun m => Sum.elim (totalDegreeEqAeval S.θ c₀ (p m)) (totalDegreeEqAeval S'.θ tagInProof_10 (p' m))) inferInstance).1
  obtain ⟨q, a1, a2, a3⟩ := OptimalSubvarieties.existsEventuallyOfForall S.model S.derivLogDeriv le_rfl hp hT ev (hξ.comp Sum.inl)
  obtain ⟨q', b1Impl, b2Impl, b3Impl⟩ := OptimalSubvarieties.existsEventuallyOfForall S'.model S'.derivLogDeriv le_rfl hp' hT' evalEqZero_5 (hξ.comp Sum.inr)
  obtain rfl : ξ = Sum.elim (totalDegreeEqAeval S.θ c₀ q) (totalDegreeEqAeval S'.θ tagInProof_10 q') := by rw [a3, b3Impl]; ext (_ | _) <;> rfl
  obtain ⟨𝓡, r1, r2⟩ := R.cl
  have r : R.R q q' := (r2 q a1 q' b1Impl _ _ (inv_ne_zero a2) (inv_ne_zero b2Impl)).1 fun f hf => by
    rw [← OptimalSubvarieties.rationalPointSmul, ← OptimalSubvarieties.rationalPointSmul]
    refine (hξ f (r1 f hf)).2 ?_
    filter_upwards [e, ev, evalEqZero_5] with m u v v'
    rw [OptimalSubvarieties.rationalPointSmul, OptimalSubvarieties.rationalPointSmul]
    exact (r2 _ (hp m) _ (hp' m) _ _ (inv_ne_zero v.1) (inv_ne_zero v'.1)).2 u f hf
  refine ⟨q, q', ⟨a1, ?_⟩, ⟨b1Impl, ?_⟩, r, fun n hn => ?_⟩
  · rintro _ ⟨e, P, h1, h2, rfl⟩
    simpa using OptimalSubvarieties.evalIffFilter_2 (hξ.comp Sum.inl) a2 h1 h2 id (t := fun _ => 1) fun _ => AlgebraicNumbersImpl.one_mem
  · rintro _ ⟨e, P, h1, h2, rfl⟩
    simpa using OptimalSubvarieties.evalIffFilter_2 (hξ.comp Sum.inr) b2Impl h1 h2 id (t := fun _ => 1) fun _ => AlgebraicNumbersImpl.one_mem
  have n1 := S.model.ne q a1
  have n2Impl := S'.model.ne q' b1Impl
  obtain ⟨-, -, al, -, totalDegreeIffEval⟩ := R.mem q q' r
  obtain ⟨j, -, hj⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰)
    (P := fun (j : Fin n → S.κ) m => AlgebraicIndependent AlgebraicNumbersImpl fun i => totalDegreeEqAeval S.θ c₀ (p m) (j i)) Set.finite_univ).1 (by
      filter_upwards [hn, ev] with m u v
      have z := S.model.ne _ (hp m)
      exact (((k.hRK _ _ AlgebraicNumbersImpl _ _ z z).1 c₀ v.1 n).1 u.1).imp fun _ h => ⟨trivial, h⟩)
  obtain ⟨j', hj'⟩ := ((k.hRK _ _ AlgebraicNumbersImpl _ _ n2Impl n2Impl).1 tagInProof_10 b2Impl _).1 le_rfl
  have i2Impl := algebraicIndependentElim_2 (x := fun m i => totalDegreeEqAeval S.θ c₀ (p m) (j i)) (y := fun m i => totalDegreeEqAeval S'.θ tagInProof_10 (p' m) (j' i))
    (ξ := fun i => totalDegreeEqAeval S.θ c₀ q (j i)) (by
      have e : ∀ (u : S.κ → ℂ) (v : S'.κ → ℂ), (fun i => Sum.elim u v (Sum.map j j' i)) =
        Sum.elim (fun i => u (j i)) fun i => v (j' i) := fun u v => by ext (_ | _) <;> rfl
      have := hξ.comp (Sum.map j j')
      rw [e, funext fun m => e (totalDegreeEqAeval S.θ c₀ (p m)) (totalDegreeEqAeval S'.θ tagInProof_10 (p' m))] at this
      exact this) hj'
    (by filter_upwards [hn, hj] with m u v
        exact ⟨v, fun i => (OptimalSubvarieties.iffDivZeroZeroMem k.hRK (S'.model.ne _ (hp' m))).1 u.2 _ _⟩)
  generalize hz : Sum.elim (fun i => totalDegreeEqAeval S.θ c₀ q (j i)) (fun i => S'.θ q' (j' i) / S'.θ q' tagInProof_10) = z at i2Impl
  have z0 : (fun o : Option _ => o.elim 1 z) ≠ 0 := fun h => one_ne_zero (congrFun h none)
  have matrixInProof_62 : ∀ o : Option _, IsAlgebraic (detIdentity_2 AlgebraicNumbersImpl (S.θ q)) (o.elim 1 z) := by
    rintro (_ | i | i) <;> rw [← hz]
    · exact isAlgebraic_one
    · exact isAlgebraic_algebraMap (⟨_, le_sup_right (a := AlgebraicNumbersImpl) (Subfield.subset_closure ⟨c₀, j i, rfl⟩)⟩ : detIdentity_2 AlgebraicNumbersImpl (S.θ q))
    · exact al _ _
  have l1 := OptimalSubvarieties.unfoldAlgebraicIndependentLe k.hRK n1 z0 fun c c' => by rw [div_eq_mul_inv]; exact (matrixInProof_62 c').mul (matrixInProof_62 c).inv
  have l2Impl := ((k.hRK _ _ AlgebraicNumbersImpl _ _ z0 z0).1 none one_ne_zero _).2 ⟨some ∘ finSumFinEquiv.symm, by
    simpa [Function.comp_def] using i2Impl.comp _ finSumFinEquiv.symm.injective⟩
  obtain ⟨-, u1, primrecGtUnpair, -⟩ := k.hRK _ _ AlgebraicNumbersImpl _ _ n1 n2Impl
  have wittVector := primrecGtUnpair.1 al
  unfold aevalLeMul; omega
end FinModelModelPData
open FinModelModelPData

theorem sMemEval (G : DomIntegralIdentityFinFaceData) (k : ConjData) : SubringPullCondition := by
  intro ι S h
  suffices main : ∀ s a (𝒰 : Ultrafilter ℕ) (p : ℕ → (S a).A) q, (S a).sd q < s → (∀ m, p m ∈ (S a).X) → (S a).subfieldInProof_3 AlgebraicNumbersImpl 𝒰 p q →
      ∀ᶠ m in (𝒰 : Filter ℕ), (S a).sd q + (S a).aevalLeMul (p m) ≤ (S a).sd (p m) + (S a).aevalLeMul q from
    fun a 𝒰 p q => main _ a 𝒰 p q (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => exact fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ s ih =>
  have BinaryPolynomialImpl := fun a => (G.f.binaryPolynomial _ _ _ (S a).θ (S a).𝒯 (S a).model).1
  have subIff := fun a => (G.f.subIff_5 _ _ _ (S a).θ (S a).𝒯 _ _ _ _ (S a).model (S a).spec).2.2
  have gen : ∀ a W, Subvariety (S a).X (isHomogeneousIdentity (S a).θ) W → W ⊆ (S a).X → ∃ w ∈ W, W ⊆ (S a).prodIdentity_3 AlgebraicNumbersImpl w ∧ (S a).zilberPinkConjectureEqToL W ≤ (S a).aevalLeMul w :=
    fun a W w1Impl w2Impl => (BinaryPolynomialImpl a W AlgebraicNumbersImpl w1Impl OptimalSubvarieties.algebraicNumbersCountable_2).imp fun w u => ⟨u.1, u.2, (mono G u.2).trans (prodIdentityIdentity G k (w2Impl u.1)).le⟩
  have pos : ∀ a (𝒰 : Ultrafilter ℕ) (p : ℕ → (S a).A) q, (S a).sd q < s + 1 → (∀ m, p m ∈ (S a).X) → (S a).subfieldInProof_3 AlgebraicNumbersImpl 𝒰 p q →
      (∀ᶠ m in (𝒰 : Filter ℕ), 0 < (S a).aevalLeMul (p m)) →
      ∀ᶠ m in (𝒰 : Filter ℕ), (S a).sd q + (S a).aevalLeMul (p m) ≤ (S a).sd (p m) + (S a).aevalLeMul q := by
    intro a 𝒰 p q hs hp lim ev
    obtain ⟨n, b, R, hR⟩ := (h a).1 _ (xMemDetLog _ _ _ q) (closedConditionProdIdentity G lim.1)
    obtain ⟨⟨i, e⟩, -, hi⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun (i : Fin n × ℕ) m =>
      ∃ x : (S a).A × (S (b i.1)).A, (x.1 ∈ (S a).prodIdentity_3 AlgebraicNumbersImpl q ∧ (R i.1).R x.1 x.2 ∧ 0 < i.2 ∧ i.2 ≤ (S a).aevalLeMul x.1 ∧ (S (b i.1)).aevalLeMul x.2 = 0) ∧
        (R i.1).R (p m) x.2 ∧ (S (b i.1)).sd x.2 + (R i.1).lam + (S a).aevalLeMul (p m) ≤ (S a).sd (p m) + i.2)
      (Set.finite_univ.prod (Set.finite_Iic ((S a).zilberPinkConjectureEqToL ((S a).prodIdentity_3 AlgebraicNumbersImpl q))))).1 (by
        filter_upwards [ev, lim.ev G hp] with m u v
        obtain ⟨i, p', W, w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20, hValuationEqMax, mvPolynomialEval, valuationMapAddEqOfLtLeftEq⟩ := hR _ v u
        obtain ⟨w, x1, -, x2Impl⟩ := gen a W w1Impl fun _ y => (submoduleExpSym y).1
        exact ⟨(i, _), ⟨trivial, mono G submoduleExpSym⟩, (w, p'), ⟨submoduleExpSym x1, submoduleInProof_20 w x1, mvPolynomialEval, x2Impl, hValuationEqMax⟩, submoduleInProof_20 _ w2Impl, valuationMapAddEqOfLtLeftEq⟩)
    obtain ⟨x, x1, x2Impl⟩ := existsFilter_4 hi
    have hp' := fun m => ((R i).mem _ _ (x1 m).2.1).2.1
    obtain ⟨q₁, q', l1, l2Impl, r1, -⟩ := addBound_87 k (R i) 𝒰 hp hp' (x2Impl.mono fun _ y => y.1)
    obtain ⟨ω, q'', expLeNorm, logLeMul, -, r2⟩ := addBound_87 k (R i) 𝒰 (fun m => (x1 m).1.1) hp' (Eventually.of_forall fun m => (x1 m).2.1)
    have y1Impl := r2 e (Eventually.of_forall fun m => (x1 m).2.2.2)
    have y2 := specLeastLe G k lim.1 (expLeNorm.zModIff (xMemDetLog _ _ _ q) (Eventually.of_forall fun m => (x1 m).1))
    have hRLeY := specLeastLe G k l1.1 (l1.prodIdentity_3 lim)
    have maxInProof := specLeastLe G k logLeMul.1 (logLeMul.prodIdentity_3 l2Impl)
    have ofRealInv := ((R i).mem _ _ r1).2.2.2.1
    have hAddEqCastAdd : 0 < e := (x1 0).2.2.1
    filter_upwards [ih _ 𝒰 _ q'' (by omega) hp' logLeMul, x2Impl] with m u v
    have : (S (b i)).sd (x m).2 + (R i).lam + (S a).aevalLeMul (p m) ≤ (S a).sd (p m) + e := v.2
    omega
  intro a 𝒰 p q hs hp lim
  rcases 𝒰.em fun m => 0 < (S a).aevalLeMul (p m) with h0 | h0
  · exact pos a 𝒰 p q hs hp lim h0
  obtain ⟨J, b, R, TwoFamGenSymData, n, N, ⟨j₀, h₀⟩, hJImpl⟩ := (h a).2
  suffices zero : ∀ t j, N < n j + t → ∀ (p : ℕ → (S a).A) q, (S a).sd q < s + 1 → (∀ m, p m ∈ (S a).X) → (S a).subfieldInProof_3 AlgebraicNumbersImpl 𝒰 p q →
      (∀ᶠ m in (𝒰 : Filter ℕ), (S a).aevalLeMul (p m) = 0 ∧ ∃ p', TwoFamGenSymData j (p m) p') →
      ∀ᶠ m in (𝒰 : Filter ℕ), (S a).sd q ≤ (S a).sd (p m) + (S a).aevalLeMul q by
    filter_upwards [h0, zero (N + 1) j₀ (by omega) p q hs hp lim (h0.mono fun m u => ⟨by omega, h₀ _ (hp m)⟩)] with m u v
    omega
  intro t
  induction t with
  | zero => exact fun j u => absurd (hJImpl j).1 (by omega)
  | succ t hSum =>
  intro j hj p q hs hp lim ev
  obtain ⟨-, g1, ⟨ζ, z1Impl, g2⟩, continuousLinearMapInProof⟩ := hJImpl j
  obtain ⟨p', hp', e1⟩ := existsFilter_4 (P := fun x => x ∈ (S (b j)).X) (Q := fun m x => TwoFamGenSymData j (p m) x ∧ (S (b j)).aevalLeMul x = 0)
    (ev.mono fun m ⟨u, x, v⟩ => by
      obtain ⟨a1, a2, a3, -⟩ := (R j).mem _ _ (g1 _ _ v).1
      exact ⟨x, a2, v, Nat.le_zero.1 ((OptimalSubvarieties.unfoldAlgebraicIndependentLe k.hRK ((S a).model.ne _ a1) ((S _).model.ne _ a2) a3).trans u.le)⟩)
  obtain ⟨q₁, q', l1, l2Impl, r1, r2⟩ := addBound_87 k (R j) 𝒰 hp hp' (e1.mono fun _ y => (g1 _ _ y.1).1)
  have y1Impl := r2 0 (e1.mono fun _ y => ⟨Nat.zero_le _, y.2⟩)
  have y2 := specLeastLe G k l1.1 (l1.prodIdentity_3 lim)
  have hRLeY := specLeastLe G k lim.1 (lim.prodIdentity_3 l1)
  have ofRealInv := ((R j).mem _ _ r1).2.2.2.1
  have fin : (∀ᶠ m in (𝒰 : Filter ℕ), (S (b j)).sd q' ≤ (S (b j)).sd (p' m) + (S (b j)).aevalLeMul q') →
      ∀ᶠ m in (𝒰 : Filter ℕ), (S a).sd q ≤ (S a).sd (p m) + (S a).aevalLeMul q := fun u => by
    filter_upwards [u, e1] with m u v
    have := (g1 _ _ v.1).2
    omega
  have hl := l2Impl.ev G hp'
  rcases 𝒰.em fun m => ClosedConditionDimCondition (S (b j)).X (S (b j)).θ (S (b j)).sp ((S (b j)).prodIdentity_3 AlgebraicNumbersImpl q') (p' m) with ju | ju
  · obtain ⟨w, w1Impl, w2Impl⟩ := existsFilter_4 (P := fun x => x ∈ (S (b j)).prodIdentity_3 AlgebraicNumbersImpl q' ∧ 0 < (S (b j)).aevalLeMul x)
      (Q := fun m x => p' m ∈ (S (b j)).prodIdentity_3 AlgebraicNumbersImpl x ∧ (S (b j)).sd x ≤ (S (b j)).sd (p' m) + (S (b j)).aevalLeMul x)
      (ju.mono fun m ⟨W, w1Impl, w2Impl, submoduleExpSym, submoduleInProof_20, hValuationEqMax⟩ => by
        obtain ⟨w, x1, x2Impl, powBoundInProof_2⟩ := gen _ W w1Impl fun _ y => (submoduleExpSym y).1
        exact ⟨w, ⟨submoduleExpSym x1, lt_of_lt_of_le submoduleInProof_20 powBoundInProof_2⟩, x2Impl w2Impl, (hValuationEqMax w x1).trans (Nat.add_le_add_left powBoundInProof_2 _)⟩)
    refine fin ?_
    filter_upwards [w2Impl, pos _ 𝒰 w q' (by omega) (fun m => (w1Impl m).1.1) ⟨l2Impl.1, fun f hf =>
      ⟨fun x => Eventually.of_forall fun m => (w1Impl m).1.2 f hf x, fun x => (l2Impl.2 f hf).2 ((x.and w2Impl).mono fun _ y => y.2.1.2 f hf y.1)⟩⟩
      (Eventually.of_forall fun m => (w1Impl m).2)] with m u v
    omega
  obtain ⟨t₁, t1, t2, t3Impl⟩ := OptimalSubvarieties.closedInclusion (noeth G (S a)) (xMemDetLog _ _ AlgebraicNumbersImpl q) AlgebraicNumbersImpl.zero_mem
  obtain ⟨t₂, univPiFinset, ltOfLeOfNeSubAddCancel, powBoundInProof_10⟩ := OptimalSubvarieties.closedInclusion (noeth G (S (b j))) (xMemDetLog _ _ AlgebraicNumbersImpl q') AlgebraicNumbersImpl.zero_mem
  obtain ⟨E, E1Impl, E2, E3⟩ := OptimalSubvarieties.finiteDimensionalLeAlgebraic ((((t1.union univPiFinset).insert ζ).insert (S a).ζ).insert (S (b j)).ζ)
    (Set.insert_subset (OptimalSubvarieties.algebraicNumbersIffIsAlgebraic.2 (S _).alg) (Set.insert_subset (OptimalSubvarieties.algebraicNumbersIffIsAlgebraic.2 (S a).alg)
      (Set.insert_subset (OptimalSubvarieties.algebraicNumbersIffIsAlgebraic.2 z1Impl) (Set.union_subset t2 ltOfLeOfNeSubAddCancel))))
  simp only [Set.insert_subset_iff, Set.union_subset_iff] at E2
  obtain ⟨z2Impl, powMemAddSubmonoid, finCasesExacts, connInProof, connInProof_2⟩ := E2
  have cVImpl := closedInProof connInProof t3Impl
  have hContinuousAtEqDeriv := closedInProof connInProof_2 powBoundInProof_10
  obtain ⟨c, e, hA⟩ := (S (b j)).arith E _ E1Impl hContinuousAtEqDeriv
  rcases 𝒰.em fun m => ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) → ∀ x, ClosedConditionDimCondition_2 (S (b j)).X (S (b j)).θ σ (p' m) x →
    ∀ d, IntermediateFieldFiniteDimensional E d ((S (b j)).θ x) → (S (b j)).EncArrTopEncData ((S (b j)).sp x) (c * d ^ e) with hx | hx
  · have f := k.conjInProof_44 _ _ _ _ _ _ _ _ _ (S (b j)).model (S _).spec (S _).orbit E (OptimalSubvarieties.algebraicNumbersCountable_2.mono E3).to_subtype z2Impl _ hContinuousAtEqDeriv c e
    obtain ⟨Z, -, hZImpl⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun Z m => Z = (S (b j)).sp (p' m)) f).1 (by
      filter_upwards [hl, e1, ju, hx] with m x1 x2Impl powBoundInProof_2 powBoundInProof_8
      exact ⟨_, ⟨p' m, x1, fun c₀ i => OptimalSubvarieties.isAlgebraicInProof_34 E ((OptimalSubvarieties.iffDivZeroZeroMem k.hRK ((S _).model.ne _ (hp' m))).1 x2Impl.2 c₀ i), powBoundInProof_2, rfl, powBoundInProof_8⟩, rfl⟩)
    refine fin (hZImpl.mono fun m u => (monoSpecLe G (hp' m) l2Impl.1 (l2Impl.zModIff (closedAlgebraicNumbers_2 G (hp' m)) (hZImpl.mono fun m' v => ?_))).trans (Nat.le_add_right _ _))
    rw [← u, v]; exact ((S _).spec.least _ (hp' m')).1.2
  obtain ⟨F, hF⟩ := continuousLinearMapInProof c
  obtain ⟨j', -, optionEquivLeftEqAeval_2⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun j' m => ∃ x,
    (x ∈ (S a).prodIdentity_3 AlgebraicNumbersImpl q ∧ n j < n j' ∧ (S a).aevalLeMul x = 0 ∧ ∃ x', TwoFamGenSymData j' x x') ∧ (S a).prodIdentity_3 E x = (S a).prodIdentity_3 E (p m) ∧ (S a).sd x = (S a).sd (p m))
    F.finite_toSet).1 (by
      filter_upwards [hl, e1, ju, hx, ev, lim.ev G hp] with m x1 x2Impl powBoundInProof_2 powBoundInProof_8 valuePos_6 powBoundAddBoundLe
      simp only [not_forall] at powBoundInProof_8
      obtain ⟨σ, hσ, y, c1, d, hd, notBallCountable⟩ := powBoundInProof_8
      obtain ⟨valuationIdentity_8, valueEqZero_18⟩ := ((((subIff _ σ (hσ _ z2Impl)).2 _ _ c1).2 E hσ).2 _ hContinuousAtEqDeriv)
      obtain ⟨σ', y', hσ', c2, id⟩ := (hA d y (valuationIdentity_8.1 x1) hd fun j => powBoundInProof_2 (valueEqZero_18 j)).resolve_left notBallCountable
      obtain ⟨x, c3Impl, -⟩ := (S a).spec.overSpec σ (hσ _ powMemAddSubmonoid) _ (hp m)
      obtain ⟨x', ofNatCond, -⟩ := (S a).spec.overSpec σ' (hσ' _ powMemAddSubmonoid) _ c3Impl.2.1
      obtain ⟨j', m1, prodEqMul, maxLeMaxRightMap⟩ := hF _ _ (g2 σ' (hσ' _ finCasesExacts) _ _ _ _ (g2 σ (hσ _ finCasesExacts) _ _ _ _ x2Impl.1 c3Impl c1) ofNatCond c2) id
      obtain ⟨f1, f2⟩ := (subIff _ σ (hσ _ powMemAddSubmonoid)).2 _ _ c3Impl
      obtain ⟨f3Impl, f4⟩ := (subIff _ σ' (hσ' _ powMemAddSubmonoid)).2 _ _ ofNatCond
      exact ⟨j', m1, x', ⟨((f4 E hσ').2 _ cVImpl).1.1 (((f2 E hσ).2 _ cVImpl).1.1 powBoundAddBoundLe), prodEqMul,
        (OptimalSubvarieties.iffDivZeroZeroMem k.hRK ((S a).model.ne _ ofNatCond.2.1)).2 (OptimalSubvarieties.algebraicNumbersMembership_3 ofNatCond (OptimalSubvarieties.algebraicNumbersMembership_3 c3Impl
          ((OptimalSubvarieties.iffDivZeroZeroMem k.hRK ((S a).model.ne _ (hp m))).1 valuePos_6.1))), maxLeMaxRightMap⟩, (f4 E hσ').1.trans (f2 E hσ).1, f3Impl.trans f1⟩)
  obtain ⟨x, x1, x2Impl⟩ := existsFilter_4 optionEquivLeftEqAeval_2
  choose x' hx' using fun m => (x1 m).2.2.2
  have mvPolynomialInProof_10 := fun m => ((hJImpl j').2.1 _ _ (hx' m)).1
  obtain ⟨q₂, -, expLeNorm, -⟩ := addBound_87 k (R j') 𝒰 (fun m => (x1 m).1.1) (fun m => ((R j').mem _ _ (mvPolynomialInProof_10 m)).2.1) (Eventually.of_forall mvPolynomialInProof_10)
  have m1 := expLeNorm.zModIff (xMemDetLog _ _ _ q) (Eventually.of_forall fun m => (x1 m).1)
  have prodEqMul : q ∈ (S a).prodIdentity_3 E q₂ := ⟨lim.1, fun f hf u => (lim.2 f (OptimalSubvarieties.closedClosedSubset _ E3 hf)).2 (by
    filter_upwards [(expLeNorm.2 f (OptimalSubvarieties.closedClosedSubset _ E3 hf)).1 u, x2Impl] with m v w
    exact (w.1.ge (aMemDetLog _ _ (hp m))).2 f hf v)⟩
  have matrixZModEqEval : ∀ y ∈ (S a).X, (S a).aevalLeMul y = finrankLeMinpoly E ((S a).θ y) := fun y u =>
    ((k.hRK _ _ E _ _ ((S a).model.ne y u) ((S a).model.ne y u)).2.2.2 AlgebraicNumbersImpl E3).2 fun _ => OptimalSubvarieties.isAlgebraicInProof_34 E
  have maxLeMaxRightMap := OptimalSubvarieties.neIffMvPolynomialLe k.hRK ((S a).model.ne q lim.1) prodEqMul
  rw [← matrixZModEqEval _ lim.1, ← matrixZModEqEval _ expLeNorm.1] at maxLeMaxRightMap
  have modelInProof : (S a).prodIdentity_3 AlgebraicNumbersImpl q₂ = (S a).prodIdentity_3 AlgebraicNumbersImpl q := by_contra fun ne => by
    have := ((G.f.submoduleMatrix_13 _ _ _ (noeth G (S a))).2.2.2.2 _ (closedConditionProdIdentity G expLeNorm.1)).2 _ (closedConditionProdIdentity G lim.1)
      ((detLogIdentity (xMemDetLog _ _ _ q) m1).ssubset_of_ne ne)
    exact absurd (((prodIdentityIdentity G k lim.1).le.trans maxLeMaxRightMap).trans (prodIdentityIdentity G k expLeNorm.1).ge) (not_le.2 this)
  have hAddEqCastAdd := specLeastLe G k lim.1 m1
  have hMulEqCastMul := specLeastLe G k expLeNorm.1 (modelInProof.ge (aMemDetLog _ _ lim.1))
  have hPowEqPowMul_4 := (x1 0).2.1
  filter_upwards [hSum j' (by omega) x q₂ (by omega) (fun m => (x1 m).1.1) expLeNorm
    (Eventually.of_forall fun m => (x1 m).2.2), x2Impl] with m u v
  omega

theorem overComap (G : DomIntegralIdentityFinFaceData) (k : ConjData) : ClsCondition := by
  intro ι S a co em V hV
  by_contra hinf
  obtain ⟨s, starLeSum⟩ := ((G.f.subgroupInProof_21 _ _ (S a).X (S a).θ).1 V hV.1).1
  obtain ⟨n, κ, K, k1Impl, k2Impl, k3, k4, k5, k6⟩ := OptimalSubvarieties.subfieldSubsetK s
  have cVImpl : ClosedImpl (S a).X (mvPolynomialIsHomogeneous_3 (S a).θ K) V := closedInProof (Subfield.closure_le.2 k6) starLeSum
  have VX : V ⊆ (S a).X := by obtain ⟨T, -, rfl⟩ := cVImpl; exact fun _ h => h.1
  have differentiableOnGtEval := fun x u => ((G.f.subIff_5 _ _ _ (S a).θ (S a).𝒯 _ _ _ _ (S a).model (S a).spec).2.1 K k2Impl x u).2
  let W := Set.Infinite.natEmbedding _ hinf
  have opt : ∀ m, ∀ T ∈ V, (W m).1 ⊆ (S a).prodIdentity_3 K T → ((S a).sd T : ℤ) - finrankLeMinpoly K ((S a).θ T) ≤ defect _ _ (S a).subMembershipSubalgebra (W m).1 →
      (W m).1 = (S a).prodIdentity_3 K T := fun m T hT h1 h2 => by_contra fun ne => by
    have := (W m).2.2.2 _ (closedConditionProdIdentity G (VX hT)) (h1.ssubset_of_ne ne) (detLogIdentity cVImpl hT)
    rw [differentiableOnGtEval T (VX hT) _ (aMemDetLog _ _ (VX hT)) subset_rfl] at this
    rw [← prodIdentityIdentity G k (VX hT)] at h2
    exact absurd this (not_lt.2 h2)
  choose p p1 p2 using fun m => (G.f.binaryPolynomial _ _ _ (S a).θ (S a).𝒯 (S a).model).1 (W m).1 K (W m).2.1 (Set.countable_coe_iff.1 k3)
  have pV : ∀ m, p m ∈ V := fun m => (W m).2.2.1 (p1 m)
  have hp := fun m => VX (pV m)
  have lo : ∀ m, ((S a).sd (p m) : ℤ) - finrankLeMinpoly K ((S a).θ (p m)) ≤ defect _ _ (S a).subMembershipSubalgebra (W m).1 := fun m => by
    have e2 : (S a).zilberPinkConjectureEqToL (W m).1 ≤ _ := (mono G (p2 m)).trans (prodIdentityIdentity G k (hp m)).le
    rw [differentiableOnGtEval _ (hp m) _ (p1 m) (p2 m)]
    exact sub_le_sub_left (by exact_mod_cast e2) _
  obtain ⟨b, e, e1, e2⟩ := em n κ K k1Impl k2Impl k4 k5
  obtain ⟨q, lim, l2Impl⟩ := e2 (hyperfilter ℕ) p hp
  obtain ⟨i, hi⟩ := (e1 q lim.1).2
  have fin : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), (W m).1 = (S a).prodIdentity_3 K q := by
    filter_upwards [co b _ _ _ (fun m => ((e1 _ (hp m)).1 i).1) (l2Impl i), lim.ev G hp] with m x y
    refine opt m q (lim.zModIff cVImpl (Eventually.of_forall pV)) ((p2 m).trans (detLogIdentity (xMemDetLog _ _ _ _) y)) (le_trans ?_ (lo m))
    obtain ⟨-, y1Impl, -⟩ := (e1 q lim.1).1 i
    obtain ⟨-, y2, hRLeY⟩ := (e1 _ (hp m)).1 i
    omega
  refine Set.Finite.notMem_hyperfilter (Set.Subsingleton.finite fun m hm m' hm' => ?_) fin
  exact W.injective (Subtype.ext (hm.trans hm'.symm))
end MixedShimura
