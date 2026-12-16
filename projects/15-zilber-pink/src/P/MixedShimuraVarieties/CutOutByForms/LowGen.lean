import P.MixedShimuraVarieties.CutOutByForms.NotSubsetUpdate
import P.MixedShimuraVarieties.CutOutByForms.EvalIffAeval
import P.MixedShimuraVarieties.CutOutByForms.LinearIndependentMemSubmodule
import P.MixedShimuraVarieties.CutOutByForms.SubmoduleCompletion

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.MvPolynomialSubgroupCondition_13
open SiegelModularVarieties OptimalSubvarieties.matrixInProof_45 MvPolynomial MixedSiegelBounds
open SiegelOptimalBounds (E subgroupRingAut Le polynomialIdentity_2 integralBoundEqMin rBound SubfieldWittVectorCondition)
open OptimalSubvarieties.JacobiForms (computableGtSub)
open SiegelModularVarieties.F (isHomogeneousIdentity)
attribute [local irreducible] SiegelOptimalBounds.E PureShimuraBounds.A
variable {P κ : Type} [Fintype κ] {j : ℕ} {Y V : Set P} {𝒯 : Finset (Finset κ)} {θ : P → κ → ℂ}

theorem hNeSubmodule (G : OptimalSubvarieties.DomIntegralIdentityFinFaceData) (fx : subgroupRingAut) (valuationLtOne : ContainsSpecialLinearCardCondition_3) (p1 : IntegralClosureBounds.colIdentityMemValuationSubring) (finsuppAntidiagIffDegree : F.ModelInProof Y θ 𝒯) (hV : F.Subvariety Y (isHomogeneousIdentity θ) V) {R v e w : ℕ}
    (ev : F.dim Y (isHomogeneousIdentity θ) V = v) (hd : MvPolynomialUnivCondition θ v e V) (hAckBound : SiegelOptimalBounds.ContainsSpecialLinearImpl R) (hw : Fintype.card κ * (e + 1) ^ (v + 1) + j * v ≤ w)
    (c1 : w + 2 + j * Fintype.card κ ≤ R) (c2 : (e + 1) ^ (v + 1) ≤ R) (c3Impl : 1 + (v + 1) * e ≤ R) (ofNatCond : 1 + j ≤ R)
    (cc : Fin (w + 2) → Fin j → κ) : ∃ H : MvPolynomial (Fin (w + 2)) ℤ, H ≠ 0 ∧ submoduleInProof_39 (E 2 R) H ∧ (∃ k, H.IsHomogeneous k) ∧
      ∀ p ∈ pXImpl j V, aeval (finrankEqSubmodule θ p ∘ cc) H = 0 := by
  subst ev
  obtain ⟨-, c₀, I, b1Impl, b2Impl⟩ := linearIndependentMemSubmodule G finsuppAntidiagIffDegree hV hd
  obtain ⟨finiteSet, modelInProof_6⟩ := xLePow_6 finsuppAntidiagIffDegree j
  choose f f1 f2 f3Impl using b2Impl
  choose y hy using f2
  have nd : ∀ c, ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous (e + 1) ∧ (∃ T ∈ V, eval (θ T) Q ≠ 0) ∧ ∀ T, eval (θ T) Q ≠ 0 →
      θ T c₀ ≠ 0 ∧ f c (fun o => o.elim (y c none) fun l => F.totalDegreeEqAeval θ c₀ T (I l)) ≠ 0 := fun c => by
    have e1 : ∀ {σ : Type} (g : _ → σ), divisorsImageImage e fun x : σ → ℂ => f c fun o => o.elim (y c none) fun l => x (g l) := fun g => by
      obtain ⟨R, a, b⟩ := (f1 c).intermediateFieldGt (fun o => o.elim (.inl (y c none)) fun l => .inr (g l))
      exact ⟨R, a, fun x => (congrArg (f c) (funext fun o => by cases o <;> rfl)).trans (b x)⟩
    obtain ⟨Q, q1Impl, q2Impl⟩ := (e1 I).hom c₀
    obtain ⟨T, t1, t2, t3Impl⟩ := b1Impl _ _ (e1 id) ⟨fun l => y c (some l), fun z => hy c
      ((congrArg (f c) (funext fun o => by cases o <;> rfl)).trans z)⟩
    exact ⟨Q, q1Impl, ⟨T, t1, fun z => t3Impl ((q2Impl _).1 z t2)⟩, fun T z => Classical.not_imp.1 fun u => z ((q2Impl _).2 u)⟩
  choose Q q1Impl q2Impl q3Impl using nd
  obtain ⟨s, -, hs⟩ := fMemS (Fin (w + 2)) (E 2 R)
  obtain ⟨p, m, g⟩ := gen modelInProof_6 fx (closedConditionUniv finsuppAntidiagIffDegree fun _ => hV)
    (𝒮 := (Set.range fun x : Fin j × κ => Set.univ.pi fun l => {z ∈ Y | l = x.1 → eval (θ z) (Q x.2) = 0}) ∪
      (fun H => {p ∈ pXImpl j Y | True → eval (finrankEqSubmodule θ p) (rename cc (map (Int.castRingHom ℂ) H)) = 0}) ''
        {H | H ∈ s ∧ ∃ k, H.IsHomogeneous k})
    ((Set.countable_range _).union ((s.countable_toSet.mono fun _ a => a.1).image _)) (by
      rintro _ (⟨x, rfl⟩ | ⟨H, ⟨-, k, h⟩, rfl⟩)
      exacts [closedUniv_2 finsuppAntidiagIffDegree fun l => evalIdentity_18 θ (q1Impl _) _, evalIdentity_18 _ (h.map _).rename_isHomogeneous _])
  have divisorsImageInr := fun i => computableGtSub hV.1 (m i trivial)
  have nz : ∀ i c, eval (θ (p i)) (Q c) ≠ 0 := fun i c z =>
    let ⟨T, t1, t2⟩ := q2Impl c
    t2 ((g _ (Or.inl ⟨(i, c), rfl⟩) (fun l _ => ⟨divisorsImageInr l, fun u => u ▸ z⟩) (a := fun _ => T) (fun _ _ => t1) i trivial).2 rfl)
  have n0 := fun i => (q3Impl c₀ _ (nz i c₀)).1
  obtain ⟨H, h0, h1, h2, h3⟩ := evalIffAeval valuationLtOne G.f.conjInProof_31 p1 hAckBound f1 (fun c => y c none) I hw c1 c2 c3Impl ofNatCond (y := fun i => F.totalDegreeEqAeval θ c₀ (p i))
    (fun i c => ⟨f3Impl c _ (m i trivial) (n0 i), (q3Impl c _ (nz i c)).2⟩) cc (∏ i, θ (p i) c₀)
  have ev : ∀ q : Fin j → P, eval (finrankEqSubmodule θ q) (rename cc (map (Int.castRingHom ℂ) H)) = aeval (finrankEqSubmodule θ q ∘ cc) H := fun q =>
    (eval_rename _ _ _).trans (polynomialEqEval_3 _ _)
  refine ⟨H, h0, h1, h2, fun q hq => (ev q).symm.trans ((g _ (Or.inr ⟨H, ⟨hs H h1, h2⟩, rfl⟩)
    ⟨fun i _ => divisorsImageInr i, fun _ => (ev p).trans ((congrArg (aeval · H) (funext fun l => ?_)).trans h3)⟩ hq).2 trivial)⟩
  change ∏ i, θ (p i) (cc l i) = (∏ i, θ (p i) c₀) * ∏ i, θ (p i) (cc l i) / θ (p i) c₀
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ (n0 i)).symm

theorem sMemEval (fx : subgroupRingAut) (finsuppAntidiagIffDegree : F.ModelInProof Y θ 𝒯) {subMembershipSubalgebra submoduleInProof_61 : Set P → Prop} (s1 : F.ClosedConditionIsLeastCondition Y (isHomogeneousIdentity θ) subMembershipSubalgebra) (s2 : F.ClosedConditionIsLeastCondition Y (isHomogeneousIdentity θ) submoduleInProof_61)
    {s μ ω ω' : ℕ} {setInProof_3 hEqInProof_40} (h : submoduleInProof_12 Y θ subMembershipSubalgebra submoduleInProof_61 j s setInProof_3 hEqInProof_40) (hV : F.Subvariety Y (isHomogeneousIdentity θ) V) {Z : Set (Fin j → P)}
    (hj : μ + s < j) (ringHomEqMatrix : MixedShimuraBounds.NcardUnivCondition_2 (pXImpl j Y) (finrankEqSubmodule θ) setInProof_3 ω Z) (l : ω ≤ ω') (c0 : Fintype.card (Fin j → κ) + 2 ≤ ω') (hZInclusion_2 : pXImpl j V ⊆ Z)
    (derivationInProof_3 : ∀ W ⊆ Z, F.Subvariety (pXImpl j Y) (isHomogeneousIdentity (finrankEqSubmodule θ)) W → F.dim (pXImpl j Y) (isHomogeneousIdentity (finrankEqSubmodule θ)) W ≤ μ + j * F.dim Y (isHomogeneousIdentity θ) V) :
    ∃ Q : MvPolynomial κ ℂ, (∃ k ≤ ω * ω' ^ MixedSiegelBounds.A.kkImpl (Fintype.card (Fin j → κ)), Q.IsHomogeneous k) ∧ (∃ p ∈ V, eval (θ p) Q ≠ 0) ∧
      ∀ W, F.Subvariety Y (isHomogeneousIdentity θ) W → W ⊆ V → F.defect Y (isHomogeneousIdentity θ) subMembershipSubalgebra W < F.defect Y (isHomogeneousIdentity θ) subMembershipSubalgebra V → ∀ p ∈ W, eval (θ p) Q = 0 := by
  classical
  obtain ⟨oneMemPow, powBoundInProof, oneBound⟩ := ringHomEqMatrix
  obtain ⟨finiteSet, modelInProof_6⟩ := xLePow_6 finsuppAntidiagIffDegree j
  have no := (fx.coeffX_2 _ _ _ _ _ modelInProof_6).1
  have aevalEqZero := (fx.submoduleMatrix_13 _ _ _ (fx.coeffX_2 _ _ _ _ _ finsuppAntidiagIffDegree).1).2.2.2.1
  have mn' := (fx.submoduleMatrix_13 _ _ _ no).2.2.2.1
  have genIdentity : ∀ W, F.Subvariety (pXImpl j Y) (isHomogeneousIdentity (finrankEqSubmodule θ)) W → ∃ p ∈ W, setInProof_3 (hEqInProof_40 p) ∧ W ⊆ hEqInProof_40 p := fun W u =>
    let ⟨p, a, b⟩ := gen modelInProof_6 fx u h.logLeFinrank.1 fun S m => (h.sub S m).1
    have c := (h.logLeFinrank.2 p (computableGtSub u.1 a)).1
    ⟨p, a, c.1, b _ c.1 c.2⟩
  obtain ⟨U, hU⟩ := s2.2 V hV
  obtain ⟨T, hT⟩ := s1.2 U (s2.1 U hU.1.1)
  have pV := closedConditionUniv (j := j) finsuppAntidiagIffDegree fun _ => hV
  obtain ⟨p₀, g1, -, g2⟩ := genIdentity _ pV
  have lo := h.low V U p₀ hV hU (fun i => g1 i trivial) g2
  have ex : ∀ W ∈ oneMemPow.toFinset.filter fun W => p₀ ∉ W, ∃ (Q : MvPolynomial (Fin j → κ) ℂ) (k : ℕ), k ≤ ω' ^ MixedSiegelBounds.A.kkImpl (Fintype.card (Fin j → κ)) ∧
      Q.IsHomogeneous k ∧ eval (finrankEqSubmodule θ p₀) Q ≠ 0 ∧ ∀ q ∈ W, eval (finrankEqSubmodule θ q) Q = 0 := fun W m => by
    obtain ⟨m1, prodEqMul⟩ := Finset.mem_filter.1 m
    have maxLeMaxRightMap := oneMemPow.mem_toFinset.1 m1
    obtain ⟨𝒢, c1, c2⟩ := MixedSiegelBounds.A.univCard fx modelInProof_6 maxLeMaxRightMap.1 c0 (MixedSiegelBounds.A.MvPolynomialUnivCondition.mono (oneBound W maxLeMaxRightMap) l)
    by_contra hc
    exact prodEqMul (c2.superset ⟨computableGtSub pV.1 g1, fun Q hQ => by_contra fun z => let ⟨⟨k, a, b⟩, _⟩ := c1 Q hQ
      hc ⟨Q, k, a, b, z, fun T hT => (c2.subset hT).2 Q hQ⟩⟩)
  choose! Θ k k1Impl k2Impl k3 k4 using ex
  obtain ⟨Q, q1Impl, q2Impl, q3Impl⟩ := isHomogeneousEqZero (IsHomogeneous.prod _ Θ k k2Impl) g1 (by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 k3)
    (S := {y | ∃ W, (F.Subvariety Y (isHomogeneousIdentity θ) W ∧ W ⊆ V ∧ F.defect Y (isHomogeneousIdentity θ) subMembershipSubalgebra W < F.defect Y (isHomogeneousIdentity θ) subMembershipSubalgebra V) ∧ y ∈ W})
    (fun _ ⟨_, a, b⟩ => a.2.1 b) fun τ hτ => by
    choose W hW hτ using fun i => hτ i trivial
    have pW := closedConditionUniv finsuppAntidiagIffDegree fun i => (hW i).1
    obtain ⟨p, h1, h2, h3⟩ := genIdentity _ pW
    obtain ⟨W', w2Impl, w1Impl, submoduleExpSym⟩ := existsSSupMemDim fx.submoduleMatrix_13 no setInProof_3 pW ((Set.pi_mono fun i _ => (hW i).2.1).trans hZInclusion_2)
    have maxInProof_2 : W' ∈ oneMemPow.toFinset.filter fun W => p₀ ∉ W := Finset.mem_filter.2 ⟨oneMemPow.mem_toFinset.2 w1Impl, fun m => by
      choose S hS using fun i => s1.2 _ (hW i).1
      have submoduleInProof_86 := hU.1.2.trans hT.1.2
      obtain ⟨p', r1, r2⟩ := h.up U S p hU.1.1 (fun i => ⟨(hS i).1.1, hU.1.2 ((hW i).2.1 (h1 i trivial)), (hS i).1.2 (h1 i trivial)⟩)
        T hT fun i => (hS i).2 ⟨hT.1.1, (hW i).2.1.trans submoduleInProof_86⟩
      have addBound := (h.logLeFinrank.2 p' fun i _ => (r1 i).1).1
      have e1 := mn' _ _ ((h.logLeFinrank.2 p (computableGtSub pW.1 h1)).2 ⟨addBound.1, pMemZ (h.sub _ addBound.1).1 (computableGtSub pW.1 h1) addBound.2 fun i => (r1 i).2⟩)
      have e2 : ∑ i, ((F.dim Y (isHomogeneousIdentity θ) (S i) : ℤ) + F.dim Y (isHomogeneousIdentity θ) U - F.dim Y (isHomogeneousIdentity θ) T) ≤
          ∑ i, ((F.dim Y (isHomogeneousIdentity θ) (W i) : ℤ) + (F.dim Y (isHomogeneousIdentity θ) U - F.dim Y (isHomogeneousIdentity θ) V - 1)) := Finset.sum_le_sum fun i _ => by
        obtain ⟨S', a, b, c⟩ := (dimIdentity_3 (Y := Y) (𝓕 := isHomogeneousIdentity θ) (hS i).1.1 (hS i).1.2).2
        have := aevalEqZero _ _ ((hS i).2 ⟨a, b⟩)
        have := (dimIdentity_3 (Y := Y) (𝓕 := isHomogeneousIdentity θ) hT.1.1 submoduleInProof_86).1
        have := (hW i).2.2
        omega
      rw [Finset.sum_add_distrib (f := fun i => (F.dim Y (isHomogeneousIdentity θ) (W i) : ℤ)), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Nat.cast_sum, mul_sub, mul_sub, mul_one, ← Nat.cast_mul, ← Nat.cast_mul] at e2
      have e3Impl := nLeDim finsuppAntidiagIffDegree fx _ W (fun i => (hW i).1) le_rfl
      have e4 := (dimIdentity_3 (Y := pXImpl j Y) (𝓕 := isHomogeneousIdentity (finrankEqSubmodule θ)) h2 h3).1
      obtain ⟨q, -, a, b⟩ := genIdentity _ w1Impl.1
      obtain ⟨S', a', b', e5⟩ := (dimIdentity_3 (Y := pXImpl j Y) (𝓕 := isHomogeneousIdentity (finrankEqSubmodule θ)) a b).2
      have e6 := lo.trans (mn' _ _ ((h.logLeFinrank.2 p₀ (computableGtSub pV.1 g1)).2 ⟨a', b' m⟩))
      have e7Impl := derivationInProof_3 W' w1Impl.2.1 w1Impl.1
      have e8 := (Nat.cast_le.2 e1).trans (r2.trans (add_le_add le_rfl e2))
      omega⟩
    rw [map_prod]
    exact Finset.prod_eq_zero maxInProof_2 (k4 W' maxInProof_2 _ (w2Impl fun i _ => hτ i))
  refine ⟨Q, ⟨_, (Finset.sum_le_card_nsmul _ _ _ k1Impl).trans (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans ?_)), q1Impl⟩, q2Impl,
    fun W a b c y m => q3Impl y ⟨W, ⟨a, b, c⟩, m⟩⟩
  rwa [Set.ncard_eq_toFinset_card _ oneMemPow] at powBoundInProof

theorem ackLtAckRightLe {k R : ℕ} (b : SiegelOptimalBounds.ContainsSpecialLinearImpl R) (l : k ≤ 999 := by norm_num) : E k R ≤ PureShimuraBounds.A 3 R :=
  have : 65536 ≤ R := b
  (ackBound_13 (by omega) (by omega)).trans ((show ack 6 R = PureShimuraBounds.A 1 R by unfold PureShimuraBounds.A; rfl).le.trans (monotoneIterateOfIdLeLtAckRightLe_2 (by norm_num) R))

theorem lowGen (G : OptimalSubvarieties.DomIntegralIdentityFinFaceData) (fx : subgroupRingAut) (valuationLtOne : ContainsSpecialLinearCardCondition_3) (p1 : IntegralClosureBounds.colIdentityMemValuationSubring) (p2 : IntegralClosureBounds.BinaryPolynomialImpl) : hImageDisjoint := by
  intro P κ _ Y θ 𝒯 subMembershipSubalgebra submoduleInProof_61 b c finsuppAntidiagIffDegree s1 s2 _ hb hn _ H d V hV hd
  have B : SiegelOptimalBounds.ContainsSpecialLinearImpl (d + b) := le_trans hb le_add_self
  have a1 : ∀ {k}, Le k (d + b) (Fintype.card κ) := Le.subInProof_2 (hn.trans le_add_self)
  have a2 : ∀ {k}, Le k (d + b) (F.dim Y (isHomogeneousIdentity θ) V) := Le.subInProof_2 (((linearIndependentMemSubmodule G finsuppAntidiagIffDegree hV hd).1.trans hn).trans le_add_self)
  have a3 : ∀ {k}, Le k (d + b) d := Le.subInProof_2 le_self_add
  generalize ev : F.dim Y (isHomogeneousIdentity θ) V = v at hd a2
  have a4Impl : Le 3 (d + b) ((d + 1) ^ (v + 1)) := (a3.add Le.ackBound).pow (a2.add Le.ackBound)
  obtain ⟨μ, hμ⟩ : ∃ μ, Fintype.card κ * (d + 1) ^ (v + 1) = μ := ⟨_, rfl⟩
  have ackBound_2 : Le 4 (d + b) μ := hμ ▸ a1.mul a4Impl
  obtain ⟨j, hj⟩ : ∃ j, μ + b + 1 = j := ⟨_, rfl⟩
  have ackBound_3 : Le 6 (d + b) j := hj ▸ (ackBound_2.add (Le.subInProof_2 le_add_self)).add Le.ackBound
  have a7 : Le 9 (d + b) (μ + j * v + 2) := Le.add (Le.add ackBound_2.mono (ackBound_3.mul a2)) Le.ackBound
  have ackBound_5 : Fintype.card (Fin j → κ) ≤ E 1 (d + b) := integralBoundEqMin B (by simpa using (a1.pow ackBound_3).mono (k := 99))
  choose Φ pairIdentity f1 f2 f3Impl using hNeSubmodule (j := j) (w := μ + j * v) G fx valuationLtOne p1 finsuppAntidiagIffDegree hV ev hd (B.E 1) (hμ ▸ le_rfl)
    (integralBoundEqMin B (Le.add a7.mono (Le.mul ackBound_3.mono a1))) (integralBoundEqMin B a4Impl.mono) (integralBoundEqMin B (Le.add Le.ackBound (Le.mul (Le.add a2 Le.ackBound) a3)))
    (integralBoundEqMin B (Le.add Le.ackBound ackBound_3.mono))
  rw [show E 2 (E 1 (d + b)) = E 3 (d + b) from SiegelOptimalBounds.addIdentity_3 2 1 _] at f1
  obtain ⟨setInProof_3, hEqInProof_40, h, ringHomEqMatrix⟩ := H (PureShimuraBounds.A 3 (d + b)) j ((integralBoundEqMin B ackBound_3.mono).trans (ackLtAckRightLe B))
  obtain ⟨finiteSet, modelInProof_6⟩ := xLePow_6 finsuppAntidiagIffDegree j
  replace ringHomEqMatrix := ringHomEqMatrix (Set.range fun cc => rename (Sum.inr ∘ cc) (Φ cc)) (by
    rintro _ ⟨cc, rfl⟩
    refine ⟨fun t ρ r1 r2 => ?_, (f2 cc).imp fun k u => ?_⟩
    · rw [aeval_rename]
      refine (p2 _ _ _ (2 ^ E 3 (d + b)) (f1 cc).1 (fun m => by exact_mod_cast (f1 cc).2 m) _ ρ r1 fun i => r2 _).trans
        (mul_le_mul ?_ (pow_le_pow_right₀ r1 (ackLtAckRightLe B)) (by positivity) (by positivity))
      have : (E 3 (d + b) + 1) ^ (μ + j * v + 2) * 2 ^ E 3 (d + b) ≤ 2 ^ PureShimuraBounds.A 3 (d + b) := ((polynomialIdentity_2 (k := 3) B (Le.mul (Le.pow
        (Le.add (Le.subInProof_2 le_rfl) Le.ackBound) (Le.subInProof_2 (SiegelOptimalBounds.up (integralBoundEqMin B a7.mono)))) (Le.pow Le.ackBound (Le.subInProof_2 le_rfl)))).trans
        (ackLtAckRightLe B)).trans Nat.lt_two_pow_self.le
      rw [Fintype.card_fin]
      exact_mod_cast this
    · rw [show (Sum.elim (fun _ => 0) fun _ => 1 : Fin 0 ⊕ (Fin j → κ) → ℕ) = 1 from funext (by rintro (i | i); exacts [i.elim0, rfl])]
      exact u.rename_isHomogeneous)
  beta_reduce
  generalize c (PureShimuraBounds.A 3 (d + b)) = ω at ringHomEqMatrix ⊢
  have l : d + b ≤ ω + d + b := by omega
  have B' := B.mono l
  have valuationBoundContainsSpecialLe := ackBound_5.trans (SiegelOptimalBounds.stepIffWIdentityLe 1 l)
  have a0 : ω ≤ E 1 (ω + d + b) := SiegelOptimalBounds.cardLeMinpoly 1 (by omega)
  have key := sMemEval (μ := μ) fx finsuppAntidiagIffDegree s1 s2 h hV (by omega) ringHomEqMatrix (a0.trans le_self_add) (Nat.add_le_add_right valuationBoundContainsSpecialLe 2)
  rw [ev] at key
  obtain ⟨Q, ⟨k, q0, q1Impl⟩, q2Impl⟩ := key (fun p m => ⟨computableGtSub (closedConditionUniv finsuppAntidiagIffDegree fun _ => hV).1 m, by
      rintro _ ⟨cc, rfl⟩
      rw [aeval_rename]
      exact f3Impl cc p m⟩) fun W u w => dimBound modelInProof_6 fx w fun cc =>
    ⟨map (Int.castRingHom ℂ) (Φ cc), fun z => pairIdentity cc (map_injective _ Int.cast_injective (z.trans (map_zero _).symm)),
      (f2 cc).imp fun _ a => a.map _, fun p m => (polynomialEqEval_3 _ _).trans (by
        have := (u m).2 _ ⟨cc, rfl⟩
        rw [aeval_rename] at this
        exact this)⟩
  exact ⟨Q, ⟨⟨k, q0.trans ((polynomialIdentity_2 (k := 1) B' (Le.mul (Le.subInProof_2 a0) (Le.pow (Le.add (Le.subInProof_2 le_rfl) Le.ackBound) (Le.mul (Le.pow Le.ackBound
    (Le.mul (Le.add (Le.subInProof_2 valuationBoundContainsSpecialLe) Le.ackBound) (Le.add (Le.subInProof_2 valuationBoundContainsSpecialLe) Le.ackBound))) (Le.pow (Le.add (Le.subInProof_2 valuationBoundContainsSpecialLe) Le.ackBound) Le.ackBound))))).trans
    (ackLtAckRightLe (k := 1 + 1) B' (by norm_num))), q1Impl⟩, fun _ => trivial⟩, q2Impl⟩
end MixedShimuraBounds.MvPolynomialSubgroupCondition_13
