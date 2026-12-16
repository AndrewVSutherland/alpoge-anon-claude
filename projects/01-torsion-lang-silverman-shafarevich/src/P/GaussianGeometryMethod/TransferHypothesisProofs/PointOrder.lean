import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.ExtendTop

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction StrongSwapTheory

section Pair
variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {S : SubReadSurjReadData A n} {P : A.PrImpl} {𝒜 σ B : Type} [Fintype 𝒜]
  [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] [Fintype B] {w : σ → 𝒜 → A.idealMvPowerSeries} {E : FilterPrimesPrimesCondition A n P 𝒜}
  {top bot : B → σ} {o : σ → ℕ}

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem InjectiveElimCondition.injectiveTop_2 (ackGt_2 : InjectiveElimCondition top bot o) : Function.Injective top :=
  fun β β' e => Sum.inl_injective (ackGt_2.1 (a₁ := .inl β) (a₂ := .inl β') e)

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem InjectiveElimCondition.injectiveBot (ackGt_2 : InjectiveElimCondition top bot o) : Function.Injective bot :=
  fun β β' e => Sum.inr_injective (ackGt_2.1 (a₁ := .inr β) (a₂ := .inr β') e)

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem InjectiveElimCondition.topNeBot (ackGt_2 : InjectiveElimCondition top bot o) (β β' : B) : top β ≠ bot β' :=
  fun e => Sum.inl_ne_inr (ackGt_2.1 (a₁ := .inl β) (a₂ := .inr β') e)

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem InjectiveElimCondition.involutiveExtendTop_2 (ackGt_2 : InjectiveElimCondition top bot o) :
    Function.Involutive (extendTop top bot) :=
  involutiveExtendTop ackGt_2.injectiveTop_2 ackGt_2.injectiveBot ackGt_2.topNeBot

omit [DecidableEq σ] in
private theorem minEqSum_2 (ackGt_2 : InjectiveElimCondition top bot o) :
    ∑ α, min (o α) (o (extendTop top bot α)) + univFilter_9 top o = ∑ α, o α := by
  classical
  have ht := ackGt_2.injectiveTop_2
  have key : ∀ α, min (o α) (o (extendTop top bot α)) +
      ∑ β, (if top β = α ∧ o α ≠ 0 then 1 else 0) = o α := by
    intro α
    by_cases h : ∃ β, top β = α
    · obtain ⟨β, rfl⟩ := h
      rw [extendTopEqBot ht, ackGt_2.2 β,
        Finset.sum_eq_single β (fun β' _ h' => by simp [ht.ne h']) (by simp)]
      simp only [true_and]
      split_ifs <;> omega
    by_cases h' : ∃ β, bot β = α
    · obtain ⟨β, rfl⟩ := h'
      rw [extendTopEqTop ackGt_2.injectiveBot ackGt_2.topNeBot, ackGt_2.2 β,
        Finset.sum_eq_zero (fun β' _ => by simp [ackGt_2.topNeBot β' β])]
      omega
    simp only [not_exists] at h h'
    rw [extendTopIdentity h h', Finset.sum_eq_zero (fun β _ => by simp [h β])]
    simp
  have count : ∑ α, ∑ β, (if top β = α ∧ o α ≠ 0 then 1 else 0) = univFilter_9 top o := by
    rw [Finset.sum_comm, univFilter_9, Finset.card_filter]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_eq_single (top β) (fun α _ h => by simp [Ne.symm h]) (by simp)]
    simp
  rw [← count, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => key α

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem subMembershipBound_9 (ackGt_2 : InjectiveElimCondition top bot o)
    (hlev : ∀ α l, subMembership (fun j : Fin n => cardIffValuationIdentity o (α, j)) l = if l < o α then 1 else 0) (β : B)
    (l : ℕ) :
    subMembership (fun j : Fin n => cardIffValuationIdentity o (bot β, j)) l ≤
      subMembership (fun j : Fin n => cardIffValuationIdentity o (top β, j)) l := by
  rw [hlev, hlev, ackGt_2.2 β]
  split_ifs <;> first | exact le_rfl | exact zero_le_one | omega

private theorem addIdentity_547 (S : SubReadSurjReadData A n) (f g h : σ × Fin n → ℝ) :
    singleIdentityLeD S f (fun q => g q + h q) = singleIdentityLeD S f g + singleIdentityLeD S f h := by
  simp only [singleIdentityLeD, mul_add, Finset.sum_add_distrib]

private theorem addIdentity_589 (S : SubReadSurjReadData A n) (f g h : σ × Fin n → ℝ) :
    singleIdentityLeD S (fun q => f q + g q) h = singleIdentityLeD S f h + singleIdentityLeD S g h := by
  simp only [singleIdentityLeD, add_mul, Finset.sum_add_distrib]

omit [Fintype B] in
private theorem powIdentity_398 (order : RankInjOnCondition) (S : SubReadSurjReadData A n) (ho : ∀ α, o α ≤ n) :
    singleIdentityLeD S (fun q => (cardIffValuationIdentity o q : ℝ)) (fun q => (cardIffValuationIdentity o q : ℝ)) = valuationLtOne S (cardIffValuationIdentity o) 0 ^ 2 := by
  rw [(order S o ho).2.2.2.1 o ho, (order S o ho).1]
  simp

private theorem extendTopEqTop_2 (order : RankInjOnCondition) (S : SubReadSurjReadData A n) (ackGt_2 : InjectiveElimCondition top bot o)
    (ho : ∀ α, o α ≤ n) :
    singleIdentityLeD S (fun q => (cardIffValuationIdentity o q : ℝ)) (fun q => (cardIffValuationIdentity (o ∘ extendTop top bot) q : ℝ)) =
      valuationLtOne S (cardIffValuationIdentity o) 0 ^ 2 - univFilter_9 top o * S.κ := by
  rw [(order S o ho).2.2.2.1 (o ∘ extendTop top bot) (fun α => ho _), (order S o ho).1,
    ← minEqSum_2 ackGt_2]
  push_cast
  simp only [Function.comp_apply]
  ring

private theorem extendTopEqTop_3 (order : RankInjOnCondition) (S : SubReadSurjReadData A n) (ackGt_2 : InjectiveElimCondition top bot o)
    (ho : ∀ α, o α ≤ n) :
    singleIdentityLeD S (fun q => (cardIffValuationIdentity (o ∘ extendTop top bot) q : ℝ)) (fun q => (cardIffValuationIdentity o q : ℝ)) =
      valuationLtOne S (cardIffValuationIdentity o) 0 ^ 2 - univFilter_9 top o * S.κ := by
  rw [(order S (o ∘ extendTop top bot) (fun α => ho _)).2.2.2.1 o ho, (order S o ho).1,
    ← minEqSum_2 ackGt_2]
  push_cast
  simp only [Function.comp_apply, min_comm]
  ring

omit [Fintype B] in
private theorem extendTopEqPow (order : RankInjOnCondition) (S : SubReadSurjReadData A n) (ackGt_2 : InjectiveElimCondition top bot o)
    (ho : ∀ α, o α ≤ n) :
    singleIdentityLeD S (fun q => (cardIffValuationIdentity (o ∘ extendTop top bot) q : ℝ))
      (fun q => (cardIffValuationIdentity (o ∘ extendTop top bot) q : ℝ)) = valuationLtOne S (cardIffValuationIdentity o) 0 ^ 2 := by
  rw [(order S (o ∘ extendTop top bot) (fun α => ho _)).2.2.2.1 (o ∘ extendTop top bot)
    (fun α => ho _), (order S o ho).1]
  simp only [Function.comp_apply, min_self]
  congr 1
  exact_mod_cast Equiv.sum_comp (ackGt_2.involutiveExtendTop_2.toPerm _) o

variable (point : TypCondition_2) (order : RankInjOnCondition) (hP : P ∈ S.W) (valuationIdentity_2 : IsUniformLocal fun ω α => E α ω)
  (ackGt_2 : InjectiveElimCondition top bot o) (ho : ∀ α, o α ≤ n)

omit [Fintype σ] in
include point hP valuationIdentity_2 ackGt_2 in
private theorem topBot_4 [Finite σ] (frame : MatrixCondition_2 P w) (t : A.idealMvPowerSeries) :
    MatrixCondition_2 P (matrixInProof_31 top bot (fun _ => t) w) :=
  have := Fintype.ofFinite σ
  ((point S P w E hP frame valuationIdentity_2).mvPolynomialDvdAeval top bot (fun _ => t)
    ⟨ackGt_2.injectiveTop_2, ackGt_2.topNeBot⟩).1

include point order hP valuationIdentity_2 ackGt_2 ho in
private theorem botTopIdentity_5 (frame : MatrixCondition_2 P w) (x y : A.idealMvPowerSeries)
    (hd : IsUnit (P.2 (y - x))) :
    MatrixCondition_2 P (botTop top bot x y w) ∧ S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => x) w) (cardIffValuationIdentity o) P E =
      S.mvPolynomialEqAeval (botTop top bot x y w) (cardIffValuationIdentity o) P E := by
  have f1 := topBot_4 point hP valuationIdentity_2 ackGt_2 frame x
  have hu := isUnitExtendBot P ackGt_2.injectiveBot hd
  have f2 := isUnitCoeff_2 P f1 hu
  obtain ⟨f3Impl, e3Impl⟩ := (point S P _ E hP f2 valuationIdentity_2).mvPolynomialDvdAeval bot top (fun _ => 1)
    ⟨ackGt_2.injectiveBot, fun β β' e => ackGt_2.topNeBot β' β e.symm⟩
  refine ⟨f3Impl, ?_⟩
  rw [botTop, e3Impl _ fun β => .inr (subMembershipBound_9 ackGt_2 (order S o ho).2.2.1 β),
    contUnitEq S hP valuationIdentity_2 f1 hu]

include point hP valuationIdentity_2 ackGt_2 in
private theorem botTopIdentity_4 (x y : A.idealMvPowerSeries) (f : MatrixCondition_2 P (botTop top bot x y w)) :
    S.mvPolynomialEqAeval (botTop top bot y x w) (cardIffValuationIdentity o) P E =
      S.mvPolynomialEqAeval (botTop top bot x y w) (cardIffValuationIdentity (o ∘ extendTop top bot)) P E := by
  have inv := ackGt_2.involutiveExtendTop_2
  obtain ⟨-, e⟩ := (point S P _ E hP f valuationIdentity_2).sub (extendTop top bot)
    (cardIffValuationIdentity (o ∘ extendTop top bot))
    (cardIffValuationIdentity o) inv.injective (fun β j => by simp [cardIffValuationIdentity, inv β])
    (fun q hq => absurd ⟨extendTop top bot q.1, inv q.1⟩ hq)
  rw [e, botTopIdentity_2 ackGt_2.injectiveTop_2 ackGt_2.injectiveBot ackGt_2.topNeBot]

include point order hP valuationIdentity_2 ackGt_2 ho in
private theorem matrixEqTop_5 (frame : MatrixCondition_2 P w) (x y : A.idealMvPowerSeries) (hd : IsUnit (P.2 (y - x))) :
    conePairing (S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => x) w) (cardIffValuationIdentity o) P E)
      (S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => y) w) (cardIffValuationIdentity o) P E) =
      valuationLtOne S (cardIffValuationIdentity o) 0 ^ 2 - univFilter_9 top o * S.κ := by
  obtain ⟨f, ex⟩ := botTopIdentity_5 point order hP valuationIdentity_2 ackGt_2 ho frame x y hd
  obtain ⟨-, eyImpl⟩ := botTopIdentity_5 point order hP valuationIdentity_2 ackGt_2 ho frame y x
    (by rw [← neg_sub, map_neg]; exact hd.neg)
  rw [ex, eyImpl, botTopIdentity_4 point hP valuationIdentity_2 ackGt_2 x y f,
    ((point S P _ E hP f valuationIdentity_2).metric _ _).2.2.2, extendTopEqTop_2 order S ackGt_2 ho]

include point hP valuationIdentity_2 ackGt_2 in
private theorem botTopIdentity_3 (x y s : A.idealMvPowerSeries) (hd : IsUnit (P.2 (y - x)))
    (he : IsUnit (P.2 (s - x)))
    (f : MatrixCondition_2 P (botTop top bot x y w)) (f' : MatrixCondition_2 P (botTop top bot x s w)) :
    S.mvPolynomialEqAeval (botTop top bot x y w) (cardIffValuationIdentity o + cardIffValuationIdentity (o ∘ extendTop top bot)) P E =
      S.mvPolynomialEqAeval (botTop top bot x s w) (cardIffValuationIdentity o + cardIffValuationIdentity (o ∘ extendTop top bot)) P E := by
  have ht := ackGt_2.injectiveTop_2
  have hb := ackGt_2.injectiveBot
  have disjointSpan := ackGt_2.topNeBot
  have hu := isUnitExtendBot P hb he
  have f2 := isUnitCoeff_2 P f hu
  have sym : ∀ β,
      (fun j : Fin n => (cardIffValuationIdentity o + cardIffValuationIdentity (o ∘ extendTop top bot) : σ × Fin n → ℝ≥0) (bot β, j)) =
      fun j : Fin n => (cardIffValuationIdentity o + cardIffValuationIdentity (o ∘ extendTop top bot) : σ × Fin n → ℝ≥0) (top β, j) :=
    fun β => by
    funext j
    simp only [Pi.add_apply, cardIffValuationIdentity, Function.comp_apply, extendTopEqBot ht, extendTopEqTop hb disjointSpan]
    exact add_comm _ _
  obtain ⟨-, e3Impl⟩ := (point S P _ E hP f2 valuationIdentity_2).mvPolynomialDvdAeval bot top (fun _ => (y - x) - (s - x))
    ⟨hb, fun β β' e => disjointSpan β' β e.symm⟩
  have key : matrixInProof_31 bot top (fun _ => (y - x) - (s - x))
      (submoduleIdentityCard (extendBot bot (s - x)) (botTop top bot x y w)) =
      submoduleIdentityCard (extendBot bot (y - x)) (botTop top bot x s w) := by
    refine fEqG_17 (top := top) (bot := bot) (fun β => funext fun l => ?_)
      (fun β => funext fun l => ?_) (fun α h h' => funext fun l => ?_)
    · rw [topIdentity_33 _ _ _ (fun β' => (disjointSpan β β').symm)]
      simp only [submoduleIdentityCard, extendBotEqOne _ (fun β' => (disjointSpan β β').symm),
        botTopEqTop ht disjointSpan]
    · rw [topIdentity_36 hb]
      simp only [submoduleIdentityCard, extendBotEqD hb, extendBotEqOne _ (fun β' => (disjointSpan β β').symm),
        botTopEqTop ht disjointSpan, botTopEqTop_2 ht hb disjointSpan]
      ring
    · rw [topIdentity_33 _ _ _ h']
      simp only [submoduleIdentityCard, extendBotEqOne _ h', botTopIdentity _ _ _ h h']
  rw [← contUnitEq S hP valuationIdentity_2 f hu, ← e3Impl _ fun β => .inr fun l => (congrArg (subMembership · l) (sym β)).le,
    key, contUnitEq S hP valuationIdentity_2 f' (isUnitExtendBot P hb hd)]

include point order hP valuationIdentity_2 ackGt_2 ho in
private theorem distLeMatrix_13 (frame : MatrixCondition_2 P w) (k Q : ℕ) (N : Fin k → ℤ)
    (u : Fin k → (A.finrankBound P).M.F) (s : A.idealMvPowerSeries) (t : WittVectorSubfieldCarrier P.1) (hQ : IsUnit (Q : WittVectorSubfieldCarrier P.1))
    (htsImpl : Q * t = P.2 s) (hN : Function.Injective (fun v => (N v : ZMod P.1)))
    (hu : ∀ v, IsUnit (t - (N v : WittVectorSubfieldCarrier P.1))) :
    ∑ v, valuationLtOne S (cardIffValuationIdentity o) 0 * (valuationLtOne S (cardIffValuationIdentity o) 0 -
        dist (u v) (S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => (N v : A.idealMvPowerSeries) * Q) w) (cardIffValuationIdentity o) P E)) -
      univFilter_9 top o * S.κ ≤
      conePairing (evalIdentity_7 P.1 (fun v => onePointAlgebraicClosure (N v : ZMod P.1)) u (onePointSubfield_2 t))
        (S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => s) w) (cardIffValuationIdentity o) P E) := by
  have hQ' : IsUnit (P.2 (Q : A.idealMvPowerSeries)) := by rwa [map_natCast]
  have hq := isUnitExtendBot P ackGt_2.injectiveBot hQ'
  have ptsImage := isUnitCoeff_2 P frame hq
  have node : ∀ (c : A.idealMvPowerSeries) (t' : WittVectorSubfieldCarrier P.1), P.2 (Q : A.idealMvPowerSeries) * t' = P.2 c →
      S.ξ P.1 E (matrixInProof_83 top bot t'
        (Matrix.of fun α l => P.2 (submoduleIdentityCard (extendBot bot (Q : A.idealMvPowerSeries)) w α l)))
        (cardIffValuationIdentity o) = S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => c) w) (cardIffValuationIdentity o) P E := fun c t' h => by
    rw [matrixIdentity_499 P ackGt_2.injectiveBot ackGt_2.topNeBot w _ c t' h]
    exact contUnitEq S hP valuationIdentity_2 (topBot_4 point hP valuationIdentity_2 ackGt_2 frame c) hq _
  have elimNode : ∀ v, S.ξ P.1 E (matrixInProof_83 top bot (N v : WittVectorSubfieldCarrier P.1)
      (Matrix.of fun α l => P.2 (submoduleIdentityCard (extendBot bot (Q : A.idealMvPowerSeries)) w α l))) (cardIffValuationIdentity o) =
      S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => (N v : A.idealMvPowerSeries) * Q) w) (cardIffValuationIdentity o) P E := fun v =>
    node _ _ (by rw [map_mul, map_intCast, map_natCast, mul_comm])
  have hs := node s t (by rw [map_natCast]; exact htsImpl)
  have h0 : RadialMetricAction.radius
      (S.ξ P.1 E (Matrix.of fun α l => P.2 (submoduleIdentityCard (extendBot bot (Q : A.idealMvPowerSeries)) w α l))
      (cardIffValuationIdentity o)) = valuationLtOne S (cardIffValuationIdentity o) 0 := by
    rw [← ((point S P w E hP frame valuationIdentity_2).metric (cardIffValuationIdentity o) (cardIffValuationIdentity o)).2.1]
    exact congrArg RadialMetricAction.radius (contUnitEq S hP valuationIdentity_2 frame hq _)
  have facts := (order S o ho).2.2.2.2 top bot ackGt_2
  have law := (S.cont P hP).aevalEqAlgebraMap E _ (cardIffValuationIdentity o) top bot k N u t valuationIdentity_2 ptsImage ackGt_2.1 facts.1 hN hu
  beta_reduce at law
  rw [hs, facts.2] at law
  simpa only [elimNode, h0] using law


include point order hP valuationIdentity_2 ackGt_2 ho in
private theorem distLeTop (frame : MatrixCondition_2 P w) (k Q : ℕ) (N : Fin (k + 2) → ℤ)
    (c : Fin (k + 2) → ℝ≥0) (s : A.idealMvPowerSeries) (t : WittVectorSubfieldCarrier P.1) (hQ : IsUnit (Q : WittVectorSubfieldCarrier P.1))
    (htsImpl : Q * t = P.2 s) (hN : Function.Injective (fun v => (N v : ZMod P.1)))
    (hu : ∀ v, IsUnit (t - (N v : WittVectorSubfieldCarrier P.1))) (c0 : c 0 = 1) (c1 : c 1 = 1) (cardLeM : ∀ v, c v ≤ 1) :
    dist (evalIdentity_7 P.1 (fun v => onePointAlgebraicClosure (N v : ZMod P.1))
        (fun v => c v • S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => (N v : A.idealMvPowerSeries) * Q) w) (cardIffValuationIdentity o) P E)
        (onePointSubfield_2 t))
      ((∑ v, c v) • S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => s) w) (cardIffValuationIdentity o) P E) ≤
      √(2 * (univFilter_9 top o * S.κ)) := by
  have hr : ∀ x : A.idealMvPowerSeries, RadialMetricAction.radius (S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => x) w) (cardIffValuationIdentity o) P E) =
      valuationLtOne S (cardIffValuationIdentity o) 0 := fun x =>
    ((point S P _ E hP (topBot_4 point hP valuationIdentity_2 ackGt_2 frame x) valuationIdentity_2).metric (cardIffValuationIdentity o)
      (cardIffValuationIdentity o)).2.1
  have hc := distLeMatrix_13 point order hP valuationIdentity_2 ackGt_2 ho frame (k + 2) Q N
    (fun v => c v • S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => (N v : A.idealMvPowerSeries) * Q) w) (cardIffValuationIdentity o) P E) s t hQ htsImpl
    hN hu
  simp only [distEqMul_4 (cardLeM _), hr] at hc
  have hsum : ∑ v, c v = (∑ v : Fin k, c v.succ.succ) + 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, c0, c1]
    ring
  have hMinEqCard : ∑ v, (c v : ℝ) = ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2 := by
    rw [← NNReal.coe_sum, hsum]
    push_cast
    ring
  have hPolynomialMembership : (((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2) *
      RadialMetricAction.radius (S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => s) w) (cardIffValuationIdentity o) P E) ^ 2 -
      univFilter_9 top o * S.κ ≤
      conePairing (evalIdentity_7 P.1 (fun v => onePointAlgebraicClosure (N v : ZMod P.1))
        (fun v => c v • S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => (N v : A.idealMvPowerSeries) * Q) w) (cardIffValuationIdentity o) P E)
        (onePointSubfield_2 t)) (S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => s) w) (cardIffValuationIdentity o) P E) := by
    have e : ∑ v, valuationLtOne S (cardIffValuationIdentity o) 0 * (valuationLtOne S (cardIffValuationIdentity o) 0 - (1 - (c v : ℝ)) * valuationLtOne S (cardIffValuationIdentity o) 0) =
        (∑ v, (c v : ℝ)) * valuationLtOne S (cardIffValuationIdentity o) 0 ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e, hMinEqCard] at hc
    rw [hr]
    exact hc
  have hNeInProof : (N 1 : ZMod P.1) ≠ (N 0 : ZMod P.1) := fun e => by
    have := congrArg Fin.val (hN e)
    simp at this
  have hmapImpl : ∀ v, P.2 ((N v : A.idealMvPowerSeries) * Q) = (Q : WittVectorSubfieldCarrier P.1) * (N v : WittVectorSubfieldCarrier P.1) := fun v => by
    rw [map_mul, map_intCast, map_natCast, mul_comm]
  have hxy : IsUnit (P.2 ((N 1 : A.idealMvPowerSeries) * Q - (N 0 : A.idealMvPowerSeries) * Q)) := by
    rw [map_sub, hmapImpl, hmapImpl, ← mul_sub]
    exact hQ.mul (isUnitInProof_20 hNeInProof)
  have hyx : IsUnit (P.2 ((N 0 : A.idealMvPowerSeries) * Q - (N 1 : A.idealMvPowerSeries) * Q)) := by
    rw [← neg_sub, map_neg]
    exact hxy.neg
  have hxs : IsUnit (P.2 (s - (N 0 : A.idealMvPowerSeries) * Q)) := by
    rw [map_sub, hmapImpl, ← htsImpl, ← mul_sub]
    exact hQ.mul (hu 0)
  have hsx : IsUnit (P.2 ((N 0 : A.idealMvPowerSeries) * Q - s)) := by
    rw [← neg_sub, map_neg]
    exact hxs.neg
  have hspecHineq := distLeSucc (A.finrankBound P) k N
    (fun v => c v • S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => (N v : A.idealMvPowerSeries) * Q) w) (cardIffValuationIdentity o) P E) t hN
  simp only [c0, c1, one_smul, valuationIdentity_3, hr] at hspecHineq
  rw [← Finset.sum_mul] at hspecHineq
  obtain ⟨fxy, hSubNeSubNeZero_7⟩ := botTopIdentity_5 point order hP valuationIdentity_2 ackGt_2 ho frame _ _ hxy
  obtain ⟨-, hSubNeSubNeZero_8⟩ := botTopIdentity_5 point order hP valuationIdentity_2 ackGt_2 ho frame _ _ hyx
  obtain ⟨lieSubalgebra, -⟩ := botTopIdentity_5 point order hP valuationIdentity_2 ackGt_2 ho frame _ _ hxs
  obtain ⟨-, hPointOrder⟩ := botTopIdentity_5 point order hP valuationIdentity_2 ackGt_2 ho frame _ _ hsx
  have hV : S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => (N 0 : A.idealMvPowerSeries) * Q) w) (cardIffValuationIdentity o) P E ⊞₂
      S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => (N 1 : A.idealMvPowerSeries) * Q) w) (cardIffValuationIdentity o) P E =
      S.mvPolynomialEqAeval (botTop top bot ((N 0 : A.idealMvPowerSeries) * Q) s w)
        (cardIffValuationIdentity o + cardIffValuationIdentity (o ∘ extendTop top bot)) P E := by
    rw [← botTopIdentity_3 point hP valuationIdentity_2 ackGt_2 _ _ s hxy hxs fxy lieSubalgebra, hSubNeSubNeZero_7, hSubNeSubNeZero_8,
      botTopIdentity_4 point hP valuationIdentity_2 ackGt_2 _ _ fxy]
    exact ((S.cont P hP).matrixNeZero.add E _ _ _ valuationIdentity_2 fxy).symm
  have hzs : S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => s) w) (cardIffValuationIdentity o) P E =
      S.mvPolynomialEqAeval (botTop top bot ((N 0 : A.idealMvPowerSeries) * Q) s w) (cardIffValuationIdentity (o ∘ extendTop top bot)) P E := by
    rw [hPointOrder, botTopIdentity_4 point hP valuationIdentity_2 ackGt_2 _ _ lieSubalgebra]
  have chartAtIdentity := (point S P _ E hP lieSubalgebra valuationIdentity_2).metric
  have coe : (fun q => ((cardIffValuationIdentity o + cardIffValuationIdentity (o ∘ extendTop top bot) : σ × Fin n → ℝ≥0) q : ℝ)) =
      fun q => (cardIffValuationIdentity o q : ℝ) + (cardIffValuationIdentity (o ∘ extendTop top bot) q : ℝ) := by
    funext q
    simp
  have hzV : conePairing (S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => s) w) (cardIffValuationIdentity o) P E)
      (S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => (N 0 : A.idealMvPowerSeries) * Q) w) (cardIffValuationIdentity o) P E ⊞₂
        S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => (N 1 : A.idealMvPowerSeries) * Q) w) (cardIffValuationIdentity o) P E) =
      2 * RadialMetricAction.radius (S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => s) w) (cardIffValuationIdentity o) P E) ^ 2 -
        univFilter_9 top o * S.κ := by
    rw [hr, hV, hzs, (chartAtIdentity _ _).2.2.2, coe, addIdentity_547, extendTopEqTop_3 order S ackGt_2 ho,
      extendTopEqPow order S ackGt_2 ho]
    ring
  have hVV : conePairing (S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => (N 0 : A.idealMvPowerSeries) * Q) w) (cardIffValuationIdentity o) P E ⊞₂
        S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => (N 1 : A.idealMvPowerSeries) * Q) w) (cardIffValuationIdentity o) P E)
      (S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => (N 0 : A.idealMvPowerSeries) * Q) w) (cardIffValuationIdentity o) P E ⊞₂
        S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => (N 1 : A.idealMvPowerSeries) * Q) w) (cardIffValuationIdentity o) P E) +
      4 * RadialMetricAction.radius (S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => s) w) (cardIffValuationIdentity o) P E) ^ 2 -
      4 * conePairing (S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => s) w) (cardIffValuationIdentity o) P E)
        (S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => (N 0 : A.idealMvPowerSeries) * Q) w) (cardIffValuationIdentity o) P E ⊞₂
          S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => (N 1 : A.idealMvPowerSeries) * Q) w) (cardIffValuationIdentity o) P E) =
      2 * (univFilter_9 top o * S.κ) := by
    rw [hzV, hr, hV, (chartAtIdentity _ _).2.2.2, coe, addIdentity_547, addIdentity_589, addIdentity_589,
      extendTopEqTop_3 order S ackGt_2 ho, extendTopEqPow order S ackGt_2 ho, extendTopEqTop_2 order S ackGt_2 ho,
      powIdentity_398 order S ho]
    ring
  have hdist : dist (evalIdentity_7 P.1 (fun v => onePointAlgebraicClosure (N v : ZMod P.1))
        (fun v => c v • S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => (N v : A.idealMvPowerSeries) * Q) w) (cardIffValuationIdentity o) P E)
        (onePointSubfield_2 t))
      (S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => (N 0 : A.idealMvPowerSeries) * Q) w) (cardIffValuationIdentity o) P E ⊞₂
        S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => (N 1 : A.idealMvPowerSeries) * Q) w) (cardIffValuationIdentity o) P E) ≤
      ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) *
        RadialMetricAction.radius (S.mvPolynomialEqAeval (matrixInProof_31 top bot (fun _ => s) w) (cardIffValuationIdentity o) P E) := by
    rw [hr, NNReal.coe_sum]
    exact hspecHineq
  rw [hsum]
  exact distLeMul_47 hPolynomialMembership hdist hzV hVV

end Pair

theorem pointOrder : TypConditionCondition_8 := by
  intro point order A n S P 𝒜 σ B _ _ _ _ _ w E top bot o hP frame valuationIdentity_2 ackGt_2 ho
  refine ⟨fun s hs => ?_, fun k Q N u s t hQ htsImpl hN hu => ?_,
    fun k Q N c s t hQ htsImpl hN hu c0 c1 cardLeM => ?_⟩
  · exact matrixEqTop_5 point order hP valuationIdentity_2 ackGt_2 ho frame s 0
      (by rw [zero_sub, map_neg]; exact hs.neg)
  · exact distLeMatrix_13 point order hP valuationIdentity_2 ackGt_2 ho frame k Q N u s t hQ htsImpl hN hu
  · exact distLeTop point order hP valuationIdentity_2 ackGt_2 ho frame k Q N c s t hQ htsImpl hN hu c0 c1 cardLeM

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
