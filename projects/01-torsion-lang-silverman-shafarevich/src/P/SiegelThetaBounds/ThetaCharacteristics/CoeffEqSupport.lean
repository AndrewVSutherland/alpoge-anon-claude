import P.SiegelThetaBounds.ThetaCharacteristics.HomExtOfCompEq
import P.SiegelThetaBounds.ThetaCharacteristics.EvenQuotientGroup

set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas.PbImpl
open SiegelModularVarieties.IntegralClosureBounds MvPolynomial Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData inrIdentity submoduleInProof_13)

section AutomorphicForms
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

def subringInProof_2 (S : Set X) : Subring (S → ℂ) where
  carrier := {F | ∃ F' : X → ℂ, (∀ p ∈ S, AnalyticAt ℂ F' p) ∧ ∀ p : S, F p = F' p}
  mul_mem' := fun ⟨F, h, e⟩ ⟨G, h', e'⟩ =>
    ⟨F * G, fun p hp => (h p hp).mul (h' p hp), fun p => by simp [e, e']⟩
  one_mem' := ⟨fun _ => 1, fun _ _ => analyticAt_const, fun _ => rfl⟩
  add_mem' := fun ⟨F, h, e⟩ ⟨G, h', e'⟩ =>
    ⟨F + G, fun p hp => (h p hp).add (h' p hp), fun p => by simp [e, e']⟩
  zero_mem' := ⟨fun _ => 0, fun _ _ => analyticAt_const, fun _ => rfl⟩
  neg_mem' := fun ⟨F, h, e⟩ => ⟨-F, fun p hp => (h p hp).neg, fun p => by simp [e]⟩

def subringInProof_180 {S : Set X} (F : X → ℂ) (h : ∀ p ∈ S, AnalyticAt ℂ F p) : subringInProof_2 S := ⟨fun p => F p, F, h, fun _ => rfl⟩

def mvPowerSeriesCoeff {S : Set X} (p : S) : subringInProof_2 S →+* ℂ := (Pi.evalRingHom (fun _ : S => ℂ) p).comp (subringInProof_2 S).subtype

def coeffEqSupport (S : Set X) : ℂ →+* subringInProof_2 S :=
  (Pi.constRingHom S ℂ).codRestrict (subringInProof_2 S) fun z => ⟨fun _ => z, fun _ _ => analyticAt_const, fun _ => rfl⟩

theorem aEqB_27 {S : Set X} {a b : subringInProof_2 S} (h : ∀ p, mvPowerSeriesCoeff p a = mvPowerSeriesCoeff p b) : a = b := Subtype.ext (funext h)

end AutomorphicForms

theorem isDomainSubring_2 (hC : SequenceOfBlowupsCondition.AddSubgroupCardCondition) (hJImpl : SequenceOfBlowupsCondition.IdealCondition) {g : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (inrIdentitySubmodule g d e)} {Γ : Subgroup (submoduleAddSubmonoid g)} (hc : MvPolynomialSubgroupMemZeroLocusData h S Γ) (hs : ∀ p ∈ S, p.2.1 ∈ SequenceOfBlowupsCondition.submoduleInProof_11 g)
    (hS : IsConnected S) : IsDomain (subringInProof_2 S) := by
  obtain ⟨p₀, hp₀⟩ := hS.nonempty
  haveI : Nontrivial (subringInProof_2 S) := (mvPowerSeriesCoeff ⟨p₀, hp₀⟩).domain_nontrivial
  haveI : NoZeroDivisors (subringInProof_2 S) := ⟨fun {a b} hab => by
    obtain ⟨F, hF, iooCarrier⟩ := a.2
    obtain ⟨G, hG, hDLeG⟩ := b.2
    refine or_iff_not_imp_left.2 fun ha => aEqB_27 fun q => (hDLeG q).trans ?_
    obtain ⟨p, hp⟩ : ∃ p : S, F p ≠ 0 := by
      by_contra hn
      push Not at hn
      exact ha (aEqB_27 fun p => (iooCarrier p).trans (hn p))
    obtain ⟨r, hr, 𝓑, -, b1Impl, b2Impl⟩ := hc.loc p.1.1 (hc.mem _ p.2).1
    obtain ⟨γ, hγ, s, hs', e⟩ := b2Impl _ p.2 (mem_ball_self hr)
    have c0 : ContinuousAt s p.1.1 := ((b1Impl s hs').1 _ (mem_ball_self hr)).continuousAt
    have c1 : ContinuousAt (fun w => inrIdentity γ (s w)) p.1.1 :=
      (ContinuousAt.comp (g := submoduleInProof_13 γ) (f := fun w => (s w).1)
        (((hJImpl g).2.2 γ).1 _ (hs _ ((b1Impl s hs').2 _ (mem_ball_self hr)))).continuousAt c0.fst).prodMk c0.snd
    have c2 : Tendsto (fun w => (w, inrIdentity γ (s w))) (𝓝 p.1.1) (𝓝 p.1) := by
      have := continuousAt_id.prodMk c1
      rwa [ContinuousAt, ← e] at this
    refine hC g d _ h S Γ hc hS.isPreconnected G (fun p hp => (hG p hp).restrictScalars) ⟨_, _, c1, ?_⟩ q q.2
    filter_upwards [ball_mem_nhds _ hr, c2.eventually ((hF _ p.2).continuousAt.eventually_ne hp)] with w h1 h2
    have hm := hc.intermediateFieldAlgebraicNumbers γ hγ _ ((b1Impl s hs').2 w h1)
    have := congrArg (mvPowerSeriesCoeff ⟨_, hm⟩) hab
    rw [map_mul, map_zero] at this
    exact ⟨hm, (hDLeG ⟨_, hm⟩).symm.trans ((mul_eq_zero.1 this).resolve_left fun h0 => h2 ((iooCarrier ⟨_, hm⟩).symm.trans h0))⟩⟩
  exact NoZeroDivisors.to_isDomain _

theorem analyticAtSymSubmatrix {g : ℕ} (b : Bool) (v : submoduleInProof_9 (g + g)) : AnalyticAt ℂ (symSubmatrix b) v := by
  refine AnalyticAt.pi fun q => ?_
  simp only [symSubmatrix, SequenceOfBlowupsCondition.isTranscendenceBasisEqTrdeg, sym, Matrix.submatrix_apply, Matrix.of_apply]
  split_ifs
  all_goals exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : SequenceOfBlowupsCondition.matrixInProof_34 (g + g) => ℂ) _).analyticAt v

theorem analyticAtGtSym_4 (hA : AnalyticOnNhdSymCondition) {g M m : ℕ} (l : ℕ) (c₀ : toLexInProof g M) (b : Bool) (a : LtImpl g) (q : ZModTailDistSigData (g + g) (Fin m))
    (h : sym (symSubmatrix b q.1) ∈ pNeEval g) (h0 : spanBound M (sym (symSubmatrix b q.1)) c₀ ≠ 0) :
    AnalyticAt ℂ (fun q : ZModTailDistSigData (g + g) (Fin m) => detNeAlgebraMap l c₀ (sym (symSubmatrix b q.1)) a) q := by
  have h1 : ∀ y, AnalyticAt ℂ (fun q : ZModTailDistSigData (g + g) (Fin m) => polynomialMvPolynomial (sym (symSubmatrix b q.1)) y) q := fun y =>
    AnalyticAt.comp (g := fun v : submoduleInProof_9 g => polynomialMvPolynomial (sym v) y) (f := fun q : ZModTailDistSigData (g + g) (Fin m) => symSubmatrix b q.1) (hA g y _ h)
      (AnalyticAt.comp (g := symSubmatrix b) (analyticAtSymSubmatrix b _) analyticAt_fst)
  exact (h1 _).div (h1 _) h0

theorem finSuccEquivIff {n : ℕ} {w : Option (Fin n) → ℂ} {f : Fin (n + 1) → ℂ} :
    w = padicIntDistinct f ↔ ∀ i, f i = w (finSuccEquiv n i) :=
  ⟨fun h i => by simp [h, padicIntDistinct], fun h => funext fun o => by simp [padicIntDistinct, h]⟩

theorem isAlgebraicMatrix {h : ℕ} (hh : 0 < h) (k : ℤ) : IsAlgebraic ℚ (matrixInProof_49 h k) := by
  refine IsAlgebraic.of_pow (n := 8 * h ^ 2) (by positivity) ?_
  have hh' : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hh.ne'
  have : matrixInProof_49 h k ^ (8 * h ^ 2) = 1 := by
    rw [matrixInProof_49, ex, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨k, by push_cast; field_simp⟩
  rw [this]; exact isAlgebraic_one

theorem expSymEqLogBound {g : ℕ} {h : ℤ} {ζ : ℤ → ℂ} {u : LtImpl g → ℂ} (S : EvenAevalIdentityValuationData h ζ u) (κ : ℂ) (a : LtImpl g) :
    ∃ s : (idealMvPowerSeries_2 g → Fin 2) → Fin 2, (u a / κ) ^ 4 = ∑ m, ζ (4 * h ^ 2 * (s m : ℕ) + 2 * h * aevalIdentity_2 (-a) (relIndexIdentity m)) / 2 ^ g *
      (u (h • relIndexIdentity m) / κ) ^ 3 * (u (-a + -a + h • relIndexIdentity m) / κ) := by
  obtain ⟨s, hs⟩ := S.cardEqSum
  refine ⟨fun m => ⟨(s m % 2).toNat, by omega⟩, ?_⟩
  have e := hs a a a (-a) (-a) (by module)
  simp only [add_neg_cancel, zero_add, S.even] at e
  have e1 : (u a / κ) ^ 4 = 2 ^ g * (u a * u a * u a * u a) / (2 ^ g * κ ^ 4) := by
    rw [mul_div_mul_left _ _ (pow_ne_zero _ two_ne_zero)]; ring
  rw [e1, e, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e2 : (((s m % 2).toNat : ℕ) : ℤ) = s m - 2 * (s m / 2) := by omega
  rw [hPowIdentity_8.mulOneMatrixIdentityEq S (b := 4 * h ^ 2 * ((s m % 2).toNat : ℕ) + 2 * h * aevalIdentity_2 (-a) (relIndexIdentity m)) (s m / 2) (by rw [e2]; ring)]
  ring

theorem haveIConn (hC : SequenceOfBlowupsCondition.AddSubgroupCardCondition) (hJImpl : SequenceOfBlowupsCondition.IdealCondition) (hA : AnalyticOnNhdSymCondition) (hS : MatrixSubmoduleCondition_2) (hE : PtsMatrixCondition) : SubringCharZeroCondition_3 := by
  intro g M m n basisInProof_18 L _ _ _ I c₀ T ξ Y J 𝒮 Γ ρ l hT hξ evalEqFderiv hl p₀ hp₀ hind
  classical
  haveI := isDomainSubring_2 hC hJImpl evalEqFderiv.evalEqFderiv evalEqFderiv.hs evalEqFderiv.conn
  have hAlgebraMapNeZero : 0 < 2 * l := by have := hl.pos; omega
  obtain ⟨⟨M', hM'⟩, ⟨_, ⟨hM, -⟩, -⟩, -⟩ := basisInProof_18
  let W : Fin (n + 1) → subringInProof_2 𝒮 := fun i => subringInProof_180 (fun p => p.1 (finSuccEquiv n i)) fun p _ =>
    ((ContinuousLinearMap.proj (finSuccEquiv n i)).comp (ContinuousLinearMap.fst ℂ _ _)).analyticAt p
  let mvPowerSeriesDegree : MvPolynomial (Fin (n + 1)) ℚ →+* subringInProof_2 𝒮 := eval₂Hom ((coeffEqSupport 𝒮).comp (algebraMap ℚ ℂ)) W
  have hValuationLeOne_2 : ∀ p : 𝒮, (mvPowerSeriesCoeff p).comp mvPowerSeriesDegree = mvPolynomialInProof_87 fun i => p.1.1 (finSuccEquiv n i) := fun p => hom_ext_of_comp_eq fun i => by
    rw [mvPolynomialIdentity_55, RingHom.comp_apply, eval₂Hom_X']; rfl
  have subtypeRange : ∀ i, mvPowerSeriesDegree.IsIntegralElem (W i) := fun i => by
    rw [← eval₂Hom_X' ((coeffEqSupport 𝒮).comp (algebraMap ℚ ℂ)) W i]; exact mvPowerSeriesDegree.isIntegralElem_map
  have iC : ∀ z, IsAlgebraic ℚ z → mvPowerSeriesDegree.IsIntegralElem (coeffEqSupport 𝒮 z) := fun z hz => by
    obtain ⟨q, hq, e⟩ := hz.isIntegral
    exact ⟨q.map C, hq.map _, by
      rw [Polynomial.eval₂_map, RingHom.ext_rat (mvPowerSeriesDegree.comp C) ((coeffEqSupport 𝒮).comp (algebraMap ℚ ℂ)), ← Polynomial.hom_eval₂, e,
        map_zero]⟩
  let matrixInProof_32 : Fin m → subringInProof_2 𝒮 := fun i => subringInProof_180 (fun p => p.2.2 i) fun p _ =>
    ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℂ _ _).comp
      (ContinuousLinearMap.snd ℂ _ _))).analyticAt p
  have iX : ∀ i, mvPowerSeriesDegree.IsIntegralElem (matrixInProof_32 i) := fun i => by
    obtain ⟨q, hq, e⟩ := mvPolynomialIff_7.1 (hξ i)
    refine ⟨q, hq, aEqB_27 fun p => ?_⟩
    obtain ⟨-, φ, e1, e2⟩ := evalEqFderiv.pts p p.2
    rw [Polynomial.hom_eval₂, hValuationLeOne_2, map_zero, ← funext (finSuccEquivIff.1 e1), show mvPowerSeriesCoeff p (matrixInProof_32 i) = val φ (ξ i) from e2 i]
    exact evalEqZero_18 φ (hξ i) e
  have hτ : ∀ (b : Bool), ∀ p ∈ 𝒮, sym (symSubmatrix b p.2.1) ∈ pNeEval g ∧ spanBound M (sym (symSubmatrix b p.2.1)) c₀ ≠ 0 ∧
      ∀ c, p.2.2 (cond b (I.u' c) (I.u c)) = matrixIdentity_3 M c₀ (sym (symSubmatrix b p.2.1)) c := by
    intro b p hp
    obtain ⟨a1, a2, a3, a4Impl, -, ackBound_3⟩ := (evalEqFderiv.pts p hp).1
    cases b
    exacts [⟨a1, a3, fun c => (ackBound_3 c).1⟩, ⟨a2, a4Impl, fun c => (ackBound_3 c).2⟩]
  let U : Bool → LtImpl g → subringInProof_2 𝒮 := fun b a => subringInProof_180 (fun p => detNeAlgebraMap l c₀ (sym (symSubmatrix b p.2.1)) a) fun p hp =>
    AnalyticAt.comp (g := fun q : ZModTailDistSigData (g + g) (Fin m) => detNeAlgebraMap l c₀ (sym (symSubmatrix b q.1)) a)
      (analyticAtGtSym_4 hA l c₀ b a _ (hτ b p hp).1 (hτ b p hp).2.1) analyticAt_snd
  have toFunFinsupp : ∀ b a (p : 𝒮), mvPowerSeriesCoeff p (U b a) = submoduleInProof_74 (2 * l) (sym (symSubmatrix b p.1.2.1)) a / spanBound M (sym (symSubmatrix b p.1.2.1)) c₀ :=
    fun _ _ _ => rfl
  have iU : ∀ b a, mvPowerSeriesDegree.IsIntegralElem (U b a) := by
    intro b
    have sys := fun p : 𝒮 => (hS g (2 * l) hAlgebraMapNeZero _ (hτ b p p.2).1).1
    have i2Impl : ∀ μ : idealMvPowerSeries_2 g → Fin 2, mvPowerSeriesDegree.IsIntegralElem (U b (((2 * l : ℕ) : ℤ) • relIndexIdentity μ)) := fun μ => by
      let c : toLexInProof g M := fun i => ⟨8 * M' * μ i, by
        have := Nat.mul_le_mul_left (8 * M') (Nat.lt_succ_iff.1 (μ i).2); omega⟩
      have : U b (((2 * l : ℕ) : ℤ) • relIndexIdentity μ) = matrixInProof_32 (cond b (I.u' c) (I.u c)) := aEqB_27 fun p => by
        refine Eq.trans ?_ ((hτ b p p.2).2.2 c).symm
        rw [toFunFinsupp, matrixIdentity_3, submoduleInProof_74]
        have h1 : (M' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        have h2 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        have h3 : (M : ℚ) = 16 * M' := by exact_mod_cast hM'
        refine congrArg (fun y => polynomialMvPolynomial _ y / _) (funext fun i => ?_)
        show _ = ((8 * M' * μ i : ℕ) : ℚ) / M
        simp only [Pi.smul_apply, smul_eq_mul, relIndexIdentity, h3]
        push_cast; field_simp; ring
      rw [this]; exact iX _
    refine isIntegralElemInProof_6 (κ := idealMvPowerSeries_2 g → Fin 2) mvPowerSeriesDegree (U b)
      (hPowIdentity_8.rangeInProof_31 _ (N := 8 * ((2 * l : ℕ) : ℤ) ^ 2) (by positivity) fun a ν => aEqB_27 fun p => ?_) fun a => ?_
    · have e : (8 * ((2 * l : ℕ) : ℤ) ^ 2) • ν = (4 * ((2 * l : ℕ) : ℤ)) • (2 * ((2 * l : ℕ) : ℤ)) • ν := by module
      rw [toFunFinsupp, toFunFinsupp, e, hPowIdentity_8.matrixIdentity_160 (sys p), hPowIdentity_8.aevalIdentityIdentity_9, hPowIdentity_8.mulOneMatrixIdentityEq (sys p) (b := 0) (aevalIdentity_2 ν a) (by ring), (sys p).z0, one_mul]
    · let c : ((idealMvPowerSeries_2 g → Fin 2) → Fin 2) → (idealMvPowerSeries_2 g → Fin 2) → subringInProof_2 𝒮 := fun s μ =>
        coeffEqSupport 𝒮 (matrixInProof_49 (2 * l) (4 * ((2 * l : ℕ) : ℤ) ^ 2 * (s μ : ℕ) + 2 * ((2 * l : ℕ) : ℤ) * aevalIdentity_2 (-a) (relIndexIdentity μ)) / 2 ^ g) *
          U b (((2 * l : ℕ) : ℤ) • relIndexIdentity μ) ^ 3
      have h0 : ∏ s, (U b a ^ 4 - ∑ μ, c s μ * U b (-a + -a + ((2 * l : ℕ) : ℤ) • relIndexIdentity μ)) = 0 := aEqB_27 fun p => by
        obtain ⟨s, hs⟩ := expSymEqLogBound (sys p) (spanBound M (sym (symSubmatrix b p.1.2.1)) c₀) a
        rw [map_prod, map_zero]
        refine Finset.prod_eq_zero (Finset.mem_univ s) ?_
        simp only [map_sub, map_pow, map_sum, map_mul, c, toFunFinsupp]
        exact sub_eq_zero.2 hs
      obtain ⟨s, -, hs⟩ := Finset.prod_eq_zero_iff.1 h0
      refine ⟨c s, _, fun μ => (iC _ ?_).mul _ ?_, sub_eq_zero.1 hs⟩
      · rw [div_eq_mul_inv]
        exact (isAlgebraicMatrix hAlgebraMapNeZero _).mul ((isAlgebraic_nat 2).pow g).inv
      · rw [pow_three]; exact (i2Impl μ).mul _ ((i2Impl μ).mul _ (i2Impl μ))
  obtain ⟨isIntegralInProof_181, φ₀, e1, e2⟩ := evalEqFderiv.pts p₀ hp₀
  have linearIndependentInProof_55 : AlgebraicIndependent ℚ fun i => p₀.1 (finSuccEquiv n i) := hind.comp _ (finSuccEquiv n).injective
  obtain ⟨j, hj⟩ := intermediateFieldEqAlgebraMap hT φ₀ (by rw [funext (finSuccEquivIff.1 e1)]; exact linearIndependentInProof_55)
  have hjT : ∀ i, j (T i) = p₀.1 (finSuccEquiv n i) := fun i => (hj _ (aMembershipSubringMembershipMem T i)).trans (finSuccEquivIff.1 e1 i)
  have hSpecMapIdentity : ∀ i, j (ξ i) = p₀.2.2 i := fun i => (hj _ (hξ i)).trans (e2 i).symm
  obtain ⟨h1, h2⟩ := isIntegralElemInProof_2 hE hT.1 mvPowerSeriesDegree (mvPowerSeriesCoeff ⟨p₀, hp₀⟩) j (by
    rw [hValuationLeOne_2]; exact hom_ext_of_comp_eq fun i => by rw [mvPolynomialIdentity_55, RingHom.comp_apply, mvPolynomialIdentity_55, hjT])
  choose Z z1Impl z2Impl using fun k => h1 _ (iC _ (isAlgebraicMatrix hAlgebraMapNeZero k))
  choose V v1 v2 using fun b a => h1 _ (iU b a)
  let G : GeneralPositionImpl g L := ⟨Z, V false, V true, j, linearIndependentIff p₀.2, spanIff p₀.2⟩
  have h3 : ∀ p ∈ 𝒮, ∃ φ : subringInProof_12 T →+* ℂ, SpanIffSubringCondition G c₀ l T ξ (val φ) p ∧ ∀ a, IsAlgebraic ℚ a → val φ a = G.j a := by
    intro p hp
    obtain ⟨ψ, hψ⟩ := h2 (mvPowerSeriesCoeff ⟨p, hp⟩)
    exact ⟨ψ, ⟨finSuccEquivIff.2 fun i => hψ _ (subtypeRange i) _ (hjT i), fun i => (hψ _ (iX i) _ (hSpecMapIdentity i)).symm,
      fun k => hψ _ (iC _ (isAlgebraicMatrix hAlgebraMapNeZero k)) _ (z2Impl k),
      fun a => ⟨hψ _ (iU false a) _ (v2 false a), hψ _ (iU true a) _ (v2 true a)⟩⟩,
      fun a ha => hψ _ (iC (j a) (ha.algHom j.toRatAlgHom)) a rfl⟩
  refine ⟨G, ⟨?_, z2Impl, fun a => ⟨v2 false a, v2 true a⟩⟩,
    ⟨finSuccEquivIff.2 hjT, fun i => (hSpecMapIdentity i).symm, z2Impl, fun a => ⟨v2 false a, v2 true a⟩⟩, h3, fun p hp e => ?_⟩
  · rw [show (fun i => G.j (ξ i)) = p₀.2.2 from funext hSpecMapIdentity]; exact isIntegralInProof_181
  · obtain ⟨ψ, ⟨u1, primrecGtUnpair, wittVector, u4⟩, ha⟩ := h3 p hp
    obtain ⟨j', hj'⟩ := intermediateFieldEqAlgebraMap hT ψ (by rw [funext (finSuccEquivIff.1 u1), e]; exact linearIndependentInProof_55)
    obtain ⟨s, hs⟩ := algebraicNumbersIdentity_3 hT j j' fun i => by rw [hj' _ (aMembershipSubringMembershipMem T i), finSuccEquivIff.1 u1 i, e, hjT]
    have k : ∀ a ∈ subringInProof_12 T, j (s a) = val ψ a := fun a h => (hs a).trans (hj' a h)
    exact ⟨s, fun a h => j.injective ((k a (aMembership_14 h)).trans (ha a h)),
      finSuccEquivIff.2 fun i => (k _ (aMembershipSubringMembershipMem T i)).trans (finSuccEquivIff.1 u1 i), fun i => (primrecGtUnpair i).trans (k _ (hξ i)).symm,
      fun i => (k _ (z1Impl i)).trans (wittVector i),
      fun a => ⟨(k _ (v1 false a)).trans (u4 a).1, (k _ (v1 true a)).trans (u4 a).2⟩⟩

end SiegelModularVarieties.GaloisOrbitLemmas.PbImpl
