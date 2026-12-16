import P.IntegralShimuraModels.IntegralAffineCharts.BallContinuousAt
import P.PureShimuraBounds.SpreadingOutSubrings.LiePlaceMaxCondition
set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts.NumberFieldValuationCondition_3
open Matrix MvPolynomial NumberField PureShimura.matrixInProof_3 Subring DetIdentityAlgAlgebraicNumbersToData Filter Topology IsLocalRing
open IntegralLieConnections (subsemiringDep RangeIsAlgClosedCondition addSubgroupLam subfieldInProof_2)
open PureShimuraBounds.C (subgroupInProof_3 MatrixRootCondition AnalyticOnNhdBallMapsToKroneckerData MatrixAttributeFromColsData LiePlaceMaxCondition)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} {W : DetIdentityAlgAlgebraicNumbersToData D C s K} {j : Fin W.n} {l N : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l} (A : W.FinFiniteDimensionalAlgebraicData H N)
include A
theorem idealEqComap (aevalEqPolynomial : SubmoduleAnalyticOnNhdCondition) (mvPolynomialEval_4 : IsNoetherianRingFiniteTypeCondition) (imp : EtaleNhdsCondition) (pt : SubmoduleCondition_6) (conn : IntegralLieConnections.ClosureIsPreconnectedCondition) {R : Type} [CommRing R] [IsDomain R] {φ : W.S j →+* R} {g}
    (e : φ.Etale) (i : subsemiringDep (W.P j) W.𝒬 φ g) (q : Ideal R) (k : q.IsPrime) {R₀ n : ℕ} {υ : Fin n → R} {ζ : 𝓞 K} (z1Impl : subgroupInProof_3 R₀ ζ)
    (z2Impl : ∀ b, ((W.P j).t b).1 ∈ Set.range (W.f (W.i j))) {ρ : Option (Fin (C.r 3)) → W.S j}
    (powMemAddSubmonoid : ∀ i, (ρ i).1 = i.elim (W.κ ζ) (W.f (W.i j))) (finCasesExacts : MatrixRootCondition R₀ υ) (connInProof : ∀ i, AnalyticOnNhdBallMapsToKroneckerData R₀ υ (φ (ρ i)))
    (connInProof_2 : ∀ b d a, (∀ k, d (φ ((W.P j).t k)) = if b = k then 1 else 0) → addSubgroupLam (W.P j) φ g d a →
      (∀ i, AnalyticOnNhdBallMapsToKroneckerData R₀ υ (d (υ i))) ∧ ∀ i, AnalyticOnNhdBallMapsToKroneckerData R₀ υ (a i)) :
    ∃ (a : DomIsDomainIsUnitSubringData C s K N) (φ' : _) (g' : _), (W.EtaleLamEtaleSubsemiringDepToData a j φ' g' ∧ MatrixAttributeFromColsData R₀ a) ∧ ∃ q' : Ideal a.R, q'.IsPrime ∧ q'.comap φ' = q.comap φ := by
  obtain ⟨e0, ok, un, -, e1⟩ := A.etaleLam j
  have ez := ((mvPolynomialEval_4 _ _ _ e0).2.2.2.1 R φ).1.2 e
  obtain ⟨⟨d, du⟩, d1⟩ := aevalEqPolynomial _ _ _ ez
  obtain ⟨c1, c2, c3Impl⟩ := conn s _ R _ φ ok (subfieldInProof_18 un φ) g i.1
  choose a ha using fun b => (c1 (d b) (((aevalEqPolynomial _ _ _ e0).2 _ fun i j => (ok.dt i j).1).2 R φ
    ((d b).toLinearMap.toAddMonoidHom.comp φ.toAddMonoidHom) fun x y => (congrArg (d b) (map_mul φ x y)).trans
      (((d b).leibniz _ _).trans (congrArg _ (mul_comm _ _))))).exists
  have p1 := (pt D C s K W l H N A j).2.1
  have e2 := RingHom.Etale.stableUnderComposition _ _ (e1 (W.κ.codRestrict _ A.setoidBoundLeRflMem) fun _ => rfl) e
  rw [comp_eval₂Hom] at e2
  refine ⟨{
    R := R, dom := inferInstance, o := φ.comp (W.κ.codRestrict _ A.setoidBoundLeRflMem), t := φ ∘ (W.P j).t, d := d, dt := du, A := a
    un := map_natCast φ N ▸ (IsUnit.of_mul_eq_one (a := (N : W.S j)) ⟨_, (A.setoidBound.1 le_rfl).2.1⟩
      (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')))).map φ
    etaleLam := e2
    evalEqZero_7 := fun b b' => congrFun (c2 _ _ _ _ (ha b) (ha b') ((d1 d du).1 b b'))
    flipCondition := c3Impl d a ha (by rw [show (of fun i k => d i (φ ((W.P j).t k))) = 1 from Matrix.ext du, det_one]; exact isUnit_one)
    i := W.i j, f := fun l => φ ⟨_, A.setoidBoundLeRflMem_2 l⟩, eta := subringMembership A mvPolynomialEval_4 e rfl
    subringInProof_3 := fun x y E => W.Pt y (x.comp φ) ∧ E = g.map x * W.E j y
    aevalIdentity_3 := (A.mulIdentity_257 j).imp fun T u => ⟨u.1, fun l m => (u.2 l (.inr m)).elim fun P q => (IsUnit.of_mul_eq_one
      (⟨_, evalBoundInProof_2 A.setoidBoundLeRflMem A.setoidBoundLeRflMem_2 P⟩ * ⟨_, (A.setoidBound.1 le_rfl).2.2⟩) (Subtype.ext ((mul_assoc _ _ _).symm.trans ((congrArg (· * (W.h (W.i j) j 1)⁻¹)
        (show W.f (W.i j) l * eval₂ W.κ (W.f (W.i j)) P = W.h (W.i j) j 1 by rw [DetIdentityAlgAlgebraicNumbersToData.h, q, eval₂_mul, eval₂_X] <;> rfl)).trans
        (mul_inv_cancel₀ (A.gen j).2.1))))).map φ⟩
    all := fun x => ⟨fun ⟨y, _, u, _⟩ c => (p1 _).1.1 ⟨y, u⟩ ⟨_, A.setoidBoundLeRflMem c⟩ c rfl, fun u =>
      ((p1 (x.comp φ)).1.2 fun b c k => (Subtype.ext k : b = ⟨_, A.setoidBoundLeRflMem c⟩) ▸ u c).imp fun _ k => ⟨_, k, rfl⟩⟩
    fr := ?_
    prodLeNorm := ?_ }, φ, g, ⟨⟨⟨e, i⟩, fun b => ⟨rfl, ha b⟩, fun _ _ _ => Iff.rfl⟩, n, υ, ζ, finCasesExacts, z1Impl,
      (congrArg (fun r => AnalyticOnNhdBallMapsToKroneckerData R₀ υ (φ r)) (Subtype.ext (powMemAddSubmonoid none))).mp (connInProof none),
      fun l => (congrArg (fun r => AnalyticOnNhdBallMapsToKroneckerData R₀ υ (φ r)) (Subtype.ext (powMemAddSubmonoid (some l)))).mp (connInProof (some l)),
      fun b => ⟨(z2Impl b).imp fun _ h => congrArg φ (Subtype.ext h), connInProof_2 b _ _ (du b) (ha b)⟩⟩, q, k, rfl⟩
  · rintro x y _ ⟨u, rfl⟩
    obtain ⟨-, f1, f2⟩ := A.fr j y _ u
    have t := A.intermediateFieldNeZero_5 u.zModIff u.le
    refine ⟨u.zModIff, (f1 _ (existsSubsemiringDepUnits i x)).1, fun l => (eq_div_iff t).1 ((u ⟨_, A.setoidBoundLeRflMem_2 l⟩).toPIdentity (A.subringInProof_66 u.zModIff t l)), fun y' E' => ⟨?_, ?_⟩⟩
    · rintro ⟨u', rfl⟩
      obtain ⟨γ, m, rfl⟩ := ((p1 _).2 y y' u).1 u'
      exact ⟨γ, m, rfl, by rw [Matrix.mul_assoc, f2 γ m]⟩
    rintro ⟨γ, m, rfl, k⟩
    refine ⟨((p1 _).2 y _ u).2 ⟨γ, m, rfl⟩, ?_⟩
    have := congrArg (· * γ⁻¹.1.map (Int.cast : ℤ → ℂ)) k
    simpa only [← f2 γ m, Matrix.mul_assoc, show γ.1.map (Int.cast : ℤ → ℂ) * γ⁻¹.1.map Int.cast = 1 from (L.idealIdentityIdentity γ).1,
      Matrix.mul_one] using this
  rintro x _ _ w ⟨u, rfl⟩ r rfl
  obtain ⟨ξ, rfl, h⟩ := prodLeNorm A aevalEqPolynomial imp e ez du ha u r
  exact ⟨ξ, fun z => g.map (ξ z) * W.E j (w z), rfl, rfl, h.mono fun z h => ⟨⟨h.1, rfl⟩, h.2⟩⟩
omit A

theorem maximalSpectrumIdeal (evalEqFderiv : SubringCharZeroCondition) (aevalEqPolynomial : SubmoduleAnalyticOnNhdCondition) (mvPolynomialEval_4 : IsNoetherianRingFiniteTypeCondition) (imp : EtaleNhdsCondition) (residueEqZero_2 : EtaleValuationSubringCondition) (pt : SubmoduleCondition_6) (reg : IsOfFinAddOrderLinearIndependent) (commuteIff : SubmoduleMatrixSubringCondition)
    (conn : IntegralLieConnections.ClosureIsPreconnectedCondition) : LiePlaceMaxCondition := fun D C s K W l H N A R₀ ⟨_, ζ, z1Impl, z⟩ G => by
  have k : ∀ j (𝔪 : MaximalSpectrum (W.S j)), ∃ (a : DomIsDomainIsUnitSubringData C s K N) (φ : _) (g : _), (W.EtaleLamEtaleSubsemiringDepToData a j φ g ∧ MatrixAttributeFromColsData R₀ a) ∧
      ∃ q : Ideal a.R, q.IsPrime ∧ q.comap φ = 𝔪.asIdeal := fun j 𝔪 => by
    obtain ⟨z2Impl, ρ, powMemAddSubmonoid, sl⟩ := z j
    obtain ⟨U, _, _, ι, g, n, υ, q, -, a, b, c, e, finCasesExacts, connInProof, connInProof_2⟩ := sl 𝔪.asIdeal 𝔪.isMaximal
      (by rw [Nat.cast_one]; exact (Ideal.ne_top_iff_one _).1 𝔪.isMaximal.ne_top)
    exact e ▸ idealEqComap A aevalEqPolynomial mvPolynomialEval_4 imp pt conn a b q c z1Impl z2Impl powMemAddSubmonoid finCasesExacts connInProof connInProof_2
  choose a φ g h1 h2 using k
  choose E hE using fun j => (evalEqFderiv _ _ (fun 𝔪 => (a j 𝔪).R) (φ j) fun 𝔪 => (h1 j 𝔪).1.etaleLam.1).2 ⊥ fun 𝔪 m _ => ⟨⟨𝔪, m⟩, h2 j _⟩
  obtain ⟨𝒢, pr, ok⟩ : ∃ 𝒢, (∀ g ∈ 𝒢, MatrixAttributeFromColsData R₀ g) ∧ W.IsAlgClosedSubringCondition_2 N 𝒢 := ⟨⋃ j, a j '' E j, fun _ m =>
    (Set.mem_iUnion.1 m).elim fun j ⟨𝔪, _, e⟩ => e ▸ (h1 j 𝔪).2, Set.finite_iUnion fun j => (E j).finite_toSet.image _, fun _ m =>
    (Set.mem_iUnion.1 m).imp fun j ⟨𝔪, _, e⟩ => e ▸ ⟨_, _, (h1 j 𝔪).1⟩, fun j k _ _ x => by
      obtain ⟨𝔪, m, y, e⟩ := hE j k x fun _ z => (congrArg x z).trans x.map_zero
      exact ⟨_, Set.mem_iUnion.2 ⟨j, 𝔪, m, rfl⟩, _, _, y, (h1 j 𝔪).1, e⟩⟩
  clear hE E h1 h2 g φ a
  refine ⟨𝒢, ok, ⟨⟨ok.1, A.fin.1, A.fin.2.1⟩, fun y m => ?_, fun p p1 n v y ⟨i, m, t, r, T, hT, u⟩ => ?_,
    fun a ha a' ha' σ d α β x x' y y' E E' F F' u u' c f h m m' prodEqZero oneMemPow powBoundInProof oneBound mulBoundInProof_4 e => ?_,
    fun p p1 n v d al a ha a' ha' α x x' y E E' c h oneMemPow powBoundInProof r r' e => ?_⟩, pr⟩
  · obtain ⟨i, t⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y m)
    obtain ⟨T, hT, u⟩ := (C.base 3 three_pos dvd_rfl).1.model.aevalIdentity_3 y m
    obtain ⟨j, k⟩ := valuationIdentity_6 ⊤ A (valuationSubringEqOne_3 (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')) m t (fun _ => trivial) hT fun l h =>
      valuationSubringEqOne_3 (div_ne_zero (Finset.prod_ne_zero_iff.1 u l h) t)
    have := polynomialEqEval m (show W.S j ≤ W.L y from fun _ u => ((subringIff_4 m).1 (k u)).elim fun _ h => h.2.zModIff)
    obtain ⟨a, ha, φ, g, x, b, e⟩ := ok.2.2 j ℂ _
    exact ⟨a, ha, x, _, (b.on _ _ _).2 ⟨e ▸ this, rfl⟩⟩
  · obtain ⟨j, k⟩ := valuationIdentity_6 v.V A (valuationEqOne_34 _ p1 n v.lt) m t r hT u
    obtain ⟨ε, q⟩ := existsOneMemInclusion v fun _ u => (subringIff_4 m).1 (k u)
    have := isAlgClosedResidueField_3 v.V
    obtain ⟨a, ha, φ, g, x, b, e⟩ := ok.2.2 j _ ((residue v.V).comp ε)
    obtain ⟨x, ⟨rfl, -⟩, -⟩ := (residueEqZero_2 _ _ φ b.etaleLam.1).1 v.V ε x e
    exact ⟨a, ha, comapIffValuation_3 v x, _, (b.on _ _ _).2 ⟨q, rfl⟩, fun r => (x r).2⟩
  all_goals
    obtain ⟨j, φ, g, b⟩ := ok.2.1 a ha
    obtain ⟨j', φ', g', b'⟩ := ok.2.1 a' ha'
    obtain ⟨w1Impl, rfl⟩ := (b.on _ _ _).1 oneMemPow
    obtain ⟨w2Impl, rfl⟩ := (b'.on _ _ _).1 powBoundInProof
  · rw [((b.on _ _ _).1 oneBound).2, ((b'.on _ _ _).1 mulBoundInProof_4).2]
    exact (commuteIff D C s K W l H N A j j' σ d α β y y' u u' f h m m' prodEqZero).2.2.2 _ _ c w1Impl.le w2Impl.le e
  obtain ⟨c₀, q, q'⟩ := (A.hk j j' d α h).2 y w1Impl.zModIff w1Impl.le w2Impl.le
  rw [Matrix.mul_assoc, q', ← Matrix.mul_assoc, ← Matrix.mul_assoc] at e
  obtain ⟨g₁, g1⟩ := b.etaleLam.2.1.1.exists_right_inv
  rw [← mul_one c, ← map_one x.mapMatrix, ← g1, map_mul, ← mul_assoc, RingHom.mapMatrix_apply, ← gIdentity_17 A w1Impl.zModIff w1Impl.le e]
  simp only [Matrix.mul_apply]
  have le : W.S j ⊔ W.pS α (W.S j') ⊔ coeffEqSupport W.F v.V.toSubring ≤ W.subringInProof_34 y v.V.toSubring :=
    sup_le (sup_le (fun z u => (subringIff_4 w1Impl.zModIff).2 ⟨_, r _, w1Impl ⟨z, u⟩⟩) (by
      rintro _ ⟨z, u, rfl⟩
      exact (subringIff_4 w1Impl.zModIff).2 ⟨_, r' _, (A.pull d α h y w1Impl.zModIff _ _).2 (w2Impl ⟨z, u⟩)⟩))
      (powLeAdd_2 fun c h => (subringIff_4 w1Impl.zModIff).2 ⟨_, h, A.algebraMapMemSubring w1Impl.zModIff c⟩)
  exact fun i k => sum_mem fun a _ => mul_mem (sum_mem fun b _ => mul_mem (r' _) ((q b a).int (fun _ u => (subringIff_4 w1Impl.zModIff).1 (le u))
    ((((reg D C s K W l H N A j j').2.2 d α h).2 _ (G p p1 n v d al)).1 b a).2.2)) (r _)
end PureShimura.IntegralAffineCharts.NumberFieldValuationCondition_3
