import P.SiegelThetaBounds.ThetaNullValues.Shift
import P.SiegelThetaBounds.ThetaNullValues.BinaryPolynomialIsAlgClosedCondition
import P.SiegelThetaBounds.ThetaNullValues.ContainsSpecialLinearNumberField
import P.SiegelThetaBounds.ThetaNullValues.ContainsSpecialLinearCharZero
import P.SiegelThetaBounds.ThetaNullValues.OddCondition
import P.SiegelThetaBounds.ThetaNullValues.DotProduct
set_option autoImplicit false
noncomputable section

section
namespace OptimalSubvarieties.ThetaGaloisOrbits.subgroupInProof_6
open Matrix Complex SiegelModularVarieties Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData HsInProof inrIdentity submoduleInProof_13)
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof SubmoduleLiftCondition IsSaturatedImpl HsImpl submoduleInProof_10)
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl aevalIdentity_2 matrixInProof_49 CardSubalgebraCondition Dv Bd CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialInProof_26 padicIntDistinct CardInrIdentityCondition AnalyticOnNhdSubfieldCondition mvPolynomialEqLam ArithmeticSubmoduleMatrixCondition finrankBound AnalyticOnNhdPolynomialCondition TendstoComapCondition ValuationLamCondition finSuccEquivIdentity aMembership_5)
variable {g r M m n : ℕ}
set_option maxHeartbeats 800000 in
theorem addSubgroupRed (withReducibleInProof_5 : SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition) (matrixIdentity_5 : LieCondition) (hMap_19 : SequenceOfBlowupsCondition.MatrixIntermediateFieldCondition_3) : ContainsSpecialLinearCardCondition_30 → CharZeroIsAlgClosedCondition_28 → CharZeroIsAlgClosedCondition_37 → CharZeroIsAlgClosedCondition_43 → CharZeroIsAlgClosedCondition_48 → CharZeroIsAlgClosedCondition_46 → SubgroupCoreConditionCondition_2 → SiegelModularVarieties.GaloisOrbitLemmas.CharZeroIsAlgClosedCondition_8 → SiegelModularVarieties.GaloisOrbitLemmas.AlgebraicIndependentValuation → SiegelModularVarieties.GaloisOrbitLemmas.AlgebraicIndependentValuation_2 →
  SiegelModularVarieties.GaloisOrbitLemmas.LamSubgroupCondition → SiegelModularVarieties.GaloisOrbitLemmas.DisjointNcardCondition → ContainsSpecialLinearCharZero_12 := by
  intro intCard_5 conjIntCard modInProof_11 modInProof_3 conjInProof_10 modInProof_8 hA modInProof_7 modInProof_10 modInProof_6 hCoeffInProof_8 downInProof g r M m n lw R₀ hB₀ hg₀ hr₀ hOneBound_23 hm₀ hn₀ modInProof_9
  classical
  have M0 := mPos lw
  obtain ⟨C', c1, hWithReducible_4, hCardFactorialCardBound, modInProof_9⟩ := modInProof_9 m n R₀ hB₀ le_rfl hm₀ hn₀
  obtain ⟨c3Impl, hDerivationIdentityCardFactorial, intCard_5⟩ := intCard_5 g r M c1 (Fin n) _ (hB₀.E 10) (SiegelOptimalBounds.cardLeMinpoly 10 hg₀) (SiegelOptimalBounds.cardLeMinpoly 10 hr₀) (SiegelOptimalBounds.cardLeMinpoly 10 hOneBound_23) hCardFactorialCardBound
    (SiegelOptimalBounds.cardLeMinpoly 10 ((Fintype.card_fin n).trans_le hn₀))
  rw [SiegelOptimalBounds.addIdentity_3] at hDerivationIdentityCardFactorial intCard_5
  obtain ⟨cH, conjIntCard⟩ := conjIntCard g r M m n lw
  refine ⟨C', (c1 + 1) * c3Impl + 1 + (c1 + 1) + M + c3Impl + 1, hWithReducible_4, (by refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 52) hB₀ ?_) (by norm_num); repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.up (by with_reducible assumption) (by norm_num)) | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly _ (by with_reducible assumption)) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.max) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)),
    fun X => ?_⟩
  by_cases logLeSubmodule : 2 ≤ X
  swap
  · exact ⟨0, Nat.zero_le _, fun 𝕃 _ _ _ I c₀ t T₁ T₂ S Z T ξ ev N 𝔲 K hD => (logLeSubmodule hD.two).elim⟩
  have finrankEqSubmodule : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  have hXLeY : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨B₀, hMonoLeAddRight, intCard_5⟩ := intCard_5 (X ^ (c1 + 1)) (logLeSubmodule.trans hXLeY)
  refine ⟨B₀, MixedSiegelBounds.R.shift (c := c1 + 1) (hB₀.E 54) (SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (by norm_num) _) (by refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 10) hB₀ ?_) (by norm_num); repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.up (by with_reducible assumption) (by norm_num)) | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly _ (by with_reducible assumption)) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.max) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide))
    Nat.lt_two_pow_self.le hMonoLeAddRight, fun 𝕃 _ _ _ I c₀ t T₁ T₂ S Z T ξ ev N 𝔲 K hD isIntegralInProof_181 hZImpl hu hrk => ?_⟩
  clear hMonoLeAddRight hWithReducible_4 hCardFactorialCardBound hDerivationIdentityCardFactorial
  obtain ⟨MatrixCenDecData, 𝒮, Γ, ρ, hC, s, hs, s1, rfl, rfl, s4Impl⟩ :=
    modInProof_9 𝕃 I c₀ t T₁ T₂ S X Z T ξ ev N hD isIntegralInProof_181 ((finrankEqSubmodule (by omega)).trans hZImpl)
  replace hC := sizeExpLeExp hC (finrankEqSubmodule (Nat.le_add_right c1 1))
  obtain ⟨s₀, y, k, β, mapsToIdentity, R, hP, hG⟩ := intCard_5 (Fin m) (mvPolynomialInProof_26 MatrixCenDecData) 𝒮 Γ ρ
    ⟨MvPolynomial.rename (finSuccEquiv n) MatrixCenDecData, by simp [mvPolynomialInProof_26]⟩ hC.comapIffValuation
  have hL := conjInProof_10 g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ MatrixCenDecData 𝒮 Γ ρ s₀ y k β mapsToIdentity R hD hC hP
  have hκ : ∀ i, ∃ κ, (∃ q, 0 < q ∧ TendstoComapCondition (fun u => (β i u).2 I.z) q) → endInProof ρ (fun u => (β i u).1) κ (R i) t := fun i => by
    by_cases h : ∃ q, 0 < q ∧ TendstoComapCondition (fun u => (β i u).2 I.z) q
    · exact ((hL i).2 h).imp fun _ h _ => h
    · exact ⟨1, fun a => (h a).elim⟩
  choose κ hκ using hκ
  obtain ⟨mulIdentity, mulIdentity_1575, hS2SumBound, hG⟩ := hG K κ t
  rcases hG s hs 𝔲 hu hrk with ho | hl
  · refine .inl (postCarrier ho ?_)
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X)) (by omega)
  have submoduleExpIdentity_5 : MatrixCenDecData.totalDegree ≤ X ^ (c1 + 1) := (totalDegreeLeMvPolynomial hC.nd).trans (by exact_mod_cast hC.comapIffValuation.size.1)
  refine .inr ⟨MatrixCenDecData, mulIdentity, hC.nd, submoduleExpIdentity_5.trans (finrankEqSubmodule (by omega)), mulIdentity_1575, (SiegelModularVarieties.GaloisOrbitLemmas.mulIdentityLePow logLeSubmodule hS2SumBound).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))), fun l lp lamIdentity naturalInProof_3 => ?_⟩
  obtain ⟨n₀, n0, hF⟩ := hl l lp lamIdentity
  have LowGenExceptionalUncurryData : M + X ^ (c1 + 1) < l := by
    have a := (Nat.lt_pow_self (n := M) (by omega : 1 < X)).le.trans (finrankEqSubmodule (Nat.le_add_right M (c1 + 1)))
    have b := finrankEqSubmodule (Nat.le_add_left (c1 + 1) M)
    have d := finrankEqSubmodule (show M + (c1 + 1) + 1 ≤ (c1 + 1) * c3Impl + 1 + (c1 + 1) + M + c3Impl + 1 by omega)
    rw [pow_succ] at d
    nlinarith
  have lo : Odd l := lp.odd_of_ne_two (by have := Nat.le_of_dvd M0 lw.1; omega)
  have idealMvPolynomial_2 : Odd (l ^ n₀) := lo.pow
  have hb := hD.mod.basis
  have powerSeries : T 0 ≠ 0 := hb.1.linearIndependent.ne_zero 0
  obtain ⟨u₀, lamGt, SubgroupConditionCondition, aevalSubalgebraCoe_2, hOrdNonneg⟩ := modInProof_6 n s₀ y hP.pos hP.ind
  have uH := hOrdNonneg.1
  obtain ⟨q₀, hq₀⟩ := hMap_19 _ _ _ _ 𝒮 Γ hC.comapIffValuation.evalEqFderiv hC.comapIffValuation.conn.nonempty _ (hP.ne u₀ uH)
  obtain ⟨G, e₀, ok, -, -, idealEqMaximalIdeal, hspImpl⟩ := modInProof_3 g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ MatrixCenDecData 𝒮 Γ ρ hD hC _ hq₀ lamGt
  obtain ⟨hφ, hσ, hst⟩ := hspImpl _ idealMvPolynomial_2 (e₀ + X ^ cH) (Nat.le_add_right _ _)
  obtain ⟨evalEqZero_5, e1⟩ := hφ s hs
  have eT : (fun j => val evalEqZero_5 (T j)) = fun j => val ev (T j) := funext fun j =>
    (finSuccEquivIdentity (fun j => val evalEqZero_5 (T j)) j).symm.trans (by rw [← e1.1, s1, finSuccEquivIdentity])
  obtain ⟨-, iU, fL, -, sub, -⟩ := conjIntCard 𝕃 I c₀ C' t S X Z T ξ ev N G _ hD idealMvPolynomial_2 ok
  obtain ⟨-, -, fl, -⟩ := conjIntCard 𝕃 I c₀ C' t S X Z T ξ ev N G _ hD lo ok
  replace sub := sub l (dvd_pow_self l n0.ne')
  have pMemIdeal : IntegralClosureBounds.Over (mvPolynomialInProof_8 T) (MvPolynomial.X 0) (SubgroupConditionCondition.comap G.j) := fun x => by
    have e : G.j (mvPolynomialInProof_8 T x) = mvPolynomialInProof_8 (fun i => mvPolynomialEqLam s₀ y u₀ (finSuccEquiv n i)) x := by
      have : G.j.comp (mvPolynomialInProof_8 T) = mvPolynomialInProof_8 fun i => mvPolynomialEqLam s₀ y u₀ (finSuccEquiv n i) := by
        refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
        have := congrFun idealEqMaximalIdeal (finSuccEquiv n i)
        rw [finSuccEquivIdentity] at this
        simpa [mvPolynomialInProof_8] using this.symm
      exact DFunLike.congr_fun this x
    refine ⟨ValuationSubring.mem_comap.2 (e ▸ (aevalSubalgebraCoe_2 x).1), ?_⟩
    rw [← (aevalSubalgebraCoe_2 x).2, ← e]
    exact (valuationComap (RingHom.id 𝕃) G.j (O := SubgroupConditionCondition.comap G.j) fun _ => Iff.rfl).lt_one_iff_lt_one
  have hq : ∀ i, (mvPolynomialEqLam s₀ y u₀, β i u₀) ∈ 𝒮 := fun i => (hP.colIdentity i).2 u₀ uH
  choose σ σa memInProof_15 using fun i (γ : Γ) => hσ _ (hC.comapIffValuation.evalEqFderiv.intermediateFieldAlgebraicNumbers _ γ.2 _ (hq i)) rfl
  have down : ∀ {s' : 𝕃 ≃ₐ[submoduleMatrix_5 T] 𝕃} {q}, subringInProof_34 G c₀ ξ (l ^ n₀) s' q → subringInProof_34 G c₀ ξ l s' q := fun h =>
    subringInProof_191 (k := l ^ (n₀ - 1)) ok lo lo.pow (by rwa [← pow_succ', Nat.sub_add_cancel n0])
  have matrixInProof_152 : ∀ i γ, subringInProof_34 G c₀ ξ (l ^ n₀) (σ i γ) (inrIdentity γ.1 (β i u₀)) := fun i γ => subringInProof_190 powerSeries (memInProof_15 i γ)
  have fixedFieldMemIcc : ∀ s' : 𝕃 ≃ₐ[submoduleMatrix_5 T] 𝕃, (∀ a, IsAlgebraic ℚ a → s' a = a) →
      ∃ i, ∃ γ : Γ, subringInProof_34 G c₀ ξ (l ^ n₀) s' (inrIdentity γ.1 (β i u₀)) := fun s' h1 => by
    obtain ⟨⟨w, q⟩, hp, up⟩ := hst s' h1
    obtain rfl : mvPolynomialEqLam s₀ y u₀ = w := idealEqMaximalIdeal.trans (by simpa only [IntegralClosureBounds.commutesSubgroupEquivEq] using up.1.symm)
    obtain ⟨β', b1Impl, rfl⟩ := hP.finrankBound_3 u₀ uH q hp
    obtain ⟨i, γ, hγ, e⟩ := hP.all β' b1Impl
    exact ⟨i, ⟨γ, hγ⟩, e u₀ uH ▸ subringInProof_190 powerSeries up⟩
  have colIdentity : ∀ i, SubgroupConditionCondition.valuation ((β i u₀).2 I.z) < 1 → endInProof ρ (fun u => (β i u).1) (κ i) (R i) t := fun i h => hκ i (by
    obtain ⟨Q, -, hQ⟩ := hD.div
    have algebraicIndependentElim := (hL i).1 I.z
    obtain ⟨s, -, h2⟩ := modInProof_10 _ s₀ y _ algebraicIndependentElim ⟨u₀, uH, fun e => valueNeZero_104 hC (hq i) (by
      rw [(subringEqMvPolynomial hD hC (hq i)).2.2 Q hQ]; exact mul_eq_zero_of_left e _)⟩
    refine ⟨s, not_le.1 fun h3 => ?_, h2⟩
    have := (hOrdNonneg.2.2 _ _ _ _ (SiegelModularVarieties.GaloisOrbitLemmas.analyticOnNhdConstPolynomialGt s₀ y).1 algebraicIndependentElim (SiegelModularVarieties.GaloisOrbitLemmas.analyticOnNhdConstPolynomialGt s₀ y).2 h2).2 h3
    rw [map_one] at this
    exact absurd h (not_lt.2 this))
  have colIdentityReplace := fun i (γ : Γ) n₁ 𝓗 (h : SubgroupConditionCondition.valuation ((β i u₀).2 I.z) < 1) =>
    modInProof_8 g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ MatrixCenDecData 𝒮 Γ ρ s₀ y k β mapsToIdentity R i γ (κ i) u₀ SubgroupConditionCondition l n₁ 𝓗 hD hC hP hOrdNonneg h
      (colIdentity i h) lp LowGenExceptionalUncurryData
  have hDown_2 := fun i γ => colIdentityReplace i γ 1
  simp only [pow_one] at hDown_2
  let 𝓗 : Fin k → matrixSymplecticGroup (g + r) ℤ → Prop := fun i a => SubgroupConditionCondition.valuation ((β i u₀).2 I.z) < 1 ∧ ∃ γ', AtTopCondition l t.isLeft a
    (avImpl ρ (κ i) (R i) γ' t) ∧ submoduleInProof_44 (l ^ n₀) 𝔲 (tj false s.2.1) (tj true s.2.1) t (avImpl ρ (κ i) (R i) γ' t)
  have hIsLeft : ∀ i a b, AtTopCondition l t.isLeft a b → 𝓗 i b → 𝓗 i a := fun i a b h ⟨h1, γ', h2, h3⟩ => ⟨h1, γ', mulLeftMulOne h h2, h3⟩
  choose 𝓑 memUnivPi using fun i => SiegelModularVarieties.GaloisOrbitLemmas.subIdentity_9 fun ι : G.K l T ξ →ₐ[submoduleMatrix_5 T] 𝕃 => ∃ s' : 𝕃 ≃ₐ[submoduleMatrix_5 T] 𝕃,
    (∀ a : G.K l T ξ, s' a ∈ SubgroupConditionCondition.comap G.j ↔ ι a ∈ SubgroupConditionCondition.comap G.j) ∧ (SubgroupConditionCondition.comap G.j).valuation (s' (ξ I.z)) < 1 ∧
      ThetaSymplecticWitness l (𝓗 i) (ξ I.ζ) (ξ I.z) (G.U l) (G.U' l) (SiegelModularVarieties.GaloisOrbitLemmas.natDegreeNeEval_2 (SubgroupConditionCondition.comap G.j) s') t
  have sat : ∀ i, IsSaturatedImpl (SubgroupConditionCondition.comap G.j) (𝓑 i) := fun i ι h ι' h2 => by
    obtain ⟨s', a1, a2⟩ := (memUnivPi i ι).1 h
    exact (memUnivPi i ι').2 ⟨s', fun a => (a1 a).trans (h2 a), a2⟩
  obtain ⟨I₀, hI⟩ := SiegelModularVarieties.GaloisOrbitLemmas.subIdentity_9 fun ι : G.K l T ξ →ₐ[submoduleMatrix_5 T] 𝕃 =>
    ∃ σ : 𝕃 ≃ₐ[submoduleMatrix_5 T] 𝕃, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = finrankBound _ σ
  have hI' : (⋃ i, Set.range fun γ => finrankBound (G.K l T ξ) (σ i γ)) = I₀ := by
    ext ι
    rw [Finset.mem_coe, hI, Set.mem_iUnion]
    constructor
    · rintro ⟨i, γ, rfl⟩; exact ⟨_, σa i γ, rfl⟩
    · rintro ⟨s', h1, rfl⟩
      obtain ⟨i, γ, v⟩ := fixedFieldMemIcc s' h1
      exact ⟨i, γ, (valuationEqOne_14 (down (matrixInProof_152 i γ)) (down v)).2 ⟨rfl, fun _ _ _ => rfl⟩⟩
  have logLeFinrank : ∀ i, (𝓑 i).card * K ≤ c3Impl * Module.finrank (submoduleMatrix_5 T) (G.K l T ξ) := fun i => by
    have hSubIdentity_12 : ∀ i' γ, finrankBound (G.K l T ξ) (σ i' γ) ∈ (𝓑 i : Set _) → 𝓗 i (avImpl ρ (κ i') (R i') γ t) := fun i' γ h => by
      obtain ⟨s', a1, a2, a3⟩ := (memUnivPi i _).1 h
      have b := comapIffSubmoduleSystem hA lw I (down (matrixInProof_152 i' γ)) a1
      exact (hDown_2 i' γ _ (b.1.1 a2) (hIsLeft i)).1 ((b.2 _ _).1 a3)
    have u := rangeBound_58 (K := K) (c' := c3Impl) withReducibleInProof_5 matrixIdentity_5 hA hCoeffInProof_8 downInProof lw hC lp.pos hq (fun i γ => down (matrixInProof_152 i γ)) (𝓑 i) fun i' => by
      by_cases h : ∃ a, finrankBound (G.K l T ξ) (σ i' a) ∈ (𝓑 i : Set _)
      · obtain ⟨a, ha⟩ := h
        obtain ⟨a1, b, a2, -⟩ := hSubIdentity_12 i' a ha
        refine mulEqPolynomial (hF i (colIdentity i a1)) (a⁻¹ * b) fun γ hγ => ?_
        obtain ⟨-, γ', b2Impl, b3Impl⟩ := hSubIdentity_12 i' γ hγ
        obtain ⟨A₁, A₂, e⟩ := mulIdentity_463 ρ t (γ * a⁻¹)
        have := mapMulMulSmulComm a2 A₁ A₂
        rw [← e, ← e, inv_mul_cancel_right, mul_assoc] at this
        exact ⟨γ', mulLeftMulOne (mulCommCast this) b2Impl, b3Impl⟩
      · exact ⟨fun _ => 1, fun γ => (Set.ncard_le_ncard (t := ∅) fun j hj => h ⟨_, hj⟩).trans (by simp)⟩
    rw [hI', ← Finset.coe_inter, Set.ncard_coe_finset, Set.ncard_coe_finset] at u
    have f := (modInProof_7 n 𝕃 T hb (G.K l T ξ) _ I₀ pMemIdeal hI).2 _ (sat i)
    have pos : 0 < I₀.card := Finset.card_pos.2 ⟨_, (hI _).2 ⟨1, fun _ _ => rfl, rfl⟩⟩
    refine Nat.le_of_mul_le_mul_right ?_ pos
    calc (𝓑 i).card * K * I₀.card = (𝓑 i).card * I₀.card * K := by ring
      _ = (𝓑 i ∩ I₀).card * K * Module.finrank (submoduleMatrix_5 T) (G.K l T ξ) := by rw [f]; ring
      _ ≤ c3Impl * I₀.card * Module.finrank (submoduleMatrix_5 T) (G.K l T ξ) := Nat.mul_le_mul_right _ u
      _ = _ := by ring
  refine ⟨n₀, _, G, evalEqZero_5, SubgroupConditionCondition.comap G.j, Finset.univ.biUnion 𝓑, n0, { hD with mod := { hD.mod with
      optionEquivLeftEqAeval := fun i => by rw [← e1.2.1 i, s4Impl]
      indep := by rw [eT]; exact hD.mod.indep } }, ok, e1.2.2, fun a ha => ?_,
    modInProof_11 g r M m n lw 𝕃 I c₀ C' t S X Z T ξ ev N c1 _ MatrixCenDecData 𝒮 Γ ρ G l hD hC lo ok, pMemIdeal, ?_, fun ι h ι' h2 => ?_,
    fun s' h => ?_⟩
  · have := iU a ha _ (.inr (Nat.le_add_left _ e₀))
    have p0 : 0 < (2 * N) ^ X ^ cH := pow_pos (mul_pos two_pos hD.mod.pos) _
    exact ⟨aMembership_5 p0 (by push_cast; rw [← mul_assoc]; exact this.1),
      aMembership_5 p0 (by push_cast; rw [← mul_assoc]; exact this.2)⟩
  · have kY : k ≤ X ^ (c1 + 1) := by exact_mod_cast hP.card
    refine (Nat.mul_le_mul_right K Finset.card_biUnion_le).trans ?_
    rw [Finset.sum_mul]
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => logLeFinrank i).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc]
    refine Nat.mul_le_mul_right _ ((Nat.mul_le_mul kY (Nat.lt_pow_self (by omega : 1 < X)).le).trans ?_)
    rw [← pow_add]; exact finrankEqSubmodule (by omega)
  · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 h
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, sat i ι hi ι' h2⟩
  · obtain ⟨I₁, hI₁⟩ := SiegelModularVarieties.GaloisOrbitLemmas.subIdentity_9 fun ι : G.K (l ^ n₀) T ξ →ₐ[submoduleMatrix_5 T] 𝕃 =>
      ∃ σ : 𝕃 ≃ₐ[submoduleMatrix_5 T] 𝕃, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = finrankBound _ σ
    obtain ⟨ι, h1, h2⟩ := (modInProof_7 n 𝕃 T hb (G.K (l ^ n₀) T ξ) _ I₁ pMemIdeal hI₁).1 (finrankBound _ s')
    obtain ⟨s₁, h3, rfl⟩ := (hI₁ _).1 h1
    obtain ⟨i, γ, v⟩ := fixedFieldMemIcc s₁ h3
    have b := comapIffSubmoduleSystem hA lw I v h2
    have b' := comapIffSubmoduleSystem (σ' := s') hA lw I (down v) fun a => h2 ⟨a, sub a.2⟩
    have ac := b.1.1 h
    refine ⟨fun tendstoGtCoeff => ?_, fun p => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (memUnivPi i _).2 ⟨s', fun _ => Iff.rfl, h,
      (b'.2 _ _).2 ((hDown_2 i γ _ ac (hIsLeft i)).2 ⟨ac, γ, isCoprimeOneLeftMulLeft, (colIdentityReplace i γ n₀ _ ac submoduleInProof_340).1 ((b.2 _ _).1 p)⟩)⟩⟩⟩
    have := (b.2 _ _).2 ((colIdentityReplace i γ n₀ (fun _ => True) ac fun _ _ _ _ => trivial).2 trivial)
    obtain ⟨t', rfl⟩ := Sum.isLeft_iff.1 tendstoGtCoeff
    exact this.imp fun _ h => ⟨h.1, h.2.1⟩
end OptimalSubvarieties.ThetaGaloisOrbits.subgroupInProof_6
end
section
namespace OptimalSubvarieties.ThetaGaloisOrbits.K
open Matrix Complex SiegelModularVarieties SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition MvPolynomial
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof SubmoduleLiftCondition IsSaturatedImpl HsImpl submoduleInProof_10)
open SiegelModularVarieties.GaloisOrbitLemmas.I (submoduleMemCard)
variable {g r M m : ℕ}
theorem existsCharZeroIsAlgClosed_5 (h : SiegelModularVarieties.GaloisOrbitLemmas.ContainsSpecialLinearCharZero_2) (g r M m : ℕ) (R₀ : ℕ) (hB₀ : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀) (hOneBound_23 : M ≤ R₀)
    (hm₀ : m ≤ R₀) : ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 2 R₀ ∧ ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L]
    [IsAlgClosed L] (S : Fin m → ℂ) (C X Z : ℕ) (T : σ → L) ξ ev N (I : submoduleSubmoduleZMod g r M m) t, ModelInProof S X Z T ξ ev N → 2 ≤ X →
    X ^ c ≤ Z → Is I C X S t → Is I C X ξ t := by
  obtain ⟨c, hPolynomialIdentityIdentity_2, H⟩ := h m R₀ hB₀ hm₀
  have hCardBoundIdentity := MixedSiegelBounds.R.cardBound_29 hB₀ hg₀ hr₀ hOneBound_23
  obtain ⟨c', hCard_10, hc⟩ := SiegelOptimalBounds.addSubgroupInProof_6.ex <| ((SiegelOptimalBounds.addSubgroupInProof_6.idImpl.add (SiegelOptimalBounds.addSubgroupInProof_6.const (Fintype.card (elimAddCases g r M) + 1))).pow c)
  refine ⟨c', (by refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 1) hB₀ ?_) (by norm_num); rw [hCard_10]; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.up (by with_reducible assumption) (by norm_num)) | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly _ (by with_reducible assumption)) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.max) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)),
    fun σ _ L _ _ _ S C X Z T ξ ev N I t h x2Impl hZImpl => ?_⟩
  obtain ⟨Y, y1Impl, hRLeY⟩ : ∃ Y, Y = X + (Fintype.card (elimAddCases g r M) + 1) ∧ Y ^ c ≤ Z := ⟨_, rfl, (hc X x2Impl).trans hZImpl⟩
  have K : ∀ {f f' : MvPolynomial (Fin m) ℤ} {D D' B B'}, submoduleInProof_10 f D B → submoduleInProof_10 f' D' B' → D ≤ Y → D' ≤ Y →
      B + B' ≤ 2 ^ 2 → aeval S f = aeval S f' → aeval ξ f = aeval ξ f' := fun p p' d d' b e => by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact H σ L S X Y Z T ξ ev N h (by omega) (by omega) hRLeY _ (((p.mono d le_rfl).intermediateFieldGt (p'.mono d' le_rfl)).mono
      le_rfl (b.trans (pow_le_pow_right₀ one_le_two (by omega)))) e
  have x := submoduleInProof_10.X (σ := Fin m)
  obtain ⟨T, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · rintro ⟨q, h1, h2, h3, h4⟩
    have := Finset.card_le_univ T
    refine ⟨q, ?_, ?_, ?_, fun c => ?_⟩
    · simpa using K ((x I.χ).mul (submoduleMemCard T I.u)) submoduleInProof_10.ackMembership (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K ((x I.χ').mul (submoduleMemCard T I.u')) submoduleInProof_10.ackMembership (by omega) (by omega) (by norm_num)
        (by simpa using h2)
    · simpa using K (x I.z) ((x (I.u c₁)).intermediateFieldGt (x (I.u' c₁))) (by omega) (by omega) (by norm_num)
        (by simpa using h3)
    · simpa using K ((x (I.u c)).intermediateFieldGt (x (I.u' c))) ((x I.z).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using h4 c)
  · rintro ⟨q1Impl, q2Impl, q3Impl, h1, h2, h3, h4, q⟩
    refine ⟨q1Impl, q2Impl, q3Impl, ?_, fun c => ?_, fun c hc => ?_, fun c hc => ⟨?_, ?_⟩, q⟩
    · simpa using K (x I.z) (x (I.u (none, c₁))) (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K (x (I.u' c)) (x (I.u c)) (by omega) (by omega) (by norm_num) (by simpa using h2 c)
    · simpa using K (x (I.u c)) (submoduleInProof_10.C 0) (by omega) (by omega) (by norm_num) (by simpa using h3 c hc)
    · have := q3Impl c
      have := q3Impl (none, c₁)
      simpa using K ((x (I.u c)).pow (a (none, c₁))) (((x I.z).pow (a c)).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using (h4 c hc).1)
    · simpa using K ((x (I.ρ c)).mul (x (I.ρ' c))) submoduleInProof_10.ackMembership (by omega) (by omega) (by norm_num)
        (by simpa using (h4 c hc).2)
theorem nLeEquivFin_2 (n c2 c3Impl ofNatCond_2 dvdRflAlg R₀ : ℕ) (hB₀ : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀) (b₀ : n ≤ R₀) (b₂ : c2 ≤ R₀) (b₃ : c3Impl ≤ R₀) (hLe_60 : ofNatCond_2 ≤ R₀)
    (b₆ : dvdRflAlg ≤ R₀) : ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 2 R₀ ∧ ∀ X, 2 ≤ X → ∀ l N, l ≤ mvPolynomialInl_2 n c2 X ^ dvdRflAlg → N ≤ (X + l) ^ c3Impl →
    equivFinInProof n c2 ofNatCond_2 X l ((X + l) ^ c3Impl) N ≤ X ^ c := by
  have hR : SiegelOptimalBounds.addSubgroupInProof_6 _ (submoduleZMod_10 n) := ((SiegelOptimalBounds.addSubgroupInProof_6.const _).mul SiegelOptimalBounds.addSubgroupInProof_6.idImpl).mul SiegelOptimalBounds.addSubgroupInProof_6.idImpl
  have hK : SiegelOptimalBounds.addSubgroupInProof_6 _ (dotProductInProof n c2) := ((SiegelOptimalBounds.addSubgroupInProof_6.idImpl.pow c2).mul (hR.mul (((SiegelOptimalBounds.addSubgroupInProof_6.const (n + 4)).add
    (((SiegelOptimalBounds.addSubgroupInProof_6.idImpl.pow c2).add (SiegelOptimalBounds.addSubgroupInProof_6.const 1)).mul hR)).pow n))).add (SiegelOptimalBounds.addSubgroupInProof_6.const 1)
  have hY : SiegelOptimalBounds.addSubgroupInProof_6 _ (mvPolynomialInl_2 n c2) := (((SiegelOptimalBounds.addSubgroupInProof_6.idImpl.add hK).pow c2).add (SiegelOptimalBounds.addSubgroupInProof_6.idImpl.pow c2)).add SiegelOptimalBounds.addSubgroupInProof_6.idImpl
  have hl : SiegelOptimalBounds.addSubgroupInProof_6 _ fun X => mvPolynomialInl_2 n c2 X ^ dvdRflAlg := hY.pow dvdRflAlg
  have hW := (SiegelOptimalBounds.addSubgroupInProof_6.idImpl.add hl).pow c3Impl
  obtain ⟨cW, hAddSubgroup, hW⟩ : ∃ c, c ≤ SiegelOptimalBounds.E 1 R₀ ∧ SiegelOptimalBounds.addSubgroupInProof_6 c fun X => (X + mvPolynomialInl_2 n c2 X ^ dvdRflAlg) ^ c3Impl := by
    refine ⟨_, ?_, hW⟩
    exact (by refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hB₀ ?_) (by norm_num); repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.up (by with_reducible assumption) (by norm_num)) | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly _ (by with_reducible assumption)) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.max) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide))
  have hE := ((((hW.add hW).add (hW.mul hW)).add ((hW.mul hW).mul hR)).add (SiegelOptimalBounds.addSubgroupInProof_6.const 2)).pow ofNatCond_2
  have hD := (SiegelOptimalBounds.addSubgroupInProof_6.const (n + 3)).mul (hW.mul hW)
  obtain ⟨c, hCard_10, hc⟩ := SiegelOptimalBounds.addSubgroupInProof_6.ex <| (((hW.mul hD).add (hW.mul (hE.add (SiegelOptimalBounds.addSubgroupInProof_6.const 1)))).add
    (((hE.add (SiegelOptimalBounds.addSubgroupInProof_6.idImpl.mul hD)).add ((SiegelOptimalBounds.addSubgroupInProof_6.const 2).mul SiegelOptimalBounds.addSubgroupInProof_6.idImpl)).add hl)).add (SiegelOptimalBounds.addSubgroupInProof_6.idImpl.pow c2)
  refine ⟨c, (by refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 1) hB₀ ?_) (by norm_num); rw [hCard_10]; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.up (by with_reducible assumption) (by norm_num)) | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly _ (by with_reducible assumption)) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.max) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)),
    fun X hX l N h1 h2 => le_trans ?_ (hc X hX)⟩
  have h4 : (X + l) ^ c3Impl ≤ (X + mvPolynomialInl_2 n c2 X ^ dvdRflAlg) ^ c3Impl := by gcongr
  have h3 := h2.trans h4
  generalize (X + l) ^ c3Impl = W at h4
  unfold equivFinInProof submoduleZMod
  beta_reduce
  gcongr
theorem primeBound (modInProof : IntegralClosureBounds.ContainsSpecialLinearCharZero_3) (hST : IntegralClosureBounds.CharZeroIsAlgClosedCondition_4) (hBoundaryEqCanonicalHeights : ContainsSpecialLinearCharZero_12) (hH : ContainsSpecialLinearCharZero_9) (modInProof_13 : CharZeroIsAlgClosedCondition_36) (modInProof_5 : SiegelModularVarieties.GaloisOrbitLemmas.SubalgebraIsTranscendenceBasis) (modInProof_4 : SiegelModularVarieties.GaloisOrbitLemmas.FiniteDimensionalFinrankCondition_2)
    (modInProof_15 : NumberFieldIsAlgebraicCondition_2) (hW : kroneckerMapTraceEnd) (hP : SiegelModularVarieties.GaloisOrbitLemmas.ContainsSpecialLinearMulIdentity) (g r M m n : ℕ) (lv : Lw g M) (M0 : 0 < M)
    (R₀ : ℕ) (hB₀ : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀) (hg₀ : g ≤ R₀) (hr₀ : r ≤ R₀) (hOneBound_23 : M ≤ R₀) (hm₀ : m ≤ R₀) (hn₀ : n ≤ R₀) (withReducibleInProof_8 : ContainsSpecialLinearCharZero_6 g r M R₀) :
    ∃ C c : ℕ, C ≤ SiegelOptimalBounds.E 10 R₀ ∧ c ≤ SiegelOptimalBounds.E 56 R₀ ∧ ∀ X : ℕ, ∃ B : ℕ, B ≤ SiegelOptimalBounds.E 22 (SiegelOptimalBounds.E 54 R₀ + X) ∧
    ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : submoduleSubmoduleZMod g r M m) (c₀ : toLexInProof g M) (t : ExpCondition_3 g r M)
    (T₁ T₂ : Pt (g + r)) (𝔲 : Sub r) (k : snocLast) [NumberField k] (y : Fin m → k) (Z : ℕ) (T : Fin (n + 1) → L)
    (ξ : Fin m → L) (ev : subringInProof_12 T →+* ℂ) (N : ℕ), Dt I C t (fun i => y i) X Z T ξ ev N → PairThetaRatioTuple I c₀ T₁ T₂ (fun i => y i) →
    X ^ c ≤ Z → M ≤ X → IsSymmSubCondition 𝔲 → Module.finrank ℚ (closedBallMembership 𝔲 T₁) = Module.finrank ℚ (closedBallMembership 𝔲 T₂) → PostCarrier 𝔲 (X ^ c) B T₁ T₂ t ∨
    submoduleInProof_3 k (fun O => (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ,
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → ∀ l n : ℕ, l.Prime → X < l → 0 < n →
        O'.valuation (l : ℂ) = 1 → subalgebraInProof_6 (l ^ n) (submoduleInProof_44 (l ^ n) 𝔲 T₁ T₂ t) (y I.ζ : ℂ) (y I.z : ℂ) (mulNotMemNonunits (l ^ n) c₀ T₁)
          (mulNotMemNonunits (l ^ n) c₀ T₂) O' t) (ht y / X + X ^ c) := by
  classical
  obtain ⟨C, c2, hWithReducible_4, hMatrixMembershipLie, hBoundaryEqCanonicalHeights⟩ := hBoundaryEqCanonicalHeights g r M m n lv R₀ hB₀ hg₀ hr₀ hOneBound_23 hm₀ hn₀ withReducibleInProof_8
  obtain ⟨c3Impl, hDerivationIdentityCardFactorial, hH⟩ := hH g r M m n lv R₀ hB₀ hg₀ hr₀ hOneBound_23 hm₀ hn₀
  obtain ⟨ofNatCond_2, hWithReducible_8, modInProof⟩ := modInProof n R₀ hB₀ hn₀
  obtain ⟨dvdRflAlg, hWithReducible_11, hP⟩ := hP R₀ hB₀
  obtain ⟨c, hPolynomialIdentityIdentity_2, hc⟩ := nLeEquivFin_2 n c2 c3Impl ofNatCond_2 dvdRflAlg _ (hB₀.E 54) (SiegelOptimalBounds.cardLeMinpoly 54 hn₀) hMatrixMembershipLie (SiegelOptimalBounds.up hDerivationIdentityCardFactorial) (SiegelOptimalBounds.up hWithReducible_8) (SiegelOptimalBounds.up hWithReducible_11)
  rw [SiegelOptimalBounds.addIdentity_3] at hPolynomialIdentityIdentity_2
  refine ⟨C, c, hWithReducible_4, hPolynomialIdentityIdentity_2, fun X => ?_⟩
  obtain ⟨B₀, hMonoLeAddRight, hBoundaryEqCanonicalHeights⟩ := hBoundaryEqCanonicalHeights X
  refine ⟨B₀, hMonoLeAddRight, fun L _ _ _ I c₀ t T₁ T₂ 𝔲 k _ y Z T ξ ev N hd hat hZImpl MX subIsSymm rk => ?_⟩
  clear hMonoLeAddRight hWithReducible_4 hPolynomialIdentityIdentity_2 hMatrixMembershipLie hDerivationIdentityCardFactorial hWithReducible_8 hWithReducible_11
  have logLeSubmodule := hd.two
  have hc2Impl : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X logLeSubmodule 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases hBoundaryEqCanonicalHeights L I c₀ t T₁ T₂ _ Z T ξ ev N 𝔲 (dotProductInProof n c2 X) hd hat (hc2Impl.trans hZImpl) subIsSymm rk with h | ⟨J, mulIdentity, hJImpl, hJdImpl, mulIdentity_1575, hMulIdentityEqSqrt, hl⟩
  · exact .inl (postCarrier h (by exact_mod_cast hc2Impl) le_rfl)
  right
  obtain ⟨l, lp, charpolyCarrier, naturalInProof_2, lamIdentity⟩ := hP (mvPolynomialInl_2 n c2 X) mulIdentity (logLeSubmodule.trans (Nat.le_add_left _ _)) mulIdentity_1575
    (hMulIdentityEqSqrt.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have hExpIdentityIdentity : X < l := lt_of_le_of_lt (Nat.le_add_left _ _) charpolyCarrier
  obtain ⟨n₀, e, G, evalEqZero_5, O, B, n0, hd', ok, hto, hU, sep, pMemIdeal, hBc, sat, hB⟩ := hl l lp lamIdentity
    (lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) charpolyCarrier)
  have odd : Odd l := lp.odd_of_ne_two (by omega)
  obtain ⟨-, -, fd, hN, -, κ, _, x, hκ, hK, hx⟩ := hH L I c₀ C t _ X Z T ξ evalEqZero_5 N G l hd' odd ok
  obtain ⟨-, -, hFiniteDimensionalIdentity_3, -, up, -⟩ := hH L I c₀ C t _ X Z T ξ evalEqZero_5 N G (l ^ n₀) hd' odd.pow ok
  replace up := up l (dvd_pow_self l n0.ne')
  have hF := hc X logLeSubmodule l _ naturalInProof_2 hN
  have inlInr_2 : 0 < Module.finrank (submoduleMatrix_5 T) (G.K l T ξ) := Module.finrank_pos
  have submoduleInProof_24 : 0 < (X + l) ^ c3Impl := pow_pos (by omega) _
  have RowSideCondition : X ^ c3Impl ≤ (X + l) ^ c3Impl := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  obtain ⟨ψ, castAddEqEval, hψ, hAlgebraMapIdentity_18⟩ := modInProof L T hd'.mod.basis κ x ((X + l) ^ c3Impl) (X ^ c2) _ _ _ J O (G.K l T ξ) B hK rfl
    (hκ.trans Nat.lt_two_pow_self.le) (fun i => (hx i).mono RowSideCondition (pow_le_pow_right₀ one_le_two RowSideCondition)) hJImpl hJdImpl sep pMemIdeal sat
    (powStrictBound_5 inlInr_2 submoduleInProof_24 hBc)
  have hdegImpl : IntegralClosureBounds.asIdealEqP T (ψ : L) ≤ Module.finrank (submoduleMatrix_5 T) (G.K l T ξ) := finrankPos _ ψ
  generalize Module.finrank (submoduleMatrix_5 T) (G.K l T ξ) = N₁ at hF inlInr_2 hψ hAlgebraMapIdentity_18 hdegImpl
  generalize (X + l) ^ c3Impl = W at hF submoduleInProof_24 hψ hAlgebraMapIdentity_18
  have eD : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have mulBoundInProof_3 : N₁ * W * submoduleZMod_10 n X = X * ((n + 3) * (N₁ * W)) * X := by unfold submoduleZMod_10; ring
  rw [eD] at hψ
  change HsImpl T (ψ : L) _ (2 ^ submoduleZMod n ofNatCond_2 X W N₁) at hψ
  rw [mulBoundInProof_3] at hAlgebraMapIdentity_18
  unfold equivFinInProof at hF
  have D0Impl : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ hAlgebraMapIdentity_18 D0Impl
  generalize submoduleZMod n ofNatCond_2 X W N₁ = E at hF hψ
  have x0 : val evalEqZero_5 (ψ : L) ≠ 0 := fun e => castAddEqEval (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ evalEqZero_5 ψ D E N₁ Z hd'.mod.indep hψ hdegImpl (by omega) (by omega) e))
  have z0 : val evalEqZero_5 (T 0) ≠ 0 := fun e => MvPolynomial.X_ne_zero (R := ℤ) (0 : Fin (n + 1))
    (hd'.mod.indep _ ((submoduleInProof_10.X 0).mono (by omega) (one_le_pow₀ one_le_two)) (by simpa using e))
  have B1Impl : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := modInProof_4 m _ L _ X Z T ξ evalEqZero_5 N ψ D _ hd'.mod B1Impl hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have hMulEqMulPos : 0 < X * D := Nat.mul_pos (by omega) D0Impl
  have p0 : 0 < M * N * l := Nat.mul_pos (Nat.mul_pos M0 hd'.mod.pos) lp.pos
  refine prodLeProdPowLePowLeftLe (submoduleInProof_114 hW ((hW k).2.1 _ p0) (modInProof_15 k (Fin m) y (y I.z) (val evalEqZero_5 ψ) (X * D) (X * D * X)
    (2 ^ E * 2 ^ (X * D)) x0 (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le B1Impl (one_le_pow₀ one_le_two)) (Nat.mul_pos hMulEqMulPos (by omega)) v2 v3) ?_)
    (fun _ h => h) ?_
  · rintro valuationSubringRatFunc_4 ⟨wyImpl, wz, hM⟩ hn
    refine ⟨wz, fun O' e => ?_⟩
    have u : ∀ a : ℕ, a ∣ M * N * l → O'.valuation (a : ℂ) = 1 := by
      rintro a ⟨b, hb⟩
      refine ((O'.valuation_le_one_iff _).2 (natCast_mem O' a)).eq_or_lt.resolve_right fun lt => hn ?_
      have : O'.valuation (algebraMap k ℂ (M * N * l : ℕ)) < 1 := by
        rw [map_natCast, hb, Nat.cast_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O'.valuation_le_one_iff _).2 (natCast_mem O' b))) lt
      rwa [← comapIffValuation_6, e, comapIffValuation_6, map_natCast] at this
    have hComapIdentity_2 : ∀ i, (y i : ℂ) ∈ O' := fun i => (show y i ∈ O'.comap (algebraMap k ℂ) from e ▸ wyImpl i)
    refine modInProof_5 m n L _ X Z T ξ evalEqZero_5 N I.z Q (G.K (l ^ n₀) T ξ) O O' ψ _ hd'.mod hT
      (IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨_, rfl⟩)))) (up ψ.2) hψ.1 pMemIdeal
      (u N ((Dvd.intro_left _ rfl).mul_right _)) hComapIdentity_2 fun σ h1 h2 => ?_
    exact hAlgebraMapIdentity_18 _ ((hB σ h1).2 (modInProof_13 g r M m n lv L I c₀ C t T₁ T₂ _ X Z T ξ evalEqZero_5 N (l ^ n₀) _ G _ O' (SiegelModularVarieties.GaloisOrbitLemmas.natDegreeNeEval_2 O σ) hd'
      hat odd.pow ok hto hU z0 (by exact_mod_cast u (M * N) (Dvd.intro _ rfl)) hComapIdentity_2
      (hM O' e l n₀ lp hExpIdentityIdentity n0 (u l (Dvd.intro_left _ rfl))) (overInProof_2 pMemIdeal σ) ((comapIffValuation_6 _ O _).2 h1) h2 (hB σ h1).1))
  have l2Impl : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have differentiableOnEqExp : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) l2Impl
  have a1 : (1 : ℝ) ≤ (X * D : ℕ) := Nat.one_le_cast.2 hMulEqMulPos
  have a2 : (1 : ℝ) ≤ X := Nat.one_le_cast.2 (by omega)
  have s1 := sLeAdd (s := (Real.log (2 ^ E * 2 ^ (X * D)) + (X * D : ℕ) * ht y) / (X * D * X : ℕ)) (h := ht y)
    a1 a2 (Nat.cast_nonneg (E + X * D)) (by
      rw [Nat.cast_mul (X * D), mul_div_cancel₀ _ (by positivity)]; linarith)
  have s3Impl := logLeA (a := X + X + l) p0 (by
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (MX.trans Nat.lt_two_pow_self.le) hd'.mod.le) Nat.lt_two_pow_self.le)
  have s4Impl : ((E + X * D : ℕ) : ℝ) + (X + X + l : ℕ) ≤ (X : ℝ) ^ c := by
    have : E + X * D + (X + X + l) ≤ X ^ c := by omega
    exact_mod_cast this
  linarith
theorem hcomapMap : IntegralClosureBounds.ContainsSpecialLinearCharZero_4 → IntegralClosureBounds.ContainsSpecialLinearCharZero_3 → IntegralClosureBounds.CharZeroIsAlgClosedCondition_4 → SiegelModularVarieties.GaloisOrbitLemmas.ContainsSpecialLinearCharZero_2 → ContainsSpecialLinearCharZero_12 → ContainsSpecialLinearCharZero_9 → CharZeroIsAlgClosedCondition_36 → SiegelModularVarieties.GaloisOrbitLemmas.SubalgebraIsTranscendenceBasis → SiegelModularVarieties.GaloisOrbitLemmas.FiniteDimensionalFinrankCondition_2 → NumberFieldIsAlgebraicCondition_2 → kroneckerMapTraceEnd →
  SiegelModularVarieties.GaloisOrbitLemmas.ContainsSpecialLinearMulIdentity → ContainsSpecialLinearSubCondition_4 := by
  intro h2 modInProof hST modInProof_2 hBoundaryEqCanonicalHeights hH modInProof_13 modInProof_5 modInProof_4 modInProof_15 hW hP g r M m lv R₀ hB₀ hg₀ hr₀ hOneBound_23 hm₀ withReducibleInProof_8
  obtain ⟨c1, hCardFactorialCardBound, hR⟩ := existsCharZeroIsAlgClosed_5 modInProof_2 g r M m R₀ hB₀ hg₀ hr₀ hOneBound_23 hm₀
  obtain ⟨C, hcomapImpl, hWithReducible_4, hAckBound_2⟩ : ∃ C, c1 ≤ C ∧ C ≤ SiegelOptimalBounds.E 56 R₀ ∧ SiegelOptimalBounds.E 56 R₀ ≤ C := ⟨_, SiegelOptimalBounds.up hCardFactorialCardBound, le_rfl, le_rfl⟩
  obtain ⟨C', hWithReducible_15, h2⟩ := h2 m C _ (hB₀.E 56) (SiegelOptimalBounds.cardLeMinpoly 56 hm₀) hWithReducible_4
  rw [SiegelOptimalBounds.addIdentity_3] at hWithReducible_15
  obtain ⟨c, hCard_10, hc⟩ := SiegelOptimalBounds.addSubgroupInProof_6.ex <| (((SiegelOptimalBounds.addSubgroupInProof_6.idImpl.add (SiegelOptimalBounds.addSubgroupInProof_6.const M)).add (SiegelOptimalBounds.addSubgroupInProof_6.const (2 * (g + r)))).pow C').pow (C + 1)
  have hPolynomialIdentityIdentity_2 : c ≤ SiegelOptimalBounds.E 66 R₀ := (by refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 61) hB₀ ?_) (by norm_num); rw [hCard_10]; repeat' first | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.up (by with_reducible assumption) (by norm_num)) | exact SiegelOptimalBounds.Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly _ (by with_reducible assumption)) | (with_reducible first | apply SiegelOptimalBounds.Le.add | apply SiegelOptimalBounds.Le.mul | apply SiegelOptimalBounds.Le.pow | apply SiegelOptimalBounds.Le.max) | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide))
  clear hCard_10
  refine ⟨SiegelOptimalBounds.E 10 R₀, c, SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (by norm_num) _, hPolynomialIdentityIdentity_2, fun P BinaryPolynomialImpl => ⟨_, le_rfl, fun I c₀ t T₁ T₂ 𝔲 k _ y hat his hz subIsSymm rk => ?_⟩⟩
  replace hc : ((P + M + 2 * (g + r)) ^ C') ^ (C + 1) ≤ P ^ c := hc P BinaryPolynomialImpl
  have h0 := valueNonneg_2 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have z0 : ((y I.z : k) : ℂ) ≠ 0 := fun e => hz (Subtype.ext e)
  rcases h2 ℂ (fun i => y i) I.z (P + M + 2 * (g + r)) z0 (by omega) with ⟨G, Q, EvalEvalCondition, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, argInProof_3, hMulEqZero_9, mod, hdivImpl⟩
  · have submonoidInProof : 0 < G.natAbs := Int.natAbs_pos.2 EvalEvalCondition
    refine .inr (prodLeProdPowLePowLeftLe ((hW k).2.1 _ submonoidInProof) (fun O ⟨wyImpl, wz, _⟩ => ?_) ?_)
    · have a2 : O.valuation (G : ℂ) < 1 := by
        rw [e, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (IntegralClosureBounds.aevalMemAdjoin O wyImpl Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simpa only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg] using a2
    · have s2 := logLeA (a := P ^ c) submonoidInProof (by
        rw [Int.abs_eq_natAbs] at hG
        exact le_trans (by exact_mod_cast hG) (Nat.pow_le_pow_right two_pos ((Nat.le_self_pow (by omega) _).trans hc)))
      have := div_nonneg h0 P0.le
      push_cast at s2 ⊢
      linarith
  have logLeSubmodule : 2 ≤ X := by omega
  obtain ⟨addSubgroupLam, cn, hPrimeBoundMPos, hPrimeBoundMPos_2, hcnImpl⟩ := primeBound modInProof hST hBoundaryEqCanonicalHeights hH modInProof_13 modInProof_5 modInProof_4 modInProof_15 hW hP g r M m n lv (mPos lv) R₀ hB₀ hg₀ hr₀ hOneBound_23 hm₀
    (nm.le.trans hm₀) withReducibleInProof_8
  obtain ⟨MvPolynomialCardCondition_2, hWithReducible_10, hcnImpl⟩ := hcnImpl X
  have hC := hPrimeBoundMPos_2.trans hAckBound_2
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn ≤ (P : ℝ) ^ c := by
    exact_mod_cast ((Nat.pow_le_pow_right (by omega) (hC.trans (Nat.le_succ C))).trans
      (Nat.pow_le_pow_left hMulEqZero_9 _)).trans hc
  rcases hcnImpl L I c₀ t T₁ T₂ 𝔲 k y (X ^ C) T ξ ev N' ⟨logLeSubmodule, mod, hdivImpl, hR _ L _ _ X _ T ξ ev N' I t mod logLeSubmodule (up _ hcomapImpl)
    (memNonunitsIffOrGt (algebraMap k ℂ) his hPrimeBoundMPos (by omega)), z0⟩ hat
    (up _ hC) (by omega) subIsSymm rk with h | h
  · exact .inl (postCarrier h top (SiegelOptimalBounds.up (MixedSiegelBounds.R.shift (hB₀.E 66) (SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (by norm_num) _) hPolynomialIdentityIdentity_2
      ((hMulEqZero_9.trans ((Nat.le_self_pow (by omega) _).trans hc)).trans Nat.lt_two_pow_self.le) hWithReducible_10)))
  · exact .inr (prodLeProdPowLePowLeftLe h (fun O ⟨a, b, d⟩ => ⟨a, b, fun O' e l n lp hl => d O' e l n lp (lt_of_le_of_lt argInProof_3 hl)⟩)
      (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 (by omega))) top))
end OptimalSubvarieties.ThetaGaloisOrbits.K
end
