import P.SiegelThetaBounds.ThetaCharacteristics.Subring
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ThetaGaloisOrbits.subgroupInProof_6
open Matrix Complex SiegelModularVarieties Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData HsInProof inrIdentity submoduleInProof_13)
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof SubmoduleLiftCondition IsSaturatedImpl HsImpl submoduleInProof_10)
open SiegelModularVarieties.GaloisOrbitLemmas (LtImpl aevalIdentity_2 matrixInProof_49 CardSubalgebraCondition Dv Bd CardNatAbsCondition mvPolynomialInProof_16 mvPolynomialInProof_26 padicIntDistinct CardInrIdentityCondition AnalyticOnNhdSubfieldCondition mvPolynomialEqLam ArithmeticSubmoduleMatrixCondition finrankBound AnalyticOnNhdPolynomialCondition TendstoComapCondition ValuationLamCondition finSuccEquivIdentity aMembership_5)
variable {g r M m n : ℕ}

theorem arithmeticActionIdentity_149 (hA : SubgroupCoreConditionCondition_2) (lw : Lw g M) {c₀ : toLexInProof g M} {γ : submoduleAddSubmonoid (g + r)} (hγ : mvPolynomialInProof_2 M γ) {l : ℕ} (hl : 0 < l)
    {T T' : Pt (g + r)} (h : T ∈ detEqUniv g r) (h0 : OptimalSubvarieties.co M T (none, c₀) ≠ 0) (h' : T' ∈ detEqUniv g r)
    (h0Impl : OptimalSubvarieties.co M T' (none, c₀) ≠ 0) (e : ∀ a, submoduleInProof_39 l a → mulNotMemNonunits l c₀ T a = mulNotMemNonunits l c₀ T' a) (b : LtImpl (g + r)) (hb : submoduleInProof_39 l b) :
    mulNotMemNonunits l c₀ (arithmeticActionImpl γ.1 T) b = mulNotMemNonunits l c₀ (arithmeticActionImpl γ.1 T') b := by
  obtain ⟨-, -, k, hk⟩ := hA g r M lw c₀ γ hγ.1 fun a b => dvd_trans (by norm_num) (hγ.2 a b)
  have e0 : γ.1 *ᵥ ((γ⁻¹).1 *ᵥ b) = b := by
    rw [mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, one_mulVec]
  have a1 := (hk T h h0 l hl).1 ((γ⁻¹).1 *ᵥ b)
  have a2 := (hk T' h' h0Impl l hl).1 ((γ⁻¹).1 *ᵥ b)
  rw [e _ ((submoduleIff_41 hA lw hγ).1 (by rwa [e0])), a2, e0] at a1
  exact (mul_left_cancel₀ (pow_ne_zero _ (Complex.exp_ne_zero _)) a1).symm

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] {I : submoduleSubmoduleZMod g r M m} {c₀ : toLexInProof g M} {T : Fin (n + 1) → 𝕃} {ξ : Fin m → 𝕃}
  {c Y : ℕ} {MatrixCenDecData : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (submoduleAddSubmonoid (subgroupEquiv g r))}
  {ρ : Bool → Γ →* submoduleAddSubmonoid (g + r)} {G : subgroupInProof_3 g r 𝕃} {l k : ℕ} {w : Option (Fin n) → ℂ} {q : Fin k → ZModTailDistSigData (subgroupEquiv g r) (Fin m)}
  {σ : Fin k → Γ → 𝕃 ≃ₐ[submoduleMatrix_5 T] 𝕃}
theorem rangeBound_58 (withReducibleInProof_5 : SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition) (matrixIdentity_5 : LieCondition) (hA : SubgroupCoreConditionCondition_2) (hCoeffInProof_8 : SiegelModularVarieties.GaloisOrbitLemmas.LamSubgroupCondition) (downInProof : SiegelModularVarieties.GaloisOrbitLemmas.DisjointNcardCondition) (lw : Lw g M)
    (C : CastCharZeroIntegerData I c₀ T ξ c Y MatrixCenDecData 𝒮 Γ ρ) (hl : 0 < l) [FiniteDimensional (submoduleMatrix_5 T) (G.K l T ξ)] (hq : ∀ i, (w, q i) ∈ 𝒮)
    (polynomialMvPolynomial_3 : ∀ i γ, subringInProof_34 G c₀ ξ l (σ i γ) (inrIdentity γ.1 (q i))) (B : Set (G.K l T ξ →ₐ[submoduleMatrix_5 T] 𝕃)) {K c' : ℕ}
    (hB : ∀ i, ArithmeticSubmoduleMatrixCondition K c' fun γ => finrankBound (G.K l T ξ) (σ i γ) ∈ B) :
    (B ∩ ⋃ i, Set.range fun γ => finrankBound (G.K l T ξ) (σ i γ)).ncard * K ≤
      c' * (⋃ i, Set.range fun γ => finrankBound (G.K l T ξ) (σ i γ)).ncard := by
  have M0 := mPos lw
  have mem : ∀ i (γ : Γ), (w, inrIdentity γ.1 (q i)) ∈ 𝒮 := fun i γ => C.comapIffValuation.evalEqFderiv.intermediateFieldAlgebraicNumbers _ γ.2 _ (hq i)
  have mul : ∀ i (x a : Γ) j, tj j (inrIdentity (x * a).1 (q i)).1 = arithmeticActionImpl (ρ j x).1 (tj j (inrIdentity a.1 (q i)).1) := fun i x a j =>
    (congrArg (fun y : ZModTailDistSigData (subgroupEquiv g r) (Fin m) => tj j y.1) (mulIdentity_33 withReducibleInProof_5 C x a (hq i))).trans (inrIdentityEqArithmeticAction withReducibleInProof_5 matrixIdentity_5 C x (mem i a) j)
  have eqv : ∀ i i' (a b x : Γ), finrankBound (G.K l T ξ) (σ i a) = finrankBound (G.K l T ξ) (σ i' b) →
      finrankBound (G.K l T ξ) (σ i (x * a)) = finrankBound (G.K l T ξ) (σ i' (x * b)) := fun i i' a b x e => by
    rw [valuationEqOne_14 (polynomialMvPolynomial_3 _ _) (polynomialMvPolynomial_3 _ _)] at e ⊢
    refine ⟨e.1, fun j y hy => ?_⟩
    rw [mul, mul]
    exact arithmeticActionIdentity_149 hA lw (C.st j x) hl (condDistinct C j (mem i a)).1 (condDistinct C j (mem i a)).2.1 (condDistinct C j (mem i' b)).1
      (condDistinct C j (mem i' b)).2.1 (e.2 j) y hy
  obtain ⟨H, H1, H2, H3Impl⟩ := SiegelModularVarieties.GaloisOrbitLemmas.normalMemCoreCondition ρ (32 * l ^ 2 * M ^ 2) (by positivity)
  refine downInProof _ k K c' (fun i => Set.range fun γ => finrankBound (G.K l T ξ) (σ i γ)) B (fun i i' => ?_) fun i =>
    hCoeffInProof_8 Γ _ (fun γ => finrankBound (G.K l T ξ) (σ i γ)) _ B K c' H (eqv i i) (fun a h hh => ?_) (fun _ h => h) (hB i)
  · rw [or_iff_not_imp_right, Set.not_disjoint_iff]
    rintro ⟨_, ⟨a, rfl⟩, b, e⟩
    ext ι
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x * a⁻¹ * b, by simpa using eqv i' i b a (x * a⁻¹) e⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x * b⁻¹ * a, by simpa using eqv i i' a b (x * b⁻¹) e.symm⟩
  · refine (valuationEqOne_14 (polynomialMvPolynomial_3 _ _) (polynomialMvPolynomial_3 _ _)).2 ⟨rfl, fun j y _ => ?_⟩
    obtain ⟨-, -, _, a1⟩ := hA g r M lw c₀ _ (C.st j h).1 (coreConditionCoeffMembership C j h)
    rw [mul]
    exact congrFun ((a1 _ (condDistinct C j (mem i a)).1 (condDistinct C j (mem i a)).2.1 l hl).2 (H3Impl h hh j)) y
end

set_option maxHeartbeats 800000 in
theorem oddCondition (withReducibleInProof_5 : SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition) (matrixIdentity_5 : LieCondition) (hMap_19 : SequenceOfBlowupsCondition.MatrixIntermediateFieldCondition_3) : OddCondition_3 := by
  intro intCard_5 modInProof_9 conjIntCard modInProof_11 modInProof_3 conjInProof_10 modInProof_8 hA modInProof_7 modInProof_10 modInProof_6 hCoeffInProof_8 downInProof g r M m n lw
  classical
  have M0 := mPos lw
  obtain ⟨C', c1, modInProof_9⟩ := modInProof_9 g r M m n lw
  obtain ⟨c3Impl, intCard_5⟩ := intCard_5 g r M c1 (Fin n)
  obtain ⟨cH, conjIntCard⟩ := conjIntCard g r M m n lw
  refine ⟨C', (c1 + 1) * c3Impl + 1 + (c1 + 1) + M + c3Impl + 1, fun X => ?_⟩
  by_cases logLeSubmodule : 2 ≤ X
  swap
  · exact ⟨0, fun 𝕃 _ _ _ I c₀ t T₁ T₂ S Z T ξ ev N 𝔲 K hD => (logLeSubmodule hD.two).elim⟩
  have finrankEqSubmodule : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  have hXLeY : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨B₀, intCard_5⟩ := intCard_5 (X ^ (c1 + 1)) (logLeSubmodule.trans hXLeY)
  refine ⟨B₀, fun 𝕃 _ _ _ I c₀ t T₁ T₂ S Z T ξ ev N 𝔲 K hD isIntegralInProof_181 hZImpl hu hrk => ?_⟩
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
