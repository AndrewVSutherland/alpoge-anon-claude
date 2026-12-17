import P.SiegelModularVarieties.ThetaValueFields.CenterInvariant
set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData HsInProof inrIdentity submoduleInProof_13)
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof SubmoduleLiftCondition IsSaturatedImpl HsImpl submoduleInProof_10)

section
variable {g M m n : ℕ} {L : Type} [Field L] [CharZero L] (G : GeneralPositionImpl g L) (T : Fin (n + 1) → L) (ξ : Fin m → L)
def valuationSubringInProof (O : ValuationSubring L) (ι : G.K T ξ →ₐ[submoduleMatrix_5 T] L) : ValuationSubring (G.K T ξ) := O.comap (ι : G.K T ξ →+* L)

theorem valuationSubringIffValuation_2 (hP : ValuationSubringComapCondition) (I : CardZModCondition g M m) (O : ValuationSubring L) (σ : L ≃ₐ[submoduleMatrix_5 T] L) (l : ℕ) (v v' : DerivationConstLinOrdCases g ℤ)
    (t : PrimrecPrimrecRelCondition g M) : ((valuationSubringInProof G T ξ O (finrankBound _ σ)).valuation (G.x T ξ I.z) < 1 ↔ O.valuation (σ (ξ I.z)) < 1) ∧
    (SubmonoidSubmoduleCondition (G.x T ξ I.ζ) (G.a T ξ) (G.b T ξ) (valuationSubringInProof G T ξ O (finrankBound _ σ)) ↔ SubmonoidSubmoduleCondition (ξ I.ζ) G.U G.U' (natDegreeNeEval_2 O σ)) ∧
    (ThetaSymplecticWitness l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) (valuationSubringInProof G T ξ O (finrankBound _ σ)) t ↔
      ThetaSymplecticWitness l v v' (ξ I.ζ) (ξ I.z) G.U G.U' (natDegreeNeEval_2 O σ) t) :=
  ⟨(hP g M _ _ (finrankBound (G.K T ξ) σ : G.K T ξ →+* L) O l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) t).1,
    (hP g M _ _ (algebraMap (G.K T ξ) L) (natDegreeNeEval_2 O σ) l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) t).2⟩

theorem valuationSubringIffValuation_3 (hP : ValuationSubringComapCondition) (I : CardZModCondition g M m) (O : ValuationSubring ℂ) {σ : L ≃ₐ[submoduleMatrix_5 T] L} {l : ℕ} {c₀ : toLexInProof g M}
    {p : submoduleInProof_26 g n m} (h : SpanIffSubringCondition G c₀ l T ξ (fun a => G.j (σ a)) p) (v v' : DerivationConstLinOrdCases g ℤ) (t : PrimrecPrimrecRelCondition g M) :
    ((valuationSubringInProof G T ξ (O.comap G.j) (finrankBound _ σ)).valuation (G.x T ξ I.z) < 1 ↔ O.valuation (p.2.2 I.z) < 1) ∧
    (SubmonoidSubmoduleCondition (G.x T ξ I.ζ) (G.a T ξ) (G.b T ξ) (valuationSubringInProof G T ξ (O.comap G.j) (finrankBound _ σ)) ↔
      SubmonoidSubmoduleCondition (p.2.2 I.ζ) (detNeAlgebraMap l c₀ (linearIndependentIff p.2)) (detNeAlgebraMap l c₀ (spanIff p.2)) O) ∧
    (ThetaSymplecticWitness l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) (valuationSubringInProof G T ξ (O.comap G.j) (finrankBound _ σ)) t ↔
      ThetaSymplecticWitness l v v' (p.2.2 I.ζ) (p.2.2 I.z) (detNeAlgebraMap l c₀ (linearIndependentIff p.2)) (detNeAlgebraMap l c₀ (spanIff p.2)) O t) := by
  have e1 : detNeAlgebraMap l c₀ (linearIndependentIff p.2) = fun a => G.j (σ (G.U a)) := funext fun a => (h.2.2.2 a).1.symm
  have e2 : detNeAlgebraMap l c₀ (spanIff p.2) = fun a => G.j (σ (G.U' a)) := funext fun a => (h.2.2.2 a).2.symm
  rw [e1, e2, h.2.1 I.z, h.2.1 I.ζ]
  exact hP g M _ _ (G.j.comp (finrankBound (G.K T ξ) σ : G.K T ξ →+* L)) O l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ)
    (G.b T ξ) t
end

theorem subIdentity_9 {α : Type} [Finite α] (P : α → Prop) : ∃ B : Finset α, ∀ a, a ∈ B ↔ P a :=
  ⟨(Set.toFinite {a | P a}).toFinset, fun _ => Set.Finite.mem_toFinset _⟩

set_option maxHeartbeats 800000 in
theorem intCard : CanonicalHeightsCondition := by
  intro intCard_5 modInProof_9 modInProof_12 conjIntCard modInProof_3 conjInProof_16 modInProof_7 modInProof_10 modInProof_6 intCard_3 modInProof_11 conjIntCard_2 conjInProof_10 hCoeffInProof_8 downInProof clsInProof_12 fixedFieldInProof modInProof_8 hJ2 hMulIdentity_10 hMap_19 g M m n lv
  classical
  have M0 : 0 < M := lv.2.1.choose_spec.1.1
  obtain ⟨c1, modInProof_9⟩ := modInProof_9 g M m n lv
  obtain ⟨c2, modInProof_12⟩ := modInProof_12 g M m n lv
  obtain ⟨c3Impl, intCard_5⟩ := intCard_5 g c2 (Fin n)
  obtain ⟨_, conjIntCard⟩ := conjIntCard g M m n lv.1 M0
  obtain ⟨_, intCard_3⟩ := intCard_3 g M m n lv
  refine ⟨(c1 + 1) * c3Impl + 1 + (c1 + 1) + M + c3Impl, ?_⟩
  intro L _ _ _ I c₀ t τ τ' S X Z T ξ ev N 𝔥 N₀ v K hD hZImpl sumBound hvImpl hN
  have logLeSubmodule := hD.two
  have finrankEqSubmodule : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  obtain ⟨MatrixCenDecData, 𝒮, Γ, ρ, hC, s, hs, s1, s2, s3Impl, s4Impl⟩ := modInProof_9 L I c₀ t τ τ' S X Z T ξ ev N hD ((finrankEqSubmodule (by omega)).trans hZImpl)
  replace hC := hC.mono (finrankEqSubmodule (Nat.le_add_right c1 1))
  have hXLeY : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨r, y, k, β, mapsToIdentity, R, hP, hG⟩ := intCard_5 (Fin m) (X ^ (c1 + 1) : ℕ) (mvPolynomialInProof_26 MatrixCenDecData) 𝒮 Γ ρ (by exact_mod_cast logLeSubmodule.trans hXLeY)
    hC.size ⟨MvPolynomial.rename (finSuccEquiv n) MatrixCenDecData, by simp [mvPolynomialInProof_26]⟩ hC.evalEqFderiv hC.hs hC.conn hC.detEqFromCols hC.four hC.valuationInProof_11
    (modInProof_12 L I c₀ S X Z T ξ ev N _ MatrixCenDecData 𝒮 Γ ρ hD.mod logLeSubmodule hXLeY hC)
  have hL := conjInProof_10 g M m n lv L I c₀ t τ τ' S X Z T ξ ev N _ MatrixCenDecData 𝒮 Γ ρ r y k β mapsToIdentity R hD hC hP
  have hκ : ∀ i, ∃ κ : submoduleAddSubmonoid g, (∃ s, 0 < s ∧ TendstoComapCondition (fun u => (β i u).2 I.z) s) → t.isLeft → κ ∈ adjoinLeSubmodule g M ∧ CoreCondition 32 κ.1 1 ∧
      ∃ b, spanBound M (sym b) c₀ ≠ 0 ∧ subfieldInProof_3 (fun u => symSubmatrix false (β i u).1) b ∧
        subfieldInProof_3 (fun u => symSubmatrix true (β i u).1) (submoduleInProof_13 κ b) := fun i => by
    by_cases h : (∃ s, 0 < s ∧ TendstoComapCondition (fun u => (β i u).2 I.z) s) ∧ t.isLeft
    · obtain ⟨κ, h1, h2⟩ := (hL i h.1).1 h.2
      exact ⟨κ, fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨1, fun a b => (h ⟨a, b⟩).elim⟩
  choose κ hκ using hκ
  have hb := hD.mod.basis
  have totalDegreeGt : ∀ i, ξ i ∈ subringInProof_12 T := fun i => aMembership_5 hD.mod.pos (hD.mod.hs i).1
  have S0 : S I.z ≠ 0 := fun e => by
    obtain ⟨Q, -, hQ⟩ := hD.div
    have : s.1 none = 0 := by
      have := finSuccEquivIdentity (fun i => val ev (T i)) 0
      rw [finSuccEquiv_zero, ← s1] at this
      rw [this, hQ, IntegralClosureBounds.algebraMapInProof_2 ev (totalDegreeGt _) (IntegralClosureBounds.aevalMemAdjoin _ totalDegreeGt Q), hD.mod.optionEquivLeftEqAeval, e, zero_mul]
    exact (hC.evalEqFderiv.mem s hs).1 (by simp [mvPolynomialInProof_16, mvPolynomialInProof_26, this])
  have x0 : ξ I.z ≠ 0 := fun e => S0 (by rw [← hD.mod.optionEquivLeftEqAeval, e, IntegralClosureBounds.valueEqZero_2])
  have hN' : (N₀ : ℝ) ≤ Real.exp (X ^ (c1 + 1) : ℕ) := by
    have a : (N₀ : ℝ) ≤ 2 ^ (X ^ (c1 + 1)) := by exact_mod_cast hN.trans (Nat.pow_le_pow_right (by norm_num) hXLeY)
    rw [← mul_one ((X ^ (c1 + 1) : ℕ) : ℝ), Real.exp_nat_mul]
    exact a.trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _)
  have s2' : sym (symSubmatrix false s.2.1) = τ := s2
  rcases hG s hs 𝔥 N₀ v K κ (s2' ▸ sumBound) hvImpl hN' with hsmImpl | ⟨mulIdentity, mulIdentity_1575, hS2SumBound, hl⟩
  · left
    rw [s2'] at hsmImpl
    obtain ⟨𝔫, a, h1, h2, h3, h4, h5⟩ := hsmImpl
    refine ⟨𝔫, a, h1, h2, h3, h4, h5.trans ?_⟩
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X)) (by omega)
  refine Or.inr ⟨MatrixCenDecData, mulIdentity, hC.nd, hC.deg.trans (finrankEqSubmodule (by omega)), mulIdentity_1575, (mulIdentityLePow logLeSubmodule hS2SumBound).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))), fun l lp lamIdentity naturalInProof_3 => ?_⟩
  have LowGenExceptionalUncurryData : M < l := lt_trans (lt_of_lt_of_le (Nat.lt_pow_self (by omega : 1 < X)) (finrankEqSubmodule (by omega))) naturalInProof_3
  have lo : Odd l := lp.odd_of_ne_two (by have := Nat.le_of_dvd M0 lv.1; omega)
  have hF : ∀ i v', (∃ s, 0 < s ∧ TendstoComapCondition (fun u => (β i u).2 I.z) s) →
      ArithmeticSubmoduleMatrixCondition K c3Impl fun γ : Γ => lam ρ l v v' (κ i) (R i) γ t := by
    intro i v' h
    rcases t with ⟨powerSeries, c₁⟩ | t
    · obtain ⟨k1Impl, k2Impl, b, -, k3⟩ := hκ i h rfl
      refine (hl l lp lamIdentity i).1 ⟨b, k3⟩ (fun e => S0 ?_) v'
      have hAevalIdentity_52 : symSubmatrix false s.2.1 ∈ SequenceOfBlowupsCondition.submoduleInProof_11 g := (hC.pts s hs).1.1
      have e2 : τ' = arithmeticActionImpl (κ i).1 τ := by
        rw [← s3Impl, ← s2', spanIff, e]
        exact ((hMulIdentity_10 g _).2 _ ((hJ2 g).2.2.2 _ _ hAevalIdentity_52).1).2.1
      obtain ⟨-, _, hk⟩ := clsInProof_12 g M lv c₀ (κ i) k1Impl fun a b => dvd_trans (by norm_num) (k2Impl a b)
      rw [← hD.mod.optionEquivLeftEqAeval, hD.ty.2.2.2.1, IntegralClosureBounds.valuationBound_11 ev (totalDegreeGt _) (totalDegreeGt _), hD.mod.optionEquivLeftEqAeval, hD.mod.optionEquivLeftEqAeval,
        (hD.loc.2.2.2.2.2 c₁).1, (hD.loc.2.2.2.2.2 c₁).2, e2, (hk τ hD.loc.1 hD.loc.2.2.1).2.1, sub_self]
    · exact (hl l lp lamIdentity i).2 ((hL i h).2 rfl)
  obtain ⟨u₀, lamGt, SubgroupConditionCondition, hO, hOrdNonneg⟩ := modInProof_6 n r y hP.pos hP.ind
  have uH := hOrdNonneg.1
  obtain ⟨q₀, hq₀⟩ := hMap_19 _ _ _ _ 𝒮 Γ hC.evalEqFderiv hC.conn.nonempty _ (hP.ne u₀ uH)
  obtain ⟨G, ok, idealEqMaximalIdeal, hφ, hσ⟩ := modInProof_3 g M m n lv L I c₀ T ξ _ MatrixCenDecData 𝒮 Γ ρ l hb totalDegreeGt hC lo _ hq₀ lamGt
  obtain ⟨evalEqZero_5, e1, -⟩ := hφ s hs
  have eT : (fun j => val evalEqZero_5 (T j)) = fun j => val ev (T j) := funext fun j =>
    (finSuccEquivIdentity (fun j => val evalEqZero_5 (T j)) j).symm.trans (by rw [← e1.1, s1, finSuccEquivIdentity])
  haveI := (intCard_3 L I c₀ S X Z T ξ ev N l G hD.mod logLeSubmodule lp.pos ok).1
  have DenArithmeticActionCondition : ∀ a, G.U a ∈ subringInProof_12 T ∧ G.U' a ∈ subringInProof_12 T := fun a => by
    have := (conjIntCard L I c₀ S X Z T ξ ev N l G hD.mod logLeSubmodule lo ok).2.1 a
    have p0 : 0 < 2 ^ g * N := mul_pos (by positivity) hD.mod.pos
    exact ⟨aMembership_5 p0 (by push_cast; exact this.1), aMembership_5 p0 (by push_cast; exact this.2)⟩
  have pMemIdeal : IntegralClosureBounds.Over (mvPolynomialInProof_8 T) (MvPolynomial.X 0) (SubgroupConditionCondition.comap G.j) := fun x => by
    have e : G.j (mvPolynomialInProof_8 T x) = mvPolynomialInProof_8 (fun i => mvPolynomialEqLam r y u₀ (finSuccEquiv n i)) x := by
      have : G.j.comp (mvPolynomialInProof_8 T) = mvPolynomialInProof_8 fun i => mvPolynomialEqLam r y u₀ (finSuccEquiv n i) := by
        refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
        have := congrFun idealEqMaximalIdeal.1 (finSuccEquiv n i)
        rw [finSuccEquivIdentity] at this
        simpa [mvPolynomialInProof_8] using this.symm
      exact DFunLike.congr_fun this x
    refine ⟨ValuationSubring.mem_comap.2 (e ▸ (hO x).1), ?_⟩
    rw [(fixedFieldInProof g M L ℂ G.j SubgroupConditionCondition l v v 0 (mvPolynomialInProof_8 T x) G.U G.U' t).1, e]
    exact (hO x).2
  have mem : ∀ i (γ : Γ), (mvPolynomialEqLam r y u₀, inrIdentity γ.1 (β i u₀)) ∈ 𝒮 := fun i γ =>
    hC.evalEqFderiv.intermediateFieldAlgebraicNumbers _ γ.2 _ ((hP.colIdentity i).2 u₀ uH)
  choose σ σa memInProof_15 using fun i (γ : Γ) => hσ _ (mem i γ) rfl
  have mul : ∀ i (x a : Γ), inrIdentity (x * a).1 (β i u₀) = inrIdentity x.1 (inrIdentity a.1 (β i u₀)) := fun i x a =>
    Prod.ext (((hJ2 _).2.2.2 a.1 _ (hC.hs _ ((hP.colIdentity i).2 u₀ uH))).2.2.2 x.1) rfl
  have eqv : ∀ i i' (a b x : Γ), finrankBound (G.K T ξ) (σ i a) = finrankBound (G.K T ξ) (σ i' b) →
      finrankBound (G.K T ξ) (σ i (x * a)) = finrankBound (G.K T ξ) (σ i' (x * b)) := fun i i' a b x e => by
    rw [finrankBoundIffCenterInvariant G T ξ (memInProof_15 _ _) (memInProof_15 _ _)] at e ⊢
    have pa := (hC.pts _ (mem i a)).1
    have pb := (hC.pts _ (mem i' b)).1
    simp only [centerInvariant, Prod.mk.injEq] at e ⊢
    rw [mul, mul, (hC.zMod_5 x _ (mem i a)).1, (hC.zMod_5 x _ (mem i a)).2, (hC.zMod_5 x _ (mem i' b)).1,
      (hC.zMod_5 x _ (mem i' b)).2]
    exact ⟨e.1, arithmeticActionIdentity_48 clsInProof_12 lv (hC.st _ _) lp.pos pa.1 pa.2.2.1 pb.1 pb.2.2.1 e.2.1,
      arithmeticActionIdentity_48 clsInProof_12 lv (hC.st _ _) lp.pos pa.2.1 pa.2.2.2.1 pb.2.1 pb.2.2.2.1 e.2.2⟩
  obtain ⟨H, H1, H2, H3Impl⟩ := normalMemCoreCondition ρ (32 * l ^ 2 * M ^ 2) (by have := lp.pos; positivity)
  have hEvalIdentityIdentity : ∀ i (a : Γ), ∀ h ∈ H, finrankBound (G.K T ξ) (σ i (h * a)) = finrankBound (G.K T ξ) (σ i a) := fun i a h hh => by
    rw [finrankBoundIffCenterInvariant G T ξ (memInProof_15 _ _) (memInProof_15 _ _)]
    have pa := (hC.pts _ (mem i a)).1
    simp only [centerInvariant, Prod.mk.injEq]
    rw [mul, (hC.zMod_5 h _ (mem i a)).1, (hC.zMod_5 h _ (mem i a)).2]
    obtain ⟨-, _, a1⟩ := clsInProof_12 g M lv c₀ _ (hC.st false h).1 (hC.st false h).2
    obtain ⟨-, _, a2⟩ := clsInProof_12 g M lv c₀ _ (hC.st true h).1 (hC.st true h).2
    exact ⟨rfl, ((a1 _ pa.1 pa.2.2.1).2.2 l lp.pos).2 (H3Impl h hh _), ((a2 _ pa.2.1 pa.2.2.2.1).2.2 l lp.pos).2 (H3Impl h hh _)⟩
  obtain ⟨I₀, hI⟩ := subIdentity_9 fun ι : G.K T ξ →ₐ[submoduleMatrix_5 T] L =>
    ∃ σ : L ≃ₐ[submoduleMatrix_5 T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = finrankBound _ σ
  have hI' : (⋃ i, Set.range fun γ => finrankBound (G.K T ξ) (σ i γ)) = I₀ := by
    ext ι
    rw [Finset.mem_coe, hI, Set.mem_iUnion]
    constructor
    · rintro ⟨i, γ, rfl⟩; exact ⟨_, σa i γ, rfl⟩
    · rintro ⟨s', h1, rfl⟩
      obtain ⟨⟨w, q⟩, hp, up⟩ := conjInProof_16 g M m n lv L I c₀ T ξ _ MatrixCenDecData 𝒮 Γ ρ l G hb totalDegreeGt DenArithmeticActionCondition hC lp.pos ok hφ s' h1
      obtain rfl : mvPolynomialEqLam r y u₀ = w := idealEqMaximalIdeal.1.trans (by simpa only [IntegralClosureBounds.commutesSubgroupEquivEq] using up.1.symm)
      obtain ⟨β', b1Impl, rfl⟩ := hP.finrankBound_3 u₀ uH q hp
      obtain ⟨i, γ, hγ, e⟩ := hP.all β' b1Impl
      exact ⟨i, ⟨γ, hγ⟩, (finrankBoundIffCenterInvariant G T ξ (memInProof_15 _ _) up).2 (by rw [e u₀ uH])⟩
  obtain ⟨hcoordEach, NumberFieldLamCondition⟩ := modInProof_7 n L T hb (G.K T ξ) _ I₀ pMemIdeal hI
  have z0 : ∀ i, (β i u₀).2 I.z ≠ 0 := fun i => by
    have : (β i u₀).2 I.z = _ := (memInProof_15 i 1).2.1 I.z
    rw [this]; simpa using x0
  have hTendstoInMeasureGtAtTop : ∀ i, SubgroupConditionCondition.valuation ((β i u₀).2 I.z) < 1 → ∃ s, 0 < s ∧ TendstoComapCondition (fun u => (β i u).2 I.z) s := fun i h => by
    have algebraicIndependentElim := (conjIntCard_2 g M m n lv L I c₀ T ξ _ MatrixCenDecData 𝒮 Γ ρ r y (β i) hb totalDegreeGt hC (hP.colIdentity i)).1 I.z
    obtain ⟨s, -, h2⟩ := modInProof_10 _ r y _ algebraicIndependentElim ⟨u₀, uH, z0 i⟩
    refine ⟨s, not_le.1 fun h3 => ?_, h2⟩
    have := (hOrdNonneg.2.2 _ _ _ _ (analyticOnNhdConstPolynomialGt r y).1 algebraicIndependentElim (analyticOnNhdConstPolynomialGt r y).2 h2).2 h3
    rw [map_one] at this
    exact absurd h (not_lt.2 this)
  have colIdentityReplace := fun i (γ : Γ) v' (h : SubgroupConditionCondition.valuation ((β i u₀).2 I.z) < 1) =>
    modInProof_8 g M m n lv L I c₀ t X T ξ _ MatrixCenDecData 𝒮 Γ ρ r y (β i) (mapsToIdentity i) l (R i) γ (κ i) u₀ SubgroupConditionCondition v v' hb totalDegreeGt hD.ty x0 hC (hP.colIdentity i)
      hOrdNonneg (z0 i) lp LowGenExceptionalUncurryData (hP.mapsToIdentity i).1 (hP.mapsToIdentity i).2.2 (hP.aevalIdentity i false).1 (hP.aevalIdentity i false).2 (hκ i (hTendstoInMeasureGtAtTop i h))
  refine ⟨G, evalEqZero_5, SubgroupConditionCondition.comap G.j, { hD with mod := { hD.mod with
      optionEquivLeftEqAeval := fun i => by rw [← e1.2.1 i, s4Impl]
      indep := by rw [eT]; exact hD.mod.indep } }, ok, by rw [← s2, ← s3Impl]; exact e1.2.2,
    modInProof_11 g M m n lv L I c₀ t τ τ' S X Z T ξ ev N _ MatrixCenDecData 𝒮 Γ ρ l G hD hC lp lo ok, pMemIdeal, fun tendstoGtCoeff s' h => ?_, fun v' => ?_⟩
  · obtain ⟨ι, h1, h2⟩ := hcoordEach (finrankBound _ s')
    have e : valuationSubringInProof G T ξ (SubgroupConditionCondition.comap G.j) (finrankBound _ s') = valuationSubringInProof G T ξ (SubgroupConditionCondition.comap G.j) ι := ValuationSubring.ext _ _ h2
    have a := valuationSubringIffValuation_2 G T ξ fixedFieldInProof I (SubgroupConditionCondition.comap G.j) s' l v v t
    rw [← Finset.mem_coe, ← hI', Set.mem_iUnion] at h1
    obtain ⟨i, γ, rfl⟩ := h1
    have b := valuationSubringIffValuation_3 G T ξ fixedFieldInProof I SubgroupConditionCondition (memInProof_15 i γ) v v t
    rw [e] at a
    exact a.2.1.1 (b.2.1.2 ((colIdentityReplace i γ v (b.1.1 (a.1.2 h))).1 tendstoGtCoeff))
  · obtain ⟨B, hB⟩ := subIdentity_9 fun ι : G.K T ξ →ₐ[submoduleMatrix_5 T] L =>
      (valuationSubringInProof G T ξ (SubgroupConditionCondition.comap G.j) ι).valuation (G.x T ξ I.z) < 1 ∧
        ThetaSymplecticWitness l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) (valuationSubringInProof G T ξ (SubgroupConditionCondition.comap G.j) ι) t
    have sat : IsSaturatedImpl (SubgroupConditionCondition.comap G.j) B := fun ι h ι' h2 => by
      have e : valuationSubringInProof G T ξ (SubgroupConditionCondition.comap G.j) ι = valuationSubringInProof G T ξ (SubgroupConditionCondition.comap G.j) ι' := ValuationSubring.ext _ _ h2
      rw [hB] at h ⊢
      rwa [← e]
    refine ⟨B, ?_, sat, fun s' h1 h2 => ?_⟩
    · have u := downInProof _ k K c3Impl (fun i => Set.range fun γ => finrankBound (G.K T ξ) (σ i γ)) B (fun i i' => ?_) fun i => ?_
      · rw [hI', ← Finset.coe_inter, Set.ncard_coe_finset, Set.ncard_coe_finset] at u
        have f := NumberFieldLamCondition B sat
        have pos : 0 < I₀.card := Finset.card_pos.2 ⟨_, (hI _).2 ⟨1, fun _ _ => rfl, rfl⟩⟩
        refine le_trans (Nat.le_of_mul_le_mul_right ?_ pos) (Nat.mul_le_mul_right _ (by omega : c3Impl ≤ _))
        calc B.card * K * I₀.card = B.card * I₀.card * K := by ring
          _ = (B ∩ I₀).card * K * Module.finrank (submoduleMatrix_5 T) (G.K T ξ) := by rw [f]; ring
          _ ≤ c3Impl * I₀.card * Module.finrank (submoduleMatrix_5 T) (G.K T ξ) := Nat.mul_le_mul_right _ u
          _ = _ := by ring
      · rw [or_iff_not_imp_right, Set.not_disjoint_iff]
        rintro ⟨_, ⟨a, rfl⟩, b, e⟩
        ext ι
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨x * a⁻¹ * b, by simpa using eqv i' i b a (x * a⁻¹) e⟩
        · rintro ⟨x, rfl⟩
          exact ⟨x * b⁻¹ * a, by simpa using eqv i i' a b (x * b⁻¹) e.symm⟩
      · by_cases h : SubgroupConditionCondition.valuation ((β i u₀).2 I.z) < 1
        · exact hCoeffInProof_8 Γ _ (fun γ => finrankBound (G.K T ξ) (σ i γ)) (fun γ => lam ρ l v v' (κ i) (R i) γ t) B K c3Impl H (eqv i i) (hEvalIdentityIdentity i) (fun a ha => (colIdentityReplace i a v' h).2
            ((valuationSubringIffValuation_3 G T ξ fixedFieldInProof I SubgroupConditionCondition (memInProof_15 i a) v v' t).2.2.1 ((hB _).1 ha).2)) (hF i v' (hTendstoInMeasureGtAtTop i h))
        · have : ((B : Set _) ∩ Set.range fun γ => finrankBound (G.K T ξ) (σ i γ)) = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            rintro _ ⟨h1, a, rfl⟩
            exact h ((valuationSubringIffValuation_3 G T ξ fixedFieldInProof I SubgroupConditionCondition (memInProof_15 i a) v v' t).1.1 ((hB _).1 h1).1)
          rw [this]; simp
    · have a := valuationSubringIffValuation_2 G T ξ fixedFieldInProof I (SubgroupConditionCondition.comap G.j) s' l v v' t
      exact (hB _).2 ⟨a.1.2 h1, a.2.2.2 h2⟩
end SiegelModularVarieties.GaloisOrbitLemmas
