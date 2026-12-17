import P.SiegelThetaBounds.ThetaNullValues.RedOneLeTwo
import P.SiegelThetaBounds.ThetaNullValues.ContainsSpecialLinearCharZero
import P.SiegelThetaBounds.ThetaNullValues.ContainsSpecialLinearNumberField
import P.SiegelThetaBounds.ThetaNullValues.BinaryPolynomialIsAlgClosedCondition
import P.SiegelThetaBounds.ThetaNullValues.SubringSubCondition
import P.SiegelThetaBounds.ThetaNullValues.IdealMvPolynomialCondition
import P.SiegelModularVarieties.ThetaValueFields.ValuationSubring
import P.SiegelThetaBounds.ThetaNullValues.SubmoduleZMod
import P.SiegelThetaBounds.ThetaNullValues.AMemT
import P.SiegelThetaBounds.ThetaNullValues.OrdLogHeight
import P.SiegelThetaBounds.ThetaNullValues.ConstGood
import P.SiegelThetaBounds.ThetaNullValues.HeightLeFinrank
set_option autoImplicit false
noncomputable section
attribute [local irreducible] SiegelOptimalBounds.E
section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex Filter Topology
open SiegelModularVarieties.SequenceOfBlowupsCondition (submoduleInProof_9 sym inrIdentitySubmodule ZModTailDistSigData MvPolynomialSubgroupMemZeroLocusData HsInProof inrIdentity submoduleInProof_13)
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof SubmoduleLiftCondition IsSaturatedImpl HsImpl submoduleInProof_10)
set_option maxHeartbeats 800000 in
theorem intCardMap : IdealMvPolynomialCondition_13 → SubringContainsSpecialLinear_10 → SubringConditionMvPolynomial → CharZeroIsAlgClosedCondition_23 → SubringCharZeroCondition_3 → AddSubgroupRowCondition → CharZeroIsAlgClosedCondition_8 → AlgebraicIndependentValuation → AlgebraicIndependentValuation_2 → BinaryPolynomialIsAlgClosedCondition → SubringCharZeroCondition_6 → SubringCharZeroCondition_5 → SubringCharZeroCondition_2 → LamSubgroupCondition → DisjointNcardCondition →
    SubringCoreConditionCondition → ValuationSubringComapCondition → SubringCharZeroCondition_7 → SequenceOfBlowupsCondition.NumberFieldIsCMCondition → SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition → SequenceOfBlowupsCondition.MatrixIntermediateFieldCondition_3 → SubringContainsSpecialLinear_5 := by
  intro intCard_5 modInProof_9 modInProof_12 conjIntCard modInProof_3 conjInProof_16 modInProof_7 modInProof_10 modInProof_6 intCard_3 modInProof_11 conjIntCard_2 conjInProof_10 hCoeffInProof_8 downInProof clsInProof_12 fixedFieldInProof modInProof_8 hJ2 hMulIdentity_10 hMap_19 g M m n lv R₀ hR hnGe hm₀ hn₀
  classical
  have M0 : 0 < M := lv.2.1.choose_spec.1.1
  obtain ⟨c1, b₁, modInProof_9⟩ := modInProof_9 g M m n lv R₀ hR hnGe hm₀ hn₀
  obtain ⟨c2, b₂, modInProof_12⟩ := modInProof_12 g M m n lv R₀ hR hnGe hm₀ hn₀
  obtain ⟨c3Impl, b₃, intCard_5⟩ := intCard_5 g c2 (Fin n) _ (hR.E 5) (SiegelOptimalBounds.cardLeMinpoly 5 hnGe.1.subalgebraBound_2) b₂ (SiegelOptimalBounds.cardLeMinpoly 5 ((Fintype.card_fin n).trans_le hn₀))
  rw [SiegelOptimalBounds.addIdentity_3] at b₃
  obtain ⟨_, conjIntCard⟩ := conjIntCard g M m n lv.1 M0
  obtain ⟨_, intCard_3⟩ := intCard_3 g M m n lv
  refine ⟨(c1 + 1) * c3Impl + 1 + (c1 + 1) + M + c3Impl, (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 17) b₁)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 17) b₃)
    have b2Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 17 hnGe.1.le.1)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 17) hR ?_)
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible exact b2Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), ?_⟩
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
end

section
namespace SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition
open Matrix Complex
open SiegelModularVarieties.IntegralClosureBounds (subringInProof_15 subringInProof_12 submoduleMatrix_5 val mvPolynomialInProof_8 ModelInProof SubmoduleLiftCondition IsSaturatedImpl HsImpl submoduleInProof_10)
open SiegelModularVarieties.MumfordTateBounds (snocLast subalgebraInProof DerivationMvPolynomialCondition)
set_option maxHeartbeats 1600000 in
theorem nLePow_9 (n c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg R₀ : ℕ) (hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀) (normIff : n ≤ R₀) (toAffineIdentity_11 : c2 ≤ R₀) (toAffineIdentity : c3Impl ≤ R₀) (toAffineIdentity_8 : ofNatCond ≤ R₀) (hLe_148 : ofNatCond_2 ≤ R₀) (toAffineIdentity_12 : dvdRflAlg ≤ R₀) :
    ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 1 R₀ ∧ ∀ X, 2 ≤ X → ∀ l N, l ≤ submoduleZMod_11 n c2 X ^ dvdRflAlg → N ≤ (X + l) ^ ofNatCond →
    submoduleZMod_2 n c2 ofNatCond_2 X l ((X + l) ^ c3Impl) N ≤ X ^ c := by
  have hR₁ : SiegelOptimalBounds.addSubgroupInProof_6 _ (submoduleZMod_10 n) := ((SiegelOptimalBounds.addSubgroupInProof_6.const _).mul SiegelOptimalBounds.addSubgroupInProof_6.idImpl).mul SiegelOptimalBounds.addSubgroupInProof_6.idImpl
  have hK : SiegelOptimalBounds.addSubgroupInProof_6 _ (submoduleZMod_8 n c2) := ((SiegelOptimalBounds.addSubgroupInProof_6.const _).mul (hR₁.mul (((SiegelOptimalBounds.addSubgroupInProof_6.const (n + 4)).add
    (((SiegelOptimalBounds.addSubgroupInProof_6.idImpl.pow c2).add (SiegelOptimalBounds.addSubgroupInProof_6.const 1)).mul hR₁)).pow n))).add (SiegelOptimalBounds.addSubgroupInProof_6.const 1)
  have hY : SiegelOptimalBounds.addSubgroupInProof_6 _ (submoduleZMod_11 n c2) := (((SiegelOptimalBounds.addSubgroupInProof_6.idImpl.add hK).pow c2).add (SiegelOptimalBounds.addSubgroupInProof_6.idImpl.pow c2)).add SiegelOptimalBounds.addSubgroupInProof_6.idImpl
  have hl : SiegelOptimalBounds.addSubgroupInProof_6 _ (fun X => submoduleZMod_11 n c2 X ^ dvdRflAlg) := hY.pow dvdRflAlg
  have hW := (SiegelOptimalBounds.addSubgroupInProof_6.idImpl.add hl).pow c3Impl
  have hN := (SiegelOptimalBounds.addSubgroupInProof_6.idImpl.add hl).pow ofNatCond
  have hE := ((((hW.add hN).add (hN.mul hW)).add ((hN.mul hW).mul hR₁)).add (SiegelOptimalBounds.addSubgroupInProof_6.const 2)).pow ofNatCond_2
  have hD := (SiegelOptimalBounds.addSubgroupInProof_6.const (n + 3)).mul (hN.mul hW)
  obtain ⟨c, e₁, hc⟩ := SiegelOptimalBounds.addSubgroupInProof_6.ex <| (((hN.mul hD).add (hN.mul (hE.add (SiegelOptimalBounds.addSubgroupInProof_6.const 1)))).add
    (((SiegelOptimalBounds.addSubgroupInProof_6.idImpl.mul (hE.add (SiegelOptimalBounds.addSubgroupInProof_6.idImpl.mul hD))).add SiegelOptimalBounds.addSubgroupInProof_6.idImpl).add hl)).add (SiegelOptimalBounds.addSubgroupInProof_6.idImpl.pow c2)
  refine ⟨c, (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 normIff)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 toAffineIdentity_11)
    have b2Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 toAffineIdentity)
    have b3Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 toAffineIdentity_8)
    have b4Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 hLe_148)
    have pointSubmoduleLePow := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 toAffineIdentity_12)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible exact b2Impl _
      | with_reducible exact b3Impl _
      | with_reducible exact b4Impl _
      | with_reducible exact pointSubmoduleLePow _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), fun X hX l N h1 h2 => le_trans ?_ (hc X hX)⟩
  have h3 : N ≤ (X + submoduleZMod_11 n c2 X ^ dvdRflAlg) ^ ofNatCond := h2.trans (by gcongr)
  have h4 : (X + l) ^ c3Impl ≤ (X + submoduleZMod_11 n c2 X ^ dvdRflAlg) ^ c3Impl := by gcongr
  generalize (X + l) ^ c3Impl = W at h4
  unfold submoduleZMod_2 submoduleZMod
  beta_reduce
  gcongr
theorem primeBound (modInProof : IntegralClosureBounds.ContainsSpecialLinearCharZero_3) (hST : IntegralClosureBounds.CharZeroIsAlgClosedCondition_4) (hBoundaryEqCanonicalHeights : SubringContainsSpecialLinear_5) (hH : ContainsSpecialLinearCharZero_11) (hD : BinaryPolynomialIsAlgClosedCondition_2) (modInProof_13 : SubringCharZeroCondition_8) (modInProof_5 : SubalgebraIsTranscendenceBasis) (modInProof_4 : FiniteDimensionalFinrankCondition_2)
    (modInProof_14 : NumberFieldIsAlgebraicCondition) (hP : ContainsSpecialLinearMulIdentity) (g M m n : ℕ) (lv : subringInProof g M) (R₀ : ℕ) (hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀) (hnGe : SiegelOptimalBounds.ValuationConditionSubringCondition_3 g M R₀)
    (hm₀ : m ≤ R₀) (hn₀ : n ≤ R₀) : ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 21 R₀ ∧ ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (I : CardZModCondition g M m) (c₀ : toLexInProof g M) (t : PrimrecPrimrecRelCondition g M) (τ τ' : Pt g) (k : snocLast) [NumberField k] (y : Fin m → k) (X Z : ℕ)
    (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : subringInProof_12 T →+* ℂ) (N : ℕ) (𝔥 : Lie g) (N₀ : ℕ) (v : DerivationConstLinOrdCases g ℤ)
    (v' : ℕ → DerivationConstLinOrdCases g ℤ) (𝒬 : Finset ℕ), CardSubMembershipCondition I c₀ t τ τ' (fun i => y i) X Z T ξ ev N → X ^ c ≤ Z → y I.z ≠ 0 →
    LieValuationPrimesCondition_3 𝔥 τ → AddSubmonoidFormIsHomogeneousData 𝔥 N₀ v → Module.finrank ℚ k ≤ X → N₀ ≤ 2 ^ X →
    (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
      w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → X < l →
        l ≠ p → subalgebraInProof_6 l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (detNeAlgebraMap l c₀ τ) (detNeAlgebraMap l c₀ τ') O t) →
    MatrixDerivationCondition τ (X ^ c) ∨
      ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / X + X ^ c := by
  classical
  obtain ⟨c2, b₂, hBoundaryEqCanonicalHeights⟩ := hBoundaryEqCanonicalHeights g M m n lv R₀ hR hnGe hm₀ hn₀
  obtain ⟨c3Impl, b₃, hH⟩ := hH g M m n lv.1 (mPos_2 lv) R₀ hR hnGe.1.subalgebraBound_2 hnGe.1.le.1 hm₀ hn₀
  obtain ⟨ofNatCond, b₄, hD⟩ := hD g M m n lv R₀ hR hnGe hm₀ hn₀
  obtain ⟨ofNatCond_2, hLe_60, modInProof⟩ := modInProof n R₀ hR hn₀
  obtain ⟨dvdRflAlg, b₆, hP⟩ := hP R₀ hR
  obtain ⟨c, hPowEqPowLeOne, hc⟩ := nLePow_9 n c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg _ (hR.E 20) (SiegelOptimalBounds.cardLeMinpoly 20 hn₀) b₂ (SiegelOptimalBounds.up b₃) (SiegelOptimalBounds.up b₄) (SiegelOptimalBounds.up hLe_60) (SiegelOptimalBounds.up b₆)
  rw [SiegelOptimalBounds.addIdentity_3] at hPowEqPowLeOne
  refine ⟨c, hPowEqPowLeOne, fun L _ _ _ I c₀ t τ τ' k _ y X Z T ξ ev N 𝔥 N₀ v v' 𝒬 hd hZImpl hz sumBound hpr hk hN₀ hQ => ?_⟩
  clear b₂ b₃ b₄ hLe_60 b₆ hPowEqPowLeOne
  have logLeSubmodule := hd.two
  have hc2Impl : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X logLeSubmodule 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases hBoundaryEqCanonicalHeights L I c₀ t τ τ' _ X Z T ξ ev N 𝔥 N₀ v (submoduleZMod_8 n c2 X) hd (hc2Impl.trans hZImpl) sumBound hpr hN₀ with
    h | ⟨J, mulIdentity, hJImpl, hJdImpl, mulIdentity_1575, hMulIdentityEqSqrt, hl⟩
  · exact .inl (sizeInProof_2 h (by exact_mod_cast hc2Impl))
  right
  obtain ⟨l, lp, charpolyCarrier, naturalInProof_2, lamIdentity⟩ := hP (submoduleZMod_11 n c2 X) mulIdentity (logLeSubmodule.trans (Nat.le_add_left _ _)) mulIdentity_1575
    (hMulIdentityEqSqrt.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have hExpIdentityIdentity : X < l := lt_of_le_of_lt (Nat.le_add_left _ _) charpolyCarrier
  obtain ⟨G, evalEqZero_5, O, hd', ok, hto, sep, pMemIdeal, hex, hB⟩ := hl l lp lamIdentity
    (lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) charpolyCarrier)
  obtain ⟨B, hBc, sat, hB⟩ := hB (v' l)
  have odd : Odd l := lp.odd_of_ne_two (by omega)
  obtain ⟨-, -, κ, _, x, hκ, hK, hx⟩ := hH L I c₀ _ X Z T ξ evalEqZero_5 N l G hd'.mod logLeSubmodule odd ok
  obtain ⟨fd, hN⟩ := hD L I c₀ _ X Z T ξ evalEqZero_5 N l G hd'.mod logLeSubmodule lp.pos ok
  have hF := hc X logLeSubmodule l _ naturalInProof_2 hN
  have inlInr_2 : 0 < Module.finrank (submoduleMatrix_5 T) (G.K T ξ) := Module.finrank_pos
  have submoduleInProof_24 : 0 < (X + l) ^ c3Impl := pow_pos (by omega) _
  have RowSideCondition : X ^ c3Impl ≤ (X + l) ^ c3Impl := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  obtain ⟨ψ, castAddEqEval, hψ, hAlgebraMapIdentity_18⟩ := modInProof L T hd'.mod.basis κ x ((X + l) ^ c3Impl) (X ^ c2) _ _ _ J O (G.K T ξ) B hK rfl
    (hκ.trans Nat.lt_two_pow_self.le) (fun i => (hx i).mono RowSideCondition (pow_le_pow_right₀ one_le_two RowSideCondition)) hJImpl hJdImpl sep pMemIdeal sat
    (powStrictBound_5 inlInr_2 submoduleInProof_24 hBc)
  have hdegImpl : IntegralClosureBounds.asIdealEqP T (ψ : L) ≤ Module.finrank (submoduleMatrix_5 T) (G.K T ξ) := finrankPos _ ψ
  generalize Module.finrank (submoduleMatrix_5 T) (G.K T ξ) = N₁ at hF inlInr_2 hψ hAlgebraMapIdentity_18 hdegImpl
  generalize (X + l) ^ c3Impl = W at hF submoduleInProof_24 hψ hAlgebraMapIdentity_18
  have eD : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have mulBoundInProof_3 : N₁ * W * submoduleZMod_10 n X = X * ((n + 3) * (N₁ * W)) * X := by unfold submoduleZMod_10; ring
  rw [eD] at hψ
  change HsImpl T (ψ : L) _ (2 ^ submoduleZMod n ofNatCond_2 X W N₁) at hψ
  rw [mulBoundInProof_3] at hAlgebraMapIdentity_18
  unfold submoduleZMod_2 at hF
  have D0Impl : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ hAlgebraMapIdentity_18 D0Impl
  generalize submoduleZMod n ofNatCond_2 X W N₁ = E at hF hψ
  have x0 : val evalEqZero_5 (ψ : L) ≠ 0 := fun e => castAddEqEval (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ evalEqZero_5 ψ D E N₁ Z hd'.mod.indep hψ hdegImpl (by omega) (by omega) e))
  have B1Impl : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := modInProof_4 m _ L _ X Z T ξ evalEqZero_5 N ψ D _ hd'.mod B1Impl hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have hz' : ((y I.z : k) : ℂ) ≠ 0 := fun e => hz (Subtype.ext e)
  have main := modInProof_14 k (Fin m) y (y I.z) (val evalEqZero_5 ψ) (X * D) (X * D * X) (2 ^ E * 2 ^ (X * D))
    (𝒬.filter fun p => ¬ p ∣ N * l) x0
    (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le B1Impl (one_le_pow₀ one_le_two)) v2 v3 (by
      intro p hp
      obtain ⟨hp, filterIdentity⟩ := Finset.mem_filter.1 hp
      obtain ⟨pp, p2, w, wp, wyImpl, wz, hM⟩ := hQ p hp
      refine ⟨pp, w, wp, wz, fun O' e => ?_⟩
      subst e
      have vp : O'.valuation (p : ℂ) < 1 := by simpa using (comapIffValuation_6 _ O' _).1 wp
      have hFilterIdentityIdentity : ¬ p ∣ N := fun h => filterIdentity (h.mul_right _)
      have nIdentity_3 := valuationEqOne_16 O' vp pp hFilterIdentityIdentity
      have hValuationIdentity_68 : O'.valuation (2 * N : ℂ) = 1 := by
        have := valuationEqOne_16 O' vp pp (n := 2 * N) fun h => ((Nat.Prime.dvd_mul pp).1 h).elim
          (fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 h)) hFilterIdentityIdentity
        simpa using this
      have hM' := hM O' rfl l lp hExpIdentityIdentity (by rintro rfl; exact filterIdentity (Dvd.intro_left _ rfl))
      refine modInProof_5 m n L _ X Z T ξ evalEqZero_5 N I.z Q (G.K T ξ) O O' ψ _ hd'.mod hT
        (IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨_, rfl⟩)))) ψ.2 hψ.1 pMemIdeal nIdentity_3 wyImpl fun σ h1 h2 => ?_
      exact hAlgebraMapIdentity_18 _ (hB σ h1 (modInProof_13 g M m n lv L I c₀ t τ τ' _ X Z T ξ evalEqZero_5 N l G v (v' l) O' (natDegreeNeEval_2 O σ) hd' lp odd ok hto
        hz' hValuationIdentity_68 wyImpl hM' (overInProof_2 pMemIdeal σ) ((comapIffValuation_6 _ O _).2 h1) h2 fun ht => hex ht σ h1)))
  have l2Impl : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have differentiableOnEqExp : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) l2Impl
  have hb : (Module.finrank ℚ k : ℝ) * Real.log (2 ^ E * 2 ^ (X * D)) ≤ (X * (E + X * D) : ℕ) := by
    rw [Nat.cast_mul X]
    exact (mul_le_mul_of_nonneg_left differentiableOnEqExp (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) (Nat.cast_nonneg _))
  have s1 := sLeAdd (a := (X * D : ℕ)) (X := X) (b := (X * (E + X * D) : ℕ))
    (Nat.one_le_cast.2 (Nat.mul_pos (by omega) D0Impl)) (Nat.one_le_cast.2 (by omega)) (Nat.cast_nonneg _)
    ((Nat.cast_mul (α := ℝ) (X * D) X ▸ main).trans (add_le_add_left hb _))
  have s2 := infinitePlaceLeC (𝒬.filter fun p => p ∣ N * l) (Nat.mul_pos hd'.mod.pos lp.pos) fun p hp =>
    ⟨(hQ p (Finset.mem_filter.1 hp).1).1, (Finset.mem_filter.1 hp).2⟩
  have s3Impl := logLeA (a := X + l) (Nat.mul_pos hd'.mod.pos lp.pos)
    (by rw [pow_add]; exact Nat.mul_le_mul hd'.mod.le Nat.lt_two_pow_self.le)
  have s4Impl : ((X * (E + X * D) : ℕ) : ℝ) + (X + l : ℕ) ≤ (X : ℝ) ^ c := by
    have : X * (E + X * D) + (X + l) ≤ X ^ c := by omega
    exact_mod_cast this
  rw [← Finset.sum_filter_add_sum_filter_not 𝒬 fun p => p ∣ N * l]
  linarith
theorem normIffPrimeBoundMap : IntegralClosureBounds.ContainsSpecialLinearCharZero_4 → IntegralClosureBounds.ContainsSpecialLinearCharZero_3 → IntegralClosureBounds.CharZeroIsAlgClosedCondition_4 → ContainsSpecialLinearCharZero_10 → SubringContainsSpecialLinear_5 → ContainsSpecialLinearCharZero_11 → BinaryPolynomialIsAlgClosedCondition_2 → SubringCharZeroCondition_8 → SubalgebraIsTranscendenceBasis → FiniteDimensionalFinrankCondition_2 → NumberFieldIsAlgebraicCondition → ContainsSpecialLinearMulIdentity → SubringContainsSpecialLinear_9 := by
  intro h2 modInProof hST modInProof_2 hBoundaryEqCanonicalHeights hH hD modInProof_13 modInProof_5 modInProof_4 modInProof_14 hP g M m lv R₀ hR₀ hnGe hm₀
  choose cn normIff hcnImpl using fun n => primeBound modInProof hST hBoundaryEqCanonicalHeights hH hD modInProof_13 modInProof_5 modInProof_4 modInProof_14 hP g M m n lv (max R₀ n)
    (hR₀.mono (le_max_left _ _)) (hnGe.mono (le_max_left _ _)) (le_max_of_le_left hm₀) (le_max_right _ _)
  obtain ⟨c1, b₁, hR⟩ := modInProof_2 g M m R₀ hR₀ hnGe.1.subalgebraBound_2 hnGe.1.le.2 hm₀
  obtain ⟨C, b₂, hcomapImpl, hC⟩ : ∃ C, C ≤ SiegelOptimalBounds.E 21 R₀ ∧ c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨_, le_rfl, SiegelOptimalBounds.up b₁,
    fun n hn => by have := normIff n; rwa [max_eq_left (hn.le.trans hm₀)] at this⟩
  obtain ⟨C', b₃, h2⟩ := h2 m C _ (hR₀.E 21) (SiegelOptimalBounds.cardLeMinpoly 21 hm₀) b₂
  rw [SiegelOptimalBounds.addIdentity_3] at b₃
  refine ⟨C' * (C + 1), (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 29) b₂)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 29) b₃)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 29) hR₀ ?_)
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), fun I c₀ t τ τ' k _ y 𝔥 N P v v' 𝒬 hat his hz sumBound hpr BinaryPolynomialImpl hk hN hQ => ?_⟩
  clear b₁ b₂ b₃ normIff
  have h0 := Height.logHeight_nonneg fun o : Option (Fin m) => o.elim 1 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  rcases h2 ℂ (fun i => y i) I.z P (fun e => hz (Subtype.ext e)) BinaryPolynomialImpl with ⟨G, Q, EvalEvalCondition, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, argInProof_3, hMulEqZero_9, mod, hdivImpl⟩
  · right
    have e' : (G : k) = y I.z * MvPolynomial.aeval y Q := by
      apply (algebraMap k ℂ).injective
      rw [map_intCast, map_mul, e]
      congr 1
      exact (MvPolynomial.comp_aeval_apply y (algebraMap k ℂ).toIntAlgHom Q).symm
    have submonoidInProof : 0 < G.natAbs := Int.natAbs_pos.2 EvalEvalCondition
    have s1 := infinitePlaceLeC 𝒬 submonoidInProof fun p hp => by
      obtain ⟨pp, -, w, wp, wyImpl, wz, -⟩ := hQ p hp
      refine ⟨pp, by_contra fun hn => ?_⟩
      have a1 := valuationEqOne_16 w wp pp hn
      have a2 : w.valuation (G : k) < 1 := by
        rw [e', map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((w.valuation_le_one_iff _).2 (IntegralClosureBounds.aevalMemAdjoin w wyImpl Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simp only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg, a1, lt_self_iff_false] at a2
    have s2 := logLeA (a := P ^ C') submonoidInProof (by rw [Int.abs_eq_natAbs] at hG; exact_mod_cast hG)
    have s3Impl : ((P ^ C' : ℕ) : ℝ) ≤ (P : ℝ) ^ (C' * (C + 1)) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    have := div_nonneg h0 P0.le
    linarith
  have logLeSubmodule : 2 ≤ X := BinaryPolynomialImpl.trans argInProof_3
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn n ≤ (P : ℝ) ^ (C' * (C + 1)) := by
    have : X ^ cn n ≤ P ^ (C' * (C + 1)) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_right (by omega) ((hC n nm).trans (Nat.le_succ C))).trans (Nat.pow_le_pow_left hMulEqZero_9 _)
    exact_mod_cast this
  rcases hcnImpl n L I c₀ t τ τ' k y X (X ^ C) T ξ ev N' 𝔥 N v v' 𝒬
    ⟨logLeSubmodule, mod, hdivImpl, hat, hR _ L _ X _ T ξ ev N' I t mod logLeSubmodule (up _ hcomapImpl) (memNonunitsIffOrGt (algebraMap k ℂ) his argInProof_3)⟩
    (up _ (hC n nm)) hz sumBound hpr (hk.trans argInProof_3) (hN.trans (Nat.pow_le_pow_right two_pos argInProof_3)) (fun p hp => by
      obtain ⟨pp, p2, w, wp, wyImpl, wz, hM⟩ := hQ p hp
      exact ⟨pp, p2, w, wp, wyImpl, wz, fun O e l lp hl => hM O e l lp (lt_of_le_of_lt argInProof_3 hl)⟩) with h | h
  · exact .inl (sizeInProof_2 h top)
  · exact .inr (h.trans (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 argInProof_3)) top))
end SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition
end

section
namespace SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition
open Matrix Complex NumberField IsDedekindDomain
open SiegelModularVarieties.MumfordTateBounds (snocLast subalgebraInProof DerivationMvPolynomialCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem existsEquivFinTwoMul (g M : ℕ) : ∃ (m : ℕ) (I : CardZModCondition g M m), m = 4 * (M ^ (2 * g) + 1) ∧ ∀ (F : Type) (z ζ χ χ' : F) (u u' ρ ρ' : toLexInProof g M → F),
    ∃ ξ : Fin m → F, ξ I.z = z ∧ ξ I.ζ = ζ ∧ ξ I.χ = χ ∧ ξ I.χ' = χ' ∧ (∀ c, ξ (I.u c) = u c) ∧
      (∀ c, ξ (I.u' c) = u' c) ∧ (∀ c, ξ (I.ρ c) = ρ c) ∧ (∀ c, ξ (I.ρ' c) = ρ' c) ∧
      ∀ W : F → Prop, W z → W ζ → W χ → W χ' → (∀ c, W (u c)) → (∀ c, W (u' c)) → (∀ c, W (ρ c)) →
        (∀ c, W (ρ' c)) → ∀ i, W (ξ i) := by
  let e := Fintype.equivFin (Fin 4 × Option (toLexInProof g M))
  refine ⟨_, ⟨e (0, none), e (1, none), e (2, none), e (3, none), fun c => e (0, some c), fun c => e (1, some c),
    fun c => e (2, some c), fun c => e (3, some c)⟩, by simp [two_mul], fun F z ζ χ χ' u u' ρ ρ' =>
    ⟨fun i => (e.symm i).2.elim (![z, ζ, χ, χ'] (e.symm i).1) (![u, u', ρ, ρ'] (e.symm i).1), by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, by simp, ?_⟩⟩
  intro W h1 h2 h3 h4 h5 h6Impl h7 h8Impl i
  obtain ⟨⟨a, o⟩, rfl⟩ := e.surjective i
  simp only [Equiv.symm_apply_apply]
  fin_cases a <;> cases o <;> simp [*]
theorem nLeHeight (hC : SubringContainsSpecialLinear_9) (hH : ContainsSpecialLinearCardCondition_5) (g M m : ℕ) (lv : subringInProof g M) (R₀ : ℕ) (hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀)
    (hnGe : SiegelOptimalBounds.ValuationConditionSubringCondition_3 g M R₀) (hm₀ : m ≤ R₀) : ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 31 R₀ ∧ ∀ (I : CardZModCondition g M m) (c₀ : toLexInProof g M) (t : PrimrecPrimrecRelCondition g M)
    (τ τ' : Pt g) (k : snocLast) [NumberField k] (y : Fin m → k) (𝔥 : Lie g) (N P : ℕ) (v : DerivationConstLinOrdCases g ℤ) (v' : ℕ → DerivationConstLinOrdCases g ℤ)
    (𝒬 : Finset ℕ) (H : ℝ), 0 ≤ H → PairThetaRatioTuple I c₀ τ τ' (fun i => y i) → Is I P y t → y I.z ≠ 0 → LieValuationPrimesCondition_3 𝔥 τ → AddSubmonoidFormIsHomogeneousData 𝔥 N v →
    2 ≤ P → Module.finrank ℚ k ≤ P ^ 2 → N ≤ 2 ^ P →
    (∀ i, Height.logHeight₁ (y i) ≤ (4 ^ g + 4) * (P ^ 2 * H) + 2 * P ^ 2) →
    (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
      w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → P < l →
        M + 2 * g < l → l ≠ p → subalgebraInProof_6 l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (detNeAlgebraMap l c₀ τ) (detNeAlgebraMap l c₀ τ') O t) →
    MatrixDerivationCondition τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  obtain ⟨c, b₁, hC⟩ := hC g M m lv R₀ hR hnGe hm₀
  obtain ⟨c', e₁, hc⟩ := SiegelOptimalBounds.addSubgroupInProof_6.ex <| ((((((SiegelOptimalBounds.addSubgroupInProof_6.const (m * (4 ^ g + 4))).mul ((SiegelOptimalBounds.addSubgroupInProof_6.idImpl.pow 2).mul SiegelOptimalBounds.addSubgroupInProof_6.idImpl)).add (SiegelOptimalBounds.addSubgroupInProof_6.idImpl.pow 2)).add SiegelOptimalBounds.addSubgroupInProof_6.idImpl).add
    (SiegelOptimalBounds.addSubgroupInProof_6.const (M + 2 * g))).pow c).add ((SiegelOptimalBounds.addSubgroupInProof_6.const (m * 2)).mul (SiegelOptimalBounds.addSubgroupInProof_6.idImpl.pow 2))
  refine ⟨c', (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 30) b₁)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 30 hm₀)
    have b2Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 30 hnGe.1.subalgebraBound_2)
    have b3Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 30 hnGe.1.le.1)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 30) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible exact b2Impl _
      | with_reducible exact b3Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), fun I c₀ t τ τ' k _ y 𝔥 N P v v' 𝒬 H H0 hat his hz sumBound hpr BinaryPolynomialImpl hk hN hy hQ => ?_⟩
  have hc := hc P BinaryPolynomialImpl
  beta_reduce at hc
  obtain ⟨Q, hQ'⟩ : ∃ Q, Q = m * (4 ^ g + 4) * (P ^ 2 * P) + P ^ 2 + P + (M + 2 * g) := ⟨_, rfl⟩
  rw [← hQ'] at hc
  have PQ : P ≤ Q := by omega
  have hc' : (Q : ℝ) ^ c + m * 2 * P ^ 2 ≤ P ^ c' := by exact_mod_cast hc
  have n1 : (0 : ℝ) ≤ m * 2 * P ^ 2 := by positivity
  rcases hC I c₀ t τ τ' k y 𝔥 N Q v v' 𝒬 hat (memNonunitsIffOrGt (RingHom.id k) his PQ) hz sumBound hpr (BinaryPolynomialImpl.trans PQ) (by omega)
    (hN.trans (Nat.pow_le_pow_right two_pos PQ)) (fun p hp => by
      obtain ⟨pp, p2, w, wp, wyImpl, wz, hM⟩ := hQ p hp
      exact ⟨pp, p2, w, wp, wyImpl, wz, fun O e l lp hl => hM O e l lp (by omega) (by omega)⟩) with h | h
  · exact .inl (sizeInProof_2 h (by linarith))
  refine .inr (h.trans ?_)
  have h1 := ((hH k k _ y).2.2).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => hy i)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have IsNoetherianRingIsAlgebraicCondition : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 (by omega)
  have h2 : (m : ℝ) * (4 ^ g + 4) * (P ^ 2 * P) ≤ Q := by
    have : m * (4 ^ g + 4) * (P ^ 2 * P) ≤ Q := by omega
    exact_mod_cast this
  have h3 : (Height.logHeight fun o : Option (Fin m) => o.elim 1 y) / Q ≤ H / P + m * 2 * P ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    refine h1.trans ?_
    have a := mul_le_mul_of_nonneg_left h2 (div_nonneg H0 P0.le)
    have b := mul_le_mul_of_nonneg_left IsNoetherianRingIsAlgebraicCondition n1
    have e : H / P * (m * (4 ^ g + 4) * (P ^ 2 * P)) = m * ((4 ^ g + 4) * (P ^ 2 * H)) := by field_simp
    rw [e] at a
    nlinarith
  linarith
end SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition
end

section
namespace SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition
open Matrix Complex NumberField
open SiegelModularVarieties.MumfordTateBounds (snocLast subalgebraInProof DerivationMvPolynomialCondition)
variable {g M : ℕ}
theorem numberFieldValuationSubring (hC : SubringContainsSpecialLinear_9) (hH : ContainsSpecialLinearCardCondition_5) (h1 : SubringLieCondition_2) (hJImpl : NumberFieldValuationSubringCondition) (hT0Impl : powerSeries) (lv : subringInProof g M) (R₀ : ℕ) (hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀)
    (hnGe : SiegelOptimalBounds.ValuationConditionSubringCondition_3 g M R₀) : ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 32 R₀ ∧ ∀ (τ : Pt g) (k : snocLast)
    [NumberField k] (c₀ : toLexInProof g M) (u : toLexInProof g M → k) (𝔥 : Lie g) (N P : ℕ) (v : DerivationConstLinOrdCases g ℤ) (T : Finset (toLexInProof g M))
    (φ : k →+* ℂ) (c₁ : toLexInProof g M) (𝒬 : Finset ℕ) (H : ℝ), subalgebraInProof M k τ → spanBound M τ c₀ ≠ 0 →
    (∀ c, (u c : ℂ) = matrixIdentity_3 M c₀ τ c) → LieValuationPrimesCondition_3 𝔥 τ → AddSubmonoidFormIsHomogeneousData 𝔥 N v → 2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
    0 ≤ H → (∀ c, Height.logHeight₁ (u c) ≤ H) → 𝒬.Nonempty → (∀ p ∈ 𝒬, R1Impl k u T φ c₁ p) →
    MatrixDerivationCondition τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  obtain ⟨m, I, e₀, hI⟩ := existsEquivFinTwoMul g M
  obtain ⟨c, b₁, hw⟩ := nLeHeight hC hH g M m lv _ (hR.E 1) (hnGe.mono (SiegelOptimalBounds.rBound 1 R₀)) (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 hnGe.1.le.2)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hR ?_)
    rw [e₀]
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done))
  rw [SiegelOptimalBounds.addIdentity_3] at b₁
  refine ⟨c, b₁, fun τ k _ c₀ u 𝔥 N P v T φ c₁ 𝒬 H hinImpl n0 hu sumBound hpr BinaryPolynomialImpl hk hN H0 hh ⟨p₁, hp₁⟩ hQ => ?_⟩
  have M0 := mPos_2 lv
  obtain ⟨z1Impl, finCasesExacts⟩ := zModEqOne_5 M0
  have hMulEqLeTrans : 8 * M ^ 2 ≠ 0 := by positivity
  obtain ⟨hT, hNeInProof, hOrd_11, hOrd_10, O₁, σ₁, hOrd_12, in₁, hφ₁, un₁, -⟩ := hQ p₁ hp₁
  have hPrimeIdentity := aIdentity_24 in₁ (valuationEqOne_16 O₁ hOrd_12 hOrd_11 fun h => ((Nat.Prime.dvd_mul hOrd_11).1 h).elim
    (fun h => hOrd_10 (h.trans (Dvd.dvd.trans (by norm_num) lv.1))) fun h => hOrd_10 (hOrd_11.dvd_of_dvd_pow h)) z1Impl
  obtain ⟨τ', -, -, -, hτ', s, s0, hs⟩ := (hT0Impl g M M0 lv.2.2.1).1 σ₁ (by rw [← finCasesExacts, map_pow, hPrimeIdentity]) τ hinImpl.1
  have hs' : ∀ c, spanBound M τ' c = s * σ₁ (spanBound M τ c) := fun c => congrFun hs c
  have hu' : ∀ c, φ (u c) = matrixIdentity_3 M c₀ τ' c := fun c => by
    rw [← hφ₁, hu, matrixIdentity_3, matrixIdentity_3, hs', hs', map_div₀, mul_div_mul_left _ _ s0]
  obtain ⟨k', _, ι, ι', hk', hι, hι'⟩ := finrankIdentity_20 k φ
  obtain ⟨y, yz, hOrd_3, hOrd_4, hOrd_9, hLogBound_4, hOrd_7, hOrd_5, -, hallImpl⟩ := hI k' (ι (u c₁) - ι' (u c₁)) (ι ⟨_, hinImpl.2.2.1⟩)
    (∏ c ∈ T, ι (u c))⁻¹ (∏ c ∈ T, ι' (u c))⁻¹ (fun c => ι (u c)) (fun c => ι' (u c))
    (fun c => (ι (u c) - ι' (u c)) / (ι (u c₁) - ι' (u c₁))) fun _ => 0
  have u0 : ∀ c ∈ T, u c ≠ 0 := fun c hc e => by simpa [e] using un₁ c hc
  have z0 : ι (u c₁) - ι' (u c₁) ≠ 0 := sub_ne_zero.2 fun e => hNeInProof (by rw [← hι, ← hι', e])
  have hat : PairThetaRatioTuple I c₀ τ τ' fun i => y i :=
    ⟨hinImpl.1, hτ', n0, by rw [hs']; exact mul_ne_zero s0 ((map_ne_zero σ₁).2 n0), by simp only [hOrd_3, hι],
      fun c => ⟨by simp only [hLogBound_4, hι, hu], by simp only [hOrd_7, hι', hu']⟩⟩
  have his : Is I P y (.inl (T, c₁)) := by
    refine ⟨hT, ?_, ?_, ?_, fun c => ?_⟩
    · simp only [hOrd_4, hLogBound_4]
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun c hc => (map_ne_zero ι).2 (u0 c hc))
    · simp only [hOrd_9, hOrd_7]
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun c hc => (map_ne_zero ι').2 (u0 c hc))
    · rw [yz, hLogBound_4, hOrd_7]
    · rw [yz, hLogBound_4, hOrd_7, hOrd_5, mul_div_cancel₀ _ z0]
  have alg : ∀ x : k', IsAlgebraic ℚ (x : ℂ) := fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algebraMap (A := ℂ)
  choose! v' hv' using fun l => h1 g M m lv I c₀ (T, c₁) τ τ' _ P 𝔥 N v l hat (memNonunitsIffOrGt (algebraMap k' ℂ) his le_rfl)
    (fun i => alg _) sumBound hpr
  have derivationSubmodule : (Module.finrank ℚ k' : ℝ) ≤ P ^ 2 := by exact_mod_cast hk'.trans (Nat.pow_le_pow_left hk 2)
  have hj : ∀ (j : k →+* k') c, Height.logHeight₁ (j (u c)) ≤ P ^ 2 * H := fun j c => by
    have a := (hH k k' _ ![u c, 1]).1 j
    have e : j ∘ ![u c, 1] = ![j (u c), 1] := by funext i; fin_cases i <;> simp
    rw [e, ← Height.logHeight₁_eq_logHeight, ← Height.logHeight₁_eq_logHeight] at a
    exact a.trans (mul_le_mul derivationSubmodule (hh c) (Height.zero_le_logHeight₁ _) (by positivity))
  have hd : ∀ c, Height.logHeight₁ (ι (u c) - ι' (u c)) ≤ P ^ 2 + 2 * (P ^ 2 * H) := fun c => by
    have a := Height.logHeight₁_sub_le (ι (u c)) (ι' (u c))
    rw [totalWeight_eq_finrank] at a
    have l2Impl : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have b := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k')) l2Impl
    linarith [hj ι c, hj ι' c]
  have hp : ∀ j : k →+* k', Height.logHeight₁ (∏ c ∈ T, j (u c))⁻¹ ≤ 4 ^ g * (P ^ 2 * H) := fun j => by
    rw [Height.logHeight₁_inv]
    have := (Height.logHeight₁_prod_le T fun c => j (u c)).trans (Finset.sum_le_card_nsmul _ _ _ fun c _ => hj j c)
    rwa [hT.1, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  have q1Impl : (0 : ℝ) ≤ P ^ 2 * H := by positivity
  have q2Impl : (0 : ℝ) ≤ 4 ^ g * (P ^ 2 * H) := by positivity
  have q3Impl : (0 : ℝ) ≤ P ^ 2 := by positivity
  have hZeroGe_4 : ι ⟨_, hinImpl.2.2.1⟩ ^ (8 * M ^ 2) = 1 := by rw [← map_pow, ← map_one ι]; congr 1; exact Subtype.ext z1Impl
  refine hw I c₀ _ τ τ' k' y 𝔥 N P v v' 𝒬 H H0 hat his (by rwa [yz]) sumBound hpr BinaryPolynomialImpl
    (hk'.trans (Nat.pow_le_pow_left hk 2)) hN (hallImpl (fun x => Height.logHeight₁ x ≤ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · linarith [hd c₁]
  · rw [heightEqZero hMulEqLeTrans hZeroGe_4]; linarith
  · linarith [hp ι]
  · linarith [hp ι']
  · intro c; linarith [hj ι c]
  · intro c; linarith [hj ι' c]
  · intro c; linarith [hd c, hd c₁, heightBound_4 (ι (u c) - ι' (u c)) (ι (u c₁) - ι' (u c₁))]
  · intro _; rw [Height.logHeight₁_zero]; linarith
  intro p hp
  obtain ⟨-, -, pp, pM, O, σ, vp, valuationLtOne_6, hφ, un, mem, valuationBound⟩ := hQ p hp
  have lt : ∀ c, O.valuation ((u c : ℂ) - φ (u c)) < 1 := fun c => by
    rw [Valuation.map_sub_swap, ← hφ]
    exact valuationLtOne_6 _ (hι _ ▸ alg (ι (u c))) (mem c)
  have zilberPinkConjectureEqToL : ∀ c, (u c : ℂ) - φ (u c) ∈ O := fun c => (O.valuation_le_one_iff _).1 (lt c).le
  have subfieldIdentity_3 : ∀ c ∈ T, O.valuation (φ (u c)) = 1 := fun c hc => by
    rw [← sub_sub_cancel (u c : ℂ) (φ (u c)), Valuation.map_sub_eq_of_lt_left _ (by rw [un c hc]; exact lt c), un c hc]
  have wyImpl : ∀ i, (y i : ℂ) ∈ O := by
    refine hallImpl (fun x => (x : ℂ) ∈ O) ?_ ?_ ?_ ?_ (fun c => ?_) (fun c => ?_) (fun c => ?_) fun _ => zero_mem O
    · simpa [hι, hι'] using zilberPinkConjectureEqToL c₁
    · rw [hι]; exact (O.valuation_le_one_iff _).1 (valuationEqOne_18 O hMulEqLeTrans z1Impl).le
    · rw [← O.valuation_le_one_iff]; simp [hι, Finset.prod_eq_one un]
    · rw [← O.valuation_le_one_iff]; simp [hι', Finset.prod_eq_one subfieldIdentity_3]
    · rw [hι]; exact mem c
    · rw [hι']; simpa using sub_mem (mem c) (zilberPinkConjectureEqToL c)
    · rw [← O.valuation_le_one_iff]
      simpa [hι, hι'] using div_le_one_of_le₀ (valuationBound c) zero_le
  refine ⟨pp, pDistinct lv pM, O.comap (algebraMap k' ℂ), (comapIffValuation_6 _ O _).2 (by simpa using vp), wyImpl,
    (comapIffValuation_6 _ O _).2 (by simpa [yz, hι, hι'] using lt c₁), fun O' e l lp Pl _ hl => ?_⟩
  obtain ⟨σ', hOrd_6, hσ'⟩ := hJImpl k' O O' σ e.symm valuationLtOne_6
  have hValuationEqBy_30 : O'.valuation (p : ℂ) < 1 := by
    have := (comapIffValuation_6 (algebraMap k' ℂ) O (p : k')).2 (by simpa using vp)
    rw [← e, comapIffValuation_6] at this
    simpa using this
  refine hv' l lp (lp.odd_of_ne_two (by omega)) O' σ' (valuationEqOne_101 pp lp pM hl hValuationEqBy_30) (fun i => ?_) hOrd_6 fun c => ?_
  · have : y i ∈ O.comap (algebraMap k' ℂ) := wyImpl i
    rwa [← e] at this
  · have a : σ (y (I.u c)) = y (I.u' c) := by rw [hLogBound_4, hOrd_7, hι, hι', hφ]
    exact (hσ' _ (y (I.u c)).2 (a ▸ (y (I.u' c)).2)).trans a
theorem logLePow_120 (hC : SubringContainsSpecialLinear_9) (hH : ContainsSpecialLinearCardCondition_5) (h2 : SubringLieCondition_3) (lv : subringInProof g M) (R₀ : ℕ) (hR : SiegelOptimalBounds.ContainsSpecialLinearImpl R₀)
    (hnGe : SiegelOptimalBounds.ValuationConditionSubringCondition_3 g M R₀) : ∃ c : ℕ, c ≤ SiegelOptimalBounds.E 32 R₀ ∧ ∀ (τ : Pt g) (k : snocLast)
    [NumberField k] (c₀ : toLexInProof g M) (u : toLexInProof g M → k) (𝔥 : Lie g) (N P : ℕ) (v : DerivationConstLinOrdCases g ℤ) (a : toLexInProof g M → ℕ)
    (c₁ : toLexInProof g M) (𝒬 : Finset ℕ) (H : ℝ), subalgebraInProof M k τ → spanBound M τ c₀ ≠ 0 →
    (∀ c, (u c : ℂ) = matrixIdentity_3 M c₀ τ c) → LieValuationPrimesCondition_3 𝔥 τ → AddSubmonoidFormIsHomogeneousData 𝔥 N v → 2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
    0 ≤ H → (∀ c, Height.logHeight₁ (u c) ≤ H) → (∃ T, CardSubalgebraCondition T ∧ ∀ c ∈ T, u c ≠ 0) → (∀ c, a c ≤ P) → 𝒬.Nonempty →
    (∀ p ∈ 𝒬, R2Impl k u a c₁ p) → MatrixDerivationCondition τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  classical
  obtain ⟨m, I, e₀, hI⟩ := existsEquivFinTwoMul g M
  obtain ⟨c, b₁, hw⟩ := nLeHeight hC hH g M m lv _ (hR.E 1) (hnGe.mono (SiegelOptimalBounds.rBound 1 R₀)) (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 0 hnGe.1.le.2)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 0) hR ?_)
    rw [e₀]
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done))
  rw [SiegelOptimalBounds.addIdentity_3] at b₁
  refine ⟨c, b₁, fun τ k _ c₀ u 𝔥 N P v a c₁ 𝒬 H hinImpl n0 hu sumBound hpr BinaryPolynomialImpl hk hN H0 hh ⟨T, hT, powerSeries⟩ ha ⟨p₁, hp₁⟩ hQ => ?_⟩
  have M0 := mPos_2 lv
  obtain ⟨z1Impl, -⟩ := zModEqOne_5 M0
  have hMulEqLeTrans : 8 * M ^ 2 ≠ 0 := by positivity
  obtain ⟨z0, a0, ⟨b, hb⟩, -⟩ := hQ p₁ hp₁
  obtain ⟨y, yz, hOrd_3, -, -, hLogBound_4, hOrd_7, hOrd_5, hOrd_8, hallImpl⟩ := hI k (u c₁) ⟨_, hinImpl.2.2.1⟩ 0 0 u u
    (fun c => u c ^ a c₁ / u c₁ ^ a c) fun c => (u c ^ a c₁ / u c₁ ^ a c)⁻¹
  have hat : PairThetaRatioTuple I c₀ τ τ fun i => y i :=
    ⟨hinImpl.1, hinImpl.1, n0, n0, by simp only [hOrd_3], fun c => ⟨by simp only [hLogBound_4, hu], by simp only [hOrd_7, hu]⟩⟩
  have his : Is I P y (.inr (Finset.univ.filter fun c => u c = 0, a, c₁)) := by
    refine ⟨by simpa using z0, a0, ha, by rw [yz, hLogBound_4], fun c => by rw [hLogBound_4, hOrd_7], fun c hc => by simpa [hLogBound_4] using hc,
      fun c hc => ⟨?_, ?_⟩, ⟨T, hT, Finset.disjoint_left.2 fun c hc => by simpa using powerSeries c hc⟩, b,
      fun c hc => by simpa using hb c hc⟩
    · rw [hLogBound_4, yz, hOrd_5, mul_div_cancel₀ _ (pow_ne_zero _ z0)]
    · rw [hOrd_5, hOrd_8]
      exact mul_inv_cancel₀ (div_ne_zero (pow_ne_zero _ (by simpa using hc)) (pow_ne_zero _ z0))
  have colIdentityMemValuationSubring : (1 : ℝ) ≤ P := Nat.one_le_cast.2 (by omega)
  have q0 : (P : ℝ) * H ≤ P ^ 2 * H := mul_le_mul_of_nonneg_right (by nlinarith) H0
  have q1Impl : H ≤ P * H := le_mul_of_one_le_left H0 colIdentityMemValuationSubring
  have q2Impl : (0 : ℝ) ≤ 4 ^ g * (P ^ 2 * H) := by positivity
  have q3Impl : (0 : ℝ) ≤ P ^ 2 := by positivity
  have hp : ∀ c c', Height.logHeight₁ (u c ^ a c') ≤ P * H := fun c c' => by
    rw [Height.logHeight₁_pow]
    exact mul_le_mul (Nat.cast_le.2 (ha c')) (hh c) (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hZeroGe_4 : (⟨_, hinImpl.2.2.1⟩ : k) ^ (8 * M ^ 2) = 1 := Subtype.ext z1Impl
  refine hw I c₀ _ τ τ k y 𝔥 N P v (fun _ => 0) 𝒬 H H0 hat his (by rwa [yz]) sumBound hpr BinaryPolynomialImpl
    (hk.trans (Nat.le_self_pow two_ne_zero P)) hN (hallImpl (fun x => Height.logHeight₁ x ≤ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · linarith [hh c₁]
  · rw [heightEqZero hMulEqLeTrans hZeroGe_4]; linarith
  · rw [Height.logHeight₁_zero]; linarith
  · rw [Height.logHeight₁_zero]; linarith
  · intro c; linarith [hh c]
  · intro c; linarith [hh c]
  · intro c; linarith [hp c c₁, hp c₁ c, heightBound_4 (u c ^ a c₁) (u c₁ ^ a c)]
  · intro c; rw [Height.logHeight₁_inv]; linarith [hp c c₁, hp c₁ c, heightBound_4 (u c ^ a c₁) (u c₁ ^ a c)]
  intro p hp
  obtain ⟨-, -, -, pp, pM, w, π, vp, hAlgebraMapNeZero_2, isUnitInProof_122, valuationBound, ord⟩ := hQ p hp
  have mem : ∀ c, u c ∈ w := fun c => by
    rcases eq_or_ne (u c) 0 with e | e
    · rw [e]; exact zero_mem w
    · rw [← w.valuation_le_one_iff, ord c e]; exact pow_le_one' isUnitInProof_122.le _
  have un : ∀ c, u c ^ a c₁ / u c₁ ^ a c = 0 ∨ w.valuation (u c ^ a c₁ / u c₁ ^ a c) = 1 := fun c => by
    rcases eq_or_ne (u c) 0 with e | e
    · left; rw [e, zero_pow a0.ne', zero_div]
    · right
      rw [map_div₀, map_pow, map_pow, ord c e, ord c₁ z0, ← pow_mul, ← pow_mul, mul_comm]
      exact div_self (pow_ne_zero _ ((map_ne_zero _).2 hAlgebraMapNeZero_2))
  refine ⟨pp, pDistinct lv pM, w, vp, hallImpl (· ∈ w) (mem c₁) ((w.valuation_le_one_iff _).1 (valuationEqOne_18 w hMulEqLeTrans hZeroGe_4).le)
    (zero_mem w) (zero_mem w) mem mem (fun c => ?_) fun c => ?_,
    by rw [yz, ord c₁ z0]; exact pow_lt_one' isUnitInProof_122 a0.ne', fun O e l lp Pl LowGenExceptionalUncurryData hl => ?_⟩
  · rcases un c with e | e
    · rw [e]; exact zero_mem w
    · exact (w.valuation_le_one_iff _).1 e.le
  · rcases un c with e | e
    · rw [e, _root_.inv_zero]; exact zero_mem w
    · rw [← w.valuation_le_one_iff, map_inv₀, e, inv_one]
  subst e
  have e1 := ord c₁ z0
  rw [← map_pow] at e1
  refine h2 g M lv c₀ τ k 𝔥 N v l (a c₁) O _ π hinImpl n0 sumBound hpr lp LowGenExceptionalUncurryData
    (valuationEqOne_101 pp lp pM hl (by simpa using (comapIffValuation_6 _ O _).1 vp)) π.2 (fun e => hAlgebraMapNeZero_2 (Subtype.ext e))
    ((comapIffValuation_6 _ O _).1 isUnitInProof_122) (fun x hx h => (finrankLeDegree _ O ⟨x, hx⟩ π).1 (valuationBound _ ((comapIffValuation_6 _ O _).2 h))) ?_
    fun h => absurd (Nat.le_of_dvd a0 h) (not_le.2 (lt_of_le_of_lt (ha c₁) Pl))
  rw [yz, ← map_pow]
  exact le_antisymm ((finrankLeDegree _ O _ _).1 e1.le) ((finrankLeDegree _ O _ _).1 e1.ge)
end SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition
end

section
namespace SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition
open Matrix Complex NumberField
open SiegelModularVarieties.MumfordTateBounds (snocLast subalgebraInProof DerivationMvPolynomialCondition)
variable {g M : ℕ}
theorem powerSeries_8 : SubringContainsSpecialLinear_9 → SubringLieCondition_2 → SubringLieCondition_3 → NumberFieldValuationSubringCondition → NumberFieldFinrankCondition_2 → ContainsSpecialLinearCardCondition_5 → powerSeries → LieSubmoduleCondition → MatrixSubmoduleCondition_2 → SubringSubCondition_5 := by
  intro hC h1 h2 hJImpl hB hH hT h5 _ g M lv R₀ hR hnGe
  classical
  obtain ⟨c1, b₁, existsNumberFieldSubalgebra⟩ := numberFieldValuationSubring hC hH h1 hJImpl hT lv R₀ hR hnGe
  obtain ⟨c2, b₂, addPos⟩ := logLePow_120 hC hH h2 lv R₀ hR hnGe
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (toLexInProof g M) = q := ⟨_, rfl⟩
  have b₃ : q ≤ R₀ := by rw [← hq]; simpa [two_mul] using hnGe.1.le.2
  have pAImpl : SiegelOptimalBounds.addSubgroupInProof_6 _ (gAImpl q) := (((SiegelOptimalBounds.addSubgroupInProof_6.const 3).mul SiegelOptimalBounds.addSubgroupInProof_6.idImpl).mul (SiegelOptimalBounds.addSubgroupInProof_6.const _)).add (SiegelOptimalBounds.addSubgroupInProof_6.const 1)
  have filterIdentity : SiegelOptimalBounds.addSubgroupInProof_6 _ (constInProof q) := ((SiegelOptimalBounds.addSubgroupInProof_6.const q).mul ((SiegelOptimalBounds.addSubgroupInProof_6.const _).mul (SiegelOptimalBounds.addSubgroupInProof_6.idImpl.mul (SiegelOptimalBounds.addSubgroupInProof_6.const q)))).add
    ((SiegelOptimalBounds.addSubgroupInProof_6.const q).mul ((pAImpl.pow q).mul (SiegelOptimalBounds.addSubgroupInProof_6.const q)))
  have pPImpl : SiegelOptimalBounds.addSubgroupInProof_6 _ (constInProof_2 q) := ((((SiegelOptimalBounds.addSubgroupInProof_6.const 3).mul SiegelOptimalBounds.addSubgroupInProof_6.idImpl).mul filterIdentity).add pAImpl).add SiegelOptimalBounds.addSubgroupInProof_6.idImpl
  obtain ⟨c, e₁, hc⟩ := SiegelOptimalBounds.addSubgroupInProof_6.ex <| (filterIdentity.add (SiegelOptimalBounds.addSubgroupInProof_6.const 1)).mul (pPImpl.pow (c1 + c2))
  refine ⟨c, (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 32) b₁)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 32) b₂)
    have b2Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 32 b₃)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 32) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible exact b2Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done)), fun τ k _ c₀ y 𝔥 N A P 𝒬 hinImpl n0 hy sumBound hden BinaryPolynomialImpl A0Impl AP hk hN hQ => or_iff_not_imp_left.2 fun evalEqOne => ?_⟩
  obtain ⟨v, hpr⟩ := ((h5 g 𝔥 τ (submoduleSpanInduction sumBound.1)).2.2.2.1 N).1 hden
  have hc' : ((constInProof q P : ℝ) + 1) * (constInProof_2 q P : ℝ) ^ (c1 + c2) ≤ P ^ c := by exact_mod_cast hc P BinaryPolynomialImpl
  have PQ : P ≤ constInProof_2 q P := Nat.le_add_left _ _
  have subringInProof_12 : gAImpl q P ≤ constInProof_2 q P := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have IsNoetherianRingIsAlgebraicCondition : (1 : ℝ) ≤ constInProof_2 q P := Nat.one_le_cast.2 (by omega)
  have A1 : 0 < gAImpl q P := Nat.succ_pos _
  have h0 := Height.logHeight_nonneg y
  have submoduleInProof_24 : (0 : ℝ) ≤ (constInProof_2 q P : ℝ) ^ (c1 + c2) := by positivity
  have top : (constInProof_2 q P : ℝ) ^ (c1 + c2) ≤ P ^ c := by
    have : (0 : ℝ) ≤ constInProof q P * (constInProof_2 q P : ℝ) ^ (c1 + c2) := by positivity
    linarith
  have t1 : (constInProof_2 q P : ℝ) ^ c1 ≤ (constInProof_2 q P : ℝ) ^ (c1 + c2) := pow_le_pow_right₀ IsNoetherianRingIsAlgebraicCondition (Nat.le_add_right _ _)
  have t2 : (constInProof_2 q P : ℝ) ^ c2 ≤ (constInProof_2 q P : ℝ) ^ (c1 + c2) := pow_le_pow_right₀ IsNoetherianRingIsAlgebraicCondition (Nat.le_add_left _ _)
  have dimForAllData : ∀ c, y c ≠ 0 ↔ spanBound M τ c ≠ 0 := fun c => by
    rw [← (map_ne_zero (algebraMap k ℂ))]
    change (y c : ℂ) ≠ 0 ↔ _
    rw [hy, matrixIdentity_3, div_ne_zero_iff]
    exact and_iff_left n0
  have yr : ∀ c' c, ((y c / y c' : k) : ℂ) = matrixIdentity_3 M c' τ c := fun c' c => by
    change (y c : ℂ) / (y c' : ℂ) = _
    rw [hy, hy, matrixIdentity_3, matrixIdentity_3, matrixIdentity_3, div_div_div_cancel_right₀ n0]
  obtain ⟨T₀, hT₀, powerSeries⟩ : ∃ T₀, CardSubalgebraCondition T₀ ∧ ∀ c ∈ T₀, y c ≠ 0 := by
    obtain ⟨-, ⟨𝒯, ⟨-, -, _, _, _, -, -, -, -, -, hb⟩, degreeEqSum_2⟩, -⟩ := lv
    obtain ⟨T, hT, hχ⟩ := hb.aevalIdentity_3 τ hinImpl.1
    exact ⟨T, (degreeEqSum_2 T).1 hT, fun c hc => (dimForAllData c).2 (Finset.prod_ne_zero_iff.1 hχ c hc)⟩
  have hh := (hH k k _ y).2.1
  have key := valuationIdentity_6 (ι := (toLexInProof g M × Finset (toLexInProof g M) × (k →+* ℂ) × toLexInProof g M) ⊕
      (toLexInProof g M × (toLexInProof g M → Fin (gAImpl q P)) × toLexInProof g M) ⊕ toLexInProof g M × toLexInProof g M)
    (Sum.elim (fun i p => y i.1 ≠ 0 ∧ R1Impl k (fun c => y c / y i.1) i.2.1 i.2.2.1 i.2.2.2 p)
      (Sum.elim (fun i p => y i.1 ≠ 0 ∧ R2Impl k (fun c => y c / y i.1) (fun c => i.2.1 c) i.2.2 p)
        fun i p => SubmoduleEvalCondition k (y i.2 / y i.1) (gAImpl q P) p))
    (Sum.elim (fun _ => Height.logHeight y / constInProof_2 q P + (constInProof_2 q P : ℝ) ^ (c1 + c2))
      (Sum.elim (fun _ => Height.logHeight y / constInProof_2 q P + (constInProof_2 q P : ℝ) ^ (c1 + c2))
        fun _ => Height.logHeight y / gAImpl q P)) 𝒬 (fun p hp => by
      obtain ⟨pp, pM, O, σ, vp, valuationLtOne_6, c₂, mv⟩ := hQ p hp
      obtain ⟨c', y0Impl, ⟨T, φ, c₁, h⟩ | ⟨a, c₁, h⟩ | ⟨c, h⟩⟩ := existsHcExistsMax (mPos_2 lv) k c₀ y
        (Subtype.ext ((hy c₀).trans (div_self n0))) T₀ hT₀ powerSeries _ p A1 pp pM O σ vp valuationLtOne_6 c₂ mv
      exacts [⟨.inl (c', T, φ, c₁), y0Impl, h⟩, ⟨.inr (.inl (c', a, c₁)), y0Impl, h⟩, ⟨.inr (.inr (c', c)), h⟩]) (by
      intro i s hs
      rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
      · rcases i with i | i | i <;> simp only [Finset.sum_empty, Sum.elim_inl, Sum.elim_inr] <;> positivity
      rcases i with ⟨c', T, φ, c₁⟩ | ⟨c', a, c₁⟩ | ⟨c', c₁⟩
      · exact ((existsNumberFieldSubalgebra τ k c' _ 𝔥 N (constInProof_2 q P) v T φ c₁ s _ hinImpl ((dimForAllData c').1 (hs p hp).1) (yr c') sumBound hpr (BinaryPolynomialImpl.trans PQ)
          (hk.trans PQ) (hN.trans (Nat.pow_le_pow_right two_pos PQ)) h0 (fun c => hh c c') ⟨p, hp⟩
          fun p hp => (hs p hp).2).resolve_left fun h => evalEqOne (sizeInProof_2 h (t1.trans top))).trans (add_le_add_right t1 _)
      · exact ((addPos τ k c' _ 𝔥 N (constInProof_2 q P) v (fun c => a c) c₁ s _ hinImpl ((dimForAllData c').1 (hs p hp).1) (yr c') sumBound hpr
          (BinaryPolynomialImpl.trans PQ) (hk.trans PQ) (hN.trans (Nat.pow_le_pow_right two_pos PQ)) h0 (fun c => hh c c')
          ⟨T₀, hT₀, fun c hc => div_ne_zero (powerSeries c hc) (hs p hp).1⟩ (fun c => (a c).2.le.trans subringInProof_12) ⟨p, hp⟩
          fun p hp => (hs p hp).2).resolve_left fun h => evalEqOne (sizeInProof_2 h (t2.trans top))).trans (add_le_add_right t2 _)
      · have := (hB k _ (gAImpl q P) s (hs p hp).1 fun p hp => (hs p hp).2).trans (hh c₁ c')
        exact (le_div_iff₀' (Nat.cast_pos.2 A1)).2 this)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_finset, NumberField.Embeddings.card, hq, nsmul_eq_mul] at key
  rw [Fintype.card_fun, Fintype.card_fin, hq, ← add_assoc, ← add_mul, ← Nat.cast_add] at key
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have b1Impl : ((q * (2 ^ q * (Module.finrank ℚ k * q)) + q * (gAImpl q P ^ q * q) : ℕ) : ℝ) ≤ constInProof q P :=
    Nat.cast_le.2 (by unfold constInProof; gcongr)
  have b2Impl := mul_le_mul_of_nonneg_right b1Impl (add_nonneg (div_nonneg h0 (zero_le_one.trans IsNoetherianRingIsAlgebraicCondition)) submoduleInProof_24)
  have b3Impl := analyticAtEqEval (n := constInProof q P) h0 P0 (zero_lt_one.trans_le IsNoetherianRingIsAlgebraicCondition)
    (by exact_mod_cast (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have b4Impl := analyticAtEqEval (n := (q * q : ℕ)) h0 P0 (Nat.cast_pos.2 A1) (by exact_mod_cast Nat.le_succ _)
  have pointSubmoduleLePow : Height.logHeight y / P ≤ Height.logHeight y / A :=
    div_le_div_of_nonneg_left h0 (Nat.cast_pos.2 A0Impl) (Nat.cast_le.2 AP)
  have phiInProof := div_nonneg h0 P0.le
  linarith
end SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition
end

section
namespace SiegelModularVarieties.GaloisOrbitLemmas
open Matrix Complex
open SiegelModularVarieties.MumfordTateBounds (snocLast subalgebraInProof DerivationMvPolynomialCondition)
theorem hscalarInProof_5 : ContainsSpecialLinearNumberField_6 → NumberFieldPrimeCondition → SubringSubCondition_5 → ThetaFunctions.hscalarImpl → LieValuationPrimesCondition → SiegelOptimalBounds.SubringValuationConditionCondition := by
  intro hD discrInProof_3 hunitInProof_6 hF hL g M R₀ lv hnGe
  have hR := hnGe.1.factorialBound
  have M0 := hnGe.1.aIdentity
  have hDvdIdentity_2 := lv.1
  have hQ := lv.2.1
  obtain ⟨A0Impl, B, bAImpl, addBound_13, hS⟩ : ∃ A B : ℕ, A ≤ R₀ ∧ B ≤ R₀ ∧ ∀ (τ : Pt g) (k : snocLast) [NumberField k] (c₀ : toLexInProof g M)
      (y : toLexInProof g M → k), subalgebraInProof M k τ → spanBound M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = matrixIdentity_3 M c₀ τ c) →
      Height.logHeight y ≤ A * (Module.finrank ℚ k : ℝ) ^ B * (1 + Real.log |(NumberField.discr k : ℝ)|) :=
    ⟨_, _, le_rfl, le_rfl, hnGe.1.sz⟩
  obtain ⟨continuousGtFderiv, b₁, hD⟩ := hD R₀ hR
  obtain ⟨c, b₂, hunitInProof_6⟩ := hunitInProof_6 g M lv R₀ hR hnGe
  obtain ⟨C, e₁, hC⟩ := SiegelOptimalBounds.infinitePlaceEqZero_4 M
  refine SiegelOptimalBounds.SubalgebraSubIffCondition_2.mono (c := 2 * ((A0Impl + 2 + (B + continuousGtFderiv)) * (c + C + 2))) (fun τ k N hinImpl ⟨𝔥, sumBound, hden⟩ => ?_) (by
    have b0Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 34 bAImpl)
    have b1Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 34 addBound_13)
    have b2Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 34) b₁)
    have b3Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.up (k := 34) b₂)
    have b4Impl := fun j => SiegelOptimalBounds.Le.subInProof_2 (j := j) (SiegelOptimalBounds.cardLeMinpoly 34 hnGe.1.le.1)
    refine SiegelOptimalBounds.up (SiegelOptimalBounds.polynomialIdentity_2 (k := 34) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact b0Impl _
      | with_reducible exact b1Impl _
      | with_reducible exact b2Impl _
      | with_reducible exact b3Impl _
      | with_reducible exact b4Impl _
      | with_reducible apply SiegelOptimalBounds.Le.add
      | with_reducible apply SiegelOptimalBounds.Le.mul
      | with_reducible apply SiegelOptimalBounds.Le.pow
      | with_reducible apply SiegelOptimalBounds.Le.primrecGtFactorial
      | with_reducible apply SiegelOptimalBounds.Le.max
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.primeLogbPrime
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.ofRealIdentity_3
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.add
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mul
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.pow
      | with_reducible apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.max
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_31
      | with_reducible apply SiegelOptimalBounds.Le.cardInProof_26
      | (apply SiegelOptimalBounds.Le.mvPolynomialOfNat; decide)
      | (apply SiegelOptimalBounds.AbsOfNonnegLeRflCondition.mvPolynomialOfNat; norm_num; done))
  clear e₁ b₁ b₂
  obtain ⟨𝒯, ⟨-, -, _, _, _, -, -, -, -, -, hb⟩, -⟩ := hQ
  obtain ⟨T, hT, hχ⟩ := hb.aevalIdentity_3 τ hinImpl.1
  obtain ⟨c₀, hc₀⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hb.card T hT]; positivity)
  have n0 : spanBound M τ c₀ ≠ 0 := Finset.prod_ne_zero_iff.1 hχ c₀ hc₀
  set k₀ : snocLast := IntermediateField.adjoin ℚ ({ex (1 / (8 * M ^ 2))} ∪ Set.range (matrixIdentity_3 M c₀ τ)) with hk₀
  have le : k₀ ≤ k := IntermediateField.adjoin_le_iff.2 (by
    rintro x (rfl | ⟨i, rfl⟩)
    exacts [hinImpl.2.2.1, hinImpl.2.2.2 _ _])
  haveI := hinImpl.2.1
  haveI fd : FiniteDimensional ℚ k₀ :=
    Module.Finite.of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion le).injective
  haveI : NumberField k₀ := {}
  have detLeCard : Module.finrank ℚ k₀ ≤ Module.finrank ℚ k :=
    LinearMap.finrank_le_finrank_of_injective (f := (IntermediateField.inclusion le).toLinearMap)
      (IntermediateField.inclusion le).injective
  have algebraMapAddApply : ∀ i, matrixIdentity_3 M c₀ τ i ∈ k₀ := fun i => IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
  have hLogEqAddNonneg : subalgebraInProof M k₀ τ := ⟨hinImpl.1, fd, IntermediateField.subset_adjoin _ _ (Or.inl rfl), fun c' i => by
    have : matrixIdentity_3 M c' τ i = matrixIdentity_3 M c₀ τ i / matrixIdentity_3 M c₀ τ c' := by
      simp only [matrixIdentity_3]; rw [div_div_div_cancel_right₀ n0]
    rw [this]; exact div_mem (algebraMapAddApply _) (algebraMapAddApply _)⟩
  set y : toLexInProof g M → k₀ := fun i => ⟨_, algebraMapAddApply i⟩ with hy
  set d := Module.finrank ℚ k₀ with hd
  have d1 : 1 ≤ d := Module.finrank_pos
  set W : ℝ := Module.finrank ℚ k * Real.log (3 * N) + 2 with hW
  have submoduleMatrix : (1 : ℝ) ≤ N := by exact_mod_cast hden.1
  have l1 : 1 ≤ Real.log (3 * N) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have derivationMvPolynomial : (1 : ℝ) ≤ Module.finrank ℚ k := by exact_mod_cast d1.trans detLeCard
  have uniformPointsIffValuationSubring : (Module.finrank ℚ k : ℝ) + 2 ≤ W := by nlinarith
  have IsOpenConvexCondition : Real.log (3 * N) ≤ W := by nlinarith
  set n := ⌈W⌉₊ with hn
  have nW : W ≤ n := Nat.le_ceil W
  have hPowEqCeilLtAddOne_2 : (n : ℝ) ≤ W ^ 2 := by nlinarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ W)]
  have n2Impl : 2 ≤ n := by exact_mod_cast (by linarith : (2 : ℝ) ≤ n)
  have totalDegreeIffEval : d ≤ n := detLeCard.trans (by exact_mod_cast (by linarith : (Module.finrank ℚ k : ℝ) ≤ n))
  set P := n ^ (A0Impl + 2 + (B + continuousGtFderiv)) with hP
  have instProperSpaceMatrix : n ^ 2 ≤ P := Nat.pow_le_pow_right (by omega) (by omega)
  have BinaryPolynomialImpl : 2 * n ≤ P := by nlinarith
  have AP : 2 * (A0Impl + 1) * (d ^ B * d ^ continuousGtFderiv) ≤ P := by
    rw [hP, pow_add n (A0Impl + 2), ← pow_add d]
    refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left totalDegreeIffEval _)
    have := Nat.lt_two_pow_self (n := A0Impl + 1)
    calc 2 * (A0Impl + 1) ≤ 2 ^ (A0Impl + 2) := by rw [pow_succ]; omega
      _ ≤ _ := Nat.pow_le_pow_left n2Impl _
  have IsPrimeMvPolynomialCondition : N ≤ 2 ^ P := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) BinaryPolynomialImpl)
    have a : (3 * N : ℝ) ≤ Real.exp n := by
      rw [← Real.log_le_iff_le_exp (by positivity)]; linarith
    have b : Real.exp n ≤ 4 ^ n := by
      rw [← mul_one (n : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
    have : (N : ℝ) ≤ 2 ^ (2 * n) := by rw [pow_mul]; norm_num; linarith
    exact_mod_cast this
  have subringInProof_36 : (2 : ℝ) ≤ P := by exact_mod_cast (by omega : 2 ≤ P)
  have top : (P : ℝ) ^ (c + C + 2) ≤ W ^ (2 * ((A0Impl + 2 + (B + continuousGtFderiv)) * (c + C + 2))) := by
    rw [hP, Nat.cast_pow, ← pow_mul, pow_mul W]
    exact pow_le_pow_left₀ (by positivity) hPowEqCeilLtAddOne_2 _
  classical
  rcases hunitInProof_6 τ k₀ c₀ y 𝔥 N _ P ((NumberField.discr k₀).natAbs.primeFactors.filter fun p => ¬ p ∣ M) hLogEqAddNonneg n0
    (fun _ => rfl) sumBound hden (by omega) (by positivity) AP (by omega) IsPrimeMvPolynomialCondition (fun p hp => by
      obtain ⟨hp, hPDvdM⟩ := Finset.mem_filter.1 hp
      have pp := Nat.prime_of_mem_primeFactors hp
      obtain ⟨O, σ, hO, hI, a, ha, hNeInProof⟩ := discrInProof_3 k₀ p pp (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors hp))
      refine ⟨pp, hPDvdM, O, σ, hO, hI, ?_⟩
      by_contra hno
      push Not at hno
      have countableMvPolynomial : p.Coprime M := (Nat.Prime.coprime_iff_not_dvd pp).2 hPDvdM
      have htFinrankBound : p.Coprime (8 * M ^ 2) :=
        Nat.Coprime.mul_right (countableMvPolynomial.coprime_dvd_right (Dvd.dvd.trans (by norm_num) hDvdIdentity_2)) (countableMvPolynomial.pow_right 2)
      have hz := hI.aevalEqU (valuationEqOne_105 O hO htFinrankBound) (powIdentity_83 (n := 8 * M ^ 2) (by positivity))
      push_cast at hz
      refine hNeInProof (IntermediateField.adjoin_induction ℚ (p := fun x _ => σ x = x) ?_ ?_ ?_ ?_ ?_ ha)
      · rintro x (rfl | ⟨i, rfl⟩)
        exacts [hz, hno i]
      · intro q; simp
      · intro a b _ _ ha hb; rw [map_add, ha, hb]
      · intro a _ ha; rw [map_inv₀, ha]
      · intro a b _ _ ha hb; rw [map_mul, ha, hb]) with ⟨𝔫, X, hNeInProof, ht, hmt, hX, hle⟩ | hsum
  · refine Or.inr ⟨𝔫, X, hNeInProof, fun A hA => ((hL g 𝔫 τ).2 ht).2.1 A hA, hmt, ht.1, hX, hle.trans (le_trans ?_ top)⟩
    exact pow_le_pow_right₀ (by linarith) (by omega)
  · left
    have split : ∑ p ∈ (NumberField.discr k₀).natAbs.primeFactors, Real.log p ≤ C + ∑ p ∈
        (NumberField.discr k₀).natAbs.primeFactors.filter fun p => ¬ p ∣ M, Real.log p := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => p ∣ M)]
      refine add_le_add_left (le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
        fun p _ _ => Real.log_natCast_nonneg p) hC) _
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd M0 (Finset.mem_filter.1 hp).2))
    have inrGt : (1 : ℝ) ≤ d := by exact_mod_cast d1
    have h1 := (hS τ k₀ c₀ y hLogEqAddNonneg n0 fun _ => rfl).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (hD k₀) 1) (by positivity))
    have h2 := hLeIdeal (Height.logHeight_nonneg y) (Nat.cast_nonneg A0Impl) (one_le_pow₀ inrGt) (one_le_pow₀ inrGt)
      (Nat.cast_nonneg C) (by positivity : (0 : ℝ) ≤ (P : ℝ) ^ c) (by push_cast; rfl) h1 (split.trans (add_le_add_right hsum _))
    have h3 : Height.logHeight y ≤ (P : ℝ) ^ (c + C + 2) := by
      have a : ((2 * (A0Impl + 1) * (d ^ B * d ^ continuousGtFderiv) : ℕ) : ℝ) ≤ P := by exact_mod_cast AP
      have b : (1 + C : ℝ) ≤ (P : ℝ) ^ C := by
        have := one_add_mul_le_pow (a := (1 : ℝ)) (by norm_num) C
        exact le_trans (by linarith) (pow_le_pow_left₀ (by norm_num) (by linarith : (1 + 1 : ℝ) ≤ P) C)
      have b1Impl : (P : ℝ) ^ C ≤ P ^ (c + C) := pow_le_pow_right₀ (by linarith) (by omega)
      have b2Impl : (P : ℝ) ^ c ≤ P ^ (c + C) := pow_le_pow_right₀ (by linarith) (by omega)
      have b0Impl : (0 : ℝ) ≤ P ^ (c + C) := by positivity
      calc _ ≤ _ := h2
        _ ≤ P * (P * (P : ℝ) ^ (c + C)) := mul_le_mul a (by nlinarith) (by positivity) (by positivity)
        _ = _ := by ring
    have y0Impl : y ≠ 0 := fun e => by
      have := congrArg (fun f : toLexInProof g M → k₀ => (f c₀ : ℂ)) e
      simp [hy, matrixIdentity_3, n0] at this
    obtain ⟨s, s0, hs⟩ := hF k₀ _ y y0Impl
    refine ⟨by positivity, s / spanBound M τ c₀, div_ne_zero (by exact_mod_cast s0) n0, fun i => ?_⟩
    have e : (s : ℂ) / spanBound M τ c₀ * spanBound M τ i = ((s * y i : k₀) : ℂ) := by
      simp only [hy, matrixIdentity_3, MulMemClass.coe_mul]; field_simp
    rw [e]
    refine ⟨le (s * y i).2, (hs i).1.map (IsScalarTower.toAlgHom ℤ k₀ ℂ), fun σ => ?_⟩
    exact ((hs i).2 (σ.toRingHom.comp (algebraMap k₀ ℂ))).trans (Real.exp_le_exp.2 (h3.trans top))
end SiegelModularVarieties.GaloisOrbitLemmas
end
