import P.PureShimuraBounds.CongruenceSpans.FiniteOfDegreeEqTot
import P.PureShimuraBounds.CongruenceSpans.SubringCondition
import P.PureShimuraBounds.ModelsAndOptimalHeights.ValuationLtOne
import P.IntegralShimuraModels.MaximalSpecialFiniteness.SubringIdentityColIdentity
import P.PureShimuraBounds.CongruenceSpans.DifferentialRatFunc

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds.M.ToIffJacTheory
open PureShimura PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimuraBounds.K Matrix
variable {R R' N : ℕ} {κ ι α β : Type} [Fintype κ] [Fintype ι] [LstSubgroupCondition ℂ α] [LstSubgroupCondition ℂ β]
theorem impAevalIff {a : α} {b : β} (h : SubmoduleMatrixCondition ℂ R a b) (l : R ≤ R') : SubmoduleMatrixCondition ℂ R' a b :=
  fun j => (h j).imp fun _ p => ⟨⟨p.1.1.trans l, fun m => (p.1.2 m).up l⟩, p.2⟩
theorem aevalIff_2 {f g : α → ℂ} (h : addSubmonoidInProof ℂ R fun p : α × ℂ => p.2 * g p.1 - f p.1) (h' : addSubmonoidInProof ℂ R fun p : α × ℂ => p.2) (a : α) :
    SubmoduleMatrixCondition ℂ R a (f a / g a) := by
  by_cases z : g a = 0
  · exact polynomialNotForall h' (div_eq_zero_iff.2 (.inr z)) ⟨1, one_ne_zero⟩
  · exact polynomialNotForall h (sub_eq_zero.2 (div_mul_cancel₀ _ z)) ⟨f a / g a + 1, show (_ + 1) * g a - f a ≠ 0 by
      rwa [add_mul, div_mul_cancel₀ _ z, one_mul, add_sub_cancel_left]⟩
theorem mulIdentityCardGt (b : ContainsSpecialLinearImpl R) (n : Fintype.card κ ≤ R) (l : N ≤ R) (x : κ → ℂ) (i j : κ) :
    SubmoduleMatrixCondition ℂ (A 1 R) x (x i / x j) ∧ ∀ v : ℂ, SubmoduleMatrixCondition ℂ (A 1 R) (x, v) (x i ^ N * v / x j ^ N) := by
  have : mulIdentity (cardGt b) (Fintype.card κ) 0 := ⟨n⟩
  have : mulIdentity (cardGt b) N 0 := ⟨l⟩
  exact ⟨aevalIff_2 (f := fun x : κ → ℂ => x i) (g := fun x : κ → ℂ => x j) (P.mono (natDegreeNeEval_2 (cardGt b) 30) (cardGtMvPolynomial b 30)) (P.mono (natDegreeNeEval_2 (cardGt b) 30) (cardGtMvPolynomial b 30)) x,
    fun v => aevalIff_2 (f := fun p : (κ → ℂ) × ℂ => p.1 i ^ N * p.2) (g := fun p : (κ → ℂ) × ℂ => p.1 j ^ N) (P.mono (natDegreeNeEval_2 (cardGt b) 30) (cardGtMvPolynomial b 30))
      (P.mono (natDegreeNeEval_2 (cardGt b) 30) (cardGtMvPolynomial b 30)) (x, v)⟩
theorem aevalIdentity_18 (b : ContainsSpecialLinearImpl R) (n : Fintype.card κ ≤ R) (n' : Fintype.card ι ≤ R) (l : N ≤ R) (ε : κ → Fin N → ι)
    {S : (ι → ℂ) × (ι → ℂ) → Prop} (h : ElimCardValuationSubringCondition R S) :
    ElimCardValuationSubringCondition (A 1 R) fun w : κ → ℂ => ∃ u : ι → ℂ, ∃ t : ℂ, S (u, u) ∧ t ≠ 0 ∧ ∀ i, w i = t * ∏ j, u (ε i j) := by
  have : mulIdentity (cardGt b) (Fintype.card κ) 0 := ⟨n⟩
  have : mulIdentity (cardGt b) (Fintype.card ι) 0 := ⟨n'⟩
  have : mulIdentity (cardGt b) N 0 := ⟨l⟩
  have := (logDet.subringLinearMap (s := cardGt b) h).comp
  exact addSubmonoidImp b
theorem evalIff {F : ℕ → ℕ} (g : submoduleCompletion F) (no : CardAlgebraicIndependentCondition F) (de : SubmoduleAnalyticOnNhdCondition F) (un : CardGeneralPositionCondition F) (rtImpl : SubringMatrixCondition_5 F) {T : subgroupInProof} (m : T.AlgebraicNumbersMatrixIntermediate) (h : modelInProof_2 m R) :
    ∃ c : AlgebraicNumbersImpl, c ≠ 0 ∧ ∀ I, submoduleAddSubmonoid m (F^[5] R) (c • m.J I) := by
  classical
  obtain ⟨ξ, hξ⟩ := (no T m R h).2.1
  have c := g.subMemSubmodule h.1
  obtain ⟨b, h1, -, h2, h3, -⟩ := id h
  have n' := ValInvImpTheory.ad (j := 0) b h2 (ValInvImpTheory.coeffEqSupport (a := 1) b (by decide))
  have n := (ValInvImpTheory.ad b (ValInvImpTheory.evalGtIdentity b (ValInvImpTheory.powIdentity_2 h3) n') (ValInvImpTheory.coeffEqSupport (a := 1) b (by decide))).trans g.iterateAttributeLe
  replace n' := (ValInvImpTheory.finrankEqSubmodule b (ValInvImpTheory.powIdentity_2 h1) n').trans g.iterateAttributeLe
  choose t ht using fun (I : Fin (T.n + 1) → m.κ) (a : Fin T.n) => (T.rangeIff _).2 ⟨1, _, _, m.z1Impl (I a.succ), m.z1Impl (I 0), rfl⟩
  obtain ⟨e, he⟩ : ∃ e : T.Ω →+* ℂ, ∀ f, e (T.ι f) = T.ev ξ f := ⟨_, IsFractionRing.lift_algebraMap (g := (T.ev ξ).toRingHom) hξ⟩
  have q := mulIdentityCardGt (N := T.k * (T.n + 1)) (le_trans b c.2.1 : ContainsSpecialLinearImpl (F R)) (h1.trans c.2.1) (by omega) (inlEqPow m ξ)
  have a := g.iterateAttributeLe (R := F R) (j := 1)
  have r : ∀ I a, SubmoduleMatrixCondition ℂ (F (F R)) (inlEqPow m ξ) (e (T.φ (t I a))) := fun I _ => by
    rw [ht, map_div₀, he, he]; exact impAevalIff (q _ _).1 a
  refine un T m (F (F (F (F R)))) h.up _ m.J ξ _ (by omega) (by rw [Fintype.card_fun, Fintype.card_fin]; omega) hξ
    (fun I => ⟨m.matrixMorGt I, IntegralExpansions.P.matrixInProof_181 I, fun I' => ?_⟩) fun x => (m.imm x).imp fun I k =>
      right_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne k.1)
  rw [← he, ← he, m.jac I _ (ht I), m.jac I' _ (ht I'), map_mul, map_mul, map_pow, map_pow, he, he, mul_div_mul_comm, div_mul_eq_mul_div,
    ← map_div₀]
  exact rtImpl _ _ _ (show 65536 ≤ _ by omega) (((Fintype.card_prod _ _).trans (mul_one _)).trans_le (by omega)) (show 1 ≤ _ by omega) _ _ _
    (de T m _ h.up ξ e (t I') (t I) hξ he (by rintro ⟨a, u | u⟩; exacts [r I' a u, r I a u]))
    (impAevalIff ((q _ _).2 _) (by omega))
theorem submoduleGt_89 {D : Dt} {M k r : ℕ} {θ : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ} (h : GaloisActionOnPoints.BsImpl M k θ) : mvPolynomialInProof_2.submoduleInProof_3 D M θ k := by
  obtain ⟨⟨𝒯, b, -⟩, mvPolynomialInProof, f, -, u⟩ := h
  obtain ⟨k', w⟩ := b.full
  refine ⟨mvPolynomialInProof, fun j g => ⟨u j g, fun ⟨P, p, e⟩ => ⟨((w.2 j g).2 ⟨P, p, e⟩).1, fun γ m y x => ?_⟩⟩⟩
  rw [e _ (TorCondition.aevalMemO (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg m) x), e y x, pow_mul, mul_comm]
  exact (congrArg (MvPolynomial.aeval · P) (funext fun i => ((f i).2 γ m y x).trans (mul_comm _ _))).trans (SubmoduleEqvCondition.aevalIdentity_61 p _ _)
theorem matrixEqOne_31 (D : Dt) : submoduleInProof_31 D D 1 0 := ⟨fun x => by simp, ⟨by ext i j; simp [ad, Matrix.mul_apply],
  le_bot_iff.1 (Submodule.span_le.2 (by
    rintro _ ⟨x, -, y, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 ((show D.subDep 0 ≤ ⊥ from sInf_le ⟨fun x _ z u => by
      rw [(Submodule.mem_bot ℚ).1 u, Matrix.mulVec_zero]; exact zero_mem _, zero_mem _⟩) h), Matrix.mulVec_zero]
    exact zero_mem _))⟩, fun y u => by rwa [matrixInProof_4, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec, add_zero]⟩
end PureShimuraBounds.M.ToIffJacTheory
namespace PureShimura.AutomorphicModel.G
open Matrix Complex MvPolynomial PureShimura.AutomorphicForms PureShimura.AutomorphicForms.P PureShimura.GradedRingModels
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank isAlgebraicIff)
open PureShimuraBounds (mvPowerSeries_3 ExplicitInequalitiesImpl casesZero)
open PureShimuraBounds.M (subalgebraInProof submoduleAddSubmonoid inlEqPow withReducibleLeRfl)
open W (FInProof)
variable {D D' : Dt} {c : MatrixIsOpenConvexIsConnectedData D} {Y : filterInProof_5} {relIndexNeZero : IsOpenIsPreconnectedCondition} {T : subgroupInProof} (K : (existsMvPolynomialIdeal c Y relIndexNeZero).SubmoduleParSubalgebraMatrixBindData T) {F : ℕ → ℕ}
theorem secEqProd_2 (g : PureShimuraBounds.submoduleCompletion F) (sc : ∀ R (m : T.AlgebraicNumbersMatrixIntermediate), PureShimuraBounds.M.modelInProof_2 m R → ∃ c : GradedRingModels.AlgebraicNumbersImpl, c ≠ 0 ∧ ∀ I, submoduleAddSubmonoid m (F^[5] R) (c • m.J I))
    (k2Impl : W.CutOutInWeightEvenCondition K.pt K.g) (J₁ n) {α β j} (h : submonoidInProof_6 D D' α β) (J : subringMvPowerSeries_5 α j) (C : D'.BaseBaseIsAlgebraicYData) {M w e R : ℕ} (s1 : mvPowerSeries_3 D R) (s2 : mvPowerSeries_3 D' R)
    (lv : PureShimuraBounds.subringInProof M R) (nm : PureShimuraBounds.matrixInProof_2 C M (F R)) (supportEqUpdate : PureShimuraBounds.ElimCardValuationSubringCondition (F R) (PureShimuraBounds.MatrixCardCondition D'.X (C.θ M) fun y => C.θ M (matrixInProof_4 (1 : FlipCondition D'.n ℚ) *ᵥ y + 0)))
    (wt : mvPolynomialInProof_2.submoduleInProof_3 D' M (C.θ M) w) (k : T.k = w * (e + 1)) (kl : T.k ≤ F (F R)) : ∃ m, subalgebraInProof (casesZero F R) (subringIdentityColIdentity K J₁ n) α C M m ∧
      ∃ (ε : m.κ ≃ (Fin (e + 1) → Fin (C.r M))) (s s' : ℂ), ∀ y ∈ D.X, ∀ i,
        T.ev ((subringIdentityColIdentity K J₁ n).sec y) (m.z i) = (∏ l, C.θ M (algebraicIndependentEqZero α y) (ε i l) * (s * (j y)⁻¹ ^ w)) * s' := by
  obtain ⟨p, d, lm⟩ := lv
  obtain ⟨s, θ, s0, hθ, b⟩ := derivationEqTop c Y relIndexNeZero h J C p d wt
  have analyticAtInProof : ∀ y : D.X, s * (j y)⁻¹ ^ w ≠ 0 := fun y => mul_ne_zero s0 (pow_ne_zero w (inv_ne_zero (J.nz _ y.2)))
  have prodEqMul := fun m ε s' (f : FInProof K.pt K.g (h.subringInProof M) θ (C.𝒯 M) (e := e) m ε s') (y : D.X) i =>
    (f.ev.2 y i).trans (congrArg (· * s') (Finset.prod_congr rfl fun l _ => hθ y (ε i l)))
  have v : ∀ m ε s', FInProof K.pt K.g (h.subringInProof M) θ (C.𝒯 M) (e := e) m ε s' → ∀ (t : ℂˣ) (y : D.X) i, T.ev (K.pt (t, y)) (m.z i) =
      t * ((s * (j y)⁻¹ ^ w) ^ (e + 1) * s') * ∏ l, C.θ M (algebraicIndependentEqZero α y) (ε i l) := fun m ε s' f t y i =>
    (congrArg (T.ev · _) ((K.sc t 1 y).trans (by rw [mul_one])).symm).trans ((m.z1Impl i _ _).trans ((congrArg _ (prodEqMul m ε s' f y i)).trans (by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]; ring)))
  have ch := g.subMemSubmodule s1.1
  have r1 := nm.r
  have e1 : e + 1 ≤ T.k := k ▸ Nat.le_mul_of_pos_left _ wt.1
  have r2 : C.r M ^ (e + 1) ≤ F (F (F R)) := g.pow _
  have addBound := (PureShimuraBounds.ValInvImpTheory.ad (j := 0) (le_trans s1.1 ch.2.1) r1 (PureShimuraBounds.ValInvImpTheory.coeffEqSupport (a := 1) (le_trans s1.1 ch.2.1) (by decide))).trans g.iterateAttributeLe
  have zMod_4 : T.n ≤ R := (K.can.2.trans n).trans_le (le_trans (show Module.finrank ℝ (D.pp D.y₀) / 2 ≤ _ from
    (Nat.div_le_self _ _).trans ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ))) s1.2.1.1)
  have m0 : ∀ m ε s', FInProof K.pt K.g (h.subringInProof M) θ (C.𝒯 M) (e := e) m ε s' → PureShimuraBounds.M.modelInProof_2 m (F (F (F (F R)))) := fun m ε s' f => by
    have n1 : Fintype.card m.κ = C.r M ^ (e + 1) := (Fintype.card_congr ε).trans (by simp)
    have n2Impl := f.deg
    have z := fun y => mul_ne_zero (pow_ne_zero (e + 1) (analyticAtInProof y)) f.ev.1
    rw [Fintype.card_fin] at n2Impl
    refine ⟨show 65536 ≤ _ by omega, by omega, by omega, by omega, by omega, (congrArg (PureShimuraBounds.ElimCardValuationSubringCondition _) (funext fun x => propext ⟨?_, ?_⟩)).mp
      (PureShimuraBounds.K.P.eqvAddSubmonoid (PureShimuraBounds.M.ToIffJacTheory.aevalIdentity_18 (R := F (F (F R))) (show 65536 ≤ _ by omega) (by omega) ((Fintype.card_fin _).trans_le (by omega))
        (by omega) ε (PureShimuraBounds.K.P.eqvAddSubmonoid supportEqUpdate (by omega))) g.iterateAttributeLe)⟩
    · rintro ⟨u, t, ⟨y, o, r, _, tendstoGtAtTop, -, q⟩, t0, a⟩
      obtain ⟨y, rfl⟩ := surjectiveMulVec h o
      obtain rfl : u = _ := congrArg Prod.fst q
      refine ⟨K.pt (.mk0 _ (div_ne_zero (mul_ne_zero t0 (pow_ne_zero (e + 1) tendstoGtAtTop)) (z y)), y), funext fun i => (v m ε s' f _ y i).trans ?_⟩
      simp only [a, Units.val_mk0, div_mul_cancel₀ _ (z y), Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_fin]
      exact mul_assoc _ _ _
    rintro ⟨x, rfl⟩
    obtain ⟨⟨t, y⟩, rfl⟩ := K.pt.surjective x
    exact ⟨_, _, ⟨_, h.1.2 _ y.2, 1, 1, one_ne_zero, one_ne_zero, by simp only [L.matrixEqOne, one_mulVec, add_zero, one_smul]; rfl⟩,
      mul_ne_zero t.ne_zero (z y), v m ε s' f t y⟩
  obtain ⟨m, ε, s', f, maxLeMaxRightMap, E, e2, sizeInProof⟩ := k2Impl _ _ _ _ _ e _ b k fun m ε f => sc _ m (m0 m ε _ f)
  have powBoundInProof_63 : F^[5] (F (F (F (F R)))) ≤ casesZero F R := g.valuationBound 9
  have key : ∀ σ y y' u, σ (C.ζ M) = C.ζ M → (∀ c ∈ E, σ c.1 = c.1) → C.SrcTgtCoreConditionToRData σ y y' u → expSym M (u M) 1 → ∃ Φ, T.AlgebraicNumbersAlgebraMapCondition σ Φ ∧
      (∀ i, Φ (m.z i) = m.z i) ∧ ∀ N (A : Subgroup T.G), 0 < N → (∀ g, ∀ γ ∈ D'.subMembership N, α * (subringIdentityColIdentity K J₁ n).mat g = isAlgebraicIff γ.1 * α → g ∈ A) →
        ∀ x x' v, C.SrcTgtCoreConditionToRData σ (algebraicIndependentEqZero α ((subringIdentityColIdentity K J₁ n).pr x)) (algebraicIndependentEqZero α ((subringIdentityColIdentity K J₁ n).pr x')) v → expSym (M * N) (v (M * N)) (u (M * N)) →
          ∃ s : ℂˣ, T.SubgroupEquivSubmoduleCondition σ Φ A x (s • x') := fun σ y y' u a a' q r => by
    obtain ⟨Φ, f1, f2, f3Impl⟩ := sizeInProof σ _ _ a' (dimEqDim c Y relIndexNeZero h J C p d q)
      (fun N => h.le (dvd_mul_right M N)) fun (y y' : D.X) ⟨v, t, t'⟩ => by
        rw [mul_one] at t'
        have := mulGt_17 ((C.ex M σ p d a).2 _ _ v t (AdelicGaloisAction.expSym_2 t' r)).2.2 ((map_ne_zero σ).2 (analyticAtInProof y)) (analyticAtInProof y')
        simp only [← map_mul, ← hθ] at this
        exact this
    refine ⟨Φ, f1, f2, fun N A t l x x' v a b => ?_⟩
    have := f3Impl N A t (fun γ m => (h.zModIff.1 (h.le (dvd_mul_left N M) m)).elim fun δ k => l _ δ k.1 ((congrArg (α * ·.1.1)
      (K.g.symm_apply_apply γ)).trans k.2)) _ _ (K.pt.symm x).1 (K.pt.symm x').1 ⟨v, a, b⟩
    rwa [Prod.mk.eta, Prod.mk.eta, K.pt.apply_symm_apply, K.pt.apply_symm_apply] at this
  obtain ⟨ζ, z1Impl, z2Impl⟩ := HeckeWronskians.P.monicEqAlgebraMap ((E.finite_toSet.image Subtype.val).insert (C.ζ M)) (Set.forall_mem_insert.2
    ⟨(C.base M p d).2, Set.forall_mem_image.2 fun a _ => mem_algebraicClosure_iff.1 a.2⟩)
  exact ⟨m, ⟨⟨PureShimuraBounds.M.castLeMatrix s1, PureShimuraBounds.M.castLeMatrix s2, ⟨p, d, by omega⟩, ⟨(m0 m ε _ f).up, fun I => (maxLeMaxRightMap I).up powBoundInProof_63⟩, h.existsDetNatAbs⟩,
    ⟨fun g => ((congrArg (· ∈ m.Γ) (K.g.apply_symm_apply g)).to_iff.symm.trans (f.subMembership _)).trans h.zModIff, ⟨e, ε, fun x =>
      ⟨_, fun i => (congrArg (T.ev · _) (K.pt.apply_symm_apply x).symm).trans (v m ε s' f (K.pt.symm x).1 (K.pt.symm x).2 i)⟩,
      fun A _ => A.card_le_univ.trans ((Nat.le_succ _).trans f.deg.ge), f.aevalIdentity_3⟩, ζ, (z1Impl.tower_top (A := ℚ)).isAlgebraic,
      fun σ y y' u a => key σ y y' u (HeckeWronskians.P.eqLocusFieldRingHomEq (z2Impl _ (.inl rfl)) a) fun b t => HeckeWronskians.P.eqLocusFieldRingHomEq (z2Impl _ (.inr ⟨b, t, rfl⟩)) a⟩,
    fun σ y y' u a => key σ y y' u (a _ (withReducibleLeRfl nm.ζ)) fun b t => a _ (withReducibleLeRfl (PureShimuraBounds.K.P.algebraMapIff_2 (algebraMap GradedRingModels.AlgebraicNumbersImpl ℂ) (e2 b t)) powBoundInProof_63)⟩,
    ε, s, s', fun y q i => (congrArg (fun z => T.ev (K.pt (1, z)) _) (difPosMatEq q)).trans (prodEqMul m ε s' f ⟨y, q⟩ i)⟩
theorem subgroupEvalIff (Y : filterInProof_5) (relIndexNeZero : IsOpenIsPreconnectedCondition) (aevalMemSubmodule_2 : CharZeroIsAlgClosedCondition_3) {S : EvenAevalIdentityValuationData} (g : PureShimuraBounds.submoduleCompletion F) (nm : ExplicitInequalitiesImpl F S) (no : PureShimuraBounds.M.CardAlgebraicIndependentCondition F) (de : PureShimuraBounds.M.SubmoduleAnalyticOnNhdCondition F)
    (un : PureShimuraBounds.M.CardGeneralPositionCondition F) (rtImpl : PureShimuraBounds.M.SubringMatrixCondition_5 F) : PureShimuraBounds.M.MatrixMatrixCondition_3 (casesZero F) S ∧ PureShimuraBounds.M.SubgroupMvPolynomialCondition (casesZero F) S := by
  have sc := fun (T : subgroupInProof) R (m : T.AlgebraicNumbersMatrixIntermediate) => PureShimuraBounds.M.ToIffJacTheory.evalIff (R := R) g no de un rtImpl m
  have supportEqUpdate := fun D M R (s : mvPowerSeries_3 D R) (l : PureShimuraBounds.subringInProof M R) => nm.grImpl D D 1 0 M M R s s l l (fun i j => by
    rw [one_apply]; split_ifs; exacts [Int.cast_one (R := ℚ) ▸ PureShimuraBounds.M.subringStarIdentity s.1 le_rfl, Int.cast_zero (R := ℚ) ▸ PureShimuraBounds.M.subringStarIdentity s.1 zero_le_one])
    (fun _ => show PureShimuraBounds.IsAlgebraicSubringCondition R (0 : ℝ) from Int.cast_zero (R := ℝ) ▸ PureShimuraBounds.M.subringStarIdentity s.1 zero_le_one) (PureShimuraBounds.M.ToIffJacTheory.matrixEqOne_31 D)
  have tj : ∀ {D D' : Dt} {α β}, submonoidInProof_6 D D' α β → ∃ j, subringMvPowerSeries_5 α j ∧ (D = D' → α ≍ (1 : FlipCondition D.n ℚ) → j = 1) := fun h =>
    h.existsDetNatAbs.elim fun d k => let ⟨j, a, b, c, e, _, f, g⟩ := aevalMemSubmodule_2 _ _ d _ k; ⟨j, ⟨a, b, c, f, g⟩, e⟩
  have J₁ : ∀ D : Dt, subringMvPowerSeries_5 (D := D) (D' := D) 1 1 := fun D => (tj submonoidInProof_18).elim fun j k => k.2 rfl .rfl ▸ k.1
  have key : ∀ {D D' : Dt} {α β j}, submonoidInProof_6 D D' α β → subringMvPowerSeries_5 α j → ∀ (C : D'.BaseBaseIsAlgebraicYData) {M w}, 0 < M → 3 ∣ M → mvPolynomialInProof_2.submoduleInProof_3 D' M (C.θ M) w → ∀ e,
      ∃ (c : MatrixIsOpenConvexIsConnectedData D) (T : subgroupInProof), c.N = complexDimension D.L D.y₀ ∧ T.k = w * (e + 1) ∧ ∃ K : (existsMvPolynomialIdeal c Y relIndexNeZero).SubmoduleParSubalgebraMatrixBindData T, W.CutOutInWeightEvenCondition K.pt K.g := fun {D D' α β j} h J C M w p d wt e => by
    obtain ⟨⟨c, -⟩, c', -⟩ := And.intro (Y.addBound_2 D) (Y.addBound_2 D')
    obtain ⟨_, θ, -, -, m⟩ := derivationEqTop c Y relIndexNeZero h J C p d wt
    obtain ⟨T, k⟩ := W.existsSubgroup_3 (existsMvPolynomialIdeal c Y relIndexNeZero) _ ⟨⟨_, w, _, e, θ, m.toBsImpl, rfl⟩, rNeAlgebraMap c Y relIndexNeZero h J C⟩
    have := (Y.mulVecLinArithmeticAction D D' α ⊤ _ h.topEqAlg AutomorphicForms.IntermediateFieldAdjoinCondition.inlEqMvPolynomial).2.2.1
    rw [Submodule.map_top, LinearMap.range_eq_top.2 fun x => ⟨β *ᵥ x, (mulVec_mulVec _ _ _).trans (by rw [h.2.2.2, one_mulVec])⟩,
      show D.minpolyIdentity ⊤ D.y₀ = complexDimension D.L D.y₀ by rw [Dt.minpolyIdentity, show submoduleInProof_2 (⊤ : CoeffConstantZeroCondition D.n) = ⊤ from top_unique fun _ _ => L.yMemSubmodule, top_inf_eq]; rfl] at this
    exact ⟨c, T, (Nat.succ.inj (J.wr c c').1).symm.trans ((Y.wz D' M _ _ _ p d (C.base M p d).1 c' _ (h.1.2 _ mvPolynomialEqSum)).1.trans this), k⟩
  refine ⟨fun D R l D' α M analyticAtInProof lR s h => ?_, fun D M R s l => ?_⟩
  · choose β v using fun i => (h i).1.elim fun _ ⟨_, a, β, b, e, e', _⟩ => (⟨β, a, b, e, e'⟩ : ∃ β, submonoidInProof_6 D (D' i) (α i) β)
    choose j J _ using fun i => tj (v i)
    have N := fun i => nm.nm _ _ R (h i).2.1 (h i).2.2
    choose w wl wt using fun i => (N i).bs
    replace wt := fun i => PureShimuraBounds.M.ToIffJacTheory.submoduleGt_89 (wt i)
    choose e he using fun i => Nat.exists_eq_succ_of_ne_zero (Finset.prod_pos (s := Finset.univ.erase i) fun i _ => (wt i).1).ne'
    replace he : ∀ i, ∏ i, w i = w i * (e i + 1) := fun i => (Finset.mul_prod_erase _ w (Finset.mem_univ i)).symm.trans (congrArg _ (he i))
    obtain ⟨c, T, n, k, K, k2Impl⟩ := key (v ⟨0, analyticAtInProof⟩) (J _) _ (h _).2.2.1 (h _).2.2.2.1 (wt _) (e ⟨0, analyticAtInProof⟩)
    have ch := g.subMemSubmodule s.1
    exact ⟨T, subringIdentityColIdentity K (J₁ D) n, fun i => (secEqProd_2 K g (sc T) k2Impl _ n (v i) (J i) _ s (h i).2.1 (h i).2.2 (N i) (supportEqUpdate _ _ _ (h i).2.1 (h i).2.2)
      (wt i) (k.trans ((he _).symm.trans (he i))) ((k.trans (he _).symm).trans_le ((Finset.prod_le_pow_card _ _ _ fun i _ => wl i).trans
        (g.pow _ le_rfl ((Finset.card_fin l).trans_le (by omega)))))).imp fun _ => And.left⟩
  obtain ⟨w, wl, wt⟩ := (nm.nm D M R s l).bs
  replace wt := PureShimuraBounds.M.ToIffJacTheory.submoduleGt_89 wt
  obtain ⟨c, T, n, k, K, k2Impl⟩ := key submonoidInProof_18 (J₁ D) _ l.1 l.2.1 wt 0
  obtain ⟨m, a, ε, t, t', b⟩ := secEqProd_2 K g (sc T) k2Impl (J₁ D) n submonoidInProof_18 (J₁ D) _ s s l (nm.nm D M R s l) (supportEqUpdate D M R s l) wt k
    ((k.trans (mul_one w)).trans_le (wl.trans (g.auxTerm _)))
  exact ⟨T, _, m, ⟨a, rfl⟩, (k.trans (mul_one w)).symm ▸ wt, ε.trans (Equiv.funUnique (Fin 1) _), t * t', fun y q i => (b y q i).trans
    ((congrArg (· * t') (by simp [adjoinIff, mul_comm])).trans (mul_right_comm t _ t'))⟩
end PureShimura.AutomorphicModel.G
