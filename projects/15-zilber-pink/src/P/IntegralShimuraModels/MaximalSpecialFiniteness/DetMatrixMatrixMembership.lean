import P.IntegralShimuraModels.FrobeniusCongruences.ApplyMulLtOneOfLtOfLe
import P.IntegralShimuraModels.FrobeniusCongruences.DetMatrixInj

set_option autoImplicit false
noncomputable section
namespace PureShimura.HeckeFrobenius.subringInProof_17
open Matrix PureShimura.L PureShimura.GradedRingModels PureShimura.GradedRingModels.subgroupInProof PureShimura.GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate PureShimura.IntegralExpansions PureShimura.HeckeFrobenius.Q MvPowerSeries
open PureShimura.HeckeFrobenius.P hiding mvPolynomialInProof_3
open PureShimura.AdelicGaloisAction (isAlgebraicIff expSym_3 isSymmInProof linExpSym)
open PureShimura.matrixInProof_3 (valuationSubringInProof DenEqvCondition Eqv idealEqFinrank algebraicIndependentEqZero)
variable {D : Dt} {p d : ℕ} {V : ValuationSubring ℂ} {C : D.BaseBaseIsAlgebraicYData} {T : subgroupInProof} {o : SubgroupMatRangeMatData T D} {m : T.AlgebraicNumbersMatrixIntermediate} {g : T.G} {s : ℂˣ} {x : T.X}
  {Φ : valuationSubringArithmeticAction T} {I : toLexInProof m} {τ : matrixInProof_7 T} {σ : ℂ ≃+* ℂ} {u : ℕ → FlipCondition D.n ℤ}

theorem renameEqAeval (t : ℂˣ) (x : T.X) (i) : T.ev (t • x) (m.z i) = t.1 * T.ev x (m.z i) := (m.z1Impl i t x).trans (congrArg (· * _) (pow_one _))
theorem existsValuationSubringAlgebraMap (h : m.DifferentiableExpCondition_2 V) (x : T.X) : ∃ t : ℂˣ, m.Pt V (t • x) := by
  obtain ⟨c, k, n⟩ := ((m.pts _).1 ⟨x, rfl⟩).1
  obtain ⟨i₀, r⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 by rintro rfl; exact m.hDegreeEqE.1.ne (by simpa using m.hDegreeEqE.2 _ k))
  obtain ⟨i, -, l⟩ := Finset.univ.exists_max_image (fun i => V.valuation (T.ev x (m.z i))) ⟨i₀, Finset.mem_univ _⟩
  have q' := V.valuation.pos_iff.1 ((V.valuation.pos_iff.2 (n _ r)).trans_le (l i₀ (Finset.mem_univ _)))
  have a : ∀ k, T.ev ((Units.mk0 _ q')⁻¹ • x) (m.z k) ∈ V := fun k => (V.valuation_le_one_iff _).1 (by
    rw [renameEqAeval, map_mul, Units.val_inv_eq_inv_val, map_inv₀]; exact inv_mul_le_one_of_le₀ (l k (Finset.mem_univ _)) zero_le)
  obtain ⟨N, b, e⟩ := h i
  refine ⟨_, a, by_contra fun k => ?_⟩
  have := congrArg (fun f => V.valuation (T.ev ((Units.mk0 _ q')⁻¹ • x) f)) e
  simp only [map_pow, renameEqAeval, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ q', map_one, one_pow, map_sum] at this
  refine this.symm.not_lt (V.valuation.map_sum_lt one_ne_zero fun c u => ?_)
  rw [map_mul, map_mul, mul_comm]
  exact mul_lt_one_of_lt_of_le (((V.valuation_le_one_iff _).2 (m.vMembership (K := ⊤) a _ (m.aevalMemDegree V c))).lt_of_ne fun z => k ⟨c, u, z⟩)
    ((V.valuation_le_one_iff _).2 (m.vMembership a _ (b c).2))
theorem mulIdentity_171 (s : ℂˣ) (g : T.G) (y : T.X) (i) : T.ev (s • g • y) (m.z i) = s.1 * T.ev y (T.ρ g⁻¹ (m.z i)) := by rw [renameEqAeval, smulInvSmulMulIdentityEq, inv_inv]
theorem algebraMapIdentity_180 (b : PbImpl s g Φ) (a : s.1 ∈ AlgebraicNumbersImpl) (i) : Φ (m.z i) = algebraMap AlgebraicNumbersImpl _ ⟨_, a⟩ * T.ρ g⁻¹ (m.z i) := fIdentity_2 fun y => by
  rw [b, mulIdentity_171, map_mul, AlgHom.commutes]; rfl
theorem matEqOne (g : T.G) : o.mat g * o.mat g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
theorem matInProof_2 (h : DenEqvCondition D D d (o.mat g)) : DenEqvCondition D D d (o.mat g⁻¹) :=
  let ⟨_, a, b, _⟩ := mulIdentity_101 h; left_inv_eq_right_inv b (matEqOne g) ▸ a
theorem matInProof_5 (g : T.G) : D.Hom D (o.mat g) := ((o.inj.2 _).1 ⟨g, rfl⟩).elim fun _ h => h.2.1
theorem matIdentity (h : s • g • x = x) : algebraicIndependentEqZero (o.mat g) (o.pr x) = o.pr x := by rw [← o.eqv, ← secAdjoinIffEq s, h]
section
variable (G : TwoFamGenSymData m V p) (c : OverValuationCondition m V x I τ) (r : m.RationalPointInProof AlgebraicNumbersImpl x) (z : T.ev x (m.z (I 0)) = 1)
include G c r z
theorem constantCoeffEqAlgebraicNumbers (h : s • g • x = x) : s.1 * constantCoeff (τ (T.ρ g⁻¹ (m.z (I 0)))) = 1 ∧ s.1 ∈ AlgebraicNumbersImpl :=
  have a := (congrArg _ (c.2.2.1 _)).trans ((mulIdentity_171 s g x _).symm.trans (h.symm ▸ z))
  ⟨a, eq_inv_of_mul_eq_one_left a ▸ inv_mem (coeffMemAlgebraicNumbers G c r _ 0)⟩
omit r z in
theorem coeffIdentity_291 (f : RationalPointAlgebraicNumbers_4 C o m x σ) (n : C.SrcTgtCoreConditionToRData σ (o.pr x) (o.pr x) u) {Ψ} (a : ClosedAppSubAppData C o m 3 σ u Ψ) {F} (h : Ψ F = F) (b) :
    σ (coeff b (τ F)) = coeff b (τ F) := by
  obtain ⟨A, l, k⟩ := m.intCard fun _ : Unit => F
  obtain ⟨N, inlInr_2, q⟩ := (o.op A).1 l.op
  obtain ⟨t, w⟩ := a.2.2 N A inlInr_2 q x x u n expSym_3
  obtain rfl := unfoldEqInProof (t := t) fun i => by rw [← f.1, ← w _ (wMemSubmodule l.le (m.fMembership_2 i)), a.2.1]
  exact (congrArg (coeff b) ((congrArg τ h).symm.trans (mapDomainEqDegree G c l.op l.le a.1.1 a.2.1 (by simpa only [one_smul] using w) F (k ())))).symm
end
theorem aevalEquivEqMinpoly (fn : YUCondition) (isHomogeneousIffValuation : ValuationSubringPrimeCondition_3) (aevalDistinct_5 : ExpSymMatCondition) (is : Is o 1 C 3 m) (G : TwoFamGenSymData m V p) (B : endInProof m V p s g Φ x I τ) (z : T.ev x (m.z (I 0)) = 1)
    (f : ∀ σ, IsAlgebraicCoeffCondition V 1 σ → RationalPointAlgebraicNumbers_4 C o m x σ ∧ ∃ u, C.SrcTgtCoreConditionToRData σ (o.pr x) (o.pr x) u ∧ ∀ M : ℕ, M.Coprime p → expSym M (u M) 1) : submoduleInProof_31 m V p Φ τ :=
  fun i j b => isHomogeneousIffValuation V p _ G.1 (valuationLtOne_40 G) (coeffMemAlgebraicNumbers G B.isMaximalIffAlgebraMap.1 B.isMaximalIffAlgebraMap.2 _ b) ((B.fr i).2 j b) fun σ F => by
  obtain ⟨f, u, n, u1⟩ := f σ F
  obtain ⟨Ψ, a⟩ := f.2 _ _ u n
  have k := aevalDistinct_5 D C 3 T o m three_pos dvd_rfl is σ _ _ u Ψ g g n (C.wf _ _ _ _ n).2.2.1 a (subEqZeroMatrix fn G.1 n (matInProof_5 g) (matIdentity B.pb.2) u1)
  obtain ⟨q, al⟩ := constantCoeffEqAlgebraicNumbers G B.isMaximalIffAlgebraMap.1 B.isMaximalIffAlgebraMap.2 z B.pb.2
  have hs : σ s.1 = s.1 := by
    rw [eq_inv_of_mul_eq_one_left q, map_inv₀]; exact congrArg _ (coeffIdentity_291 G B.isMaximalIffAlgebraMap.1 f n a (k _) 0)
  rw [algebraMapIdentity_180 B.pb.1 al, algebraMapIdentity_180 B.pb.1 al j, mul_assoc, mul_assoc, ← mul_sub, map_mul, AlgHom.commutes, algebraMapIdentity_68, coeff_C_mul, map_mul, hs,
    coeffIdentity_291 G B.isMaximalIffAlgebraMap.1 f n a (by simp only [map_sub, map_mul, map_pow, k, a.2.1])]
theorem evalIffAeval (fn : YUCondition) (m0 : AdelicGaloisAction.modelInProof_2) (is : Is o 1 C 3 m) (hp : p.Prime) (v : valuationSubringInProof p) (p3Impl : p ≠ 3) (f : RationalPointAlgebraicNumbers_4 C o m x σ)
    (n : C.SrcTgtCoreConditionToRData σ (o.pr x) (o.pr x) u) (u1 : ∀ M : ℕ, M.Coprime p → expSym M (u M) 1) {δ θ a : T.G} {i B} (h : DenEqvCondition D D (p ^ i) (o.mat δ))
    (h' : DenEqvCondition D D d (o.mat θ)) (c : d.Coprime p) (cm : Commute δ θ) (fx : s • θ • x = x)
    (b : (d : ℚ) • (o.mat θ - isAlgebraicIff (u (p ^ (2 * i + 1)))) = (p ^ (2 * i + 1) : ℚ) • isAlgebraicIff B) (l : a ∈ m.Γ ⊓ cjImpl θ m.Γ) :
    ∃ t : ℂ, ∀ j, σ (T.ev (δ⁻¹ • a • x) (m.z j)) = t * T.ev (θ • δ⁻¹ • a • x) (m.z j) := by
  obtain ⟨_, -, k⟩ := C.lin 3 σ _ _ u three_pos dvd_rfl n
  rw [← mul_smul δ⁻¹]
  obtain ⟨y, w, n', -⟩ := (k _ (subMembershipMatMem (o := o) ((δ⁻¹ * a) • x))).1
  obtain ⟨β, hb, prodEqZero, rfl⟩ := fn D D C C σ _ _ _ y u w (matInProof_5 (o := o) (δ⁻¹ * a)) n (o.eqv _ x ▸ n' : C.SrcTgtCoreConditionToRData σ (algebraicIndependentEqZero _ _) y w)
  obtain ⟨u', wf, -⟩ := (m0 D (linExpSym C) σ _ _ u n).1
  obtain ⟨γ, -, e⟩ := (subMembershipIff_3 is).1 l.1
  obtain ⟨γ', r, e'⟩ := (subMembershipIff_3 is (g := a * (θ * a⁻¹ * θ⁻¹))).1 (mul_mem l.1 (inv_mem l).2)
  obtain ⟨A₁, a₁⟩ := existsMulIdentityExistsImp (matInProof_2 h)
  obtain ⟨A₂, a₂⟩ := existsMulIdentityExistsImp h
  obtain ⟨T₁, t₁⟩ := existsMulIdentityExistsImp h'
  obtain ⟨T₂, t₂⟩ := existsMulIdentityExistsImp (matInProof_2 h')
  obtain ⟨G, q, continuousLinearMapInProof⟩ := gam (α' := o.mat (δ⁻¹ * a)⁻¹) (A₁ := A₁ * γ.1) (A₂ := γ⁻¹.1 * A₂) hp v
    ((Nat.coprime_primes Nat.prime_three hp).2 p3Impl.symm) prodEqZero (zModIdentity n) (zModIdentity n') (C.wf _ _ _ _ n').2.2.1 u1
    (fun N z => ⟨_, (wf.inv N z).2⟩) (by rw [AdelicGaloisAction.ShimuraDatumOperations.mulIdentity_7, a₁, ← e, map_mul, smul_mul_assoc])
    (by rw [AdelicGaloisAction.ShimuraDatumOperations.mulIdentity_7, a₂, ← mulEqOne_35 e, _root_.mul_inv_rev, inv_inv, map_mul, mul_smul_comm]) (matEqOne _) t₁ t₂ c b (by
      have := eqvInProof_34 (submoduleInProof_396 (matInProof_2 h)) (submoduleInProof_396 h) (eqvInProof_9 (zModEqOne r))
      rw [← e', matrixEqOne_5, mul_one, ← map_mul, ← map_mul, ← map_mul, inv_mul_cancel, map_one] at this
      simp only [← map_mul]
      convert this using 2
      simp only [_root_.mul_inv_rev, inv_inv, mul_assoc, cm.inv_right.eq])
  obtain ⟨η, r', rfl⟩ := ratLog (subsemiringDep_9 (q ▸ mulEqAntidiagonal (mulEqAntidiagonal (matInProof_5 _) (mulEqAntidiagonal (matInProof_5 _) (matInProof_5 _))) hb) continuousLinearMapInProof) continuousLinearMapInProof
  obtain ⟨g, r₁, e₁⟩ := matIdentity_2 is r'
  have y : algebraicIndependentEqZero β (o.pr x) = o.pr (g • θ • (δ⁻¹ * a) • x) := by
    rw [← mul_smul θ, o.eqv, o.eqv, e₁, q, ← mulIdentity_6, mul_assoc β, ← map_mul, ← map_mul, ← map_mul, ← mul_assoc, inv_mul_cancel_right,
      inv_mul_cancel_right, mulIdentity_6, matIdentity fx]
  obtain ⟨Ψ, a⟩ := f.2 _ _ w n'
  obtain ⟨t, mv⟩ := a.2.2 3 m.Γ three_pos (fun g γ r e => (subMembershipIff_3 is).2 ⟨γ, r, e⟩) _ _ w (y ▸ show C.SrcTgtCoreConditionToRData σ _ (algebraicIndependentEqZero β (o.pr x)) w from n') expSym_3
  exact ⟨t, fun j => by rw [← mv _ (m.fMembership_2 j), a.2.1, renameEqAeval, ← T.algebraicNumbersIdentity g (m.z j) (θ • (δ⁻¹ * _) • x), m.fMembership_2 j g r₁]⟩
theorem detMatrixMatrixMembership : CanonicalHeightsSubgroupZMod_2 := by
  intro _ m0 fn t1 detMatrix hk2Impl matrixMembership inj cardEqNatDegree tan ofNatCond _ injSubringIdentity injKey aevalMemSubmodule mulEqDiagonal_2 isHomogeneousIffValuation colIdentityIntegrableGt_2 tor aevalDistinct_5 fkImpl traceEqZero pderivGt submoduleInProof_36 logLeNatAbs cardSubgroupZMod rc D C 𝔱 one
  obtain ⟨ρ⟩ := cardEqNatDegree D 𝔱 one
  obtain ⟨T, o, m, is⟩ := towerImpl detMatrix C
  obtain ⟨x, pxImpl, r, h1, h2⟩ := existsRationalPointAlgebraicNumbers_2 inj ofNatCond injKey aevalMemSubmodule tor submoduleInProof_36 logLeNatAbs one ρ is
  obtain ⟨N, matrixInProof_63, hN⟩ := isAlgebraicEqSum ρ.e ρ.alg
  refine impValuationSubring (maxGt (maxGt h2 (maxGt (rc D C 𝔱 one).2 (cardSubgroupZMod D 𝔱 one))) (primeImp (maxGt_2 (maxGt_2 h1 (maxGt_2 coprimeGtThreePosGt
    (aIdentity_5 fkImpl traceEqZero is r (pxImpl ▸ (pderivGt D _ 𝔱 one.1).1)).1)) (maxGt_2 (logLeNatAbs D C 3 T o m three_pos dvd_rfl is).2.1
      (ofFiniteProdPosGt fun i => ofFiniteProdPosGt fun b => maxGt_2 (isFractionRingIsAlgebraicIffMem_2 (ρ.alg i b)) (isFractionRingIsAlgebraicIffMem_2 (matrixInProof_63 i b))))))) ?_
  rintro p v hp ⟨⟨⟨δ, ty, colIdentity, etaleLam⟩, rc, cardSubgroupZMod⟩, ⟨⟨G, cp, pt⟩, p3Impl, fx⟩, logLeNatAbs, idealInProof_6⟩ σ u π F n hπ a b
  obtain ⟨I, τ, c⟩ := (inj T m v.V p G x).1 pt
  have z0 := v.V.valuation.ne_zero_iff.1 ((valuationIdentity_32 G c).2 ▸ one_ne_zero)
  obtain ⟨τ, c⟩ := existsMvPowerSeriesMatrix c (t := (Units.mk0 _ z0)⁻¹) (by simp [(valuationIdentity_32 G c).2])
  obtain ⟨s, Φ, B⟩ := colIdentity _ I τ c fun i => (renameEqAeval _ x i).symm.subst (motive := (· ∈ AlgebraicNumbersImpl)) (mul_mem (inv_mem (r _)) (r i))
  have z : T.ev ((Units.mk0 _ z0)⁻¹ • x) (m.z (I 0)) = 1 := (renameEqAeval _ x _).trans (inv_mul_cancel₀ z0)
  have fx' := fun σ F => (fx σ F).2.2.2 _ _ (secAdjoinIffEq _ x) z
  have hUnitsIdentity_3 := (secAdjoinIffEq (Units.mk0 _ z0)⁻¹ x).trans pxImpl
  generalize (Units.mk0 _ z0)⁻¹ • x = y at *
  have u1 : ∀ σ u, IsAlgebraicCoeffCondition v.V 1 σ → C.SrcTgtCoreConditionToRData σ D.y₀ D.y₀ u → ∀ M : ℕ, M.Coprime p → expSym M (u M) 1 := fun σ u F n M k =>
    isSymmInProof (expSym_13 k (by simpa only [matrixEqOne_5, pow_zero, mul_one] using ((rc M 0 k).1 σ u F n).1))
  obtain ⟨w, tg, matrixInProof_26⟩ := tan D 𝔱 ρ C 3 T o m one three_pos dvd_rfl is y hUnitsIdentity_3
  obtain ⟨P, derivationSubmodule, eg⟩ := mulEqDiagonal_2 T m v.V p G y I τ w c z tg
  obtain ⟨s₁, l, e₁, -, f₁, d₁, cm⟩ := matrixInProof_26 δ ty.2.1
  obtain rfl : s = s₁ := mul_inv_eq_one.1 (unfoldEqInProof (m := m) (x := y) fun i => by rw [mul_smul, inv_smul_eq_iff.2 f₁.symm, B.pb.2])
  obtain ⟨i, hδ⟩ := ty.1
  obtain ⟨u', wf, -⟩ := (m0 D (linExpSym C) σ _ _ u n).1
  obtain ⟨d, θ, W, k, hθ, finiteTypeEqSpec, q⟩ := cardSubgroupZMod u u' (2 * i + 1) wf (subgroupZMod_64 t1 one.1 n)
  obtain ⟨θ, rfl⟩ := (o.inj.2 θ).2 ⟨d, hθ⟩
  obtain ⟨s', l', e₂, -, f₂, d₂, -⟩ := matrixInProof_26 θ finiteTypeEqSpec
  have al := (constantCoeffEqAlgebraicNumbers G c B.isMaximalIffAlgebraMap.2 z f₂).2
  obtain ⟨Θ, pb⟩ := (matrixMembership T).2.2 s' θ al
  obtain ⟨A₁, -, L₁, -, j₁⟩ := logLeNatAbs 1 0 (Nat.coprime_one_left p)
  obtain ⟨A, iA, L, -⟩ := logLeNatAbs _ 0 (k.pow_left 2)
  have E := etaleLam _ 0 A (k.pow_left 2) iA L
  have le := fun η h => (j₁ d η A k h iA).trans (Subgroup.comap_mono L₁.2.1)
  have iso := hk2Impl T m m v.V p θ A A o.can.1 G G L.2.1 L.2.1 E E (le θ hθ) (fun a r => by simpa using le θ⁻¹ (matInProof_2 hθ) r)
    fun x => iff_of_true (existsValuationSubringAlgebraMap cp _) (existsValuationSubringAlgebraMap cp _)
  have integrableGt := (injSubringIdentity T m v.V p G A L.1 L.2.1 E).1 y I τ c
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have minpolyIdentity := colIdentityIntegrableGt_2 T m v.V p G s δ Φ y I τ A π s' θ Θ σ B (aevalEquivEqMinpoly fn isHomogeneousIffValuation aevalDistinct_5 is G B z fun σ F => ⟨fx' σ F,
      (fx σ F).2.1.imp fun u n => by rw [pxImpl] at n; exact ⟨hUnitsIdentity_3.symm ▸ n, u1 σ u F n⟩⟩) z (by
      have := congrArg det (eg s δ Φ _ B.pb.1 B.pb.2 (d₁ Φ B.pb.1))
      rw [det_mul, det_mul, mul_comm, mul_right_inj' derivationSubmodule, det_diagonal] at this
      rw [det_smul, this, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib, map_prod]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [map_mul, ty.2.2.2 _ 1 _ (ρ.e.ne_zero _) (by simpa using isWeightedHomogeneousIffFilter ρ (ρ.J _, 0)) (e₁ _), zpow_one, ← map_mul, inv_mul_cancel₀ p0, map_one])
    L.1 (le_inf L.2.1 (le θ hθ)) integrableGt hπ pb f₂ (fun j => integrableGt _ (by
      obtain ⟨j', t⟩ := valuationEqOne_23 ((iso.2 y).2 c.1)
      have := (v.V.valuation_le_one_iff _).2 (c.1.1 j')
      rw [← f₂, renameEqAeval, map_mul, t, mul_one, v.V.valuation_le_one_iff] at this
      refine m.valuationBound_12.2 ⟨wMemSubmodule (le θ hθ) (subEqZeroMatrixMembershipEq pb (m.fMembership_2 j)), (m.valuationBound_12 (A := ⊥)).1 ?_ |>.2⟩
      rw [algebraMapIdentity_180 pb al]
      exact mul_mem (m.topBound bot_le (m.supportedMembership this)) ((iso.1 _).1 (by rw [fIdentity_3]; exact m.topBound bot_le (m.lamMembership _ j)))))
    F (fx' σ F).1 fun a r => evalIffAeval fn m0 is hp v p3Impl (fx' σ F) (hUnitsIdentity_3.symm ▸ n) (u1 σ u F n) hδ hθ k (cm θ finiteTypeEqSpec) f₂ q ⟨L.2.1 r, le θ hθ r⟩
  have smImpl : ∀ {X : FlipCondition D.n ℂ}, TrdegOverCondition v 1 X → ∀ a b, v.V.valuation (X a b) < 1 := by
    rintro _ ⟨X, t, rfl⟩ a b
    exact (map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le (by rw [pow_one]; exact v.lt) ((v.V.valuation_le_one_iff _).2 (subringIff_9.1 t a b)))
  rw [hN (_ - _) a b, ← inv_div (σ π)]
  refine v.V.valuation.map_sum_lt one_ne_zero fun j _ => (map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le
    (fin ρ (g := idealEqFinrank (o.mat θ)) (g' := idealEqFinrank (o.mat θ⁻¹)) (fun i a => (idealInProof_6 i a).1) (smImpl ?_) (mapMatrixInProof (Rat.castHom ℂ) hθ.2.1.1) (by rw [← castEqMatrix, matEqOne, singleIdentity_4])
      (fun _ => xIdentity_73 finiteTypeEqSpec (ρ.tor _)) e₂ (fun j => valuationLtOne_52 derivationSubmodule (eg s' θ Θ _ pb f₂ (d₂ Θ pb)) minpolyIdentity (j.cast o.can.2.symm)) ?_ (fun x t k a => ?_) j a)
    ((v.V.valuation_le_one_iff _).2 (idealInProof_6 j b).2))
  · have t : o.mat θ - isAlgebraicIff (u (p ^ (2 * i + 1))) = (p : ℚ) • (((p ^ (2 * i) : ℕ) : ℚ) / d) • isAlgebraicIff W := by
      rw [(eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 hθ.1.ne')).2 q, smul_smul, smul_smul]; congr 1; push_cast; ring
    refine ((subringMembershipSubIdentity (show expSym (p ^ 1) (u p) (u (p ^ (2 * i + 1))) by
      rw [pow_one]; exact zModIdentity n p _ (pow_pos hp.pos _) (dvd_pow_self p (2 * i).succ_ne_zero))).add
      (TrdegOverCondition.existsCharZeroIsAlgClosed ⟨_, psImpl (adjoinEqZero hp k _) (primrecGtEncode W), ((congrArg idealEqFinrank t).trans (matrixSubIdentityEq _ _)).trans (by rw [pow_one]; rfl)⟩)).subringLinearMap ?_
    rw [subIdentity_18]; abel
  · refine (pow_eq_one_iff_of_nonneg zero_le (Nat.sub_ne_zero_of_lt hp.one_lt)).1 ?_
    rw [← map_pow, div_pow, ← map_pow, hπ, map_neg, map_natCast, div_self (neg_ne_zero.2 p0), map_one]
  · obtain ⟨w, r, e⟩ := ((rc 1 1 (Nat.coprime_one_left p)).1 σ u F n).2 x t k a
    rw [subIdentity_18, singleIdentity_4, one_mul, pow_one, pow_one] at e
    exact (congrArg _ e).trans_lt ((map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le v.lt ((v.V.valuation_le_one_iff _).2 r)))

end PureShimura.HeckeFrobenius.subringInProof_17
