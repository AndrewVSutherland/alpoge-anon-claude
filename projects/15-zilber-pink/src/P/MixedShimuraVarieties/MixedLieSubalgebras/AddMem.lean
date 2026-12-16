import P.MixedShimuraVarieties.MixedLieSubalgebras.IntermediateField
import P.MixedShimuraVarieties.MixedLieSubalgebras.DegreeMemSubgroup
import P.MixedShimuraVarieties.MixedLieSubalgebras.FinrankIdentityIdealIdentity

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.hFMembershipIdentity
open Matrix Complex SiegelModularVarieties Filter Topology Metric MvPolynomial OptimalSubvarieties.N
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MixedSiegelBounds (MorGtSubringCondition SubringMvPolynomialCondition_5 subringInProof repEqTop SubringSubCondition_2 SubringConditionUnivCondition)
open MixedSiegelBounds.S (ad evalIdentity_4 mulBoundInProof_14)
open SiegelOptimalBounds (E ContainsSpecialLinearImpl Le)
attribute [local irreducible] SiegelOptimalBounds.E SiegelOptimalBounds.iteratedTower

theorem inrIdentity_2 {M : ℕ} {𝔲 : Sub r} (D : distLeAdd g r M 𝔲) (T : Pt (g + r)) :
    (fun i => eval (co M T) (monomial (D.α i) (1 : ℂ))) = D.θ T := funext fun i => by rw [distLeAdd.θ, mvPolynomialIdentity_25]
theorem mvPolynomialIffArithmeticAction (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (X : OptimalSubvarieties.B.RealDepData) {M : ℕ} (hM : 0 < M) (hd : 2 ∣ M) {𝔲 : Sub r} (D : distLeAdd g r M 𝔲) {R δ : ℕ}
    (d1 : ∀ i, (D.α i).degree ≤ R) {V : Set (Pt (g + r))} (hV : SiegelOptimalBounds.MvPolynomialEvalCondition_5 (detEqUniv g r) D.θ Set.univ R V) {γ : submoduleAddSubmonoid (g + r)}
    (hγ : baseVarInProof γ) (Z : mvPowerSeries_2 g r M 𝔲) (d2 : ∀ i, (Z.β' i).degree ≤ δ) (d3 : R * R ≤ δ) :
    ∃ (β : Type) (f : β → MvPolynomial (elimAddCases g r M) ℂ), (∀ k, ∃ n ≤ δ, (f k).IsHomogeneous n) ∧
      ∀ T ∈ detEqUniv g r, (∀ k, eval (co M T) (f k) = 0) ↔ T ∈ arithmeticActionImpl γ.1 '' V ∩ Z.Z := by
  obtain ⟨𝒢, h1, rfl⟩ := hV
  obtain ⟨n, n1, n2Impl⟩ : ∃ n ≤ R, ∀ i, (D.α i).degree = n := by
    rcases isEmpty_or_nonempty (Fin D.n) with _ | ⟨⟨i⟩⟩
    exacts [⟨0, R.zero_le, isEmptyElim⟩, ⟨_, d1 i, fun j => (D.hom j i).1⟩]
  choose k k1Impl k2Impl using fun P : 𝒢 => (h1 P.1 P.2).1
  have hh : ∀ P : 𝒢, (bind₁ (fun i => monomial (D.α i) (1 : ℂ)) P.1).IsHomogeneous (n * k P) := fun P => by
    rw [← aeval_eq_bind₁]
    exact (k2Impl P).aeval _ fun i => isHomogeneous_monomial 1 (n2Impl i)
  choose f f1 f2 using fun P : 𝒢 => X.isHomogeneousIffEval hM hd (baseVarInProof_3 l hγ) (hh P)
  refine ⟨_, Sum.elim f fun i => monomial (Z.β i) 1 - monomial (Z.β' i) 1, ?_, fun T hT => ?_⟩
  · rintro (P | i)
    exacts [⟨_, (Nat.mul_le_mul n1 (k1Impl P)).trans d3, f1 P⟩,
      ⟨_, d2 i, (isHomogeneous_monomial 1 (Z.deg i)).sub (isHomogeneous_monomial 1 rfl)⟩]
  have e := arithmeticActionIdentity_2 G l (baseVarInProof_3 l hγ) hT
  rw [inv_inv] at e
  have f3Impl : ∀ P, eval (co M T) (f P) = 0 ↔ eval (D.θ (arithmeticActionImpl γ⁻¹.1 T)) P.1 = 0 := fun P => by
    rw [f2 P T hT, evalIdentity_8, inrIdentity_2]
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, map_sub, OptimalSubvarieties.C.evalEqMul, one_mul, sub_eq_zero, f3Impl]
  constructor
  · rintro ⟨a, b⟩
    exact ⟨⟨arithmeticActionImpl γ⁻¹.1 T, ⟨arithmeticActionMembership G l (baseVarInProof_3 l hγ) hT, fun P c => a ⟨P, c⟩⟩, e⟩, hT, funext b⟩
  · rintro ⟨⟨T', a, rfl⟩, b⟩
    refine ⟨fun P => ?_, congrFun b.2⟩
    rw [arithmeticActionIdentity_2 G l hγ a.1]
    exact a.2 P.1 P.2

theorem ofRealPosDef {R : ℕ} (hR : ContainsSpecialLinearImpl R) : (0 : ℝ) < 1 / E 1 R :=
  one_div_pos.2 (Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) (hR.E 1)))
theorem yEqZero_3 (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (finrankIdentity_2 : SiegelModularVarieties.N.ArithmeticActionPolynomialIdentity) {R : ℕ} (hR : ContainsSpecialLinearImpl R) (h : g ≤ R) {T : Pt (g + r)} (hT : T ∈ detEqUniv g r) :
    ∃ γ : submoduleAddSubmonoid (g + r), baseVarInProof γ ∧ MorGtSubringCondition (arithmeticActionImpl γ.1 T) ∧ MorGtSubmoduleCondition (1 / E 1 R) (arithmeticActionImpl γ.1 T) :=
  (OptimalSubvarieties.PolynomialBounds.mvPolynomialEqAlgebraMap_4 G.f.coeffX l.extInProof_7 l.extInProof_10 l.extInProof_8 finrankIdentity_2 hT).imp fun _ a => ⟨a.1, a.2, a.2.1, hcMulLeMulOfNonnegRight (ofRealPosDef hR)
    (one_div_le_one_div_of_le (by unfold SiegelModularVarieties.N.polynomialIdentity; positivity) (Nat.cast_le.2 (mulBoundInProof_14 hR h))) ((finrankIdentity_2 g).2 _ a.2.2.1), a.2.2.2⟩
theorem cardLtCardEquivFinLt {n : ℕ} (U : Set (matrixSymplecticGroup n ℂ)) (T : Pt n) : bMemV U T < 4 * (n * n) + 1 ∧ rNeDistBound U T < 4 * (n * n) + 1 := by
  have tendstoGtAtTop : bMemV U T ≤ n * n := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix])
  have r1 : rNeDistBound U T ≤ 4 * (n * n) := (Submodule.finrank_le _).trans (by simp [Module.finrank_matrix]; ring_nf; rfl)
  omega
theorem add_memInProof {R N : ℕ} (h : 1 ≤ N) : N + R ≤ (1 + R) * N := by nlinarith
theorem powBoundInProof_137 (R m : ℕ) {N : ℕ} (h : 1 ≤ N) : ((1 + R) * N + 2) ^ m ≤ ((R + 3) * N) ^ (m + 1) :=
  (Nat.pow_le_pow_left (by nlinarith) m).trans (Nat.pow_le_pow_right (Nat.mul_pos (by omega) h) m.le_succ)
theorem powBoundInProof_1822 (R N m : ℕ) {e : ℕ} (h : 0 < e) : ((((R + 3) * N) ^ (m + 1) : ℕ) : ℝ) ^ (1 / (((m + 1) * e : ℕ) : ℝ)) ≤
    (R + 3 : ℕ) * (N : ℝ) ^ (1 / (e : ℝ)) := by
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_mul (m + 1), one_div, mul_inv,
    mul_inv_cancel_left₀ (by positivity), Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), one_div]
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (by omega))
    (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 h))).trans_eq (Real.rpow_one _)) (by positivity)
theorem addLeNonnegative {R n M i x r e m c B ι : ℕ} (hR : ContainsSpecialLinearImpl R) (hn : n ≤ R + R) (hM : M ≤ R) (hi : i ≤ R) (hr : r ≤ R)
    (hx : x ≤ r * r + 1) (he : e ≤ R) (hm : m ≤ E 11 R) (hc : c ≤ i.factorial * (4 * M) ^ (x * i)) (hB : B = 4 * (n * n) + 1)
    (hι : ι = (n + n) * (n + n) * ((n + n) * (n + n))) : c * i ^ x * (B * B) *
      intermediateFieldInProof_13 ι (R * R + 4 * M + (B + B + 1) * 3 + (m + 1) * e) R * (R + 3) ≤ E 30 R := by
  rw [intermediateFieldInProof_13]
  have mu := @MixedSiegelBounds.S.evalGtIdentity
  have A : ∀ {k a}, a ≤ R → Le 0 (E k R) a := fun a => .subInProof_2 (SiegelOptimalBounds.cardLeMinpoly _ a)
  have n1 : ∀ {k}, Le 0 (E k R) 1 := .ackBound
  have toNNRealSubmodule : ∀ {k}, Le 0 (E k R) 3 := .ackBound
  have powBoundInProof_3 : ∀ {k}, Le 0 (E k R) 4 := .ackBound
  have cn : ∀ {k}, Le 1 (E k R) n := (ad (A le_rfl) (A le_rfl)).lamInProof_2 hn
  have cBImpl : ∀ {k}, Le 4 (E k R) B := ((ad (mu powBoundInProof_3 (mu cn cn)) n1).lamInProof_2 hB.le).mono (by norm_num)
  have ci : Le 4 (E 11 R) ι := ((mu (mu (ad cn cn) (ad cn cn)) (mu (ad cn cn) (ad cn cn))).lamInProof_2 hι.le).mono (by norm_num)
  have toXInProof := ((SiegelOptimalBounds.monotoneNatOfLeSuccAddBoundLe (SiegelOptimalBounds.polynomialIdentity_2 hR ((ad ci (Le.ackBound (j := 0) (a := 40))).mono (by norm_num))) _).trans
    (SiegelOptimalBounds.succPowLePowRightLe _ (SiegelOptimalBounds.polynomialIdentity_2 hR ((ad (ad (ad (ad (ad (mu (A le_rfl) (A le_rfl)) (mu powBoundInProof_3 (A hM))) (mu (ad (ad cBImpl cBImpl) n1) toNNRealSubmodule))
      (mu (ad (Le.subInProof_2 (j := 0) hm) n1) (A he))) ci) (Le.subInProof_2 (j := 0) (SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (show 9 ≤ 11 by norm_num) R))).mono
        (by norm_num))))).trans (SiegelOptimalBounds.addIdentity_47 12 R).ge
  have ofRealIdentity : Le 2 (E 13 R) x := (ad (mu (A hr) (A hr)) n1).lamInProof_2 hx
  have cg : Le 6 (E 13 R) c := ((mu (A hi).primrecGtFactorial (evalIdentity_4 (mu powBoundInProof_3 (A hM)) (mu ofRealIdentity (A hi)))).lamInProof_2 hc).mono (by norm_num)
  exact (SiegelOptimalBounds.polynomialIdentity_2 hR ((mu (mu (mu (mu cg (evalIdentity_4 (A hi) ofRealIdentity)) (mu cBImpl cBImpl)) (Le.subInProof_2 (j := 0) toXInProof)) (ad (A le_rfl) toNNRealSubmodule)).mono
    (by norm_num))).trans (SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (by norm_num) R)

attribute [local irreducible] intermediateFieldInProof_13

theorem cutHs (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (b : MvPolynomialSubringCondition_2) (finrankIdentity_2 : SiegelModularVarieties.N.ArithmeticActionPolynomialIdentity) (idealIdentity : SubringSubCondition_2) (cn : SubringMvPolynomialCondition_5) {κ₁ κ₂ κ₃ : ℕ} (al : InfinitePlaceSpecCondition κ₁)
    (ju : InfinitePlaceClosedCondition_6 κ₂) (jt : InfinitePlaceClosedCondition_5 κ₃) (ms : ContainsSpecialLinearLieCondition) (hκ : κ₁ ≤ 7 ∧ κ₂ ≤ 7 ∧ κ₃ ≤ 7 := by norm_num) : SubringConditionUnivCondition :=
    fun g M lv r 𝔲 D R finiteTypeEqSpec g₁ r₁ e V gg rr e0 eRImpl cut s hs' n N S submoduleMatrix h1 h2 h3 => by
  classical
  have addLePow_2 : subringInProof 6 g M := lv.mono (by norm_num) le_rfl
  obtain ⟨finiteTypeEqSpec, -, f2, isUnitEqMul⟩ := finiteTypeEqSpec
  have hg := (idealIdentity g M addLePow_2).good
  obtain ⟨m1, prodEqMul⟩ := (idealIdentity g M addLePow_2).pure.1.1.le
  have hR : ContainsSpecialLinearImpl R := lv.arithmeticAllDegreesForm_3.mono (m1.trans finiteTypeEqSpec.1)
  have matrixGeneralLinearGroup_2 : g ≤ R := le_self_add.trans finiteTypeEqSpec.2
  have rR : r ≤ R := le_add_self.trans finiteTypeEqSpec.2
  have R2Impl : R + R ≤ E 1 R := SiegelOptimalBounds.integralBoundEqMin hR (Le.add (.subInProof_2 le_rfl) (.subInProof_2 le_rfl))
  have ha := al g M (lv.mono hκ.1 le_rfl)
  replace ju := ju g M (lv.mono hκ.2.1 le_rfl)
  replace jt := jt g M (lv.mono hκ.2.2 le_rfl)
  have hV : F.ClosedImpl (detEqUniv g r) D.isHomogeneousIdentity V := cut.nontrivialTensorProduct subset_rfl
  have hd : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hg.maxIdentity.2.1
  have X := basicInProof G l b
  have submoduleInProof_8 := b.extInProof_2 g r M _ _ hg
  have hs := (ha r 𝔲 D).1
  obtain ⟨Γ, hCardEqSubmonoid, hΓ⟩ := X.baseVarMemSubgroup (g := g) (r := r) lv.1 hd
  have s2 := (b.conjInProof_11 g r M _ _ hg 𝔲 D).2
  choose Z₀ z1Impl z2Impl using OptimalSubvarieties.C.tMembership_3 (g := g) (M := M) D.symm
  have auImpl := addIffSubmoduleSubmodule (g := g) G l D.symm isUnitEqMul g₁ r₁
  obtain ⟨m, matrixInProof_60, ms⟩ : ∃ m ≤ E 11 R, LieIntegralBoundCondition_4 (g₁ + g) (r₁ + r) (1 / E 1 R) m := by
    obtain ⟨m, a1, a2⟩ := ms (g₁ + g) (r₁ + r) _ (ofRealPosDef hR) (E 1 R) (hR.E 1) ((Nat.add_le_add (gg.trans matrixGeneralLinearGroup_2) matrixGeneralLinearGroup_2).trans R2Impl)
      ((Nat.add_le_add (rr.trans rR) rR).trans R2Impl) (by rw [one_div, inv_inv])
    refine ⟨m, a1.trans_eq (SiegelOptimalBounds.addIdentity_3 10 1 R), fun 𝔥 T N a b c => ?_⟩
    obtain ⟨H, _, d1, d2, -⟩ := a2 𝔥 T N a b c
    exact ⟨H, fun k i j => (d1 k i j).1, d2⟩
  obtain ⟨B, eB⟩ : ∃ B, B = 4 * ((g₁ + g + (r₁ + r)) * (g₁ + g + (r₁ + r))) + 1 := ⟨_, rfl⟩
  have hB : ∀ U (T : Pt (g₁ + g + (r₁ + r))), bMemV U T < B ∧ rNeDistBound U T < B := eB ▸ cardLtCardEquivFinLt
  have hEvalDistinctEqPull : ∀ γ : Γ.filter baseVarInProof, baseVarInProof γ.1 := fun γ => (Finset.mem_filter.1 γ.2).2
  choose Z powMemAddSubmonoid hZImpl using fun (γ : Γ.filter baseVarInProof) (o : Ox r → toLexInProof g M) => degreeMemSubgroup G l X lv.1 hd submoduleInProof_8 (Z₀ o) (hEvalDistinctEqPull γ)
  obtain ⟨γ₁, r1, -, r2⟩ := yEqZero_3 G l finrankIdentity_2 hR (gg.trans matrixGeneralLinearGroup_2) hs'
  obtain ⟨K, hK⟩ : ∃ K, K = intermediateFieldInProof_13 (Fintype.card (rangeNatDegree_2 (g₁ + g + (r₁ + r)))) (R * R + 4 * M + (B + B + 1) * 3 + (m + 1) * e) R :=
    ⟨_, rfl⟩
  have nu : Fintype.card ((Γ.filter baseVarInProof × (Ox r → toLexInProof g M)) × Fin B × Fin B) * K * (R + 3) ≤ E 30 R := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
      Fintype.card_fun (α := Ox r), hK]
    exact addLeNonnegative hR (by have := finiteTypeEqSpec.2; omega) (m1.trans finiteTypeEqSpec.1) (by simpa [two_mul] using prodEqMul.trans finiteTypeEqSpec.1) rR (by
      rw [Fintype.card_option]; exact Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) eRImpl matrixInProof_60
      ((Finset.card_filter_le _ _).trans (hCardEqSubmonoid.trans_eq (by rw [Fintype.card_prod]))) eB
      (by simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin])
  replace h3 : (∑ _ : (Γ.filter baseVarInProof × (Ox r → toLexInProof g M)) × Fin B × Fin B, (K : ℝ)) *
      ((((R + 3) * N) ^ (m + 1) : ℕ) : ℝ) ^ (1 / (((m + 1) * e : ℕ) : ℝ)) < S.card := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.cast_mul]
    refine lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (powBoundInProof_1822 R N m e0) (Nat.cast_nonneg _)).trans ?_) h3
    rw [← mul_assoc, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 nu) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  clear nu eB hCardEqSubmonoid
  obtain ⟨x, S', t1, t2, t3Impl⟩ := logPos_2 (β := (Γ.filter baseVarInProof × (Ox r → toLexInProof g M)) × Fin B × Fin B) (fun _ => (K : ℝ)) (fun x p => ∃ q ∈ detEqUniv g r, IdealIndRenameBindData (D.θ p) (D.θ q) ∧ arithmeticActionImpl x.1.1.1.1 q ∈ (Z x.1.1 x.1.2).idealMvPowerSeries ∧
      (MorGtSubringCondition (arithmeticActionImpl x.1.1.1.1 q) ∧ MorGtSubmoduleCondition (1 / E 1 R) (arithmeticActionImpl x.1.1.1.1 q)) ∧ arithmeticActionImpl x.1.1.1.1 q ∈ arithmeticActionImpl x.1.1.1.1 '' V ∩ (Z x.1.1 x.1.2).Z ∧
      D.zilberPinkConjectureEqToL (D.aevalIdentity_2 (arithmeticActionImpl x.1.1.1.1 q)) = n ∧ ∃ 𝔥, IntegralIdentityLogCondition 𝔥 (boundedDegreeMembership (arithmeticActionImpl γ₁.1 s) (arithmeticActionImpl x.1.1.1.1 q)) ∧ TotalDegreeCondition 𝔥 ((1 + R) * N) ∧
        bMemV (integralBound 𝔥) (boundedDegreeMembership (arithmeticActionImpl γ₁.1 s) (arithmeticActionImpl x.1.1.1.1 q)) = x.2.1 ∧ rNeDistBound (integralBound 𝔥) (boundedDegreeMembership (arithmeticActionImpl γ₁.1 s) (arithmeticActionImpl x.1.1.1.1 q)) = x.2.2 ∧
        ∀ T ∈ detEqUniv g r, IntegralIdentityLogCondition 𝔥 (boundedDegreeMembership (arithmeticActionImpl γ₁.1 s) T) → T ∈ D.aevalIdentity_2 (arithmeticActionImpl x.1.1.1.1 q)) (fun p hp => by
    obtain ⟨a1, a2, 𝔥, a3, a4Impl, ackBound_2⟩ := h1 p hp
    have m := wSubsetX_2 hV a1
    choose o ho using (submoduleInProof_8.off p m).2
    obtain ⟨b3Impl, -, -, _, -, b4Impl⟩ := s2 _ p (z2Impl o p m ho)
    obtain ⟨-, n1, -, n2Impl⟩ := ((l.extInProof_3 g r).2.2 p m).2.2.2.2.2 𝔲 D.symm
    obtain ⟨q, q1Impl, q2Impl⟩ : ∃ q ∈ submoduleSubmodule (detNeAlgebraMap g 𝔲) p, q ∈ (Z₀ o).Z :=
      ⟨_, n2Impl.ge ⟨_, (b4Impl.self_of_nhdsWithin m).1, rfl⟩, (b4Impl.self_of_nhdsWithin m).2⟩
    obtain ⟨γ, g1, g2⟩ := yEqZero_3 G l finrankIdentity_2 hR matrixGeneralLinearGroup_2 q1Impl.1
    obtain ⟨γ', continuousLinearMapInProof, subgroupInProof_2, decayLog⟩ := hΓ γ g1
    have liftExistsNatGe := arithmeticActionMembership G l (baseVarInProof_2 l decayLog) q1Impl.1
    have impLieMem : arithmeticActionImpl γ'.1 (arithmeticActionImpl (γ'⁻¹ * γ).1 q) = arithmeticActionImpl γ.1 q := by
      rw [← arithmeticActionIdentity G l (baseVarInProof_2 l decayLog) subgroupInProof_2 q1Impl.1, mul_inv_cancel_left]
    have subDep_3 := (D.sep p m _ liftExistsNatGe).2 ⟨_, decayLog, q, q1Impl, rfl⟩
    have finrankPosTransLe := hZImpl ⟨γ', Finset.mem_filter.2 ⟨continuousLinearMapInProof, subgroupInProof_2⟩⟩ o _ decayLog q ⟨b3Impl q1Impl, q2Impl⟩
    rw [mul_inv_cancel_left] at finrankPosTransLe
    have cl := (hs.sub _ (hs.least p m).1.1).1.1
    have e1 : D.aevalIdentity_2 (arithmeticActionImpl γ.1 q) = arithmeticActionImpl γ.1 '' D.aevalIdentity_2 p := by
      rw [((jt r 𝔲 D V hV q q1Impl.1).2 γ g1).2.1, ((jt r 𝔲 D V hV p m).1 q q1Impl.1 ((D.sep p m q q1Impl.1).2 (xMembership _ q1Impl))).1]
    obtain ⟨minimalInProof_3, d1, d2⟩ := auImpl 𝔥 _ N a3 a4Impl
    obtain ⟨δ, d3, -, mulLePow⟩ := (l.lieCondition g₁ r₁ g r).2.1 γ₁ γ r1 g1
    obtain ⟨hFrame_76, valuationIdentity_8⟩ := existsDerivation G δ minimalInProof_3
    have valueEqZero_18 := (d2 s hs' q q1Impl.1).2 ⟨p, ((l.extInProof_12 g r _ p n1).2.1 q q1Impl).2.1.ge (yMemSubmoduleSubmodule _ m), a3⟩
    refine ⟨((⟨γ', Finset.mem_filter.2 ⟨continuousLinearMapInProof, subgroupInProof_2⟩⟩, o), ⟨_, (hB (integralBound hFrame_76) (boundedDegreeMembership (arithmeticActionImpl γ₁.1 s) (arithmeticActionImpl γ.1 q))).1⟩,
      ⟨_, (hB (integralBound hFrame_76) (boundedDegreeMembership (arithmeticActionImpl γ₁.1 s) (arithmeticActionImpl γ.1 q))).2⟩), _, liftExistsNatGe, subDep_3, ?_⟩
    rw [impLieMem, e1]
    refine ⟨finrankPosTransLe.1, g2, ⟨⟨_, ackMembershipMembership hV a1 liftExistsNatGe subDep_3, impLieMem⟩, finrankPosTransLe.2⟩, (closedIdentity G b hg D g1 cl).2.2.trans a2, hFrame_76,
      mulLePow s hs' q q1Impl.1 ▸ ((traceDivisibility G l d3 valuationIdentity_8).2.2 _ valueEqZero_18.1).2.1 valueEqZero_18, prodLeDegree ((traceDivisibility G l d3 valuationIdentity_8).1 _ d1) (add_memInProof submoduleMatrix), rfl, rfl,
      fun T hT h => ?_⟩
    have f1 := arithmeticActionMembership G l (baseVarInProof_3 l g1) hT
    have f2 := arithmeticActionIdentity_2 G l (baseVarInProof_3 l g1) hT
    rw [inv_inv] at f2
    have f3Impl := ((traceDivisibility G l (baseVarInProof_3 l d3) (derivationInProof_5 δ valuationIdentity_8)).2.2 _ h.1).2.1 h
    rw [← f2, ← mulLePow s hs' _ f1, arithmeticActionIdentity_2 G l d3 (((l.lieCondition g₁ r₁ g r).1 _ _).1.2 ⟨hs', f1⟩)] at f3Impl
    obtain ⟨T', f4, f5⟩ := (d2 s hs' _ f1).1 f3Impl
    exact ⟨_, ackMembershipMembership cl (ackBound_2 T' f4.1 f5) f1 (invNeZeroSmulSmul ((D.sep _ f1 _ f4.1).2 (xMembership _ f4))), f2⟩) h3
  choose! q q1Impl q2Impl q3Impl q4Impl using t2
  obtain ⟨β, f, f3Impl, f4⟩ := mvPolynomialIffArithmeticAction G l X lv.1 hd D f2 cut (hEvalDistinctEqPull x.1.1) (Z x.1.1 x.1.2) (δ := R * R + 4 * M + (B + B + 1) * 3)
    (fun i => ((powMemAddSubmonoid _ _ i).trans (by rw [z1Impl, mul_one])).trans_le (le_add_self.trans le_self_add)) (le_self_add.trans le_self_add)
  subst hK
  obtain ⟨T, u1, primrecGtUnpair, wittVector, u4, hNLeT_2⟩ := existsBallSubmoduleSubmodule G l cn addLePow_2 finiteTypeEqSpec (ha r 𝔲 D) f3Impl f4 ms (Nat.mul_pos m.succ_pos e0)
    ((Nat.mul_le_mul_right 3 (Nat.succ_le_succ (Nat.add_le_add x.2.1.2.le x.2.2.2.le))).trans le_add_self) r2
    (Nat.cast_le.2 (powBoundInProof_137 R m submoduleMatrix)) (S := S'.image fun p => arithmeticActionImpl x.1.1.1.1 (q p))
    (Finset.forall_mem_image.2 q4Impl) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => h2 p (t1 hp) p' (t1 hp') (by
        obtain ⟨a, a0, a1⟩ := q2Impl p hp
        obtain ⟨a', a2, a3⟩ := invNeZeroSmulSmul (q2Impl p' hp')
        rw [← arithmeticActionIdentity_2 G l (hEvalDistinctEqPull x.1.1) (q1Impl p' hp'), ← show _ = arithmeticActionImpl _ (q p') from e, arithmeticActionIdentity_2 G l (hEvalDistinctEqPull x.1.1) (q1Impl p hp), a1,
          smul_smul] at a3
        exact ⟨_, mul_ne_zero a2 a0, a3⟩)])
  obtain ⟨p, hp, e⟩ := Finset.mem_image.1 u1
  exact ⟨p, t1 hp, ((jt r 𝔲 D V hV p (wSubsetX_2 hV (h1 p (t1 hp)).1)).1 _ (q1Impl p hp) (q2Impl p hp)).2 (((jt r 𝔲 D V hV _ (q1Impl p hp)).2
    _ (hEvalDistinctEqPull x.1.1)).2.2 (e ▸ ju r 𝔲 D _ _ T (closedIdentity G b hg D (hEvalDistinctEqPull x.1.1) hV).1 primrecGtUnpair (e ▸ q3Impl p hp) wittVector u4 hNLeT_2))⟩

end OptimalSubvarieties.hFMembershipIdentity
