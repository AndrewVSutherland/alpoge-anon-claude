import P.MixedShimuraVarieties.MixedSiegelBounds.IsDomainFiniteTypeCondition
import P.MixedShimuraVarieties.MixedSiegelBounds.AevalIdentityInclusion
import P.MixedShimuraVarieties.JacobiForms.AddIdentity

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.JacobiForms
open SiegelModularVarieties Matrix Complex MvPolynomial MixedSiegelBounds MixedSiegelBounds.BaseSubalgebraCondition
open SiegelOptimalBounds (ContainsSpecialLinearImpl E iteratedTower Le addIdentity_3 stepIffWIdentityLe monotoneNatOfLeSuccXBoundLe rBound cardLeMinpoly integralBoundEqMin)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g n M : ℕ}

def powIdentity_2 (o : Ox (n + 1)) : Ox (n + 1) := if inlIdentity o 0 = 1 then some ⟨(0, 0), le_rfl⟩ else none
def argInProof (o : Ox (n + 1)) (j : Fin n) : Ox (n + 1) := if inlIdentity o j.succ = 1 then some ⟨(j.succ, j.succ), le_rfl⟩ else none
theorem inlIdentityIdentity_13 (o : Ox (n + 1)) : inlIdentity (powIdentity_2 o) 0 = inlIdentity o 0 ∧ ∀ j : Fin n, inlIdentity (powIdentity_2 o) j.succ = 0 := by
  unfold powIdentity_2
  split_ifs with h
  · exact ⟨by rw [h]; simp [inlIdentity], fun j => by simp [inlIdentity]⟩
  · exact ⟨((inlIdentityIdentity_3 o 0).resolve_right h).symm, fun _ => rfl⟩
theorem powIdentityEqMorGt (b1Impl : B1Impl) {T : Pt (g + (n + 1))} (h : T ∈ detEqUniv g (n + 1)) (o : Ox (n + 1)) (c : toLexInProof g M) :
    co M T (powIdentity_2 o, c) = ringHomBound M (rankLeMinpoly T) (fun i => morGt T i 0 * inlIdentity o 0) c * eeImpl (JacobiForms.evalGtIdentity o 0 0 * ssImpl T 0 0) := by
  rw [addIdentity_11 b1Impl h]
  congr 2
  · funext i; simp [mulVec, dotProduct, Fin.sum_univ_succ, (inlIdentityIdentity_13 o).1, (inlIdentityIdentity_13 o).2]
  · simp [charPIsLocalRing, JacobiForms.evalGtIdentity, trace, mul_apply, Fin.sum_univ_succ, (inlIdentityIdentity_13 o).1, (inlIdentityIdentity_13 o).2]
theorem singleEqInlIdentity (H : LstSubgroupCondition) (b1Impl : B1Impl) {τ : Pt g} (hτ : τ ∈ pNeEval g) (v : idealMvPowerSeries_2 g → ℝ) {y : Fin n → ℂ} (hy : ∀ j, y j ≠ 0) (t : ℂ)
    (o : Ox (n + 1)) (c : toLexInProof g M) : co M (mvPolynomialEqAeval τ (comapIffValuation n v) (logLeNatAbs y + t • single 0 0 1)) (o, c) =
      ringHomBound M τ (fun i => v i * inlIdentity o 0) c * eeImpl (JacobiForms.evalGtIdentity o 0 0 * t) * ∏ j, if inlIdentity o j.succ = 1 then y j else 1 := by
  rw [addIdentity_11 b1Impl (H.zModIff hτ _ (singleIsSymm y t)), H.subIsSymmEq hτ _ (singleIsSymm y t), H.morGtEqV hτ _ (singleIsSymm y t),
    H.sIdentity_12 hτ _ (singleIsSymm y t), singleEqProd (α := fun j => if inlIdentity o j.succ = 1 then 1 else 0) (fun j => by
      rcases inlIdentityIdentity_3 o j.succ with h | h <;> simp [JacobiForms.evalGtIdentity, h]) hy, mul_assoc]
  congr 2
  · funext i; simp [mulVec, dotProduct, comapIffValuation, Fin.sum_univ_succ]
  · simp only [pow_ite, pow_one, pow_zero]
theorem matrixConsEqAdd (p : aevalIdentityFromCols g n) (t : ℂ) : matrixCons_4 p t = mvPolynomialPolynomial_3 p + ofRealIdentity_6 g n t := by
  have : (diagonal (Fin.cons t fun j => log (p.2.2 j) / (Real.pi * I)) : Pt (n + 1)) = logLeNatAbs p.2.2 + t • single 0 0 1 := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [logLeNatAbs, diagonal_apply, single_apply, (Fin.succ_ne_zero _).symm]
  simp only [matrixCons_4, this]
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j <;> simp [mvPolynomialPolynomial_3, ofRealIdentity_6, distBound_6, comapIffValuation]
theorem addEqInrFIff (H : LstSubgroupCondition) {τ : Pt g} (hτ : τ ∈ pNeEval g) (v : idealMvPowerSeries_2 g → ℝ) (y : Fin n → ℂ) (t : ℂ) :
    mvPolynomialPolynomial_3 (τ, mapsToIdentity τ v, y) + ofRealIdentity_6 g n t = mvPolynomialEqAeval τ (comapIffValuation n v) (logLeNatAbs y + (inrFIff τ v + t) • single 0 0 1) := by
  rw [inrFIffIdentity, ofRealIdentity_6, ← H.addIdentity_49 hτ _ (singleIsSymm y _), add_assoc, ← add_smul]
theorem finsuppEqProd_2 {κ ι : Type} [Fintype ι] (x : κ → ℂ) (a : κ) (f : ι → κ) :
    aevalEqZero x (Finsupp.single a 1 + ∑ j, Finsupp.single (f j) 1) = x a * ∏ j, x (f j) := by
  rw [addEqMul_50, sumEqProd_3]; simp [aevalEqZero]
def DegreeAevalIdentityCondition (g n M : ℕ) (β β' : elimAddCases g (n + 1) M →₀ ℕ) : Prop := β.degree = n + 1 ∧ β'.degree = n + 1 ∧
  ∀ p ∈ aevalIdentity_23 g n, ∀ t, aevalEqZero (co M (mvPolynomialPolynomial_3 p + ofRealIdentity_6 g n t)) β = aevalEqZero (co M (mvPolynomialPolynomial_3 p + ofRealIdentity_6 g n t)) β'
theorem addIdentity_265 (H : LstSubgroupCondition) (generalPositionGt : SurjectiveDenSubgroupCondition) (b1Impl : B1Impl) {T : Pt (g + (n + 1))} (h : T ∈ detEqUniv g (n + 1)) (off : ∀ o, ∃ c, co M T (o, c) ≠ 0)
    (hb : ∀ β β', DegreeAevalIdentityCondition g n M β β' → aevalEqZero (co M T) β = aevalEqZero (co M T) β') :
    ∃ p ∈ aevalIdentity_23 g n, ∃ t, co M T = co M (mvPolynomialPolynomial_3 p + ofRealIdentity_6 g n t) := by
  obtain ⟨c₀, h₀⟩ := off none
  have key : ∀ o c, co M T (o, c) = co M T (powIdentity_2 o, c) * ∏ j : Fin n, if inlIdentity o j.succ = 1 then
      co M T (some ⟨(j.succ, j.succ), le_rfl⟩, c₀) / co M T (none, c₀) else 1 := fun o c => by
    have := hb (Finsupp.single (o, c) 1 + ∑ _j : Fin n, Finsupp.single (none, c₀) 1)
      (Finsupp.single (powIdentity_2 o, c) 1 + ∑ j, Finsupp.single (argInProof o j, c₀) 1) ⟨by simp [add_comm], by simp [add_comm],
        fun p hp t => by
          obtain ⟨τ, hτ, v, y, hy, rfl⟩ := existsAevalIdentity_2 generalPositionGt hp
          rw [finsuppEqProd_2, finsuppEqProd_2, addEqInrFIff H hτ, singleEqInlIdentity H b1Impl hτ v hy _ o, singleEqInlIdentity H b1Impl hτ v hy _ (powIdentity_2 o), mul_assoc _ (∏ _, _),
            mul_assoc _ (∏ _, _), ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          simp only [JacobiForms.evalGtIdentity, of_apply, (inlIdentityIdentity_13 o).1, (inlIdentityIdentity_13 o).2, zero_ne_one, if_false, one_mul]
          refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
          unfold argInProof
          split_ifs
          · rw [singleIdentity_68 H b1Impl hτ v hy, mul_comm]
          · rw [one_mul]⟩
    rw [finsuppEqProd_2, finsuppEqProd_2] at this
    rw [eq_div_of_mul_eq (Finset.prod_ne_zero_iff.2 fun _ _ => h₀) this, mul_div_assoc, ← Finset.prod_div_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
    unfold argInProof
    split_ifs
    exacts [rfl, div_self h₀]
  have hy : ∀ j : Fin n, co M T (some ⟨(j.succ, j.succ), le_rfl⟩, c₀) / co M T (none, c₀) ≠ 0 := fun j z => by
    obtain ⟨c, hc⟩ := off (some ⟨(j.succ, j.succ), le_rfl⟩)
    exact hc (by rw [key, Finset.prod_eq_zero (Finset.mem_univ j) (by rw [z]; simp [inlIdentity]), mul_zero])
  refine ⟨(rankLeMinpoly T, mapsToIdentity (rankLeMinpoly T) fun i => morGt T i 0, _), ⟨h.2, hy⟩, ssImpl T 0 0 - inrFIff (rankLeMinpoly T) fun i => morGt T i 0,
    funext fun x => ?_⟩
  rw [addEqInrFIff H (τ := rankLeMinpoly T) h.2, add_sub_cancel, singleEqInlIdentity H b1Impl (τ := rankLeMinpoly T) h.2 _ hy _ x.1 x.2, ← powIdentityEqMorGt b1Impl h, ← key]

def SubringSubalgebraCondition_2 : Prop := ∀ g M, subringInProof 6 g M → ∀ r (𝔲 : Sub r), (∀ S ∈ 𝔲, S.IsSymm) → Nonempty (distLeAdd g r M 𝔲)
theorem ackCondition_3 (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (k : ConjData) (b : MvPolynomialSubringCondition_2) (subringInProof_18 : ValuationConditionDifferentiableOn) (go : SubringSubCondition_2) (sp : IsDomainFiniteTypeCondition) (mu' : SubringSubalgebraCondition_2) (z : SubringConditionCondition) :
    SubMembershipSubgroupCondition_4 := by
  intro g n M hM hd Γ hN V cVImpl
  have H : LstSubgroupCondition := ⟨G.f.coeffX, G.f.submoduleMatrix_17, l.extInProof_7, l.extInProof_10, l.extInProof_8, l.extInProof_9⟩
  have generalPositionGt := surjectiveInProof_11 G.f.coeffX
  have us := filterPairIdentity G.f l.extInProof_7 l.extInProof_10 l.extInProof_8 l.extInProof_9 l.extInProof_3 l.extInProof_20 l.extInProof_23 l.conjInProof_9 l.extInProof_28 b.hB1 b.extInProof_2
  have lv := intCard hM hd
  have addLePow_2 : subringInProof 6 g M := lv.mono (by norm_num) le_rfl
  have valuationLtOne := (go g M addLePow_2).good
  have submoduleInProof_8 := b.extInProof_2 g (n + 1) M _ _ valuationLtOne
  obtain ⟨⟨finiteSet, md'⟩, -⟩ := b.conjInProof_5 g (n + 1) M _ _ valuationLtOne
  obtain ⟨D₀, e, d1, d2⟩ := matrixGt_7 l.extInProof_3 submoduleInProof_8 md'
  obtain ⟨D⟩ := mu' g M addLePow_2 (n + 1) (subInProof_14 n) isSymmInProof_7
  have s1 := sp g M addLePow_2 _ _ D
  obtain ⟨P, hP⟩ := (l.extInProof_10 g (n + 1)).2.1
  obtain ⟨polynomialEqMvPolynomial, -⟩ := closedIdentity_3 G.f l.extInProof_7 l.extInProof_10 l.extInProof_8 l.extInProof_9 l.extInProof_3 l.extInProof_20 l.conjInProof_21 k.conjInProof_20 b.hB1 b.extInProof_2 b.conjInProof_5 b.conjInProof_4 subringInProof_18 valuationLtOne hM
    dvd_rfl D₀ (sp g M addLePow_2 _ _ D₀) (Γ := P) (fun γ => (hP γ).1) fun γ h _ => (hP γ).2 h
  obtain ⟨e1, e2⟩ := dimIdentity_12 polynomialEqMvPolynomial D₀.subMembershipSubalgebra
  have topIdentity_2 := (dimInProof_14 polynomialEqMvPolynomial D₀.subMembershipSubalgebra).2.1 (G.f.subIff_5 _ _ _ _ _ _ _ _ _ D₀.model (sp g M addLePow_2 _ _ D₀)).1
  obtain ⟨c1, supportEqUpdate⟩ := aevalIdentityInclusion H generalPositionGt l.extInProof_3 G.f l.extInProof_20 k.conjInProof_20 b.hB1 b.extInProof_2 b.conjInProof_4 subringInProof_18 us
    (divisorsImageSubgroup H G.f.conjInProof_15 G.f.conjInProof_27 l.extInProof_3 b.hB1 b.extInProof_2 generalPositionGt) valuationLtOne hM dvd_rfl D s1 hN V cVImpl
  obtain ⟨-, 𝔶, PrimrecPrimrecRelCondition, v1, v2, v3, -⟩ := us g n M _ _ valuationLtOne D
  have sY : D.subMembershipSubalgebra (up (detEqUniv g (n + 1)) D.θ mvPolynomialPolynomial_3 (aevalIdentity_23 g n)) := ⟨𝔶, PrimrecPrimrecRelCondition, v1, v2, v3⟩
  have smImpl := fun p (h : p ∈ aevalIdentity_23 g n) => (addEqP H generalPositionGt h).1
  have c2 := closedInProof_3 (s1.sub _ sY).1.1 c1
  have st : ∀ W, F.ClosedImpl (detEqUniv g (n + 1)) D.isHomogeneousIdentity W → ∀ p ∈ aevalIdentity_23 g n, ∀ t, mvPolynomialPolynomial_3 p + ofRealIdentity_6 g n t ∈ W ↔ mvPolynomialPolynomial_3 p ∈ W :=
    fun W c p hp t => ackMembershipMembership c (smImpl p hp) (addMembership_7 H (smImpl p hp) t)
      ((subgroupIff H l.extInProof_3 D (smImpl p hp) (addMembership_7 H (smImpl p hp) t)).2 ⟨1, one_mem _, t, (arithmeticActionEqEval _).symm⟩)
  simp only [IntermediateFieldNumberField_4, AevalIdentityNcardCondition, MvPolynomialIsHomogeneousCondition_35, LieAevalIdentityCondition, matrixConsEqAdd]
  refine ⟨⟨{Q | (∃ j, Q.IsHomogeneous j) ∧ ∀ T ∈ up (detEqUniv g (n + 1)) D.θ mvPolynomialPolynomial_3 V, eval (co M T) Q = 0}, fun Q h => h.1,
    fun p hp t => ?_⟩, ?_⟩
  · rw [← mvPolynomialIffEven smImpl c1 hp, ← st _ c2 p hp t]
    refine ⟨fun h Q x => x.2 _ h, fun h => by_contra fun x => ?_⟩
    obtain ⟨_, ⟨j, Q, q1Impl, -, rfl⟩, q2Impl, q3Impl⟩ := valueNeZero_41 ((closedIffMvPolynomial b valuationLtOne).1 c2).1 (addMembership_7 H (smImpl p hp) t) x
    exact q3Impl (h Q ⟨⟨j, q1Impl⟩, q2Impl⟩)
  rintro δ Dg matrixInProof_38 h0 ⟨K, _, 𝒢, k1Impl, k2Impl, eVImpl⟩
  have am : ∀ (x : elimAddCases g (n + 1) M → ℂ) β β', aeval x (monomial β (1 : K) - monomial β' 1) = 0 ↔ aevalEqZero x β = aevalEqZero x β' :=
    fun x β β' => by simp only [map_sub, aeval_monomial, map_one, one_mul, sub_eq_zero, aevalEqZero]
  have k3 : ∀ Q ∈ 𝒢 ∪ {Q | ∃ β β', DegreeAevalIdentityCondition g n M β β' ∧ Q = monomial β 1 - monomial β' 1},
      (∃ j ≤ δ + n + 1, Q.IsHomogeneous j) ∧ ∀ m, Height.logHeight₁ (Q.coeff m) ≤ matrixInProof_38 * Module.finrank ℚ K := by
    rintro Q (h | ⟨β, β', x, rfl⟩)
    · exact ⟨(k2Impl Q h).1.imp fun j y => ⟨by omega, y.2⟩, (k2Impl Q h).2⟩
    · refine ⟨⟨n + 1, by omega, (isHomogeneous_monomial _ x.1).sub (isHomogeneous_monomial _ x.2.1)⟩, fun m =>
        le_trans (le_of_eq ?_) (by positivity : (0 : ℝ) ≤ _)⟩
      classical
      simp only [coeff_sub, coeff_monomial]
      split_ifs <;> simp
  obtain ⟨ω, ⟨n1, n2Impl, -⟩, w1Impl, w2Impl, submoduleExpSym⟩ := matrixLeDim z lv D₀ e d1 d2 h0 k1Impl k3 (Z := up (detEqUniv g (n + 1)) D.θ mvPolynomialPolynomial_3 V) (by
    rw [liftIdentity_7 H generalPositionGt l.extInProof_3 submoduleInProof_8 D (computableGtSub cVImpl)]
    refine Set.Subset.antisymm ?_ fun T h => ?_
    · rintro _ ⟨γ, a, _, ⟨p, hp, t, rfl⟩, rfl⟩
      have m := addMembership_7 H (smImpl p (computableGtSub cVImpl hp)) t
      refine ⟨H.aevalMemO ((submoduleInProof_8.mem γ).1 a).1 m, fun Q h => ?_⟩
      obtain ⟨j, -, y⟩ := (k3 Q h).1
      refine aevalEqZero_26 y (((submoduleInProof_8.mem γ).1 a).2 _ m) ?_
      rcases h with h | ⟨β, β', x, rfl⟩
      exacts [(eVImpl p (computableGtSub cVImpl hp) t).1 hp Q h, (am _ _ _).2 (x.2.2 p (computableGtSub cVImpl hp) t)]
    · obtain ⟨p, hp, t, x⟩ := addIdentity_265 H generalPositionGt b.hB1 h.1 (submoduleInProof_8.off T h.1).2 fun β β' x => (am _ _ _).1 (h.2 _ (Or.inr ⟨β, β', x, rfl⟩))
      obtain ⟨γ, a, y⟩ := submoduleInProof_8.sep _ (addMembership_7 H (smImpl p hp) t) T h.1 (x ▸ oneNeZeroOneSmul _)
      exact ⟨γ, a, _, ⟨p, (eVImpl p hp t).2 fun Q q => x ▸ h.2 Q (Or.inl q), t, rfl⟩, y⟩)
  rw [e2] at w1Impl w2Impl submoduleExpSym
  have of := fun W => addIdentity_336 G l k b valuationLtOne s1 topIdentity_2 c2 (W := W)
  have sub : {W | OptimalSubvarieties.Optimal (aevalIdentity_23 g n) (fromRowsInProof Γ n) (LieSubalgebraSubmoduleCondition_2 Γ) V W} ⊆ (fun W' => isGaloisLeFinrank (ArithmeticActionDenSubgroupCondition Γ)
      {p ∈ aevalIdentity_23 g n | mvPolynomialPolynomial_3 p ∈ W'}) '' _ := fun W o => let ⟨⟨W', x, y, _⟩, _⟩ := supportEqUpdate W o; ⟨W', (of W' x).1, y.symm⟩
  refine ⟨(w1Impl.image _).subset sub, le_trans (by
    exact_mod_cast ((Set.ncard_le_ncard sub (w1Impl.image _)).trans (Set.ncard_image_le w1Impl)).trans w2Impl) n1, fun W o => ?_⟩
  obtain ⟨⟨W', x1, -, powBoundInProof_2⟩, powBoundInProof_8⟩ := supportEqUpdate W o
  refine ⟨fun c => ?_, ?_⟩
  · obtain ⟨j, Q, p1, p2, p3Impl, primrecGtPair⟩ := mulNeIsHomogeneous (x := fun T => co M T ∘ c) (w1Impl.subset (Set.sep_subset _ fun W' =>
      F.dim (detEqUniv g (n + 1)) (F.isHomogeneousIdentity (co M)) W' = OptimalSubvarieties.dim (aevalIdentity_23 g n) (fromRowsInProof Γ n) W + 1))
      ((Set.ncard_le_ncard (Set.sep_subset _ _) w1Impl).trans w2Impl) fun W' h => by
        have := (submoduleExpSym W' h.1).1
        rw [e1, h.2] at this
        exact this c
    refine ⟨j, Q, le_trans (by exact_mod_cast p1) n2Impl, p2, p3Impl, fun p hp t => ?_⟩
    obtain ⟨W', y1Impl, y2, hRLeY⟩ := powBoundInProof_8 p hp
    exact primrecGtPair _ ⟨W', ⟨(of W' y1Impl).1, (closedConditionEqDim_2 G l k b valuationLtOne y1Impl.1).2.trans (congrArg (· + 1) hRLeY)⟩,
      (st W' y1Impl.1.1 p (computableGtSub o.1.1 hp) t).2 y2⟩
  · obtain ⟨_, y1Impl, 𝔥, T, y2, hRLeY, rfl⟩ := (submoduleExpSym W' (of W' x1).1).2
    rw [(of W' x1).2] at y1Impl
    have cS := (s1.sub _ y1Impl.1.1).1.1
    have maxInProof := closedMem smImpl cS (y1Impl.2 ⟨sY, x1.2.1.trans fun _ ⟨a, p, hp, x⟩ => ⟨a, p, computableGtSub cVImpl hp, x⟩⟩)
    refine ⟨_, powBoundInProof_2 _ ⟨fun _ h => h.1, maxInProof.symm ▸ y1Impl.1.1⟩ (maxInProof.symm ▸ y1Impl), 𝔥, ω, n1, hRLeY, congrArg _ (Set.ext fun p =>
      and_congr_right fun hp => ?_)⟩
    rw [← st _ cS p hp 0, ← (((l.extInProof_3 g _).2.2 T y2.1).2.2.1 𝔥 y2).2]
    refine ⟨fun ⟨γ, a, T', x, y⟩ => ⟨T', x, y ▸ ((submoduleInProof_8.mem γ).1 a).2 T' x.1⟩, fun ⟨T', x, y⟩ => ?_⟩
    obtain ⟨γ, a, w⟩ := submoduleInProof_8.sep T' x.1 _ (addMembership_7 H (smImpl p hp) 0) y
    exact ⟨γ, a, T', x, w⟩
end OptimalSubvarieties.JacobiForms
