import P.MixedShimuraVarieties.MixedLieSubalgebras.ExistsMvPolynomialIdeal
import P.MixedShimuraVarieties.MixedLieSubalgebras.SubgroupMembership
import P.MixedShimuraVarieties.MixedLieSubalgebras.MonoDepGt3
import P.MixedShimuraVarieties.MixedLieSubalgebras.FinrankMatrixConst
import P.MixedShimuraVarieties.MixedLieSubalgebras.TMembership

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.hFMembershipIdentity
open Matrix Complex SiegelModularVarieties Filter Topology Metric MvPolynomial OptimalSubvarieties.N
open MixedSiegelBounds (MorGtSubringCondition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : Sub r}

abbrev rangeNatDegree_2 (n : ℕ) := (idealMvPowerSeries_2 n × idealMvPowerSeries_2 n) × idealMvPowerSeries_2 n × idealMvPowerSeries_2 n
def box (n Y : ℕ) : Finset (rangeNatDegree_2 n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-Y) Y
def mvPolynomialEqAdjoin (H : rangeNatDegree_2 (g + r) → ℤ) : Set (Pt (g + r)) := {T ∈ detEqUniv g r | grImpl T ∈ existsMvPolynomialIdeal fun x => (H x : ℂ)}
def LieSubringCondition_3 (g r e : ℕ) : Prop := ∀ (𝔥 : Lie (g + r)) T N, MorGtSubringCondition T → IntegralIdentityLogCondition 𝔥 T → TotalDegreeCondition 𝔥 N →
  ∃ h : idealMvPowerSeries_2 (g + r) × idealMvPowerSeries_2 (g + r) → matrixSymplecticGroup (g + r) ℤ, (∀ k i j, |h k i j| ≤ (N + 2) ^ e) ∧
    integralBound 𝔥 = Submodule.span ℂ (Set.range fun k => toC (derivationInProof (h k)))
def MvPolynomialEmptyCondition (g r M δ K : ℕ) : Prop := ∀ (L β : Type) (S : Finset (Pt (g + r))) (f : β → MvPolynomial (elimAddCases g r M) ℂ)
  (Q : L → MvPolynomial (Empty ⊕ AlgebraicNumbersCondition (g + r)) ℂ), (∀ k, SiegelOptimalBounds.SubfieldWittVectorCondition Set.univ δ (f k)) → (∀ l, (Q l).totalDegree ≤ δ) →
  (∀ p ∈ S, MorGtSubringCondition p ∧ (∀ k, eval (co M p) (f k) = 0) ∧ ∀ d l, eval (Sum.elim d (padicIntIffValuation p)) (Q l) = 0) → K < S.card →
  ∃ p ∈ S, ∃ T : ℂ → Pt (g + r), MetricBallCondition_3 T ∧ T 0 = p ∧ (∃ t ∈ ball (0 : ℂ) 1, T t ≠ p) ∧
    ∀ t ∈ ball (0 : ℂ) 1, (∀ k, eval (co M (T t)) (f k) = 0) ∧ ∃ d, ∀ l, eval (Sum.elim d (padicIntIffValuation (T t))) (Q l) = 0
theorem basicInProof (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (b : MvPolynomialSubringCondition_2) : OptimalSubvarieties.B.RealDepData :=
  ⟨G.f.coeffX, G.f.submoduleMatrix_17, G.f.submoduleCondition_5, l.extInProof_7, l.extInProof_10, l.extInProof_8, l.extInProof_9, b.extInProof_26, b.hB1, b.conjInProof_41⟩

section
variable (D : distLeAdd g r M 𝔲) {w δ : ℕ} (c₀ : Fin D.n) (j : Fin w → Fin D.n) (s : Fin w → ℂ) (Z : mvPowerSeries_2 g r M 𝔲)
def starIdentity_3 : Set (Pt (g + r)) := {T ∈ Z.idealMvPowerSeries ∩ Z.Z | D.θ T c₀ ≠ 0 ∧ F.totalDegreeEqAeval D.θ c₀ T ∘ j = s}
variable (d1 : ∀ i, (D.α i).degree ≤ δ) (d2 : ∀ i, (Z.β' i).degree ≤ δ)
include d1 d2
theorem reindexEqFromCols : ∃ (β β' : Type) (_ : Finite β') (f : β → MvPolynomial (elimAddCases g r M) ℂ) (u : β' → MvPolynomial (elimAddCases g r M) ℂ),
    (∀ k, ∃ n ≤ δ, (f k).IsHomogeneous n) ∧ (∀ k, ∃ n, (u k).IsHomogeneous n) ∧ ∀ T ∈ detEqUniv g r,
      ((∀ k, eval (co M T) (f k) = 0) ∧ ∀ k, eval (co M T) (u k) ≠ 0) ↔ T ∈ starIdentity_3 D c₀ j s Z := by
  refine ⟨_, _, inferInstance, Sum.elim (fun i => monomial (D.α (j i)) 1 - C (s i) * monomial (D.α c₀) 1)
    fun i => monomial (Z.β i) 1 - monomial (Z.β' i) 1, Sum.elim (fun _ : Unit => monomial (D.α c₀) 1)
    (Sum.elim (fun i => monomial (Z.β i) 1) fun i => monomial (Z.β' i) 1), ?_, ?_, fun T hT => ?_⟩
  · rintro (i | i)
    exacts [⟨_, d1 c₀, (isHomogeneous_monomial 1 (D.hom (j i) c₀).1).sub ((isHomogeneous_monomial 1 rfl).C_mul _)⟩,
      ⟨_, d2 i, (isHomogeneous_monomial 1 (Z.deg i)).sub (isHomogeneous_monomial 1 rfl)⟩]
  · rintro (i | i | i) <;> exact ⟨_, isHomogeneous_monomial 1 rfl⟩
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, map_sub, map_mul, eval_C, OptimalSubvarieties.C.evalEqMul, one_mul, sub_eq_zero]
  exact ⟨fun ⟨⟨a1, a2⟩, a3, a4Impl, ackBound_2⟩ => ⟨⟨⟨hT, fun i => ⟨a4Impl i, ackBound_2 i⟩⟩, hT, funext a2⟩, a3 (),
      funext fun i => (div_eq_iff (a3 ())).2 (a1 i)⟩, fun ⟨⟨a1, a2⟩, a3, a4Impl⟩ => ⟨⟨fun i => (div_eq_iff a3).1 (congrFun a4Impl i),
      congrFun a2.2⟩, fun _ => a3, fun i => (a1.2 i).1, fun i => (a1.2 i).2⟩⟩
theorem mvPolynomialIffArithmeticAction_2 (X : OptimalSubvarieties.B.RealDepData) (hM : 0 < M) (h2 : 2 ∣ M) {γ : submoduleAddSubmonoid (g + r)} (h : baseVarInProof γ) :
    ∃ (β β' : Type) (_ : Finite β') (f : β → MvPolynomial (elimAddCases g r M) ℂ) (u : β' → MvPolynomial (elimAddCases g r M) ℂ),
    (∀ k, ∃ n ≤ δ, (f k).IsHomogeneous n) ∧ ∀ T ∈ detEqUniv g r,
      ((∀ k, eval (co M T) (f k) = 0) ∧ ∀ k, eval (co M T) (u k) ≠ 0) ↔ arithmeticActionImpl γ.1 T ∈ starIdentity_3 D c₀ j s Z := by
  obtain ⟨β, β', i, f, u, a1, a2, a3⟩ := reindexEqFromCols D c₀ j s Z d1 d2
  choose n n1 n2Impl using a1
  choose m prodEqMul using a2
  choose f' b1Impl b2Impl using fun k => X.isHomogeneousIffEval hM h2 h (n2Impl k)
  choose u' _ b3Impl using fun k => X.isHomogeneousIffEval hM h2 h (prodEqMul k)
  exact ⟨β, β', i, f', u', fun k => ⟨_, n1 k, b1Impl k⟩, fun T hT => (and_congr (forall_congr' fun k => b2Impl k T hT)
    (forall_congr' fun k => (b3Impl k T hT).not)).trans (a3 _ (X.arithmeticActionMembership h hT))⟩
variable {D c₀ j s Z}
theorem starIdentityMembership {T T' : Pt (g + r)} (h : T ∈ starIdentity_3 D c₀ j s Z) (h' : T' ∈ detEqUniv g r) (p : IdealIndRenameBindData (co M T) (co M T')) :
    T' ∈ starIdentity_3 D c₀ j s Z := by
  obtain ⟨β, β', i, f, u, a1, a2, a3⟩ := reindexEqFromCols D c₀ j s Z d1 d2
  obtain ⟨b1Impl, b2Impl⟩ := (a3 T h.1.1.1).2 h
  refine (a3 T' h').1 ⟨fun k => ?_, fun k => ?_⟩
  · obtain ⟨n, -, e⟩ := a1 k
    exact (evalIff_2 (θ := co M) (K := Set.univ) ⟨n, _, e, fun _ => trivial, rfl⟩ p).2 (b1Impl k)
  · obtain ⟨n, e⟩ := a2 k
    exact _root_.mt (evalIff_2 (θ := co M) (K := Set.univ) ⟨n, _, e, fun _ => trivial, rfl⟩ p).1 (b2Impl k)
theorem starIdentityCountable (b : MvPolynomialSubringCondition_2) {c : ℝ} {𝒯} (hg : ValuationCondition g M c 𝒯) {S : Set (Pt (g + r))}
    (hc : (F.totalDegreeEqAeval D.θ c₀ '' {τ ∈ S | D.θ τ c₀ ≠ 0 ∧ F.totalDegreeEqAeval D.θ c₀ τ ∘ j = s}).Countable) : (S ∩ starIdentity_3 D c₀ j s Z).Countable := by
  refine (hc.biUnion (t := fun x _ => {T ∈ starIdentity_3 D c₀ j s Z | F.totalDegreeEqAeval D.θ c₀ T = x}) fun x _ => ?a).mono ?b
  case b => exact fun T h => Set.mem_iUnion₂.2 ⟨F.totalDegreeEqAeval D.θ c₀ T, ⟨T, ⟨h.1, h.2.2⟩, rfl⟩, h.2, rfl⟩
  rcases Set.eq_empty_or_nonempty {T ∈ starIdentity_3 D c₀ j s Z | F.totalDegreeEqAeval D.θ c₀ T = x} with e | ⟨T₁, a1, rfl⟩
  · rw [e]; exact Set.countable_empty
  have : Countable (matrixSymplecticGroup (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
  refine ((Set.countable_univ (α := submoduleAddSubmonoid (g + r))).image2 ((b.conjInProof_11 g r M c 𝒯 hg 𝔲 D).2 Z T₁ a1.1.1).2.1
    fun γ T => arithmeticActionImpl γ.1 T).mono fun T ⟨a2, e⟩ => ?_
  obtain ⟨γ, b1Impl, T', b2Impl, rfl⟩ := (D.sep T₁ a1.1.1.1 T a2.1.1.1).1 ⟨D.θ T c₀ / D.θ T₁ c₀, div_ne_zero a2.2.1 a1.2.1,
    funext fun k => ((div_eq_iff a2.2.1).1 (congrFun e k)).trans (by
      simp only [F.totalDegreeEqAeval, Pi.smul_apply, smul_eq_mul, distLeAdd.θ]; ring)⟩
  exact ⟨γ, trivial, T', ⟨b2Impl, (starIdentityMembership d1 d2 a2 b2Impl.1
    (invNeZeroSmulSmul ((((b.extInProof_2 g r M c 𝒯 hg).mem _).1 b1Impl).2 T' b2Impl.1))).1.2⟩, rfl⟩
end

variable (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) (b : MvPolynomialSubringCondition_2) (finrankIdentity_2 : SiegelModularVarieties.N.ArithmeticActionPolynomialIdentity) {c : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))} (hg : ValuationCondition g M c 𝒯)
  {e N : ℕ} (ms : LieSubringCondition_3 g r e) {Γ : Finset (submoduleAddSubmonoid (g + r))} (hΓ : ∀ γ, baseVarInProof γ → ∃ γ' ∈ Γ, baseVarInProof γ' ∧ γ'⁻¹ * γ ∈ subgroupInProof_5 g r M)
  (D : distLeAdd g r M 𝔲)
include G l b finrankIdentity_2 hg ms hΓ
theorem idealEqLog {S : Set (Pt (g + r))} (h : D.EncArrTopEncData S N) {q : Pt (g + r)} (hq : q ∈ S) : ∃ δ ∈ Γ, ∃ H ∈ box (g + r) ((N + 2) ^ e), ∃ y,
    baseVarInProof δ ∧ MorGtSubringCondition y ∧ y ∈ mvPolynomialEqAdjoin H ∧ MvPolynomialTotalDegreeCondition_2 Empty ((4 * ((g + r) * (g + r)) + 1) * 2) (existsMvPolynomialIdeal fun x => (H x : ℂ)) ∧
      IdealIndRenameBindData (co M q) (co M (arithmeticActionImpl δ⁻¹.1 y)) ∧ S = fixedFieldMemIcc (subgroupInProof_5 g r M) (arithmeticActionImpl δ⁻¹.1 '' mvPolynomialEqAdjoin H) := by
  have submoduleInProof_8 := b.extInProof_2 g r M c 𝒯 hg
  obtain ⟨𝔥, T, a₀, z, rfl⟩ := h
  obtain ⟨ε, e1, x, hx, rfl⟩ := hq
  have a := a₀.submoduleSubmoduleIff.1 hx
  rw [← a₀.matrixIdentity_28 a]
  obtain ⟨γ, hγ, red⟩ := OptimalSubvarieties.PolynomialBounds.mvPolynomialEqAlgebraMap_4 G.f.coeffX l.extInProof_7 l.extInProof_10 l.extInProof_8 finrankIdentity_2 a.1
  obtain ⟨lieInProof_140, cjImpl⟩ := existsDerivation G γ 𝔥
  obtain ⟨t1, -, t⟩ := traceDivisibility G l hγ cjImpl
  obtain ⟨δ, hδ, i, m⟩ := hΓ γ hγ
  have a' := (t x a.1).2.1 a
  obtain ⟨h, h1, h2⟩ := ms _ _ N red a' (t1 N z)
  have dt : existsMvPolynomialIdeal (fun x => (h x.1 x.2.1 x.2.2 : ℂ)) = integralBound lieInProof_140 := (congrArg (Submodule.span ℂ <| Set.range ·)
    (funext fun k => Matrix.ext fun i j => (Rat.cast_intCast _).symm)).trans h2.symm
  have zilberPinkConjectureEqToL : mvPolynomialEqAdjoin (fun x => h x.1 x.2.1 x.2.2) = arithmeticActionImpl γ.1 '' submoduleSubmodule 𝔥 x := by
    rw [(t x a.1).2.2.1, mvPolynomialEqAdjoin, dt]
    exact Set.ext fun y => ⟨fun b => a'.submoduleSubmoduleIff.2 ⟨b.1, a'.2.1, b.2⟩, fun b => ⟨b.1, (a'.submoduleSubmoduleIff.1 b).2.2⟩⟩
  refine ⟨δ, hδ, fun x => h x.1 x.2.1 x.2.2, Fintype.mem_piFinset.2 fun x => Finset.mem_Icc.2 (abs_le.1 (by
    exact_mod_cast h1 x.1 x.2.1 x.2.2)), arithmeticActionImpl γ.1 x, i, red, zilberPinkConjectureEqToL.ge ⟨x, yMemSubmoduleSubmodule _ a.1, rfl⟩, dt ▸ integralBound_16 l _ a', ?_, ?_⟩
  · rw [← arithmeticActionIdentity G l hγ (baseVarInProof_3 l i) a.1]
    exact OptimalSubvarieties.C.mulNeZeroSmulSmul (invNeZeroSmulSmul (((submoduleInProof_8.mem _).1 e1).2 x a.1)) (((submoduleInProof_8.mem _).1 m).2 x a.1)
  · rw [zilberPinkConjectureEqToL, Set.image_image, Set.image_congr fun y (h : y ∈ submoduleSubmodule 𝔥 x) => (arithmeticActionIdentity G l hγ (baseVarInProof_3 l i) h.1).symm]
    symm
    refine Set.Subset.antisymm (OptimalSubvarieties.C.equivMulRight G l (fun _ h => h.1) ?_) (OptimalSubvarieties.C.equivMulRight G l ?_ fun y hy =>
      ⟨_, inv_mem m, _, ⟨y, hy, rfl⟩, (arithmeticActionIdentity_2 G l (baseVarInProof_2 l m) hy.1).symm⟩) <;> rintro _ ⟨y, hy, rfl⟩
    exacts [⟨_, m, y, hy, rfl⟩, arithmeticActionMembership G l (baseVarInProof_2 l m) hy.1]

theorem ncardLeCard (N : ℕ) : {S | D.subMembershipSubalgebra S ∧ D.EncArrTopEncData S N}.ncard ≤ Γ.card * (box (g + r) ((N + 2) ^ e)).card := by
  classical
  rw [← Finset.card_product]
  refine le_trans (Set.ncard_le_ncard (fun S h => ?_) (Finset.finite_toSet _)) ((Set.ncard_coe_finset _).trans_le
    (Finset.card_image_le (f := fun x => fixedFieldMemIcc (subgroupInProof_5 g r M) (arithmeticActionImpl x.1⁻¹.1 '' mvPolynomialEqAdjoin x.2))))
  obtain ⟨𝔥, T, a, -, e⟩ := id h.2
  obtain ⟨δ, a1, H, a2, -, -, -, -, -, -, a3⟩ := idealEqLog G l b finrankIdentity_2 hg ms hΓ D h.2 (e.ge (xMembership _ (yMemSubmoduleSubmodule _ a.1)))
  exact Finset.mem_image.2 ⟨(δ, H), Finset.mem_product.2 ⟨a1, a2⟩, a3.symm⟩

theorem cardBox {δ K w : ℕ} (logLeFinrank : MvPolynomialEmptyCondition g r M δ K) (d1 : ∀ i, (D.α i).degree ≤ δ) (d3 : (4 * ((g + r) * (g + r)) + 1) * 2 ≤ δ)
    {S : Set (Pt (g + r))} (cl : F.ClosedImpl (detEqUniv g r) D.isHomogeneousIdentity S) (h : D.EncArrTopEncData S N) (c₀ : Fin D.n) (j : Fin w → Fin D.n)
    (s : Fin w → ℂ) (hc : (F.totalDegreeEqAeval D.θ c₀ '' {τ ∈ S | D.θ τ c₀ ≠ 0 ∧ F.totalDegreeEqAeval D.θ c₀ τ ∘ j = s}).Countable)
    (Q : Finset (Pt (g + r))) (h1 : ∀ p ∈ Q, p ∈ S ∧ D.θ p c₀ ≠ 0 ∧ F.totalDegreeEqAeval D.θ c₀ p ∘ j = s)
    (h2 : ∀ p ∈ Q, ∀ q ∈ Q, IdealIndRenameBindData (D.θ p) (D.θ q) → p = q) :
    Q.card ≤ K * (Fintype.card (Ox r → toLexInProof g M) * (Γ.card * (box (g + r) ((N + 2) ^ e)).card)) := by
  classical
  have submoduleInProof_8 := b.extInProof_2 g r M c 𝒯 hg
  choose Z z1Impl z2Impl using OptimalSubvarieties.C.tMembership_3 (g := g) (M := M) D.symm
  have d2 : ∀ o i, ((Z o).β' i).degree ≤ δ := fun o i => (z1Impl o i).trans_le (by omega)
  obtain ⟨n, hn⟩ := OptimalSubvarieties.C.degreeEqN D
  have key : ∀ p : Q, ∃ o, ∃ γ ∈ Γ, ∃ H ∈ box (g + r) ((N + 2) ^ e), ∃ y, baseVarInProof γ ∧ MorGtSubringCondition y ∧ y ∈ mvPolynomialEqAdjoin H ∧
      MvPolynomialTotalDegreeCondition_2 Empty ((4 * ((g + r) * (g + r)) + 1) * 2) (existsMvPolynomialIdeal fun x => (H x : ℂ)) ∧ S = fixedFieldMemIcc (subgroupInProof_5 g r M) (arithmeticActionImpl γ⁻¹.1 '' mvPolynomialEqAdjoin H) ∧
      arithmeticActionImpl γ⁻¹.1 y ∈ starIdentity_3 D c₀ j s (Z o) ∧ IdealIndRenameBindData (D.θ p) (D.θ (arithmeticActionImpl γ⁻¹.1 y)) := fun ⟨p, hp⟩ => by
    obtain ⟨a1, a2, a3⟩ := h1 p hp
    have m := wSubsetX_2 cl a1
    choose o ho using (submoduleInProof_8.off p m).2
    obtain ⟨b3Impl, -, -, _, -, b4Impl⟩ := (b.conjInProof_11 g r M c 𝒯 hg 𝔲 D).2 _ p (z2Impl o p m ho)
    obtain ⟨-, -, -, n2Impl⟩ := ((l.extInProof_3 g r).2.2 p m).2.2.2.2.2 𝔲 D.symm
    obtain ⟨q, q1Impl, q2Impl⟩ : ∃ q ∈ submoduleSubmodule (detNeAlgebraMap g 𝔲) p, q ∈ (Z o).Z :=
      ⟨_, n2Impl.ge ⟨_, (b4Impl.self_of_nhdsWithin m).1, rfl⟩, (b4Impl.self_of_nhdsWithin m).2⟩
    have subDep_3 : IdealIndRenameBindData (D.θ p) (D.θ q) := (D.sep p m q q1Impl.1).2 (xMembership _ q1Impl)
    obtain ⟨γ, hγ, H, hH, y, i, y1Impl, y2, hRLeY, maxInProof, ofRealInv⟩ := idealEqLog G l b finrankIdentity_2 hg ms hΓ D h (ackMembershipMembership cl a1 q1Impl.1 subDep_3)
    refine ⟨o, γ, hγ, H, hH, y, i, y1Impl, y2, hRLeY, ofRealInv, starIdentityMembership d1 (d2 o) ⟨⟨b3Impl q1Impl, q2Impl⟩, ?_⟩ (arithmeticActionMembership G l (baseVarInProof_3 l i) y1Impl.1) maxInProof,
      OptimalSubvarieties.C.mulNeZeroSmulSmul subDep_3 (OptimalSubvarieties.C.powNeZeroDegreeIdentity hn maxInProof)⟩
    obtain ⟨t, t0, e⟩ := subDep_3
    refine ⟨by rw [e]; exact mul_ne_zero t0 a2, Eq.trans (funext fun k => ?_) a3⟩
    simp only [Function.comp, F.totalDegreeEqAeval, e, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ t0]
  choose o γ k1Impl H k2Impl y k3 k4 k5 k6 frameInProof_6 frameInProof_7 frameInProof_21 using key
  rw [← Fintype.card_coe Q, ← Finset.card_univ (α := Q), ← Finset.card_univ (α := Ox r → toLexInProof g M), ← Finset.card_product,
    ← Finset.card_product]
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun p => (o p, γ p, H p)) (fun p _ => Finset.mem_product.2
    ⟨Finset.mem_univ _, Finset.mem_product.2 ⟨k1Impl p, k2Impl p⟩⟩) K fun x _ => not_lt.1 fun hC => ?_
  obtain ⟨p₁, U, hC, hU⟩ : ∃ (p₁ : Q) (U : Finset Q), K < U.card ∧ ∀ p ∈ U, o p = o p₁ ∧ γ p = γ p₁ ∧ H p = H p₁ := by
    obtain ⟨p₁, hp₁⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt hC)
    exact ⟨p₁, _, hC, fun p hp => by
      simpa only [Prod.mk.injEq] using (Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hp₁).2.symm⟩
  obtain ⟨𝒬, q1Impl, q2Impl⟩ := k6 p₁
  obtain ⟨β, β', _, f, u, f1, f2⟩ := mvPolynomialIffArithmeticAction_2 D c₀ j s (Z (o p₁)) d1 (d2 _) (basicInProof G l b) hg.maxIdentity.1
    (dvd_trans ⟨2, rfl⟩ hg.maxIdentity.2.1) (baseVarInProof_3 l (k3 p₁))
  have f3Impl := fun p hp => (f2 _ (k4 p).1).2 (by rw [← (hU p hp).1, ← (hU p hp).2.1]; exact frameInProof_7 p)
  obtain ⟨_, a, T, t1, t2, ⟨t, t3Impl, univPiFinset⟩, ltOfLeOfNeSubAddCancel⟩ := logLeFinrank 𝒬 β (U.image y) f Subtype.val (fun k => ⟨f1 k, fun _ => trivial⟩)
    (fun P => (q1Impl P.1 P.2).trans d3) (Finset.forall_mem_image.2 fun p hp => ⟨k4 p, (f3Impl p hp).1,
      fun d P => (q2Impl d _ (k4 p).1).2 (by rw [← (hU p hp).2.2]; exact (k5 p).2) P.1 P.2⟩) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => Subtype.ext (h2 _ p.2 _ p'.2 (OptimalSubvarieties.C.mulNeZeroSmulSmul (frameInProof_21 p) (by
        rw [e, (hU p hp).2.1, ← (hU p' hp').2.1]; exact invNeZeroSmulSmul (frameInProof_21 p'))))])
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 a
  refine univPiFinset ((ballInProof_9 t1.1 ((starIdentityCountable d1 (d2 (o p₁)) b hg hc).image (arithmeticActionImpl (γ p₁).1)) ?_ t t3Impl).trans t2)
  filter_upwards [ball_mem_nhds (0 : ℂ) one_pos, eventually_all.2 fun k =>
    (analyticOnNhdGtEval (compOfEqDifferentiableAtGt b t1 M) (u k) 0 (mem_ball_self one_pos)).continuousAt.eventually_ne (y := 0)
      (show eval (co M (T 0)) (u k) ≠ 0 by rw [t2]; exact (f3Impl p hp).2 k)] with t a1 a2
  have m := t1.2 t a1
  obtain ⟨a3, d, a4Impl⟩ := ltOfLeOfNeSubAddCancel t a1
  have := arithmeticActionIdentity_2 G l (baseVarInProof_3 l (k3 p₁)) m
  rw [inv_inv] at this
  exact ⟨_, ⟨(frameInProof_6 p₁).ge (xMembership _ ⟨_, ⟨m, (q2Impl d _ m).1 fun P h => a4Impl ⟨P, h⟩⟩, rfl⟩), (f2 _ m).1 ⟨a3, a2⟩⟩, this⟩

end OptimalSubvarieties.hFMembershipIdentity
