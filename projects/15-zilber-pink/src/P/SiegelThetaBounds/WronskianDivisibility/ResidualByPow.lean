import P.PureShimuraVarieties.AdelicGaloisAction.DenMapMulVec
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight
import P.PureShimuraVarieties.ShimuraDatumOperations.FwdE

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdelicGaloisAction.MvPolynomialBallCondition
open Matrix Module MvPolynomial PureShimura.Dt
open SiegelModularVarieties.F (isHomogeneousIdentity evalDistinct)
open PureShimura.L (canonicalHeights)
open PureShimura.TorCondition (xInclusion yMemSubmoduleSubmodule matrixIdentity_28)

section
variable {A : Type} {X W : Set A} {𝓕 : Set (A → ℂ)} {f : A → ℂ}
theorem powZeroTransLeMem (h : f ∈ 𝓕) : SiegelModularVarieties.F.ClosedImpl X 𝓕 {x ∈ X | f x = 0} := ⟨{f}, Set.singleton_subset_iff.2 h, by simp⟩
theorem wSubsetX_2 (h : SiegelModularVarieties.F.ClosedImpl X 𝓕 W) : W ⊆ X := let ⟨_, _, e⟩ := h; fun _ a => (e.subset a).1
theorem closedIdentity_8 : SiegelModularVarieties.F.ClosedImpl X {f | SiegelModularVarieties.F.ClosedImpl X 𝓕 {x ∈ X | f x = 0}} = SiegelModularVarieties.F.ClosedImpl X 𝓕 := by
  refine funext fun W => propext ⟨?_, fun ⟨T, a, e⟩ => ⟨T, fun f b => powZeroTransLeMem (a b), e⟩⟩
  rintro ⟨T, a, rfl⟩
  refine ⟨{g ∈ 𝓕 | ∀ x ∈ X, (∀ f ∈ T, f x = 0) → g x = 0}, fun _ => And.left, Set.ext fun x => and_congr_right fun m =>
    ⟨fun h g b => b.2 x m h, fun h f b => ?_⟩⟩
  obtain ⟨S, c, d⟩ := a b
  exact (d.symm.subset ⟨m, fun g k => h g ⟨c k, fun z p q => (d.subset ⟨p, q f b⟩).2 g k⟩⟩).2
end

section
variable {n : ℕ} {Γ : Subgroup (memPts n)} {γ : memPts n} {S S' : Set (MatrixMvPolynomialCondition n ℝ)}
theorem inlEqOne_2 (γ : memPts n) (x : MatrixMvPolynomialCondition n ℝ) : arithmeticAction γ⁻¹ (arithmeticAction γ x) = x := by rw [← TorCondition.arithmeticActionIdentity, inv_mul_cancel, TorCondition.arithmeticActionEqEval]
theorem arithmeticActionEqX_2 (h : arithmeticAction γ⁻¹ '' S = S') : arithmeticAction γ '' S' = S := by rw [← h, ← L.arithmeticActionIdentity, mul_inv_cancel, L.arithmeticActionEqEval]
theorem lieSubset (h : S ⊆ S') : fixedFieldMemIcc Γ S ⊆ fixedFieldMemIcc Γ S' := fun _ ⟨γ, a, x, b, e⟩ => ⟨γ, a, x, h b, e⟩
theorem arithmeticActionIdentity_20 (h : γ ∈ Γ) : fixedFieldMemIcc Γ (arithmeticAction γ '' S) = fixedFieldMemIcc Γ S := Set.ext fun _ =>
  ⟨fun ⟨δ, a, _, ⟨x, b, c⟩, e⟩ => ⟨δ * γ, Γ.mul_mem a h, x, b, by rw [TorCondition.arithmeticActionIdentity, c, e]⟩,
    fun ⟨δ, a, x, b, e⟩ => ⟨δ * γ⁻¹, Γ.mul_mem a (Γ.inv_mem h), _, ⟨x, b, rfl⟩, by rw [TorCondition.arithmeticActionIdentity, inlEqOne_2, e]⟩⟩
theorem finrankIdentity_11 (γ : memPts n) (U : CoeffConstantZeroCondition n) : finrank ℚ (U.map (algebraMapIffMul γ).mulVecLin) = finrank ℚ U :=
  (U.equivMapOfInjective _ (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ (L.idealIdentityIdentity γ).1))).finrank_eq.symm
end

variable {D : Dt} {T : ExpSymYData D} {σ : ℂ ≃+* ℂ} {x x' y y' : MatrixMvPolynomialCondition D.n ℝ} {u v : ℕ → FlipCondition D.n ℤ} {M N : ℕ} {γ : memPts D.n}
  {U V : CoeffConstantZeroCondition D.n} {B W : Set (MatrixMvPolynomialCondition D.n ℝ)}
theorem subgroupEquiv_2 (h : γ ∈ D.subMembership M) : ArithmeticActionCondition_2 D.L D.y₀ γ := (((canonicalHeights D M).1 γ).1 h).1
theorem subMembershipLePow (d : M ∣ N) : D.subMembership N ≤ D.subMembership M := Subgroup.closure_mono fun _ h => ⟨h.1, expSym_4 d h.2⟩
theorem expSymIsSymm (m : T.SrcTgtCoreConditionToRData σ y y' u) (k : T.CoreConditionGeneralPosition σ v N x x') : T.CoreConditionGeneralPosition σ u 3 x x' :=
  let ⟨w, k, _⟩ := k; ⟨w, k, expSym_2 (T.wf _ _ _ _ k).2.2.1 (isSymmInProof (T.wf _ _ _ _ m).2.2.1)⟩
theorem coreCondition_24 (m : T.SrcTgtCoreConditionToRData σ y y' u) (p : 0 < M) (d : N ∣ M) (k : T.CoreConditionGeneralPosition σ u M x x') : T.CoreConditionGeneralPosition σ u N x x' :=
  let ⟨w, k, c⟩ := k
  ⟨w, k, expSym_2 ((T.wf _ _ _ _ k).2.2.2.1 N M p d) (expSym_2 (expSym_4 d c) (isSymmInProof ((T.wf _ _ _ _ m).2.2.2.1 N M p d)))⟩
theorem arithmeticActionIdentity_81 (h : mvPolynomialInProof_2.AddSubgroupEncardCondition D 1 (D.subMembership M)) (S : Set (MatrixMvPolynomialCondition D.n ℝ)) :
    {Z | ∃ γ ∈ D.subMembership 3, Z = fixedFieldMemIcc (D.subMembership M) (arithmeticAction γ '' S)}.Finite := by
  have := h.2
  refine (Set.finite_range fun q : D.subMembership 1 ⧸ (D.subMembership M).subgroupOf (D.subMembership 1) => fixedFieldMemIcc (D.subMembership M) (arithmeticAction q.out.1⁻¹ '' S)).subset ?_
  rintro _ ⟨γ, a, rfl⟩
  obtain ⟨δ, e⟩ := QuotientGroup.mk_out_eq_mul ((D.subMembership M).subgroupOf (D.subMembership 1)) ⟨γ⁻¹, inv_mem (subMembershipLePow (one_dvd 3) a)⟩
  refine ⟨_, (congrArg (fun z : D.subMembership 1 => fixedFieldMemIcc (D.subMembership M) (arithmeticAction z.1⁻¹ '' S)) e).trans ?_⟩
  rw [Subgroup.coe_mul, _root_.mul_inv_rev, inv_inv, L.arithmeticActionIdentity, arithmeticActionIdentity_20 (inv_mem δ.2)]
theorem valuationIdentity_6 (hB : B ⊆ D.X) (ne : x ∈ B) (vanishingIdealEqIdeal : D.MvPolynomialEvalCondition_6 B) {𝒞 : Set (Set (MatrixMvPolynomialCondition D.n ℝ))} (fin : 𝒞.Finite)
    (cl : ∀ Y ∈ 𝒞, SiegelModularVarieties.F.ClosedImpl D.X D.castGtDet Y) (evalEqFderiv : B ⊆ ⋃₀ 𝒞) : ∃ Y ∈ 𝒞, B ⊆ Y := by
  by_contra! hc
  suffices ∃ f, D.OpensDifferentiableAtToMulData f ∧ (∀ Y ∈ 𝒞, ∀ x ∈ Y, f x = 0) ∧ ¬ ∀ x ∈ B, f x = 0 from
    let ⟨_, _, a, b⟩ := this; b fun x m => let ⟨Y, c, d⟩ := evalEqFderiv m; a Y c x d
  clear evalEqFderiv
  induction 𝒞, fin using Set.Finite.induction_on with
  | empty => exact ⟨1, ⟨1, differentiableOn_const 1, fun _ _ => rfl⟩, by simp, fun h => one_ne_zero (h _ ne)⟩
  | @insert Y s _ _ ih =>
    rw [Set.forall_mem_insert] at cl hc
    obtain ⟨f, ⟨φ, a, b⟩, pairIdentity, f1⟩ := ih cl.2 hc.2
    obtain ⟨S, c, e⟩ := cl.1
    obtain ⟨g, g1, g2⟩ : ∃ g ∈ S, ¬ ∀ x ∈ B, g x = 0 := by
      by_contra! k
      exact hc.1 fun x m => e.symm.subset ⟨hB m, fun g l => k g l x m⟩
    obtain ⟨ψ, a', b'⟩ := (c g1).1
    exact ⟨f * g, ⟨φ * ψ, a.mul a', fun y m => congrArg₂ (· * ·) (b y m) (b' y m)⟩, Set.forall_mem_insert.2
      ⟨fun x m => mul_eq_zero_of_right _ ((e.subset m).2 g g1), fun Z l x m => mul_eq_zero_of_left (pairIdentity Z l x m) _⟩,
      fun k => (vanishingIdealEqIdeal f g ⟨φ, a, b⟩ ⟨ψ, a', b'⟩ k).elim f1 g2⟩

section
variable (m0 : modelInProof_2) (m : T.SrcTgtCoreConditionToRData σ y y' u)
include m0 m
theorem pNeNatDegree_2 : ∃ u', T.SrcTgtCoreConditionToRData σ.symm y' y u' ∧ ∀ N, 0 < N → flip (T.CoreConditionGeneralPosition σ u N) = T.CoreConditionGeneralPosition σ.symm u' N :=
  let ⟨u', _, a, b⟩ := (m0 D T σ y y' u m).1
  ⟨u', a, fun N p => funext₂ fun x' x => propext (b N p x x')⟩
theorem gEqInl (p : 0 < M) (d : 3 ∣ M) (h : x' ∈ D.X) : ∃ x, T.CoreConditionGeneralPosition σ u M x x' :=
  let ⟨_, a, b⟩ := pNeNatDegree_2 m0 m
  (T.tot M _ _ _ _ p d a x' h).imp fun x => (congrFun₂ (b M p) x' x).mpr
theorem evalDistinctIffPolynomialIdentity (p : 0 < M) (d : 3 ∣ M) (w : fixedFieldMemIcc (D.subMembership M) W = W) (r : T.CoreConditionGeneralPosition σ u M x x') : x ∈ W ↔ x' ∈ evalDistinct (T.CoreConditionGeneralPosition σ u M) W :=
  ⟨fun a => ⟨x, a, r⟩, fun ⟨z, a, b⟩ => w.subset (lieSubset (Set.singleton_subset_iff.2 a)
    ((((m0 D T σ y y' u m).2.2.2 M z x' p d b).2 x x' r).2 (xInclusion _ _ rfl)))⟩
end

open Classical in
theorem totalDegreeEqTrace (tr : SiegelModularVarieties.F.FlipClosedCondition) (evalGt : CharZeroFamCondition_2) (m0 : modelInProof_2) : ClosedEvalDistinctCondition := by
  intro D M κ _ θ 𝒯 p d b T σ y y' u co m W w
  have z := evalGt D M κ θ 𝒯 p d b
  have f : ∀ {σ y y' u}, T.SrcTgtCoreConditionToRData σ y y' u → ∀ f : _ → ℂ, SiegelModularVarieties.F.ClosedImpl D.X (isHomogeneousIdentity θ) {x ∈ D.X | f x = 0} → ∃ f' : _ → ℂ,
      SiegelModularVarieties.F.ClosedImpl D.X (isHomogeneousIdentity θ) {x ∈ D.X | f' x = 0} ∧ ∀ x x', T.CoreConditionGeneralPosition σ u M x x' → (f x = 0 ↔ f' x' = 0) := fun {σ _ _ u} m f a => by
    have c := (z _).2 (co M _ _ _ _ p d m _ ((z _).1 a))
    have e := fun x x' => evalDistinctIffPolynomialIdentity m0 m p d ((z _).1 a).2 (x := x) (x' := x')
    generalize evalDistinct (T.CoreConditionGeneralPosition σ u M) _ = Z at c e
    refine ⟨fun x => if x ∈ Z then 0 else 1, ?_, fun x x' r => ((and_iff_right (T.wf _ _ _ _ r.choose_spec.1).1).symm.trans
      (e x x' r)).trans (by simp)⟩
    convert c using 1
    exact Set.ext fun x => by simpa using @wSubsetX_2 _ _ _ _ c x
  obtain ⟨u', m', e⟩ := pNeNatDegree_2 m0 m
  have := (tr _ D.X {f | SiegelModularVarieties.F.ClosedImpl D.X (isHomogeneousIdentity θ) {x ∈ D.X | f x = 0}} _ ⟨fun _ _ ⟨_, a, _⟩ => (T.wf _ _ _ _ a).imp_right And.left,
    T.tot M _ _ _ _ p d m, fun _ => gEqInl m0 m p d, f m, fun g a => (f m' g a).imp fun _ => And.imp_right fun h x x' r =>
      (h x' x ((congrFun₂ (e M p) x' x).mp r)).symm⟩).2 W
  simp only [SiegelModularVarieties.F.chains, SiegelModularVarieties.F.Subvariety, closedIdentity_8] at this ⊢
  exact ⟨(this w).1, (this w).2.1, (this w).2.2.2⟩

theorem residualByPow {κ : Type} [Fintype κ] (σ : ℂ ≃+* ℂ) (A : Matrix κ κ ℂ) {k : ℕ} {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous k) :
    ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous (1 * k) ∧
      ∀ a b : κ → ℂ, SiegelModularVarieties.IdealIndRenameBindData (fun i => σ (a i)) (A *ᵥ b) → (eval a P = 0 ↔ eval b Q = 0) := by
  refine ⟨_, h.eval₂ (C.comp (σ : ℂ →+* ℂ)) (fun i => ∑ j, C (A i j) * MvPolynomial.X j) (fun _ => isHomogeneous_C _ _)
    fun i => IsHomogeneous.sum _ _ 1 fun j _ => (isHomogeneous_X ℂ j).C_mul _, fun a b ⟨s, s0, e⟩ => ?_⟩
  have e₁ : (eval b).comp (C.comp (σ : ℂ →+* ℂ)) = σ := RingHom.ext fun _ => eval_C _
  have e₂ : (fun i => eval b (∑ j, C (A i j) * MvPolynomial.X j)) = fun i => s * (σ ∘ a) i :=
    funext fun i => .trans (by simp [mulVec, dotProduct]) (congrFun e i)
  rw [eval_eval₂, e₁, e₂, SiegelModularVarieties.colIdentityMemValuationSubring.aevalIdentity_33 h, mul_eq_zero, or_iff_right (pow_ne_zero _ s0), ← σ.map_eq_zero_iff]
  exact Eq.congr_left (eval₂_comp (σ : ℂ →+* ℂ) a P)

theorem coeffEqConstantCoeff (evalGt : CharZeroFamCondition_2) (m0 : modelInProof_2) : MvPolynomialAlgebraicNumbers := by
  intro D C M σ y y' u p d m W w
  have z := evalGt D M _ _ _ p d (C.base M p d).1
  obtain ⟨S, a, rfl⟩ := (z W).2 w
  obtain ⟨A, -, h⟩ := C.lin M σ y y' u p d m
  refine (z _).1 ⟨{g ∈ isHomogeneousIdentity (C.θ M) | ∃ f ∈ S, ∀ x x', (linExpSym C).CoreConditionGeneralPosition σ u M x x' → (f x = 0 ↔ g x' = 0)}, fun _ => And.left,
    Set.ext fun x' => ⟨fun ⟨x, b, r⟩ => ⟨(C.wf _ _ _ _ r.choose_spec.1).2.1, fun g ⟨_, f, c, e⟩ => (e x x' r).1 (b.2 f c)⟩,
      fun b => ?_⟩⟩
  obtain ⟨x, r⟩ := gEqInl m0 m p d b.1
  refine ⟨x, ⟨(C.wf _ _ _ _ r.choose_spec.1).1, fun f c => ?_⟩, r⟩
  obtain ⟨k, P, h1, -, rfl⟩ := a c
  obtain ⟨Q, q, e⟩ := residualByPow σ A h1
  have e := fun x x' (r : (linExpSym C).CoreConditionGeneralPosition σ u M x x') => let ⟨v, k, c⟩ := r; e _ _ ((h x (C.wf _ _ _ _ k).1).2 x' v k c)
  exact (e x x' r).2 (b.2 _ ⟨⟨_, Q, q, fun _ => trivial, rfl⟩, _, c, e⟩)

theorem ofNatCond (base : SubringBaseCondition) (evalGt : CharZeroFamCondition_2) (alg : CharZeroFamCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (fkImpl : F.IsCompactRelBoundCondition) (idx : mvPolynomialInProof_2.OneCardCondition) (m0 : modelInProof_2) : logHeightDistinct := by
  intro D T σ x' x u U y B co m hn hx' hB vanishingIdealEqIdeal h
  obtain ⟨u', m', fl⟩ := pNeNatDegree_2 m0 m
  suffices ∀ n, 0 < n → ∃ Y ∈ {Y | ∃ γ ∈ D.subMembership 3, Y = arithmeticAction γ '' D.submoduleSubmodule U y ∧ x ∈ Y}, ∀ b ∈ B, ∃ z ∈ Y, T.CoreConditionGeneralPosition σ u n b z by
    obtain ⟨_, ⟨γ, a, rfl, b⟩, c⟩ := SiegelModularVarieties.colIdentityMemValuationSubring.existsCountable (((fkImpl D U y hn).1 {x} (Set.singleton_subset_iff.2 (T.wf _ _ _ _ m).2.1)
      isCompact_singleton).subset (by exact fun Y ⟨γ, a, e, b⟩ => ⟨⟨γ, subgroupEquiv_2 a, e⟩, x, b, rfl⟩))
      (fun Y n => ∀ b ∈ B, ∃ z ∈ Y, T.CoreConditionGeneralPosition σ u n b z) (fun Y n n' p d c b k => (c b k).imp fun _ => And.imp_right (coreCondition_24 m p d)) this
    exact ⟨γ, a, b, c⟩
  intro n hn0Impl
  have p := Nat.mul_pos three_pos hn0Impl
  have d := dvd_mul_right 3 n
  obtain ⟨_, θ, 𝒯, b⟩ := base D _ p d
  have cl : ∀ γ ∈ D.subMembership 3, submoduleResidueField D (3 * n) (fixedFieldMemIcc (D.subMembership (3 * n)) (arithmeticAction γ '' D.submoduleSubmodule U y)) := fun γ a =>
    let ⟨c, e, _⟩ := TorCondition.algebraicIndependentEqZero canonicalHeights mulVecLinArithmeticAction (subgroupEquiv_2 a) hn
    e ▸ (evalGt D _ _ θ 𝒯 p d b _).1 (alg D _ _ θ 𝒯 p d b _ _ c).1.1
  obtain ⟨_, ⟨_, ⟨γ, a, rfl⟩, rfl⟩, s⟩ := valuationIdentity_6 hB hx' vanishingIdealEqIdeal ((arithmeticActionIdentity_81 ((idx D).1 _ p) (D.submoduleSubmodule U y)).image
    (evalDistinct (T.CoreConditionGeneralPosition σ.symm u' (3 * n)))) (by rintro _ ⟨_, ⟨γ, a, rfl⟩, rfl⟩; exact (co _ _ _ _ _ p d m' _ (cl γ a)).1) fun b k => by
      obtain ⟨_, ⟨γ, a, z, c, rfl⟩, r⟩ := h b k
      obtain ⟨_, r'⟩ := T.tot _ _ _ _ _ p d m b (hB k)
      obtain ⟨δ, a', _, rfl, rfl⟩ := (((m0 D T σ x' x u m).2.2.2 3 _ _ three_pos dvd_rfl r).2 _ _ (expSymIsSymm m r')).1 (xInclusion _ _ rfl)
      exact ⟨_, ⟨_, ⟨δ * γ, mul_mem a' a, rfl⟩, rfl⟩, _, xInclusion _ _ ⟨z, c, TorCondition.arithmeticActionIdentity δ γ z⟩, (congrFun₂ (fl _ p) _ b).mp r'⟩
  obtain ⟨δ, a', z, c, e⟩ := (evalDistinctIffPolynomialIdentity m0 m' p d (cl γ a).2 ⟨u', m', expSym_3⟩).2 (s hx')
  rw [← arithmeticActionIdentity_20 a', ← L.arithmeticActionIdentity, ← fl _ p] at s
  refine ⟨_, ⟨δ * γ, mul_mem (subMembershipLePow d a') a, rfl, L.arithmeticActionIdentity δ γ _ ▸ ⟨z, c, e.symm⟩⟩, fun b k => ?_⟩
  obtain ⟨_, ⟨ε, a₂, z, c, rfl⟩, v, k, r⟩ := s k
  exact ⟨z, c, coreCondition_24 m p (dvd_mul_left n 3) ⟨_, inlEqOne_2 ε z ▸ ((m0 D T σ _ _ v k).2.2.1 ε⁻¹ (inv_mem (subMembershipLePow d a₂))).1,
    (one_mul (u (3 * n))).subst (expSym_5 (((canonicalHeights D _).1 _).1 (inv_mem a₂)).2 r)⟩⟩

theorem dvdRflAlg (base : SubringBaseCondition) (evalGt : CharZeroFamCondition_2) (fpImpl : TorCondition) (alg : CharZeroFamCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (arrGt : F.IsOpenSubmoduleSubmoduleCondition) (hx : mvPolynomialInProof_2.CastGtContinuousOnCondition) (m0 : modelInProof_2) (tr : ClosedEvalDistinctCondition)
    (ofNatCond : logHeightDistinct) (ofNatCond_2 : matrixLeSubmodule) : evalNeEvalEval := by
  intro D T σ y' y u₀ U y₀ co m ht
  obtain ⟨_, θ, 𝒯, b⟩ := base D 3 three_pos dvd_rfl
  obtain ⟨u', m', fl⟩ := pNeNatDegree_2 m0 m
  replace alg := alg D 3 _ θ 𝒯 three_pos dvd_rfl b
  replace tr := tr D 3 _ θ 𝒯 three_pos dvd_rfl b T
  have submoduleInProof_90 := (tr _ _ _ _ co m' _ (alg U y₀ ht.1).1.1).2.2.1 (alg U y₀ ht.1).1
  rw [← fl 3 three_pos] at submoduleInProof_90
  obtain ⟨B, h, U', hB, hh, ⟨w, hw, finsuppStrictBound⟩, evalEqFderiv, vanishingIdealEqIdeal, tiImpl, mono⟩ := fpImpl D 3 _ θ 𝒯 three_pos dvd_rfl b _ submoduleInProof_90
  obtain ⟨c, e, -⟩ := tr _ _ _ _ co m _ (powZeroTransLeMem hh)
  obtain ⟨⟨S, s1, s2⟩, s3Impl⟩ := (evalGt D 3 _ θ 𝒯 three_pos dvd_rfl b _).1 c
  obtain ⟨f, f1, z, z1Impl, z2Impl⟩ : ∃ f ∈ S, ∃ z ∈ D.submoduleSubmodule U y₀, f z ≠ 0 := by
    by_contra! k
    obtain ⟨t, a, r⟩ := hw
    exact finsuppStrictBound ((e w t r).2 (s3Impl.subset (lieSubset (fun z a => s2.symm.subset ⟨a.1, fun f l => k f l z a⟩) a))).2
  obtain ⟨O, oneMemPow, powBoundInProof⟩ := continuousOn_iff'.1 ((hx D).2.1 f (s1 f1).1).1 {0}ᶜ isOpen_compl_singleton
  obtain ⟨x, x1, hg⟩ := arrGt D U y₀ O ht.1 oneMemPow ⟨z, (powBoundInProof.subset ⟨z2Impl, z1Impl.1⟩).1, z1Impl⟩
  obtain ⟨x'', r⟩ := gEqInl m0 m three_pos dvd_rfl hg.1.1
  have k : x'' ∈ evalDistinct (flip (T.CoreConditionGeneralPosition σ u₀ 3)) (fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule U y₀)) := ⟨x, xInclusion _ _ hg.1, r⟩
  obtain ⟨ε, a, x', hx', rfl⟩ := evalEqFderiv x'' k fun h0 => (powBoundInProof.symm.subset ⟨x1, hg.1.1⟩).1
    ((s2.subset ⟨x'', ⟨wSubsetX_2 submoduleInProof_90.1 k, h0⟩, r⟩).2 f f1)
  obtain ⟨v, m₁, -⟩ := r
  have m₂ := ((m0 D T σ _ x v m₁).2.2.1 ε⁻¹ (inv_mem a)).2
  rw [inlEqOne_2] at m₂
  obtain ⟨δ, a', ⟨t, t1, t2⟩, finrankBound_4⟩ := ofNatCond D T σ x' x _ U y₀ B co m₂ ht.1 hx' (hB.trans (wSubsetX_2 submoduleInProof_90.1)) vanishingIdealEqIdeal fun b k =>
    (hB k).imp fun _ => And.imp_right (expSymIsSymm m₂)
  rw [arithmeticActionEqX_2 (hg.2 δ⁻¹ (inv_mem a') (by rwa [← t2, inlEqOne_2])), ← matrixIdentity_28 hg.1.2] at finrankBound_4
  exact ⟨U', x', x, _, (tiImpl x' hx').1, hg, m₂, ofNatCond_2 D T σ x' x _ U U' B m₂ (((dimInProof_2 D U y₀).2 ht).1 x hg.1) (matrixIdentity_28 hg.1.2 ▸ hg :)
    hx' finrankBound_4 (tiImpl x' hx').1 mono, (submoduleInProof_90.2.2 _ _ (alg U' x' (tiImpl x' hx').1.1).1.1 (powZeroTransLeMem hh) fun t a => (em (h t = 0)).elim
      (fun z => .inr ⟨wSubsetX_2 submoduleInProof_90.1 a, z⟩) fun z => .inl (lieSubset (tiImpl x' hx').2 (evalEqFderiv t a z))).resolve_right fun s => finsuppStrictBound (s hw).2⟩

end PureShimura.AdelicGaloisAction.MvPolynomialBallCondition
