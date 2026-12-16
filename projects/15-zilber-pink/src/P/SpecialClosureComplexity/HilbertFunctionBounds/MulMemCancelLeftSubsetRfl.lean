import P.SpecialClosureComplexity.AuxiliaryModularForms.QuotientGroupOutEq

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.SpecialClosureComplexity.BallDifferentiableOnCondition
open MvPolynomial hiding funext
open Matrix Complex PureShimura.Z.subringInProof PureShimura.GaloisActionOnPoints.K
open PureShimura.AdelicGaloisAction (subMembershipLePow arithmeticActionIdentity_2 expSymIffCastRingHom)
open PureShimura.AutomorphicForms (BasisAevalIdentityCondition)
open PureShimura.AutomorphicForms.P (arithmeticActionIdentity arithmeticActionEqEval)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open PureShimura.GaloisActionOnPoints (idealInProof)
open PureShimura.W (RankMatrixCondition)
open PureShimura.H (valuationStrictBound)
open SiegelModularVarieties.F (isHomogeneousIdentity)
variable {D : Dt} {Γ : Subgroup (memPts D.n)} {M N w r Δ s : ℕ} {x y : MatrixMvPolynomialCondition D.n ℝ} {U : CoeffConstantZeroCondition D.n} {z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ}

theorem minpolyIdentityLeFinrank : D.minpolyIdentity U x ≤ D.n :=
  (Nat.div_le_self _ _).trans ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ))
theorem submoduleSubmoduleDistinct (dg : BinaryPolynomialIsAlgClosedCondition) (ind : BallAlgebraicIndependentCondition) (addBound_3 : F.LieSubmoduleCondition) (E : RankMatrixCondition D 3 w z Δ) (L : MatrixZModCondition D Γ M) (h : D.SubSubmoduleCondition U x) {δ₀ C₀ : ℕ}
    (b : ∀ k, heightLeFinrank_4 (finiteDimensionalAdjoin D Γ k) (D.submoduleSubmodule U x) (δ₀ * (k + C₀) ^ D.minpolyIdentity U x)) : ∃ δ C, δ ≤ (Δ + D.n) ^ (2 * D.n) * δ₀ ∧ endInProof_3 D Γ U x δ ∧
    (∀ k, hgeImpl (finiteDimensionalAdjoin D Γ (w * (k + C))) (D.submoduleSubmodule U x) (δ * (k + D.minpolyIdentity U x).choose (D.minpolyIdentity U x))) ∧
    ∀ k j (g : Fin (δ * (k + 1) ^ D.minpolyIdentity U x + 1) → MatrixMvPolynomialCondition D.n ℝ → ℂ), ∀ h ∈ finiteDimensionalAdjoin D Γ j, (∃ y ∈ D.submoduleSubmodule U x, h y ≠ 0) →
      (∀ i, g i ∈ finiteDimensionalAdjoin D Γ (j + w * k) ∧ ∃ P : Polynomial (MvPolynomial (Fin r) ℂ), P.Monic ∧ ∀ y ∈ D.submoduleSubmodule U x, ∀ t : ℂ, h y ≠ 0 →
        P.eval₂ (eval (t • z y)) (t ^ k * g i y / h y) = 0) → ∃ a : _ → ℂ, a ≠ 0 ∧ ∀ y ∈ D.submoduleSubmodule U x, ∑ i, a i * g i y = 0 := by
  obtain ⟨-, -, -, finsuppStrictBound, wd⟩ := E.pos
  obtain ⟨δ, C, -, a, c⟩ := dg _ _ (finiteDimensionalAdjoin D Γ) _ z w _ δ₀ C₀ (grImpl D Γ) (mulEqZeroImp (addBound_3 D U x h).2.2.2.2.2.2.2.1 ⟨x, yMemSubmoduleSubmodule_2 h.1⟩) finsuppStrictBound
    (fun i => baseSubMembershipSubset L.2.2.2 (E.isHomogeneousIdentity i)) (fun k f a => (E.int M k f L.1 (baseSubMembershipSubset L.2.2.1 a)).imp fun P p =>
      ⟨p.1, fun m => (p.2.1 m).1, fun y m => p.2.2 y m.1⟩) (ind D 3 w r z Δ U x E h) b
  have k : ∀ t ≤ Δ + D.n, t ^ D.minpolyIdentity U x ≤ (Δ + D.n) ^ D.n := fun t a =>
    (Nat.pow_le_pow_left a _).trans (Nat.pow_le_pow_right (by omega) minpolyIdentityLeFinrank)
  exact ⟨δ, C, a.trans (Nat.mul_le_mul_right _ ((Nat.mul_le_mul ((Nat.factorial_le_pow _).trans (k _ (minpolyIdentityLeFinrank.trans
    (Nat.le_add_left _ _)))) (k w (by omega))).trans_eq (by rw [two_mul, pow_add]))), c⟩

theorem generalTypeAdjoin_2 (ub : FinrankAddSubgroupCondition) (dg : BinaryPolynomialIsAlgClosedCondition) (ind : BallAlgebraicIndependentCondition) (boundedDegreePolynomial : SubringBaseCondition) (al : CharZeroFamCondition) (addBound_3 : F.LieSubmoduleCondition) (arrGt : F.IsOpenSubmoduleSubmoduleCondition) : MemPtsSubMembershipCondition_2 := by
  intro D w r z Δ Γ M U x d s E L h dl evalEqFderiv
  classical
  obtain ⟨y₀, -, y0Impl, gen⟩ := arrGt D U x _ h isOpen_univ ⟨x, trivial, yMemSubmoduleSubmodule_2 h.1⟩
  obtain ⟨M0, M3Impl, l1, l2Impl⟩ := id L
  obtain ⟨Q, _, ρ, r1, r2, -⟩ := effectiveFaltingsIffRoot M0 le_rfl (le_refl (D.subMembership 3))
  obtain ⟨P, hP⟩ : ∃ P : memPts D.n → Prop, ∀ γ, P γ ↔ ∃ g ∈ Γ, arithmeticAction (g * γ) '' D.submoduleSubmodule U x = D.submoduleSubmodule U x := ⟨_, fun _ => Iff.rfl⟩
  have p1 : ∀ g ∈ Γ, ∀ γ, P (g * γ) → P γ := fun g a γ p =>
    let ⟨g', b, e⟩ := (hP _).1 p; (hP _).2 ⟨g' * g, mul_mem b a, by rwa [mul_assoc]⟩
  obtain ⟨Z, hZImpl⟩ : ∃ Z : Set (MatrixMvPolynomialCondition D.n ℝ), ∀ y, y ∈ Z ↔ ∃ γ ∈ D.subMembership 3, ¬ P γ ∧ y ∈ arithmeticAction γ '' D.submoduleSubmodule U x :=
    ⟨{y | ∃ γ ∈ D.subMembership 3, ¬ P γ ∧ y ∈ arithmeticAction γ '' D.submoduleSubmodule U x}, fun _ => Iff.rfl⟩
  have z1Impl : ∀ g ∈ Γ, ∀ y ∈ Z, arithmeticAction g y ∈ Z := fun g a y m => by
    obtain ⟨γ, b, n, y', m', rfl⟩ := (hZImpl _).1 m
    exact (hZImpl _).2 ⟨g * γ, mul_mem (l2Impl a) b, mt (p1 g a γ) n, y', m', arithmeticActionIdentity _ _ _⟩
  have z2Impl : ∀ Λ ≤ Γ, fixedFieldMemIcc Λ Z = Z := fun Λ l => Set.Subset.antisymm (by rintro _ ⟨g, a, y, m, rfl⟩; exact z1Impl g (l a) y m)
    fun _ => xMembership
  have powMemAddSubmonoid : ∀ a ∈ D.subMembership 3, P a → arithmeticAction a y₀ ∉ Z := fun a b p m => by
    obtain ⟨γ, c, n, y, m, e⟩ := (hZImpl _).1 m
    obtain ⟨g, u, v⟩ := (hP _).1 p
    refine n ((hP _).2 ⟨g, u, Eq.trans ?_ v⟩)
    rw [show g * a = g * γ * (γ⁻¹ * a) by group, PureShimura.L.arithmeticActionIdentity (g * γ),
      gen (γ⁻¹ * a) (mul_mem (inv_mem c) b) (by rwa [arithmeticActionIdentity, ← e, arithmeticActionIdentity_2])]
  obtain ⟨C, hC⟩ := ub D Γ (D.subMembership 3) M _ Z y₀ (s.filter fun a => a ∈ D.subMembership 3 ∧ P a) L ⟨M0, M3Impl, l1.trans l2Impl, le_rfl⟩ l2Impl
    (fun _ a => a.1) (mulEqZeroImp (addBound_3 D U x h).2.2.2.2.2.2.2.1 ⟨_, y0Impl⟩) y0Impl ⟨isClosedIffTop.2 ⟨fun y m => by
      obtain ⟨γ, b, -, y', m', rfl⟩ := (hZImpl _).1 m
      exact addSubgroupMembership b m'.1, fun y m n => by
      obtain ⟨j, f, a, b, c⟩ := equivLeCard (grImpl D (D.subMembership M)) (y := y) ((Set.toFinite {q | ¬ P (ρ q)}).image fun q =>
        fixedFieldMemIcc (D.subMembership M) (arithmeticAction (ρ q) '' D.submoduleSubmodule U x)) (by
          rintro _ ⟨q, v, rfl⟩
          obtain ⟨U', a, b⟩ := mapDomainEqDegree (r1 q) h
          beta_reduce
          rw [b]
          refine subMembershipNeZero boundedDegreePolynomial al M0 M3Impl a m ?_
          rintro ⟨g, u, y', m', rfl⟩
          exact n (z1Impl g (l1 u) y' ((hZImpl _).2 ⟨_, r1 q, v, b.ge m'⟩)))
      refine ⟨f, a.1, fun y m => b y ?_, c⟩
      obtain ⟨γ, u, n, y', m', rfl⟩ := (hZImpl _).1 m
      obtain ⟨q, v⟩ := r2 γ u
      exact ⟨_, ⟨q, fun p => n (p1 _ (inv_mem (l1 v)) γ (by rwa [show (γ * (ρ q)⁻¹)⁻¹ * γ = ρ q by group])), rfl⟩, _, v, _,
        ⟨y', m', rfl⟩, by rw [← arithmeticActionIdentity, inv_mul_cancel_right]⟩⟩, z2Impl _ l1⟩ (z2Impl _ le_rfl)
    (fun a m => let ⟨u, v⟩ := (Finset.mem_filter.1 m).2; ⟨u, powMemAddSubmonoid a u v⟩)
    (fun m => powMemAddSubmonoid 1 (one_mem _) ((hP _).2 ⟨1, one_mem _, by rw [one_mul, PureShimura.L.arithmeticActionEqEval]⟩) (by rwa [arithmeticActionEqEval]))
    fun γ u => (em (P γ)).symm.imp (fun n y m => (hZImpl _).2 ⟨γ, u, n, m⟩) fun p => by
      obtain ⟨g, a, e⟩ := (hP _).1 p
      obtain ⟨t, t1, t2⟩ := evalEqFderiv _ (mul_mem (l2Impl a) u) e
      exact ⟨t, Finset.mem_filter.2 ⟨t1, inv_mem_iff.1 ((mul_mem_cancel_left (mul_mem (l2Impl a) u)).1 (l2Impl t2)),
        (hP _).2 ⟨_, t2, by rwa [inv_mul_cancel_right]⟩⟩, (mul_mem_cancel_left a).1 (by rwa [← mul_assoc])⟩
  obtain ⟨δ, -, a, b, -⟩ := submoduleSubmoduleDistinct dg ind addBound_3 E L h (δ₀ := s.card * d) (C₀ := C + 1) fun k => sumDistinctLtSuccOfLe (hC k _ (dl _))
    subset_rfl subset_rfl ((Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)).trans_eq (mul_assoc _ _ _).symm)
  exact fun k => sumDistinctLtSuccOfLe (b k) subset_rfl subset_rfl (Nat.mul_le_mul_right _ (a.trans_eq (mul_assoc _ _ _).symm))

theorem logLeFinrank (k3 : SiegelModularVarieties.F.subgroupInProof_7) (p2 : SiegelModularVarieties.F.BinaryPolynomialImpl) {A κ : Type} [Fintype κ] {X W : Set A} {θ : A → κ → ℂ} {𝒯} (h : SiegelModularVarieties.F.ModelInProof X θ 𝒯)
    (s : SiegelModularVarieties.F.Subvariety X (isHomogeneousIdentity θ) W) {𝒞 : Set (Set A)} (c : 𝒞.Countable) (cl : ∀ Y ∈ 𝒞, SiegelModularVarieties.F.ClosedImpl X (isHomogeneousIdentity θ) Y) (le : W ⊆ ⋃₀ 𝒞) :
    ∃ Y ∈ 𝒞, W ⊆ Y := by
  choose! t ht using fun Y m => ((k3 A κ X θ).1 Y (cl Y m)).1
  obtain ⟨p, m, e⟩ := (p2 A κ X θ 𝒯 h).1 W _ s (c.biUnion fun Y _ => show (Subfield.closure (t Y : Set ℂ) : Set ℂ).Countable from
    Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)))
  obtain ⟨Y, a, b⟩ := le m
  refine ⟨Y, a, fun y n => by_contra fun u => ?_⟩
  obtain ⟨_, ⟨k, P, p1, p2, rfl⟩, v, v'⟩ := (isClosedIffTop.1 (ht Y a)).2 y (e n).1 u
  exact v' ((e n).2 _ ⟨k, P, p1, fun m => Set.mem_biUnion a (p2 m), rfl⟩ (v p b))

section
variable {δ δ' : Fin s → FlipCondition D.n ℚ}
theorem mulActionIff {v : MatrixMvPolynomialCondition D.n ℚ} : v ∈ linearMapKer δ ↔ ∀ j, δ j *ᵥ v = v := by
  simp only [linearMapKer, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero]
theorem submoduleIff_37 : y ∈ submoduleInProof_2 (linearMapKer δ) ↔ ∀ j, valuationStrictBound D (δ j) y = y :=
  ⟨fun h j => (L.submoduleIff (W := LinearMap.eqLocus (matrixInProof_4 (δ j)).mulVecLin .id)).2 (fun v a => (L.matrixIdentity_8 _ v).trans
    (congrArg isAdicCompleteIdeal (mulActionIff.1 a j))) h, fun h => L.toRMemSubmodule.2 fun φ => mulActionIff.2 fun j =>
      (L.matrixIdentity_24 φ _ y).symm.trans (congrArg (φ ∘ ·) (h j))⟩
theorem colIdentitySubmoduleIff (i : ∀ j, D.subsemiringDep D (δ j)) (m : x ∈ D.X) (h : ∀ j, valuationStrictBound D (δ j) x = x) : D.IntegralIdentityLogCondition (linearMapKer δ) x :=
  ⟨m, fun v a v' a' => mulActionIff.2 fun j => (L.MvPolynomialIsHomogeneousCondition.colIdentity (i j).2.2.1 v v').trans (by rw [mulActionIff.1 a j, mulActionIff.1 a' j]), submoduleIff_37.2 h⟩
theorem submoduleSubmoduleIff_3 (h : ∀ j, valuationStrictBound D (δ j) x = x) : y ∈ D.submoduleSubmodule (linearMapKer δ) x ↔ y ∈ D.X ∧ ∀ j, valuationStrictBound D (δ j) y = y :=
  and_congr_right fun _ => (Submodule.sub_mem_iff_left _ (submoduleIff_37.2 h)).trans submoduleIff_37
def ZsImpl (δ : Fin s → FlipCondition D.n ℚ) : Set (MatrixMvPolynomialCondition D.n ℝ) := {y ∈ D.X | ∀ j, ∃ γ ∈ D.subMembership 3, valuationStrictBound D (δ j) y = arithmeticAction γ y}
theorem idealSpanSubset (h : ∀ j, ∃ β ∈ D.subMembership 3, δ' j = algebraMapIffMul β * δ j) : ZsImpl δ ⊆ ZsImpl δ' := fun y m => ⟨m.1, fun j =>
  let ⟨β, b, e⟩ := h j; let ⟨γ, c, e'⟩ := m.2 j; ⟨β * γ, mul_mem b c, by rw [e, mulIdentity_18, e', arithmeticActionIdentity_13, arithmeticActionIdentity]⟩⟩
variable (i : ∀ j, D.subsemiringDep D (δ j)) (l : ∀ j, ∀ γ ∈ D.subMembership M, ∃ β ∈ D.subMembership 3, δ j * algebraMapIffMul γ = algebraMapIffMul β * δ j)
include i l
theorem existsSubMembership_3 (cn : BasisAevalIdentityCondition) (c : MatrixIsOpenConvexIsConnectedData D) (E : RankMatrixCondition D 3 w z Δ) (M3Impl : 3 ∣ M) : ∃ T ⊆ finiteDimensionalAdjoin D (D.subMembership M) (w + w),
    {y ∈ D.X | ∀ f ∈ T, f y = 0} = ZsImpl δ := by
  have f := fun j a b => mul (grImpl D (D.subMembership M)) (baseSubMembershipSubset (subMembershipLePow M3Impl) (E.isHomogeneousIdentity a)) (existsSubringIdeal cn c (i j) (l j) (E.isHomogeneousIdentity b)) rfl
  have n : ∀ y ∈ D.X, z y ≠ 0 := fun y m e => (E.spanBoundLeK y m).elim fun a h => h.1 (by rw [e, dotProduct_zero])
  refine ⟨Set.range fun p : Fin s × Fin r × Fin r => (fun y => z y p.2.1 * idealInProof D (matrixInProof_4 (δ p.1)) w (z · p.2.2) y) -
    fun y => z y p.2.2 * idealInProof D (matrixInProof_4 (δ p.1)) w (z · p.2.1) y, Set.range_subset_iff.2 fun p =>
      (intermediateFieldGt (grImpl D (D.subMembership M)) _).sub_mem (f _ _ _) (f _ _ _), Set.ext fun y => and_congr_right fun m => ?_⟩
  simp only [Set.forall_mem_range, Prod.forall, Pi.sub_apply, sub_eq_zero, idealInProof, mul_div_assoc']
  refine forall_congr' fun j => ?_
  simp only [div_left_inj' (pow_ne_zero w (castGtDistinct cn (comapIdentity_6 (i j)) m).1)]
  refine ⟨fun h => E.sep _ m _ (subsemiringDepMemOfEqOfMemMem (i j) m) ?_, fun ⟨γ, g, e⟩ a b => ?_⟩
  · obtain ⟨a, a0⟩ := Function.ne_iff.1 (n y m)
    have a1 : z (valuationStrictBound D (δ j) y) a ≠ 0 := fun e => n _ (subsemiringDepMemOfEqOfMemMem (i j) m) (funext fun b =>
      (mul_eq_zero.1 ((h a b).trans (mul_eq_zero_of_right _ e))).resolve_left a0)
    exact lamInProof_9 a0 a1 fun b => (div_eq_div_iff a1 a0).2 ((mul_comm _ _).trans (h a b))
  · rw [show matrixInProof_4 (δ j) *ᵥ y = _ from e, show z (arithmeticAction γ y) a = _ from (E.isHomogeneousIdentity a).2 γ g y m,
      show z (arithmeticAction γ y) b = _ from (E.isHomogeneousIdentity b).2 γ g y m]
    ring
theorem maximalGtClosedCondition (al : CharZeroFamCondition) (k3 : SiegelModularVarieties.F.subgroupInProof_7) (p2 : SiegelModularVarieties.F.BinaryPolynomialImpl) (M0 : 0 < M) (M3Impl : 3 ∣ M) {κ : Type} [Fintype κ]
    {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {𝒯} (b : D.Base M θ 𝒯) (m : x ∈ D.X) (h : ∀ j, valuationStrictBound D (δ j) x = x) :
    Maximal (fun W => SiegelModularVarieties.F.Subvariety D.X (isHomogeneousIdentity θ) W ∧ W ⊆ ZsImpl δ) (fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule (linearMapKer δ) x)) := by
  have A := al D M _ θ 𝒯 M0 M3Impl b
  have existsMatrixPts : ∀ j β γ y, δ j * algebraMapIffMul β = algebraMapIffMul γ * δ j → valuationStrictBound D (δ j) (arithmeticAction β y) = arithmeticAction γ (valuationStrictBound D (δ j) y) := fun j β γ y e => by
    rw [← arithmeticActionIdentity_13, ← arithmeticActionIdentity_13, ← mulIdentity_18, e, mulIdentity_18]
  refine ⟨⟨(A _ _ (L.submoduleSpanInduction (colIdentitySubmoduleIff i m h))).1, ?_⟩, fun W ⟨toSubringMembership, le⟩ ge => ?_⟩
  · rintro _ ⟨β, u, y, n, rfl⟩
    refine ⟨addSubgroupMembership u n.1, fun j => ?_⟩
    obtain ⟨γ, g, e⟩ := l j β u
    exact ⟨γ * β⁻¹, mul_mem g (inv_mem (subMembershipLePow M3Impl u)), by rw [existsMatrixPts j β γ y e, ((submoduleSubmoduleIff_3 h).1 n).2, arithmeticActionIdentity, arithmeticActionIdentity_2]⟩
  haveI : Countable (FlipCondition D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  haveI : Countable (memPts D.n) := Units.val_injective.countable
  obtain ⟨_, ⟨γ, ⟨g, -⟩, rfl⟩, sub⟩ := logLeFinrank k3 p2 b.model toSubringMembership ((Set.to_countable {γ : Fin s → memPts D.n | (∀ j, γ j ∈ D.subMembership 3) ∧
      ∃ y ∈ D.X, ∀ j, valuationStrictBound D (algebraMapIffMul (γ j) * δ j) y = y}).image fun γ => fixedFieldMemIcc (D.subMembership M) {y ∈ D.X | ∀ j, valuationStrictBound D (algebraMapIffMul (γ j) * δ j) y = y}) (by
    rintro _ ⟨γ, ⟨g, y, n, e⟩, rfl⟩
    beta_reduce
    rw [← show D.submoduleSubmodule (linearMapKer fun j => algebraMapIffMul (γ j) * δ j) y = _ from Set.ext fun _ => submoduleSubmoduleIff_3 e]
    exact (A _ _ (L.submoduleSpanInduction (colIdentitySubmoduleIff (fun j => subsemiringDep_2 (subsemiringDep_4 (g j)) (i j)) n e))).1.1) fun y n => by
    choose γ g e using (le n).2
    have : ∀ j, valuationStrictBound D (algebraMapIffMul (γ j)⁻¹ * δ j) y = y := fun j => by rw [mulIdentity_18, e, arithmeticActionIdentity_13, arithmeticActionIdentity_2]
    exact ⟨_, ⟨fun j => (γ j)⁻¹, ⟨fun j => inv_mem (g j), y, (le n).1, this⟩, rfl⟩, xMembership ⟨(le n).1, this⟩⟩
  obtain ⟨β, u, x, n, rfl⟩ := sub (ge (xMembership (yMemSubmoduleSubmodule_2 m)))
  refine sub.trans ?_
  rintro _ ⟨β', u', y, n', rfl⟩
  refine ⟨β' * β⁻¹, mul_mem u' (inv_mem u), _, (submoduleSubmoduleIff_3 h).2 ⟨addSubgroupMembership u n'.1, fun j => ?_⟩, by rw [arithmeticActionIdentity, arithmeticActionIdentity_2]⟩
  obtain ⟨ε, v, e⟩ := l j β u
  have k : ∀ y, valuationStrictBound D (algebraMapIffMul (γ j) * δ j) y = y → arithmeticAction (β * γ j) (valuationStrictBound D (δ j) y) = arithmeticAction β y := fun y a => by
    rw [arithmeticActionIdentity, ← arithmeticActionIdentity_13 (γ j), ← mulIdentity_18, a]
  rw [existsMatrixPts j β ε y e, invMulEqOneSubtypeEq v (mul_mem (subMembershipLePow M3Impl u) (g j)) (subsemiringDepMemOfEqOfMemMem (i j) n.1)
    ((existsMatrixPts j β ε x e).symm.trans ((h j).trans (k x (n.2 j)).symm)), k y (n'.2 j)]
end

theorem mulMembership (ad : SpanBoundMvPolynomialCondition) {A κ ι : Type} [Fintype κ] {X Y : Set A} {θ : A → κ → ℂ} {𝒯 𝓕 k₀} (G : SubmoduleCompletionMinpolyIdentity X θ 𝒯 𝓕 k₀) (S : Finset ι)
    {W : ι → Set A} {d C : ι → ℕ} {e δ₀ : ℕ} (h : ∀ i ∈ S, SiegelModularVarieties.F.Subvariety X (isHomogeneousIdentity θ) (W i) ∧ W i ⊆ Y ∧ (∀ j ∈ S, W i ⊆ W j → i = j) ∧
      ∀ k, hgeImpl (𝓕 (w * (k + C i))) (W i) (d i * (k + e).choose e)) (u : matrixInProof_16 𝓕 Y e δ₀) :
    ∑ i ∈ S, d i ≤ e.factorial * (2 * w + 1) ^ e * δ₀ := by
  obtain ⟨C₁, a⟩ := ad A κ X θ 𝒯 𝓕 k₀ G _ (fun t => W (S.equivFin.symm t)) (fun t => (h _ (Subtype.mem _)).1) fun t t' b =>
    S.equivFin.symm.injective (Subtype.ext ((h _ (Subtype.mem _)).2.2.1 _ (Subtype.mem _) b))
  obtain ⟨K, k1Impl, k2Impl⟩ : ∃ K, C₁ ≤ K ∧ ∀ i ∈ S, C i ≤ K := ⟨C₁ + S.sup C, Nat.le_add_right _ _, fun i m =>
    (Finset.le_sup m).trans (Nat.le_add_left _ _)⟩
  have b := mBound_4 (a (w * (2 * K)) (fun t => d (S.equivFin.symm t) * (2 * K - C (S.equivFin.symm t) + e).choose e) fun t => by
    have := (h _ (S.equivFin.symm t).2).2.2.2 (2 * K - C (S.equivFin.symm t))
    rwa [Nat.sub_add_cancel ((k2Impl _ (Subtype.mem _)).trans (by omega))] at this)
    (sumDistinctLtSuccOfLe (u _) subset_rfl (Set.iUnion_subset fun t => (h _ (Subtype.mem _)).2.1) le_rfl)
  rw [S.equivFin.symm.sum_comp fun i : S => d i * (2 * K - C i + e).choose e,
    Finset.sum_coe_sort S fun i => d i * (2 * K - C i + e).choose e] at b
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos K.succ_pos e)
  calc _ ≤ e.factorial * ∑ i ∈ S, d i * (2 * K - C i + e).choose e := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_le_sum fun i m => ?_
        rw [mul_left_comm, ← Nat.ascFactorial_eq_factorial_mul_choose]
        exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by have := k2Impl i m; omega) _).trans (Nat.pow_succ_le_ascFactorial _ _))
    _ ≤ e.factorial * (δ₀ * ((2 * w + 1) * (K + 1)) ^ e) := Nat.mul_le_mul_left _ (b.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by nlinarith) _)))
    _ = _ := by rw [mul_pow, Nat.succ_eq_add_one]; ring

theorem toRingEquivIdentity (cn : BasisAevalIdentityCondition) (ch : MonodromyFramework.BasisDifferentiableCondition) (elimInProof_5 : CutOutInWeightRowCondition) (ad : SpanBoundMvPolynomialCondition) (dg : BinaryPolynomialIsAlgClosedCondition) (ind : BallAlgebraicIndependentCondition) (boundedDegreePolynomial : SubringBaseCondition) (al : CharZeroFamCondition) (addBound_3 : F.LieSubmoduleCondition)
    (k3 : SiegelModularVarieties.F.subgroupInProof_7) (p2 : SiegelModularVarieties.F.BinaryPolynomialImpl) : MatrixDepGtCondition := by
  refine fun n s => ⟨n * n * s + n + (n.factorial + 2 * n + (1 + n ^ 2 + 3 * n ^ 2)), fun D w r z Δ N M m x δ nn E M0 natDegreeBound h inj => ?_⟩
  classical
  obtain ⟨c, -⟩ := ch D
  have M3Impl := (dvd_mul_right 3 _).trans natDegreeBound
  obtain ⟨-, -, -, finsuppStrictBound, wd⟩ := E.pos
  obtain ⟨_, θ, 𝒯, b⟩ := boundedDegreePolynomial D M M0 M3Impl
  obtain ⟨K, G⟩ := existsSubMembership b
  have I := fun i j => subsemiringDep_7 ((h i).2 j).2.1.2.1.isUnit ((h i).2 j).1.1 ((h i).2 j).1.2
  choose A A' a1 a2 using fun i j => ((h i).2 j).2.1.2.2
  replace a1 : ∀ i j, idealEqTop _ (A i j) = N • δ i j := fun i j => (a1 i j).trans (Nat.cast_smul_eq_nsmul _ _ _)
  replace a2 : ∀ i j, N • (δ i j)⁻¹ ∈ subringInProof_33 D.n := fun i j => ⟨_, (a2 i j).trans (Nat.cast_smul_eq_nsmul _ _ _)⟩
  have l : ∀ i j, ∀ γ ∈ D.subMembership M, ∃ β ∈ D.subMembership 3, δ i j * algebraMapIffMul γ = algebraMapIffMul β * δ i j := fun i j γ g => by
    obtain ⟨S, s1, s2⟩ := valuationIdentity_10 (I i j) ⟨_, a1 i j⟩ (a2 i j) natDegreeBound (zModEqOne g)
    obtain ⟨β, b1Impl, b2Impl⟩ := ratLog (subsemiringDep_2 (subsemiringDep_2 (I i j) (subsemiringDep_4 g)) (subsemiringDep_3 (I i j))) s1 s2
    exact ⟨β, b1Impl, by rw [b2Impl, nonsing_inv_mul_cancel_right _ _ (isUnitDet_4 (I i j))]⟩
  have am := fun i => colIdentitySubmoduleIff (I i) (h i).1 fun j => ((h i).2 j).2.2
  have valuationBound := fun i => maximalGtClosedCondition (I i) (l i) al k3 p2 M0 M3Impl b (h i).1 fun j => ((h i).2 j).2.2
  have zilberPinkConjectureEqToL := fun i => (al D M _ θ 𝒯 M0 M3Impl b _ _ (L.submoduleSpanInduction (am i))).2
  obtain ⟨t1, t2⟩ := al D M _ θ 𝒯 M0 M3Impl b ⊤ D.y₀ ⟨AutomorphicForms.P.mvPolynomialEqSum, fun _ _ _ _ => trivial, fun _ _ => L.yMemSubmodule⟩
  rw [show fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule ⊤ D.y₀) = D.X from Set.Subset.antisymm (by rintro _ ⟨γ, g, y, n, rfl⟩; exact addSubgroupMembership g n.1)
    fun y n => xMembership ⟨n, L.yMemSubmodule⟩] at t1 t2
  have de : D.minpolyIdentity ⊤ D.y₀ = W.existsFderivContDiff D := by rw [Dt.minpolyIdentity, inf_eq_right.2 fun _ _ => L.yMemSubmodule]; rfl
  have cardMemIdeal : ∀ i e, matrixInProof_16 (finiteDimensionalAdjoin D (D.subMembership M)) (⋃₀ {W | SiegelModularVarieties.F.dim D.X (isHomogeneousIdentity θ) W = e ∧ Maximal (fun W => SiegelModularVarieties.F.Subvariety D.X (isHomogeneousIdentity θ) W ∧ W ⊆ ZsImpl (δ i)) W})
      e (Δ * M ^ D.n ^ 2 * ((w + w) * w + 1) ^ D.minpolyIdentity ⊤ D.y₀ ^ 2) := fun i e => by
    obtain ⟨T, u, v⟩ := existsSubMembership_3 (I i) (l i) cn c E M3Impl
    rw [← v, ← t2]
    refine elimInProof_5 _ _ _ θ 𝒯 _ K G _ T _ w _ e t1 (fun k f a => by_contra fun n => ?_) u (by omega) finsuppStrictBound fun y n => ?_
    · refine (E.dim M k _ f M0 a (Fintype.linearIndependent_iff.2 fun t e => congrFun (by_contra fun t0 => n ⟨t, t0, fun y m =>
        (Finset.sum_apply (⟨y, m⟩ : D.X) Finset.univ fun i => t i • fun y : D.X => f i y).symm.trans (congrFun e _)⟩))).not_gt ?_
      rw [t2, de]
      exact Nat.lt_succ_self _
    · obtain ⟨a, a0⟩ := Function.ne_iff.1 fun e : z y = 0 => (E.spanBoundLeK y n).elim fun a h => h.1 (by rw [e, dotProduct_zero])
      exact ⟨_, baseSubMembershipSubset (subMembershipLePow M3Impl) (E.isHomogeneousIdentity a), a0⟩
  choose d C _ d1 d2 _ using fun i => submoduleSubmoduleDistinct dg ind addBound_3 E ⟨M0, M3Impl, le_rfl, subMembershipLePow M3Impl⟩ (L.submoduleSpanInduction (am i)) fun k =>
    sumDistinctLtSuccOfLe (cardMemIdeal i _ k) subset_rfl (fun y n => ⟨_, ⟨zilberPinkConjectureEqToL i, valuationBound i⟩, xMembership n⟩) le_rfl
  refine ⟨d, ?_, fun i => ⟨am i, d1 i⟩⟩
  haveI : NeZero M := ⟨M0.ne'⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Δ + M + 2 := ⟨_, rfl⟩
  have p1 : ∀ t a e e', t ≤ Y ^ a → e ≤ e' → t ^ e ≤ Y ^ (a * e') := fun t a e e' u v =>
    (Nat.pow_le_pow_left u e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ v)))
  have p2 : ∀ t, t < Y ^ t := fun t => Nat.lt_pow_self (by omega)
  have p3Impl : ∀ e e', e ≤ e' → M ^ e ≤ Y ^ e' := fun e e' v => (p1 M 1 e e' (by rw [pow_one]; omega) v).trans_eq (by rw [one_mul])
  rw [← hY, ← Finset.sum_fiberwise Finset.univ fun i => ((fun j a b => (A i j a b : ZMod M), ⟨D.minpolyIdentity (linearMapKer (δ i)) (x i),
    Nat.lt_succ_of_le (minpolyIdentityLeFinrank.trans nn)⟩) : (Fin s → Fin D.n → Fin D.n → ZMod M) × Fin (n + 1)), pow_add]
  refine (Finset.sum_le_card_nsmul _ _ _ fun q _ => ?_).trans (Nat.mul_le_mul_right _ ?_)
  swap
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul, pow_add]
    exact Nat.mul_le_mul (p3Impl _ _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul nn nn))) (p2 n)
  refine (Finset.eq_empty_or_nonempty _).elim (fun e => (congrArg (∑ i ∈ ·, d i) e).trans_le (Nat.zero_le _)) fun ⟨i₀, m₀⟩ => ?_
  obtain rfl := (Finset.mem_filter.1 m₀).2
  have isHomogeneousDvdCastRingHom : ∀ i i', (fun j a b => (A i j a b : ZMod M)) = (fun j a b => (A i' j a b : ZMod M)) → ZsImpl (δ i') ⊆ ZsImpl (δ i) :=
    fun i i' e => idealSpanSubset fun j => by
      obtain ⟨S, s1, s2⟩ := expSymIffSubring.1 (AdelicGaloisAction.expSym_4 natDegreeBound (expSymIffCastRingHom.2 (congrFun e j)))
      have c' : δ i j = δ i' j + (3 * N) • S := xEqY_4 ((h i).2 j).2.1.1 (by
        rw [← a1, s2, a1, smul_add, smul_smul]; congr 2; ring)
      obtain ⟨β, b1Impl, b2Impl⟩ := ratLog (M := 3) (subsemiringDep_2 (I i j) (subsemiringDep_3 (I i' j))) (mul_mem s1 (a2 i' j)) (by
        rw [c', add_mul, mul_nonsing_inv _ (isUnitDet_4 (I i' j)), smul_mul_assoc, mul_smul_comm, smul_smul])
      exact ⟨β, b1Impl, by rw [b2Impl, nonsing_inv_mul_cancel_right _ _ (isUnitDet_4 (I i' j))]⟩
  have k : ∀ i, _ → D.minpolyIdentity (linearMapKer (δ i)) (x i) = D.minpolyIdentity (linearMapKer (δ i₀)) (x i₀) ∧ ZsImpl (δ i) = ZsImpl (δ i₀) := fun i (u : _ = _ ∧ _) =>
    ⟨u.2, (isHomogeneousDvdCastRingHom _ _ u.1.symm).antisymm (isHomogeneousDvdCastRingHom _ _ u.1)⟩
  refine (mulMembership (w := w) (C := C) ad G _ (fun i u => ?_) (cardMemIdeal i₀ (D.minpolyIdentity (linearMapKer (δ i₀)) (x i₀)))
    (W := fun i => fixedFieldMemIcc (D.subMembership M) (D.submoduleSubmodule (linearMapKer (δ i)) (x i)))).trans ?_
  · obtain ⟨e1, e2⟩ := k i ((Prod.ext_iff.1 (Finset.mem_filter.1 u).2).imp_right (congrArg Fin.val))
    refine ⟨(valuationBound i).1.1, Set.subset_sUnion_of_mem ⟨(zilberPinkConjectureEqToL i).trans e1, e2 ▸ valuationBound i⟩, fun j v le => inj (le.antisymm ((valuationBound i).2
      ⟨(valuationBound j).1.1, (valuationBound j).1.2.trans ((k j ((Prod.ext_iff.1 (Finset.mem_filter.1 v).2).imp_right
        (congrArg Fin.val))).2.trans e2.symm).le⟩ le)), fun t => ?_⟩
    rw [← e1]
    exact (d2 i t).imp fun f a => ⟨a.1, fun t b => a.2 t fun y n => b y (xMembership n)⟩
  · have intermediateFieldSubsetAdjoin_3 : w + 2 ≤ Y := by omega
    have q := fun t => Nat.pow_le_pow_left intermediateFieldSubsetAdjoin_3 t
    rw [pow_add, pow_add, pow_add,  pow_add, pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul ((Nat.factorial_le (minpolyIdentityLeFinrank.trans nn)).trans (p2 _).le)
      (p1 _ 2 _ _ (le_trans (by     nlinarith) (q 2)) (minpolyIdentityLeFinrank.trans nn))) (Nat.mul_le_mul (Nat.mul_le_mul (by omega)
        (p3Impl _ _ (Nat.pow_le_pow_left nn 2))) (p1 _ 3 _ _ (le_trans (by nlinarith [Nat.zero_le (w ^ 3)]) (q 3))
          (Nat.pow_le_pow_left      (minpolyIdentityLeFinrank.trans nn) 2)))

end PureShimura.SpecialClosureComplexity.BallDifferentiableOnCondition
