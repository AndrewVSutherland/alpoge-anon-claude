import P.MixedShimuraVarieties.LieAlgebraLifts.InitForallFinSucc
import P.MixedShimuraVarieties.DatumProducts.MatrixSubmoduleCompletionCondition
import P.MixedShimuraVarieties.LieAlgebraLifts.VecMulVecToR

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.B
open Matrix PureShimura PureShimura.L PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.arithmeticActionSubring MixedShimura MixedShimura.L MixedShimura.SubmoduleFinAttributeCandData
open SiegelModularVarieties (matrixSymplecticGroup Pt)
open OptimalSubvarieties (detEqUniv)
variable {g r j : ℕ} {B : SubmoduleFinAttributeCandData g} {B' : SubmoduleFinAttributeCandData (g * j)} {e : Fin j × Fin B.D.n ≃ Fin B'.D.n}
  {b : Fin B.DsImpl.n → matrixSymplecticGroup g ℤ} {b' : Fin B'.DsImpl.n → matrixSymplecticGroup (g * j) ℤ}

theorem injectiveInProof_264 {R : Type} : Function.Injective (PureShimuraBounds.U.fromBlocksIdentity (R := R) e) := fun x y h => funext fun i => funext fun k => by
  simpa only [PureShimuraBounds.U.fromBlocksIdentity, Equiv.symm_apply_apply] using congrFun h (e (i, k))
theorem zIdentity_103 {R : Type} (z : MatrixMvPolynomialCondition B'.D.n R) : PureShimuraBounds.U.fromBlocksIdentity e (fun i k => z (e (i, k))) = z := funext fun k =>
  congrArg z (e.apply_symm_apply k)
theorem zEqW {R : Type} {n : ℕ} {B : SubmoduleFinAttributeCandData n} {z w : MatrixMvPolynomialCondition B.E.n R} (h : z ∘ (B.e ∘ .inl) = w ∘ (B.e ∘ .inl))
    (h' : z ∘ (B.e ∘ .inr) = w ∘ (B.e ∘ .inr)) : z = w := funext fun i => by
  obtain ⟨i | i, rfl⟩ := B.e.surjective i
  exacts [congrFun h i, congrFun h' i]
section
variable {R S : Type} [Field R] [CharZero R] [Field S] {x x' : Fin j → MatrixMvPolynomialCondition B.E.n R} {z z' : MatrixMvPolynomialCondition B'.E.n R}
variable (e b b') in
def subalgebraInProof_9 {R : Type} [Field R] (x : Fin j → MatrixMvPolynomialCondition B.E.n R) (z : MatrixMvPolynomialCondition B'.E.n R) : Prop :=
  rangeInclusion R b' (z ∘ (B'.e ∘ .inl)) = isPullbackSpec R j (fun i => rangeInclusion R b (x i ∘ (B.e ∘ .inl))) ∧
    z ∘ (B'.e ∘ .inr) = PureShimuraBounds.U.fromBlocksIdentity e fun i => x i ∘ (B.e ∘ .inr)
omit [CharZero R] in
theorem rangeInclusionIdentity_6 {n g : ℕ} (b : Fin n → matrixSymplecticGroup g ℤ) (f : R →+ S) (x : MatrixMvPolynomialCondition n R) : rangeInclusion S b (f ∘ x) = (rangeInclusion R b x).map f := by
  ext p q
  simp only [rangeInclusionCast, Matrix.sum_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_sum, mul_comm _ (Int.cast _),
    ← zsmul_eq_mul, map_zsmul, Function.comp_apply]
omit [CharZero R] in
theorem subalgebraInProof_9.map (h : subalgebraInProof_9 e b b' x z) (f : R →+ S) : subalgebraInProof_9 e b b' (fun i => f ∘ x i) (f ∘ z) :=
  ⟨(rangeInclusionIdentity_6 b' f _).trans ((congrArg (Matrix.map · f) h.1).trans ((initToCGt f.map_zero j _).trans
    (congrArg _ (funext fun _ => (rangeInclusionIdentity_6 b f _).symm)))), congrArg (f ∘ ·) h.2⟩
variable (m : AlgebraicNumbersMatrixIntermediate B.DsImpl b B.π) (m' : AlgebraicNumbersMatrixIntermediate B'.DsImpl b' B'.π)
include m' in
theorem subalgebraInProof_9.submoduleEqM (h : subalgebraInProof_9 e b b' x z) (h' : subalgebraInProof_9 e b b' x z') : z = z' := zEqW (m'.injectiveRangeInclusion (h.1.trans h'.1.symm)) (h.2.trans h'.2.symm)
include m
theorem subalgebraInProof_9.inj (h : subalgebraInProof_9 e b b' x z) (h' : subalgebraInProof_9 e b b' x' z) : x = x' := funext fun i =>
  zEqW (m.injectiveRangeInclusion (congrFun (injectiveInProof_124 j (h.1.symm.trans h'.1)) i)) (congrFun (injectiveInProof_264 (h.2.symm.trans h'.2)) i)
include m'
omit [CharZero R] in
theorem subalgebraInProof_9.colIdentity (p : PureShimuraBounds.U.submoduleInProof_12 e) (h : subalgebraInProof_9 e b b' x z) (h' : subalgebraInProof_9 e b b' x' z') :
    subalgebraInProof_9 e b b' (fun i => ad B.E.L R (x i) *ᵥ x' i) (ad B'.E.L R z *ᵥ z') := ⟨by
  rw [inlInProof_17 B'.prodIdentity_2, m'.colIdentity, h.1, h'.1, ← map_mul, ← map_mul, ← map_sub]
  exact congrArg _ (funext fun i => by rw [inlInProof_17 B.prodIdentity_2, m.colIdentity]; rfl), by
  rw [inrInProof_5 B'.prodIdentity_2, h.2, h'.2, p.1]
  exact congrArg _ (funext fun i => (inrInProof_5 B.prodIdentity_2 _ _ _).symm)⟩
variable (e R) in
theorem existsSubalgebra : ∃ t : (Fin j → MatrixMvPolynomialCondition B.E.n R) →ₗ[R] MatrixMvPolynomialCondition B'.E.n R, ∀ x, subalgebraInProof_9 e b b' x (t x) := by
  choose s hs using fun x : Fin j → MatrixMvPolynomialCondition B.E.n R => m'.rangeInclusionEqA (initLowMap j (fun i => rangeInclusion R b (x i ∘ (B.e ∘ .inl))) fun _ => m.castMatrix _)
  obtain ⟨t, h⟩ : ∃ t : _ → MatrixMvPolynomialCondition B'.E.n R, ∀ x, subalgebraInProof_9 e b b' x (t x) :=
    ⟨fun x => degreeOfEqMinpoly B'.e (s x) _, fun x => ⟨(congrArg _ (inlEqA _ _)).trans (hs x), inrEqB _ _⟩⟩
  refine ⟨⟨⟨t, fun x y => (h _).submoduleEqM m' ⟨?_, congrArg₂ (· + ·) (h x).2 (h y).2⟩⟩, fun c x => (h _).submoduleEqM m' ⟨?_, congrArg (c • ·) (h x).2⟩⟩, h⟩
  · rw [Pi.add_comp, map_add, (h x).1, (h y).1, ← map_add]
    exact congrArg _ (funext fun i => (map_add _ _ _).symm)
  · refine (map_smul _ c (t x ∘ _)).trans ?_
    rw [(h x).1, ← map_smul]
    exact congrArg _ (funext fun i => (map_smul (rangeInclusion R b) c (x i ∘ _)).symm)
end
theorem lamEqS (a : SubmoduleFrameSubalgebraEmbGraphData) (p : PureShimuraBounds.U.submoduleInProof_12 e) : ∃ q t, submoduleRatFunc (E := B.E) (F := B'.E) q t ∧
    ∀ x : Fin j → B.P r, (∀ i, (x i).1 ∈ detEqUniv g r) → B'.filterInProof_4 (MixedShimuraBounds.fromBlocksIdentity e x) = t fun i => B.filterInProof_4 (x i) := by
  obtain ⟨b, -, m⟩ := rangeInclusionIdentity B.singleIdentity_6
  obtain ⟨b', -, m'⟩ := rangeInclusionIdentity B'.singleIdentity_6
  obtain ⟨q, hq⟩ := existsSubalgebra e ℚ m m'
  obtain ⟨t, ht⟩ := existsSubalgebra e ℝ m m'
  refine ⟨q, t, ⟨fun x y h => (ht x).inj m (h ▸ ht y), fun x y => ((hq x).colIdentity m m' p (hq y)).submoduleEqM m' (hq _),
    fun x y => ((ht x).colIdentity m m' p (ht y)).submoduleEqM m' (ht _), fun φ x => ((ht x).map φ.toAddMonoidHom).submoduleEqM m' (hq _),
    fun x => ((hq x).map (Rat.castHom ℝ).toAddMonoidHom).submoduleEqM m' (ht _)⟩, fun x h => subalgebraInProof_9.submoduleEqM m' ⟨?_,
      (inrEqB _ _).trans (congrArg (PureShimuraBounds.U.fromBlocksIdentity e) (funext fun i => (inrEqB (e := B.e) _ (x i).2).symm))⟩ (ht _)⟩
  have c := coeffMembershipOfRealGt a h
  rw [m'.ofRealIdentity (OptimalSubvarieties.rankLeMinpoly _) (OptimalSubvarieties.matrixInProof_45.mulMembership_4 j _ h).2, funext fun i => m.ofRealIdentity (OptimalSubvarieties.rankLeMinpoly _) (h i).2] at c
  simp only [filterIdentity_4, inlEqA]
  exact smul_right_injective _ two_ne_zero (c.trans (map_smul (isPullbackSpec ℝ j) (2 : ℝ) fun i => rangeInclusion ℝ b (B.π (OptimalSubvarieties.rankLeMinpoly (x i).1))))
theorem updateEqSingle_2 {α X : Type} [AddGroup X] (f : α → X) (p : Fin j → α) (i : Fin j) (z : α) :
    ((fun k => f (Function.update p i z k)) - fun k => f (p k)) = Pi.single i (f z - f (p i)) := funext fun k => by
  rcases eq_or_ne k i with rfl | h <;> simp [*]

theorem detEqFromCols (a : SubmoduleFrameSubalgebraEmbGraphData) (y : LieCanonicalHeightsAddBoundGraphData) (d : SubMembershipIsFormCondition) : IdealInjectiveCondition := fun g r j B B' e p => by
  have X : ∀ x : Fin j → B.P r, MixedShimuraBounds.fromBlocksIdentity e x ∈ B'.X (r * j) ↔ ∀ i, x i ∈ B.X r := fun x =>
    ⟨fun h i => ⟨initForallFinSuccMem j _ h.1 i, (p.2.1 fun i => (x i).2).1 h.2 i⟩, fun h => ⟨OptimalSubvarieties.matrixInProof_45.mulMembership_4 j _ fun i => (h i).1, (p.2.1 _).2 fun i => (h i).2⟩⟩
  obtain ⟨q, t, L, f⟩ := lamEqS (r := r) a p
  refine ⟨fun x z h => funext fun i => Prod.ext (congrFun (injectiveInProof_73 j (congrArg Prod.fst h)) i) 
      (congrFun (injectiveInProof_264 (e := e) (a₁ := fun i => (x i).2) (a₂ := fun i => (z i).2) (congrArg Prod.snd h)) i),
    X, ?_, fun l x i o => ?_, fun l x₀ x o w => ?_⟩
  · obtain ⟨𝔨, h⟩ := detLog (g := g) (r := r) (j := j) a
    refine ⟨(𝔨, ⊤), fun z => ⟨fun o => ?_, ?_⟩⟩
    · obtain ⟨m, T, u⟩ := (h _).1 o.1
      exact ⟨xMembership_6 m o.2.1, fun i => (T i, fun k => z.2 (e (i, k))), Prod.ext u (zIdentity_103 _)⟩
    · rintro ⟨m, x, rfl⟩
      exact ⟨(h _).2 ⟨m.1, _, rfl⟩, filterMembership m, fun _ _ _ _ => trivial, yMemSubmodule⟩
  · have m := (X x).1 (xMembership_6 o.1.1 o.2.1)
    obtain ⟨𝔨, n, h⟩ := ringHomBound a o.1 i
    obtain ⟨k, n', h'⟩ := L.ringHomBound (f x (fun i => (m i).1) ▸ o.2) (filterMembership (m i))
    refine ⟨(𝔨, k), ⟨n, n'⟩, Set.ext fun z => ?_⟩
    have c : ∀ u : ∀ k, Function.update x i z k ∈ B.X r, (OptimalSubvarieties.grImpl z.1 - OptimalSubvarieties.grImpl (x i).1 ∈ OptimalSubvarieties.integralBound 𝔨 ↔
        OptimalSubvarieties.grImpl (MixedShimuraBounds.fromBlocksIdentity e (Function.update x i z)).1 - OptimalSubvarieties.grImpl (MixedShimuraBounds.fromBlocksIdentity e x).1 ∈ OptimalSubvarieties.integralBound l.1) ∧ (B.filterInProof_4 z - B.filterInProof_4 (x i) ∈ submoduleInProof_2 k ↔
        B'.filterInProof_4 (MixedShimuraBounds.fromBlocksIdentity e (Function.update x i z)) - B'.filterInProof_4 (MixedShimuraBounds.fromBlocksIdentity e x) ∈ submoduleInProof_2 l.2) := fun u => ⟨by
      rw [h, ← updateEqSingle_2 (fun z : B.P r => OptimalSubvarieties.grImpl z.1), map_sub, ← initMulMembershipMem a j _ fun i => (u i).1, ← initMulMembershipMem a j _ fun i => (m i).1]; rfl, by
      rw [h', ← updateEqSingle_2, map_sub, f _ fun i => (u i).1, f _ fun i => (m i).1]⟩
    refine ⟨fun v => ?_, fun v => ?_⟩
    · have u : ∀ k, Function.update x i z k ∈ B.X r :=
        (Function.forall_update_iff x fun _ z => z ∈ B.X r).2 ⟨xMembership_6 v.1.1 v.2.1, fun k _ => m k⟩
      exact ⟨⟨((X _).2 u).1, (c u).1.1 v.1.2⟩, filterMembership ((X _).2 u), (c u).2.1 v.2.2⟩
    · have u := (X _).1 (xMembership_6 v.1.1 v.2.1)
      have s := ((Function.forall_update_iff x fun _ z => z ∈ B.X r).1 u).1
      exact ⟨⟨s.1, (c u).1.2 v.1.2⟩, filterMembership s, (c u).2.2 v.2.2⟩
  · have s : ∀ r, OptimalSubvarieties.ThetaGaloisOrbits.IsSymmSubCondition (⊥ : OptimalSubvarieties.Sub r) := fun _ S u => (Submodule.mem_bot ℚ).1 u ▸ isSymm_zero
    have n := fun i => ((((andCongrAddMem a y d g r B).2 l x₀).2 o).2.2.1 _ (w i)).1
    have m := fun i => xMembership_6 (n i).1.1 (n i).2.1
    have e1 := up a (T := fun i => (x i).1) (fun i => (n i).1) fun i k => by
      simpa only [sub_sub_sub_cancel_right] using sub_mem (w i).1.2 (w k).1.2
    have v := fun i => ((filterEqY a d o).2.1 _ (w i)).2
    have e2 := L.up (fun i => (filterEqY a d (n i)).1) (fun i k => by
      simpa only [sub_sub_sub_cancel_right] using sub_mem (v i) (v k)) (f x (fun i => (m i).1) ▸ filterMembership ((X x).2 m))
    have e3Impl : ∑ i, OptimalSubvarieties.minpolyIdentity (l.1 ⊓ OptimalSubvarieties.subDep (x i).1 ⊓ nonnegativeInProof g r) (x i).1 + ∑ i, B.E.minpolyIdentity (natDegreeEqQ l ⊓ B.E.subDep (B.filterInProof_4 (x i))) (B.filterInProof_4 (x i)) ≤
        ∑ i, minpolyIdentity (l ⊓ lieInProof_2 ⊥ (x i)) (x i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [minpolyIdentityIdentity a (l := l ⊓ lieInProof_2 ⊥ (x i)) fun A u => o.1.2.1 A u.1, ← lieEqSubDep]
      exact add_le_add le_rfl (minpolyIdentityBound_6 a d y (s r) (n i))
    rw [minpolyIdentityIdentity_9 a d (s _) ((X x).2 m), lieEqSubDep, f x fun i => (m i).1]
    exact (add_le_add e1 e2).trans (by omega)
end MixedShimuraBounds.B
