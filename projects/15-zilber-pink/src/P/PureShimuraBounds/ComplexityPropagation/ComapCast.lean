import P.IntegralShimuraModels.MaximalSpecialFiniteness.RootSetMemRootSet
import P.IntegralShimuraModels.MaximalSpecialFiniteness.ValuationLeFinrank

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.Top.TopAdjoinIUnionTheory
open Polynomial Finset IntermediateField Module
theorem eEqAdjoin (s : Finset dualNumber) (n : ℕ) (cm : ∀ E ∈ s, Lie.FiniteDimensionalStarCondition E) {r : ℕ} (mulMemToSubmodule : n * n + n * s.sup (fun E => finrank ℚ E) + 4 ≤ r) (p : r.Prime) :
    ∃ E, E = adjoin ℚ ((matrixInProof_121 (n * n) (r ^ (n * n + 1)) ∪ (X ^ (4 * r) - C 1 : ℚ[X]).rootSet ℂ) ∪ ⋃ E : s, (E.1 : Set ℂ)) ∧ 3 < r ∧ Lie.FiniteDimensionalStarCondition E ∧
      InjInjectivePadicValNatData r n E ∧ ∀ E' ∈ s, E' ≤ E ∧ n * finrank ℚ E' ≤ finrank ℚ E := by
  have zMod_4 : 0 < 4 * r := by omega
  let g : ℚ[X] := X ^ (4 * r) - C 1
  have lamBinEntropy : ∀ z : ℂ, z ∈ g.rootSet ℂ ↔ z ^ (4 * r) = 1 := fun z => by
    rw [mem_rootSet_of_ne (X_pow_sub_C_ne_zero zMod_4 1)]; simp [sub_eq_zero]
  have re : ∀ a ∈ matrixInProof_121 (n * n) (r ^ (n * n + 1)), star a = a := fun a h => starEqX (Set.mem_iUnion.1 h).choose_spec
  let S := (matrixInProof_121 (n * n) (r ^ (n * n + 1)) ∪ g.rootSet ℂ) ∪ ⋃ E : s, (E.1 : Set ℂ)
  have fd : FiniteDimensional ℚ (adjoin ℚ S) := by
    have : Finite ↥(matrixInProof_121 (n * n) (r ^ (n * n + 1)) ∪ g.rootSet ℂ) :=
      (Set.finite_iUnion fun _ => rootSet_finite _ _).union (rootSet_finite _ _)
    have := finiteDimensional_adjoin (K := ℚ) (S := matrixInProof_121 (n * n) (r ^ (n * n + 1)) ∪ g.rootSet ℂ) fun a h =>
      IsAlgebraic.isIntegral (h.elim (fun h => ⟨_, mem_rootSet.1 (Set.mem_iUnion.1 h).choose_spec⟩) fun h => ⟨_, mem_rootSet.1 h⟩)
    have := fun E : s => (cm E.1 E.2).1
    rw [adjoin_union, adjoin_iUnion, iSup_congr fun E : s => adjoin_self ℚ E.1]
    infer_instance
  have u : ∀ z : ℂ, z ^ (4 * r) = 1 → z ∈ adjoin ℚ S := fun z h => subset_adjoin _ _ (.inl (.inr ((lamBinEntropy z).2 h)))
  refine ⟨adjoin ℚ S, rfl, by omega, ⟨fd, ⟨Complex.I, u _ (by rw [pow_mul, Complex.I_pow_four, one_pow]), by simp⟩,
    mvPolynomialInProof_2.countableLeIntermediateField ?_⟩, fun ν sumLeMul h f finsuppAntidiagIffDegree d a ha ε e => ?_, fun E hE => ⟨fun a h => subset_adjoin _ _ (.inr (Set.mem_iUnion.2 ⟨⟨E, hE⟩, h⟩)), ?_⟩⟩
  · rintro σ a ((h | h) | h)
    · have k : σ a ∈ matrixInProof_121 _ _ := Set.mem_iUnion.2 ⟨_, minpolyMembership σ (Set.mem_iUnion.1 h).choose_spec⟩
      exact ⟨.inl (.inl k), by rw [re _ h, re _ k]⟩
    · have k : ∀ z ∈ g.rootSet ℂ, star z = z⁻¹ := fun z h =>
        (Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one ((lamBinEntropy z).1 h) zMod_4.ne')).symm
      exact ⟨.inl (.inr (minpolyMembership σ h)), by rw [k _ h, k _ (minpolyMembership σ h), map_inv₀]⟩
    · obtain ⟨E, h⟩ := Set.mem_iUnion.1 h
      exact ((cm E.1 E.2).2.2 σ a h).imp_left fun k => .inr (Set.mem_iUnion.2 ⟨E, k⟩)
  · obtain ⟨b, hb, l⟩ := aevalStrictBound (m := n * n) sumLeMul p h (by omega) finsuppAntidiagIffDegree (Nat.mul_le_mul d d) ha e
    exact ⟨b, adjoin.mono ℚ _ _ (fun _ k => .inl (.inl k)) hb, isNonarchimedeanIff re b hb, l⟩
  · have z := Complex.isPrimitiveRoot_exp r p.ne_zero
    have l := finrank_le_of_le_right (adjoin_simple_le_iff.2 (u _ (by rw [pow_mul', z.pow_eq_one, one_pow])))
    rw [adjoin.finrank (z.isIntegral p.pos).tower_top, ← cyclotomic_eq_minpoly_rat z p.pos, natDegree_cyclotomic,
      Nat.totient_prime p] at l
    have := Nat.mul_le_mul_left n (le_sup (f := fun E : dualNumber => finrank ℚ E) hE)
    omega
end PureShimura.Top.TopAdjoinIUnionTheory
namespace PureShimura.HeckeFrobenius.MapComapEqMapInjectiveOfInjectiveTheory
open Matrix Module PureShimura.L PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.hMulEqZero_9 PureShimura.Top.MulVecNegTopTheory Submodule
open matrixInProof_3 (ValuationPrimesFinrankCondition ContainsSpecialLinearImpl)
set_option maxSynthPendingDepth 3 in
theorem comapCast (addBound_3 : F.LieSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (sp : AdelicGaloisAction.MvPolynomialSubgroupCondition) {D : Dt} {c 𝔱 U} (b : ContainsSpecialLinearImpl D c 𝔱) (r : ValuationPrimesFinrankCondition c 𝔱 U) {D₁ : Dt} {φ : PrimrecConstCondition D.n D₁.n ℤ}
    (inj : Function.Injective φ.mulVec) (hom : ∀ x, φ * ad D₁.L ℤ x = ad D.L ℤ (φ *ᵥ x) * φ) (la : ∀ x, zeroLocusGt x ∈ U ↔ ∃ x₁, x = φ *ᵥ x₁)
    (z : ad D.L ℝ (c - φ.map Int.cast *ᵥ D₁.y₀) * φ.map (Int.cast : ℤ → ℝ) = 0) :
    IntermediateFieldSubmoduleMatrixData c 𝔱 U D₁ (𝔱.comap (φ.map Int.cast).mulVecLin) φ (c - φ.map Int.cast *ᵥ D₁.y₀) := by
  have t := r.1
  have logDetGt := ((dimInProof_2 D U c).2 t).2.1
  have iq := LinearMap.ker_eq_bot.1 (linearMapEqBot inj)
  have x0 : D₁.y₀ ∈ D₁.X := mem_connectedComponentIn D₁.mem
  have hr := castInProof_8 hom ℝ
  have hq := castInProof_8 hom ℚ
  have toFunFinsupp := uEqSubmodule la
  have ez := matrixEqCast_2 φ
  rw [← ez] at z hr
  suffices k : ∀ α : Matrix _ _ ℚ, α = φ.map Int.cast → IntegralExpansions.One D₁ (𝔱.comap α.mulVecLin) ∧ Top.KInProof D₁ D α (c - matrixInProof_4 α *ᵥ D₁.y₀) ∧
      D.submoduleSubmodule U c = (matrixInProof_4 α *ᵥ · + (c - matrixInProof_4 α *ᵥ D₁.y₀)) '' D₁.X ∧ (𝔱.comap α.mulVecLin).map α.mulVecLin = U ⊓ 𝔱 from
    let ⟨k1Impl, k2Impl, k3, k4⟩ := k _ rfl
    ⟨⟨k1Impl, b, r⟩, ⟨ez ▸ k2Impl, inj, la⟩, ⟨(add_sub_cancel _ _).symm, ez ▸ k3⟩, k4⟩
  intro α eα
  simp only [← eα] at iq hq hr toFunFinsupp z
  clear eα ez la hom inj φ
  have colIdentity : ∀ x x', α *ᵥ ad D₁.L ℚ x *ᵥ x' = ad D.L ℚ (α *ᵥ x) *ᵥ α *ᵥ x' := fun x x' => by rw [mulVec_mulVec, hq, mulVec_mulVec]
  have e : ∀ v, ad D.L ℝ c *ᵥ matrixInProof_4 α *ᵥ v = matrixInProof_4 α *ᵥ ad D₁.L ℝ D₁.y₀ *ᵥ v := fun v => by
    rw [subIdentity, Matrix.sub_mul, sub_eq_zero, ← hr] at z
    rw [mulVec_mulVec, z, mulVec_mulVec]
  have powIdentity_6 : ∀ x, x ∈ submoduleInProof_2 U ↔ ∃ z, matrixInProof_4 α *ᵥ z = x := fun x => by
    rw [toFunFinsupp, submoduleIdentity_3]; exact exists_congr fun z => and_iff_right yMemSubmodule
  have pderivGt : subalgebraInProof_9 D₁ D ⊤ α D₁.y₀ c := by
    refine ⟨⟨submoduleInfEqRight x0, fun V a b => ?_⟩, t.1.1, fun x _ => ⟨fun x' _ => colIdentity x x', by rw [← matrixIdentity_8, e]⟩⟩
    refine (map_injective_of_injective iq ((toFunFinsupp.ge.trans (t.2 _ ?_ fun w c => ?_)).antisymm (map_mono le_top))).le
    · rintro _ ⟨x, c, rfl⟩ _ ⟨x', d, rfl⟩
      exact ⟨_, a x c x' d, colIdentity x x'⟩
    · obtain ⟨v, rfl⟩ := (powIdentity_6 w).1 c.1
      rw [← neg_mem_iff, ← mulVecLinApplyMulVecMulVecEq t.1.1 c.2, e, e, submoduleIdentity_3]
      exact ⟨_, b ⟨yMemSubmodule, _, rfl⟩, rfl⟩
  have addBound_2 : D.cenImpl 𝔱 = 𝔱 := Submodule.ext fun a => cenIff.trans
    ((forall₂_congr fun x _ => by rw [mulVecDotProductEq, neg_eq_zero]).trans (b.2.1 a).symm)
  have nInProof_4 : ∀ y ∈ submoduleInProof_2 𝔱, ∀ a ∈ submoduleInProof_2 U, y - a ∈ submoduleInProof_2 (D.cenImpl U) → a ∈ submoduleInProof_2 𝔱 := fun y p a q o => addBound_2 ▸ submoduleIff_4.2 fun s w => by
    have n := submoduleMembership_3 (L := D.L) (W := submoduleInProof_2 U) (fun x a x' b => submoduleMembership (r.2.1 x a x' b)) s w
    refine xEqZero_13 sp t.1 logDetGt (n a q) (submoduleIff_4.2 fun u m => ?_)
    have := arithmeticEqMvPolynomial (L := D.L) s u (y - a)
    rwa [submoduleIff_4.1 o u m, submoduleIff_4.1 o _ (n u m), mulVec_zero, zero_add, mulVec_sub, submoduleIff_4.1 (addBound_2.symm ▸ p) s w, zero_sub,
      mulVec_neg, zero_eq_neg] at this
  have y1Impl := nInProof_4 c b.1.2.2 _ ((powIdentity_6 _).2 ⟨_, rfl⟩) (submoduleIff_4.2 fun u m => by
    obtain ⟨v, rfl⟩ := (powIdentity_6 u).1 m
    rw [mulVecDotProductEq, mulVec_mulVec, z, zero_mulVec, neg_zero])
  have tor : (𝔱.comap α.mulVecLin).map α.mulVecLin = U ⊓ 𝔱 := by rw [map_comap_eq, toFunFinsupp, Submodule.map_top]
  have fr := fun V : CoeffConstantZeroCondition D₁.n => (equivMapOfInjective _ iq V).finrank_eq
  have r1 : ValuationPrimesFinrankCondition D₁.y₀ (𝔱.comap α.mulVecLin) ⊤ := ⟨pderivGt.1, fun _ _ _ _ => trivial, by rw [top_inf_eq, fr, fr, tor, ← toFunFinsupp, r.2.2.1],
    fun x _ n => (xIdentity_63 D₁ n).elim fun y q => iq ((r.2.2.2 _ (toFunFinsupp.ge ⟨x, trivial, rfl⟩) (aevalEqZero_2 (H := ad D.L ℚ (α *ᵥ y)) (by
      rw [mulVecLin_apply, ← mulIdentity_3, ← colIdentity, q]))).trans (map_zero _).symm)⟩
  have mem : ∀ x ∈ D₁.X, matrixInProof_4 α *ᵥ x + (c - matrixInProof_4 α *ᵥ D₁.y₀) ∈ D.X := fun x p =>
    (congrArg (· ∈ D.X) (by rw [mulVec_sub]; abel)).mp (subringSubtype _ _ _ _ _ _ pderivGt x ⟨p, yMemSubmodule⟩)
  refine ⟨⟨⟨⟨x0, fun x p x' q => show α *ᵥ _ ∈ 𝔱 from colIdentity x x' ▸ b.1.2.1 _ p _ q, submoduleIffMatrix.2 y1Impl⟩, fun a => ⟨fun p x q =>
    iq ((colIdentity a x).trans (((b.2.1 _).1 p _ q).trans (map_zero _).symm)), fun p => (b.2.1 _).2 fun s w => ?_⟩,
      fun w _ => mem_iSup_of_mem ⊤ (mem_iSup_of_mem r1 yMemSubmodule)⟩, r1⟩, ⟨hq, ⟨z, Top.U.subDepIff_2.2 fun φ ψ =>
        have := toRMemSubmodule.1 (sub_mem b.1.2.2 y1Impl); (b.2.1 _).1 (this φ) _ (this ψ)⟩, mem, fun x p y _ => ?_⟩,
    Set.Subset.antisymm (fun x p => ?_) (Set.image_subset_iff.2 fun x p => ⟨mem x p, (powIdentity_6 _).2 ⟨x - D₁.y₀, funext fun i => by
      simp only [mulVec_sub, Pi.sub_apply, Pi.add_apply]; ring⟩⟩), tor⟩
  · obtain ⟨u, u1, primrecGtUnpair⟩ := subEqZero_6 U (fun w => TorCondition.wEqZero t.1) s
    have o : s - u ∈ D.cenImpl U := cenIff.2 fun x m => TorCondition.wEqZero t.1 (by
      rw [mulVec_sub, mulVecDotProductEq]; exact sub_mem (neg_mem (r.2.1 s w x m)) (t.1.2.1 x m u u1)) fun y q => by
        rw [vecMulTransposeDotProductMulVecEq, primrecGtUnpair _ (t.1.2.1 x m y q), neg_zero]
    obtain ⟨v, v1, rfl⟩ := tor.ge ⟨u1, submoduleIff_8.1 (nInProof_4 _ (submoduleMembership w) _ (submoduleMembership u1)
      ((congrArg (· ∈ submoduleInProof_2 (D.cenImpl U)) (funext fun _ => Rat.cast_sub _ _)).mp (submoduleMembership o)))⟩
    have := cenIff.1 o _ (toFunFinsupp.ge ⟨a, trivial, rfl⟩)
    rwa [mulVec_sub, mulVecLin_apply, mulVecLin_apply, ← colIdentity, p v v1, mulVec_zero, sub_zero] at this
  · rw [iq (p.trans (map_zero _).symm), show isAdicCompleteIdeal 0 = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]
  · obtain ⟨Y, a, rfl⟩ := (expIdentityLieSub D U c t.1 x).1 p
    obtain ⟨Y, rfl⟩ := (powIdentity_6 Y).1 a
    refine ⟨_, expMembership Y x0, ?_⟩
    have := expIdentity_6 (V := ⊤) (A := ad D₁.L ℝ Y) (y := D₁.y₀) (α := matrixInProof_4 α) (A' := ad D.L ℝ (matrixInProof_4 α *ᵥ Y)) (y' := c) (fun _ _ => trivial) trivial
      (fun v _ => by rw [mulVec_mulVec, hr, mulVec_mulVec]) (by rw [mulVecDotProductEq, mulVecDotProductEq (matrixInProof_4 α *ᵥ Y), mulVec_neg, e])
    rw [mulVec_sub, eq_sub_iff_add_eq] at this
    exact (funext fun i => by simp only [Pi.sub_apply, Pi.add_apply]; ring).trans this
end PureShimura.HeckeFrobenius.MapComapEqMapInjectiveOfInjectiveTheory
