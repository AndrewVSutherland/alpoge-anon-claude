import P.MixedShimuraVarieties.LieAlgebraLifts.Nonnegative

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.B
open Matrix Module PureShimura PureShimura.L MixedShimura MixedShimura.L
variable {j : ℕ}

section
variable {K X Y V : Type} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] [AddCommGroup V] [Module K V]
def submoduleInProof_36 (N : Fin j → Submodule K V) (U : Submodule K V) : Submodule K (Fin j → V) where
  carrier := {a | ∀ i, a i ∈ N i ∧ ∀ k, a i - a k ∈ U}
  zero_mem' i := ⟨zero_mem _, fun _ => (sub_self (0 : V)).symm ▸ zero_mem _⟩
  add_mem' a b i := ⟨add_mem (a i).1 (b i).1, fun k => by
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]; exact add_mem ((a i).2 k) ((b i).2 k)⟩
  smul_mem' c _ a i := ⟨(N i).smul_mem c (a i).1, fun k => by
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub]; exact U.smul_mem c ((a i).2 k)⟩
variable [FiniteDimensional K X]
theorem finrankIdentity_2 (U : Submodule K X) (f : X →ₗ[K] Y) : finrank K (U.map f) + finrank K ↥(U ⊓ LinearMap.ker f) = finrank K U := by
  rw [← LinearMap.finrank_range_add_finrank_ker (f.domRestrict U), LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq U, Submodule.map_comap_subtype]
theorem finrankBound_79 [FiniteDimensional K V] (S : Submodule K X) (f : X →ₗ[K] Y) (π : Fin j → X →ₗ[K] V) (N : Fin j → Submodule K V)
    (h0 : ∀ a, (∀ i, π i a = 0) → f a = 0) (h : ∀ k, ∀ a ∈ S, π k a = 0 → ∀ i, π i a ∈ N i) :
    finrank K (S.map f) ≤ finrank K V + ∑ i, finrank K (N i) := by
  obtain ⟨p, hp⟩ : ∃ p : X →ₗ[K] V, ∀ a ∈ S, p a = 0 → ∀ i, π i a ∈ N i := by
    cases j
    exacts [⟨0, fun _ _ _ i => i.elim0⟩, ⟨π 0, h 0⟩]
  have e1 := finrankIdentity_2 S f
  have e2 := finrankIdentity_2 S p
  have e3Impl := finrankIdentity_2 (S ⊓ LinearMap.ker p) (LinearMap.pi π)
  have e4 := (S.map p).finrank_le
  have e5 := Submodule.finrank_mono (show S ⊓ LinearMap.ker p ⊓ LinearMap.ker (LinearMap.pi π) ≤ S ⊓ LinearMap.ker f from
    fun a u => ⟨u.1.1, h0 a (congrFun u.2)⟩)
  let ι : (∀ i, N i) →ₗ[K] (Fin j → V) := LinearMap.pi fun i => (N i).subtype ∘ₗ LinearMap.proj i
  have e6 := (Submodule.finrank_mono (show (S ⊓ LinearMap.ker p).map (LinearMap.pi π) ≤ LinearMap.range ι by
    rintro _ ⟨a, u, rfl⟩
    exact ⟨fun i => ⟨_, hp a u.1 u.2 i⟩, rfl⟩)).trans ι.finrank_range_le
  rw [finrank_pi_fintype] at e6
  omega
end

variable {E F : Dt} {q : (Fin j → MatrixMvPolynomialCondition E.n ℚ) →ₗ[ℚ] MatrixMvPolynomialCondition F.n ℚ} {t : (Fin j → MatrixMvPolynomialCondition E.n ℝ) →ₗ[ℝ] MatrixMvPolynomialCondition F.n ℝ} {y : Fin j → MatrixMvPolynomialCondition E.n ℝ}
theorem singleIdentity_64 {R : Type} [CommRing R] (y : Fin j → MatrixMvPolynomialCondition E.n R) (i : Fin j) (b : MatrixMvPolynomialCondition E.n R) :
    (fun k => ad E.L R (y k) *ᵥ (Pi.single i b : Fin j → _) k) = Pi.single i (ad E.L R (y i) *ᵥ b) := funext fun k => by
  rcases eq_or_ne k i with rfl | h
  · rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, mulVec_zero]
theorem subDep_7 {U : CoeffConstantZeroCondition E.n} {y : MatrixMvPolynomialCondition E.n ℝ} (h : E.SubSubmoduleCondition U y) : ∀ a ∈ E.subDep y, ∀ u ∈ U, ad E.L ℚ a *ᵥ u ∈ U := by
  let N : CoeffConstantZeroCondition E.n :=
    { carrier := {x | ∀ u ∈ U, ad E.L ℚ x *ᵥ u ∈ U}
      add_mem' := fun a b u v => by rw [addIdentity_2, add_mulVec]; exact add_mem (a u v) (b u v)
      zero_mem' := fun u _ => by rw [valueEqZero, zero_mulVec]; exact zero_mem _
      smul_mem' := fun c _ a u v => by rw [matrixMapSmulEq, smul_mulVec]; exact U.smul_mem c (a u v) }
  refine show E.subDep y ≤ N from sInf_le ⟨fun x a x' b u v => ?_, toRMemSubmodule.2 fun φ u v => matrixIdentityMapNegEq φ y u ▸ toRMemSubmodule.1 (h.2.2 u v) φ⟩
  rw [eq_sub_of_add_eq (arithmeticEqMvPolynomial x x' u).symm]
  exact sub_mem (a _ (b u v)) (b _ (a u v))
variable (q t) in
structure submoduleRatFunc : Prop where
  inj : Function.Injective t
  mulSumProdUnivTwo : ∀ a b, ad F.L ℚ (q a) *ᵥ q b = q fun i => ad E.L ℚ (a i) *ᵥ b i
  colIdentity : ∀ a b, ad F.L ℝ (t a) *ᵥ t b = t fun i => ad E.L ℝ (a i) *ᵥ b i
  phi : ∀ (φ : ℝ →ₗ[ℚ] ℚ) a, φ ∘ t a = q fun i => φ ∘ a i
  isAdicCompleteIdeal : ∀ a, isAdicCompleteIdeal (q a) = t fun i => isAdicCompleteIdeal (a i)
variable (h : submoduleRatFunc q t)
include h
theorem submoduleRatFunc.ringHomBound {U : CoeffConstantZeroCondition F.n} (o : F.SubSubmoduleCondition U (t y)) {i} (m : y i ∈ E.X) :
    ∃ k, E.SubSubmoduleCondition k (y i) ∧ ∀ w, w ∈ submoduleInProof_2 k ↔ t (Pi.single i w) ∈ submoduleInProof_2 U := by
  have e : ∀ w, w ∈ submoduleInProof_2 (U.comap (q ∘ₗ LinearMap.single ℚ (fun _ => MatrixMvPolynomialCondition E.n ℚ) i)) ↔ t (Pi.single i w) ∈ submoduleInProof_2 U := fun w => by
    rw [toRMemSubmodule, toRMemSubmodule]
    refine forall_congr' fun φ => ?_
    rw [h.phi, show (fun k => φ ∘ (Pi.single i w : Fin j → _) k) = Pi.single i (φ ∘ w) from
      funext (Pi.apply_single (fun _ (v : MatrixMvPolynomialCondition E.n ℝ) => φ ∘ v) (fun _ => funext fun _ => φ.map_zero) i w)]
    rfl
  refine ⟨_, ⟨m, fun a u b v => ?_, fun a u => (e _).2 ?_⟩, e⟩
  · have := o.2.1 (q (Pi.single i a)) u (q (Pi.single i b)) v
    rwa [h.mulSumProdUnivTwo, singleIdentity_64, Pi.single_eq_same] at this
  · rw [← singleIdentity_64, ← h.colIdentity]
    exact wMembership o.2.2 _ ((e _).1 (submoduleMembership u))
theorem submoduleRatFunc.up {U : CoeffConstantZeroCondition E.n} (o : ∀ i, E.SubSubmoduleCondition U (y i)) (d : ∀ i k, y i - y k ∈ submoduleInProof_2 U) (m : t y ∈ F.X) :
    F.sd (t y) ≤ E.n + ∑ i, E.minpolyIdentity (U ⊓ E.subDep (y i)) (y i) := by
  have a := fun i => subDep_2 (o i).1
  have k1Impl : F.subDep (t y) ≤ (submoduleInProof_36 (fun i => E.subDep (y i)) U).map q := sInf_le ⟨by
    rintro _ ⟨b, u, rfl⟩ _ ⟨c, v, rfl⟩
    refine ⟨_, fun i => ⟨(a i).2.1 _ (u i).1 _ (v i).1, fun k => ?_⟩, (h.mulSumProdUnivTwo b c).symm⟩
    have := sub_mem (subDep_7 (o k) _ (u k).1 _ ((v i).2 k)) (subDep_7 (o i) _ (v i).1 _ ((u i).2 k))
    rwa [mulVecDotProductEq (c i), subIdentity, sub_mulVec, mulVec_sub, sub_neg_eq_add, add_comm, sub_add_sub_cancel] at this,
    toRMemSubmodule.2 fun φ => ⟨_, fun i => ⟨toRMemSubmodule.1 (a i).2.2 φ, fun k => by
      convert toRMemSubmodule.1 (d i k) φ using 1
      exact funext fun _ => (φ.map_sub _ _).symm⟩, (h.phi φ y).symm⟩⟩
  have k2Impl : submoduleInProof_2 (F.subDep (t y)) ≤ (submoduleInProof_36 (fun i => submoduleInProof_2 (E.subDep (y i))) (submoduleInProof_2 U)).map t := submoduleIff.2 fun z u => by
    obtain ⟨b, v, rfl⟩ := k1Impl u
    refine ⟨_, fun i => ⟨submoduleMembership (v i).1, fun k => ?_⟩, (h.isAdicCompleteIdeal b).symm⟩
    convert submoduleMembership ((v i).2 k) using 1
    exact funext fun _ => (Rat.cast_sub _ _).symm
  have := finrankBound_79 ((submoduleInProof_2 (F.subDep (t y)) ⊓ F.pp (t y)).comap t) t (fun i => LinearMap.proj i)
    (fun i => submoduleInProof_2 (U ⊓ E.subDep (y i)) ⊓ E.pp (y i)) (fun b u => (congrArg t (funext u)).trans t.map_zero) fun k b u z i => by
      obtain ⟨c, v, e⟩ := k2Impl u.1
      obtain rfl := h.inj e
      have s := mulVecLinApplyMulVecMulVecEq m u.2
      rw [h.colIdentity, h.colIdentity, ← map_neg] at s
      refine ⟨submoduleIdentity_4.ge ⟨?_, (v i).1⟩, -(ad E.L ℝ (y i) *ᵥ c i), ?_⟩
      · have w := (v i).2 k
        rwa [show c k = 0 from z, sub_zero] at w
      · rw [mulVecLin_apply, mulVec_neg]
        exact neg_eq_iff_eq_neg.2 (congrFun (h.inj s) i)
  rw [Submodule.map_comap_eq_of_le (inf_le_left.trans (k2Impl.trans (LinearMap.map_le_range))), finrank_fin_fun,
    finrankEqMinpolyIdentity (submoduleSpanInduction (subDep_2 m)), Finset.sum_congr rfl fun i _ => finrankEqMinpolyIdentity (submoduleIdentityMulVecLinApply (o i) (submoduleSpanInduction (a i))), ← Finset.mul_sum] at this
  rw [Dt.sd]
  omega
omit h
open SubmoduleFinAttributeCandData in
theorem minpolyIdentityBound_6 {g r : ℕ} {B : SubmoduleFinAttributeCandData g} (a : SubmoduleFrameSubalgebraEmbGraphData) (d : SubMembershipIsFormCondition) (y : LieCanonicalHeightsAddBoundGraphData) {l : B.L r} {x : B.P r} {𝔲} (s : OptimalSubvarieties.ThetaGaloisOrbits.IsSymmSubCondition 𝔲) (h : SubSubmoduleCondition l x) :
    B.E.minpolyIdentity (natDegreeEqQ l ⊓ B.E.subDep (B.filterInProof_4 x)) (B.filterInProof_4 x) ≤ B.E.minpolyIdentity (natDegreeEqQ (l ⊓ lieInProof_2 𝔲 x)) (B.filterInProof_4 x) := by
  have m : SubSubmoduleCondition (lieInProof_2 𝔲 x) x := ⟨(lieInProof_15 a s h.1.1).inlEqMvPolynomial a.l, submoduleSpanInduction (subDep_2 h.2.1)⟩
  obtain ⟨n, e⟩ := submoduleSubmoduleIdentity_4 a h m
  obtain ⟨g1, g2, -⟩ := filterEqY a d n
  refine ((y.dimInProof_3 _ _ _ (submoduleIdentityMulVecLinApply (filterEqY a d h).1 m.2)).2.1 _ g1 fun v u => ?_).1
  obtain ⟨v, v', rfl⟩ := uIdentity_2 B.e v
  have w := ((B.prodIdentity_2.2.1 _ _).1 u.1).1
  obtain ⟨T, rfl, k⟩ := submoduleSubmoduleMembership_3 a d h.1.1 w
  have c := (inlInProof_17 B.prodIdentity_2).subDep (y := B.filterInProof_4 x) (filterIdentity_4 (x := x) ▸ comapMembership h.1.1)
  rw [filterIdentity_4, ← lieEqSubDep_2 a d s h.1.1] at c
  obtain ⟨u1, primrecGtUnpair⟩ := submoduleIdentity_4.le u.2
  have w1Impl := submoduleIff_17.1 (submoduleIdentity_4.le u1).2
  have w2Impl := submoduleIff_17.1 (submoduleIff_2.2 c primrecGtUnpair)
  rw [Pi.sub_comp, filterIdentity_4, inlEqA] at w1Impl w2Impl
  exact g2 (T, v') (e.ge ⟨⟨k _ h.1 ⟨w, w1Impl⟩, u.1, (submoduleIdentity_4.le u1).1⟩, k _ m.1 ⟨w, w2Impl⟩, u.1, primrecGtUnpair⟩)
end MixedShimuraBounds.B
