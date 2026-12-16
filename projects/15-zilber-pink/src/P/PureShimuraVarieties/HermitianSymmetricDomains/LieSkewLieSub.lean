import P.PureShimuraVarieties.HermitianSymmetricDomains.SmulLieLieSkew

set_option autoImplicit false

noncomputable section
namespace PureShimura.N.A
open Module Submodule
variable {G : Type} [LieRing G] [LieAlgebra ℝ G]

theorem linearIndependentIdentity {κ : Type} {g : κ → Submodule ℝ G} (i : iSupIndep g) (t : ⨆ c, g c = ⊤) (φ : κ → G →ₗ[ℝ] G) :
    ∃ Φ : G →ₗ[ℝ] G, ∀ c, ∀ x ∈ g c, Φ x = φ c x := by
  classical
  have h := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top i t
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap g) h
  refine ⟨DirectSum.toModule ℝ κ G (fun c => φ c ∘ₗ (g c).subtype) ∘ₗ e.symm.toLinearMap, fun c x hx => ?_⟩
  have : e.symm x = DirectSum.lof ℝ κ (fun c => g c) c ⟨x, hx⟩ := e.symm_apply_eq.2
    (DirectSum.coeLinearMap_of g c ⟨x, hx⟩).symm
  simp [this]

theorem iSupLeLinearMapEq {κ M : Type} [AddCommGroup M] [Module ℝ M] {g : κ → Submodule ℝ G} (t : ⨆ c, g c = ⊤) {A B : G →ₗ[ℝ] M}
    (h : ∀ c, ∀ x ∈ g c, A x = B x) (x : G) : A x = B x :=
  (t.ge.trans (iSup_le h : _ ≤ LinearMap.eqLocus A B)) mem_top

structure dualNumber (W : ℤ → Submodule ℝ G) : Prop where
  anti : Antitone W
  topIdentity : ∃ B, W B = ⊥ ∧ W (-B) = ⊤
  colIdentity : ∀ b c, ∀ x ∈ W b, ∀ y ∈ W c, ⁅x, y⁆ ∈ W (b + c)
def InjInjectivePadicValNatData (W : ℤ → Submodule ℝ G) (H : G) : Prop := ∀ b : ℤ, ∀ x ∈ W b, ⁅H, x⁆ - (b : ℝ) • x ∈ W (b + 1)

namespace dualNumber
variable {W : ℤ → Submodule ℝ G} (F : dualNumber W) {H X x : G}
include F
theorem transitionMapImpl {P : Submodule ℝ G} (h : ∀ b, ∀ x ∈ W b, ∃ v ∈ P, x - v ∈ W (b + 1)) : P = ⊤ := by
  obtain ⟨B, h1, h2⟩ := F.topIdentity
  have : ∀ k : ℕ, W (B - k) ≤ P := fun k => by
    induction k with
    | zero => simp [h1]
    | succ k ih =>
      intro x hx
      obtain ⟨v, a, b⟩ := h _ x hx
      simpa using add_mem (ih (F.anti (by push_cast; omega) b)) a
  exact top_le_iff.1 (h2.ge.trans ((F.anti (by omega)).trans (this (2 * B).toNat)))

theorem asIdealEqP (s : InjInjectivePadicValNatData W H) (x0 : x ≠ 0) {c : ℝ} (h : ⁅H, x⁆ = c • x) : ∃ b : ℤ, c = b ∧ ∀ b', x ∈ W b' ↔ b' ≤ b := by
  obtain ⟨B, h1, h2⟩ := F.topIdentity
  obtain ⟨b, a1, a2⟩ := Int.exists_greatest_of_bdd (P := fun b => x ∈ W b)
    ⟨B, fun b hb => le_of_not_ge fun k => x0 (h1.le (F.anti k hb))⟩ ⟨-B, h2.ge trivial⟩
  refine ⟨b, by_contra fun n => ?_, fun b' => ⟨a2 b', fun k => F.anti k a1⟩⟩
  have := s b x a1
  rw [h, ← sub_smul, smul_mem_iff _ (sub_ne_zero.2 n)] at this
  have := a2 _ this
  omega

theorem evalLeUniv_2 (s : InjInjectivePadicValNatData W H) {b : ℤ} (h : ⁅H, x⁆ = (b : ℝ) • x) : x ∈ W b ∧ (x ∈ W (b + 1) → x = 0) := by
  by_cases x0 : x = 0
  · exact ⟨x0 ▸ zero_mem _, fun _ => x0⟩
  obtain ⟨b', e, k⟩ := F.asIdealEqP s x0 h
  obtain rfl := Int.cast_injective e
  exact ⟨(k b).2 le_rfl, fun m => absurd ((k _).1 m) (by omega)⟩

theorem subgroupInProof_5 {z : G} (h : z ∈ W 0) (b : ℤ) : SubalgebraInsertCondition z (W b) := fun x hx => by simpa using F.colIdentity 0 b z h x hx
theorem finsuppStrictBound (s : InjInjectivePadicValNatData W H) (h : ⁅H, x⁆ = 0) : x ∈ W 0 := (F.evalLeUniv_2 s (by simpa using h)).1

variable [FiniteDimensional ℝ G]
theorem singleEqDiagonal (s : InjInjectivePadicValNatData W H) : SubmoduleCenCondition H := F.transitionMapImpl fun b x hx => by
  have st : ∀ v ∈ W (b + 1), (ad H - (b : ℝ) • 1) v ∈ W (b + 1) := fun v hvImpl => s b v (F.anti (by omega) hvImpl)
  obtain ⟨v, hvImpl⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero ((ad H - (b : ℝ) • 1).restrict st)).2
    fun v hvImpl => Subtype.ext ((F.evalLeUniv_2 s (sub_eq_zero.1 (congrArg Subtype.val hvImpl))).2 v.2)) ⟨_, s b x hx⟩
  have e : ⁅H, v.1⁆ - (b : ℝ) • v.1 = ⁅H, x⁆ - (b : ℝ) • x := congrArg Subtype.val hvImpl
  refine ⟨x - v, mem_iSup_of_mem (b : ℝ) (jMemSubmoduleMatrix.2 ?_), by simp⟩
  rw [lie_sub]
  linear_combination (norm := module) -e

theorem conj (s : InjInjectivePadicValNatData W H) (s' : InjInjectivePadicValNatData W X) : ∃ u : G ≃ₗ[ℝ] G, (∀ x y, u ⁅x, y⁆ = ⁅u x, u y⁆) ∧
    (∀ x, u ⁅H, x⁆ = ⁅X, u x⁆) ∧ ∀ S, SubalgebraInsertCondition H S → SubalgebraInsertCondition X S → S.map u.toLinearMap = S := by
  classical
  choose π hπ using fun c : ℝ => linearIndependentIdentity (g := ev X) (ad X).eigenspaces_iSupIndep (F.singleEqDiagonal s') fun c' => if c' = c then 1 else 0
  obtain ⟨u, hu⟩ := linearIndependentIdentity (g := ev H) (ad H).eigenspaces_iSupIndep (F.singleEqDiagonal s) π
  have p1 : ∀ c S, SubalgebraInsertCondition X S → S ≤ (S ⊓ ev X c).comap (π c) := fun c S st => valuationLtOne_2 (F.singleEqDiagonal s') st fun c' x a b => by
    rw [mem_comap, hπ c c' x (jMemSubmoduleMatrix.2 b)]
    split_ifs with k
    exacts [⟨a, jMemSubmoduleMatrix.2 (k ▸ b)⟩, zero_mem _]
  have u1 : ∀ c, ∀ x ∈ ev H c, ⁅X, u x⁆ = c • u x := fun c x h =>
    hu c x h ▸ jMemSubmoduleMatrix.1 (p1 c ⊤ (fun _ _ => trivial) mem_top).2
  have primrecGtUnpair : ∀ b : ℤ, ∀ x ∈ ev H b, x - u x ∈ W (b + 1) := fun b x h => by
    rw [hu _ x h]
    refine valuationLtOne_2 (P := (W (b + 1)).comap (1 - π b)) (F.singleEqDiagonal s') (F.subgroupInProof_5 (F.finsuppStrictBound s' (lie_self X)) b) (fun c x a e => ?_)
      (F.evalLeUniv_2 s (jMemSubmoduleMatrix.1 h)).1
    rw [mem_comap, LinearMap.sub_apply, hπ _ c x (jMemSubmoduleMatrix.2 e)]
    split_ifs with k
    · simp
    · have := s' b x a
      rw [e, ← sub_smul, smul_mem_iff _ (sub_ne_zero.2 k)] at this
      simpa using this
  have tendstoGtAtTop_2 : ⨆ b : ℤ, ev H b = ⊤ := top_le_iff.1 (evalNeZero_8 (F.singleEqDiagonal s) (fun _ _ => trivial) fun c x _ n e =>
    let ⟨b, k, _⟩ := F.asIdealEqP s n e; mem_iSup_of_mem b (jMemSubmoduleMatrix.2 (k ▸ e)))
  have wittVector : ∀ x, u ⁅H, x⁆ = ⁅X, u x⁆ := iSupLeLinearMapEq (F.singleEqDiagonal s) (A := u ∘ₗ ad H) (B := ad X ∘ₗ u) fun c x h => by
    simp [jMemSubmoduleMatrix.1 h, u1 c x h]
  have inj : Function.Injective u := LinearMap.ker_eq_bot.1 (le_bot_iff.1 (valuationLtOne_2 (F.singleEqDiagonal s)
    (fun x h => by simp [wittVector, LinearMap.mem_ker.1 h]) fun c x a e => by_contra fun n => by
      obtain ⟨b, rfl, -⟩ := F.asIdealEqP s n e
      exact n ((F.evalLeUniv_2 s e).2 (by simpa [LinearMap.mem_ker.1 a] using primrecGtUnpair b x (jMemSubmoduleMatrix.2 e)))))
  refine ⟨LinearEquiv.ofInjectiveEndo u inj, fun x y => ?_, wittVector, fun S a b => eq_of_le_of_finrank_eq
    (map_le_iff_le_comap.2 (valuationLtOne_2 (F.singleEqDiagonal s) a fun c x m e => ?_)) (LinearEquiv.finrank_map_eq _ _)⟩
  · show u ⁅x, y⁆ = ⁅u x, u y⁆
    refine iSupLeLinearMapEq tendstoGtAtTop_2 (A := u ∘ₗ ad x) (B := ad (u x) ∘ₗ u) (fun c y hy => ?_) y
    show u ⁅x, y⁆ = ⁅u x, u y⁆
    rw [← lie_skew, ← lie_skew (u x), map_neg, neg_inj]
    refine iSupLeLinearMapEq tendstoGtAtTop_2 (A := u ∘ₗ ad y) (B := ad (u y) ∘ₗ u) (fun b x hx => ?_) x
    have k := addIdentity_108 (jMemSubmoduleMatrix.1 hy) (jMemSubmoduleMatrix.1 hx)
    have k' := addIdentity_108 (u1 _ y hy) (u1 _ x hx)
    rw [← Int.cast_add] at k k'
    refine (sub_eq_zero.1 ((F.evalLeUniv_2 s' (b := c + b) (x := ⁅u y, u x⁆ - u ⁅y, x⁆)
      (by rw [lie_sub, k', u1 _ _ (jMemSubmoduleMatrix.2 k), smul_sub])).2 ?_)).symm
    have m1 := F.colIdentity _ _ _ (primrecGtUnpair c y hy) _ (F.evalLeUniv_2 s (jMemSubmoduleMatrix.1 hx)).1
    have prodEqMul := F.colIdentity _ _ _ (F.evalLeUniv_2 s' (u1 _ y hy)).1 _ (primrecGtUnpair b x hx)
    rw [add_right_comm] at m1
    rw [← add_assoc] at prodEqMul
    convert sub_mem (sub_mem (primrecGtUnpair _ _ (jMemSubmoduleMatrix.2 k)) m1) prodEqMul using 1
    rw [sub_lie, lie_sub]
    abel
  · show u x ∈ S
    rw [hu c x (jMemSubmoduleMatrix.2 e)]
    exact (p1 c S b m).1
end dualNumber

theorem MvPolynomialSubringCondition.map {𝓡 : Submodule ℝ G → Prop} (C : MvPolynomialSubringCondition 𝓡) (u : G ≃ₗ[ℝ] G) (h : ∀ x y, u ⁅x, y⁆ = ⁅u x, u y⁆) :
    MvPolynomialSubringCondition fun S => 𝓡 (S.map u.toLinearMap) := by
  refine ⟨fun S a => ?_, fun S a => ?_, fun S a => ?_, fun S a => ?_⟩
  · simpa only [map_equiv_eq_comap_symm, comap_iInf] using C.inf _ a
  · simpa only [Submodule.map_iSup] using C.sup _ a
  · convert C.cenImpl _ a using 1
    ext x
    obtain ⟨x, rfl⟩ := u.surjective x
    rw [cenIff, u.surjective.forall]
    simp [cenIff, ← h]
  · convert C.submoduleInProof_324 _ a using 1
    simp only [A.submoduleInProof_324, Submodule.map_iSup]
    refine le_antisymm (iSup₂_le fun s m => le_iSup₂_of_le (u s) ⟨s, m, rfl⟩ ?_) (iSup₂_le ?_)
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨u x, (h s x).symm⟩
    · rintro _ ⟨s, m, rfl⟩
      refine le_iSup₂_of_le s m ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨_, ⟨u.symm x, rfl⟩, by simp [h]⟩

def Dual (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (W : ℤ → Submodule ℝ G) : Prop := ∀ b x, x ∈ W (-b) ↔ ∀ u ∈ W (b + 1), κ u x = 0
def grImpl (W : ℤ → Submodule ℝ G) (θ : G →ₗ[ℝ] G) (b : ℤ) : Submodule ℝ G := W b ⊓ (W (-b)).comap θ

section
variable {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {θ : G →ₗ[ℝ] G} {W : ℤ → Submodule ℝ G} (C : AddSubgroupIsOpenDifferentiableOn κ θ) (F : dualNumber W) (D : Dual κ W)
include C in
theorem matrixNegEqZeroMem {b : ℤ} {x : G} (h : x ∈ grImpl W θ b) : θ x ∈ grImpl W θ (-b) := ⟨h.2, by simpa [C.sq] using h.1⟩
include F D in
theorem matrixEqZero_47 {b c : ℤ} {x u : G} (h : x ∈ grImpl W θ b) (l : b < c) (hu : u ∈ W c) : matrixInProof_56 κ θ u x = 0 :=
  neg_eq_zero.2 ((D b _).1 h.2 u (F.anti l hu))
include C F in
theorem mulIdentity_219 {H x : G} (s : InjInjectivePadicValNatData W H) (p : θ H = -H) {b : ℤ} (h : ⁅H, x⁆ = (b : ℝ) • x) : x ∈ grImpl W θ b :=
  ⟨(F.evalLeUniv_2 s h).1, (F.evalLeUniv_2 s (by simpa using C.lieNegLieEq p h)).1⟩
include C F D
theorem matrixEqZero_64 {b c : ℤ} {x u : G} (h : x ∈ grImpl W θ b) (hu : u ∈ grImpl W θ c) (n : c ≠ b) : matrixInProof_56 κ θ x u = 0 :=
  n.lt_or_gt.elim (fun l => matrixEqZero_47 F D hu l h.1) fun l => (C.matrixIdentity_134 _ _).trans (matrixEqZero_47 F D h l hu.1)
theorem iSupIndepInProof_3 : iSupIndep (grImpl W θ) := fun b => disjoint_def.2 fun x a m => by
  have : ⨆ c, ⨆ _ : c ≠ b, grImpl W θ c ≤ LinearMap.ker (matrixInProof_56 κ θ x) :=
    iSup₂_le fun c n u h => LinearMap.mem_ker.2 (matrixEqZero_64 C F D a h n)
  exact C.valueEqZero_59 (LinearMap.mem_ker.1 (this m))
variable [FiniteDimensional ℝ G]
theorem addMembership_10 (b : ℤ) : ∀ x ∈ W b, ∃ v ∈ grImpl W θ b, x - v ∈ W (b + 1) := fun x hx =>
  let ⟨r, a, h⟩ := C.proj (W (b + 1)) x
  ⟨x - r, ⟨sub_mem hx (F.anti (by omega) a), (D b _).2 fun u m => neg_eq_zero.1 (h u m)⟩, by simpa using a⟩
theorem topEqFinrankIdentity : ⨆ b, grImpl W θ b = ⊤ := F.transitionMapImpl fun b x hx =>
  (addMembership_10 C F D b x hx).imp fun _ h => ⟨mem_iSup_of_mem b h.1, h.2⟩

theorem aevalEqPolynomial {R : Set ℤ} (hR : ∀ b, ∀ x ∈ grImpl W θ b, x ≠ 0 → b ∈ R) (ψ : ℤ → ℝ)
    (add : ∀ b ∈ R, ∀ c ∈ R, b + c ∈ R → ψ (b + c) = ψ b + ψ c) (odd : ∀ b ∈ R, -b ∈ R → ψ (-b) = -ψ b) :
    ∃ H, θ H = -H ∧ ∀ b, ∀ x ∈ grImpl W θ b, ⁅H, x⁆ = ψ b • x := by
  have t := topEqFinrankIdentity C F D
  obtain ⟨δ, hδ⟩ := linearIndependentIdentity (iSupIndepInProof_3 C F D) t fun b => ψ b • 1
  simp only [LinearMap.smul_apply, End.one_apply] at hδ
  haveI : LieAlgebra.IsKilling ℝ G := ⟨eq_bot_iff.2 fun x hx => C.valueEqZero_59 (neg_eq_zero.2 ((C.symm _ _).trans
    ((C.tr _ _).trans ((LieIdeal.mem_killingCompl _ _ _).1 hx (θ x) trivial))))⟩
  obtain ⟨H, hH⟩ := LieDerivation.IsKilling.exists_eq_ad (R := ℝ) ⟨δ, fun x y => by
    rw [← lie_skew y, sub_neg_eq_add]
    refine iSupLeLinearMapEq t (A := δ ∘ₗ ad x) (B := ad x ∘ₗ δ + ad (δ x)) (fun c y hy => ?_) y
    show δ ⁅x, y⁆ = ⁅x, δ y⁆ + ⁅δ x, y⁆
    rw [← lie_skew, ← lie_skew x, ← lie_skew (δ x), map_neg, ← neg_add, neg_inj]
    refine iSupLeLinearMapEq t (A := δ ∘ₗ ad y) (B := ad (δ y) + ad y ∘ₗ δ) (fun b x hx => ?_) x
    show δ ⁅y, x⁆ = ⁅δ y, x⁆ + ⁅y, δ x⁆
    have m : ⁅y, x⁆ ∈ grImpl W θ (c + b) := ⟨F.colIdentity _ _ _ hy.1 _ hx.1, by
      simpa only [SetLike.mem_coe, mem_comap, C.lie, neg_add] using F.colIdentity _ _ _ hy.2 _ hx.2⟩
    rw [hδ _ _ m, hδ _ _ hy, hδ _ _ hx, smul_lie, lie_smul, ← add_smul]
    by_cases n : ⁅y, x⁆ = 0
    · simp [n]
    · rw [add c (hR c y hy fun z => n (by simp [z])) b (hR b x hx fun z => n (by simp [z])) (hR _ _ m n)]⟩
  have e : ∀ b, ∀ x ∈ grImpl W θ b, ⁅H, x⁆ = ψ b • x := fun b x h => by
    simpa using (congrArg (fun D => D x) hH).trans (hδ b x h)
  refine ⟨H, eq_neg_of_add_eq_zero_left (C.valueEqZero_59 ?_), e⟩
  have : ad (θ H + H) = 0 := LinearMap.ext (iSupLeLinearMapEq t fun b x h => by
    by_cases n : x = 0
    · simp [n]
    have k := congrArg θ (e _ _ (matrixNegEqZeroMem C h))
    rw [C.lie, map_smul, C.sq, odd b (hR b x h n) (hR _ _ (matrixNegEqZeroMem C h) fun z => n (by rw [← C.sq x, z, map_zero]))] at k
    simp [k, e b x h])
  rw [AddSubgroupIsOpenDifferentiableOn.idealIdentity_4, C.tr, this, zero_mul, map_zero, neg_zero]

theorem existsLieRingLieAlgebra : ∃ H, θ H = -H ∧ InjInjectivePadicValNatData W H ∧ ∀ b, ∀ x ∈ grImpl W θ b, ⁅H, x⁆ = (b : ℝ) • x := by
  obtain ⟨H, a, h⟩ := aevalEqPolynomial C F D (R := Set.univ) (fun _ _ _ _ => trivial) Int.cast (by simp) (by simp)
  have h0 : H ∈ W 0 := by
    obtain ⟨π, p1⟩ := linearIndependentIdentity (iSupIndepInProof_3 C F D) (topEqFinrankIdentity C F D) fun b => if b = 0 then 1 else 0
    have m : ⊤ ≤ (grImpl W θ 0).comap π ⊓ (LinearMap.range (ad H)).comap (1 - π) := (topEqFinrankIdentity C F D).ge.trans
      (iSup_le fun b x hx => by
        by_cases z : b = 0
        · exact ⟨by simpa [p1 b x hx, z] using hx, 0, by simp [p1 b x hx, z]⟩
        · exact ⟨by simp [p1 b x hx, z], (b : ℝ)⁻¹ • x, by simp [p1 b x hx, z, h b x hx]⟩)
    obtain ⟨m1, v, hvImpl⟩ := m (mem_top (x := H))
    have k : ⁅H, ⁅H, v⁆⁆ = 0 := by simp [show ⁅H, v⁆ = H - π H from hvImpl, h 0 _ m1]
    have : H - π H = 0 := hvImpl.symm.trans (C.valueEqZero_59 (x := ⁅H, v⁆) (by rw [C.valueEqZero_159, a, neg_lie, k]; simp))
    exact sub_eq_zero.1 this ▸ m1.1
  refine ⟨H, a, fun b x hx => ?_, h⟩
  obtain ⟨v, m, k⟩ := addMembership_10 C F D b x hx
  convert sub_mem (F.subgroupInProof_5 h0 _ _ k) (smul_mem _ (b : ℝ) k) using 1
  rw [lie_sub, h b v m]
  module

theorem isReducedCompleteOrthogonal {s : Finset ℤ} (hR : ∀ b, ∀ x ∈ grImpl W θ b, x ≠ 0 → b ∈ s) : ∃ π : ℤ → G →ₗ[ℝ] G,
    (∀ c b, ∀ x ∈ grImpl W θ b, π c x = if b = c then x else 0) ∧ (∀ x, ∑ c ∈ s, π c x = x) ∧
    (∀ c x, π c x ∈ grImpl W θ c ∧ matrixInProof_56 κ θ (π c x) (π c x) ≤ matrixInProof_56 κ θ x x) ∧
    ∀ q : G →ₗ[ℝ] G, (∀ b, ∀ x ∈ grImpl W θ b, q x ∈ grImpl W θ b) → ∀ c x, q (π c x) = π c (q x) := by
  have t := topEqFinrankIdentity C F D
  choose π h using fun c => linearIndependentIdentity (iSupIndepInProof_3 C F D) t fun b => if b = c then 1 else 0
  replace h : ∀ c b, ∀ x ∈ grImpl W θ b, π c x = if b = c then x else 0 := fun c b x m => by
    rw [h c b x m]
    split_ifs <;> rfl
  refine ⟨π, h, fun x => (LinearMap.sum_apply _ _ _).symm.trans (iSupLeLinearMapEq t (B := 1) (fun b x m => ?_) x), fun c x => ?_,
    fun q a c => iSupLeLinearMapEq t (A := q ∘ₗ π c) (B := π c ∘ₗ q) fun b x m => by
      simp [h c b x m, h c b _ (a b x m), apply_ite q]⟩
  · by_cases n : x = 0
    · simp [n]
    · simp [h _ b x m, hR b x m n]
  have m : π c x ∈ grImpl W θ c := (t.ge.trans (iSup_le fun b x m => by
    rw [mem_comap, h c b x m]
    split_ifs with k
    exacts [k ▸ m, zero_mem _] : _ ≤ (grImpl W θ c).comap (π c))) mem_top
  have e : matrixInProof_56 κ θ (π c x) (π c x) = matrixInProof_56 κ θ (π c x) x := iSupLeLinearMapEq t (A := matrixInProof_56 κ θ (π c x) ∘ₗ π c) (fun b z k => by
    rw [LinearMap.comp_apply, h c b z k]
    split_ifs with n
    exacts [rfl, (map_zero _).trans (matrixEqZero_64 C F D m k n).symm]) x
  have := C.valueNonneg_12 (x - π c x)
  simp only [map_sub, LinearMap.sub_apply, C.matrixIdentity_134 x (π c x)] at this
  exact ⟨m, by linarith⟩
end

end PureShimura.N.A
