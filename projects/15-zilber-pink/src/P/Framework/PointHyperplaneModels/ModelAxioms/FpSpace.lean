module
public import P.MetricUltralimits.UltraproductsAndIdempotents.FoundationsLemmas
import P.Framework.PointHyperplaneModels.ModelAxioms.LinearMapInc
import P.Framework.PointHyperplaneModels.ModelAxioms.Rep
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
variable (p : ℕ) [Fact p.Prime]
abbrev FpSpace := ℕ →₀ ZMod p
abbrev FpDual := Module.Dual (ZMod p) (FpSpace p)
def e (n : ℕ) : FpSpace p := Finsupp.single n 1
def coordFunctional (n : ℕ) : FpDual p := Finsupp.lapply n
theorem mulIdentity_551 {g h : FpSpace p ≃ₗ[ZMod p] FpSpace p} (hg : ∀ᶠ n in atTop, g (e p n) = e p n)
    (hh : ∀ᶠ n in atTop, h (e p n) = e p n) : ∀ᶠ n in atTop, (g * h) (e p n) = e p n := by
  filter_upwards [hg, hh] with n h1 h2; show g (h (e p n)) = e p n; rw [h2, h1]
theorem atTopInProof_23 {g : FpSpace p ≃ₗ[ZMod p] FpSpace p} (hg : ∀ᶠ n in atTop, g (e p n) = e p n) :
    ∀ᶠ n in atTop, (g⁻¹) (e p n) = e p n := by
  filter_upwards [hg] with n h1; exact (LinearEquiv.symm_apply_eq g).2 h1.symm
def eventuallyFixingGL : Subgroup (FpSpace p ≃ₗ[ZMod p] FpSpace p) where
  carrier := {g | ∀ᶠ n in atTop, g (e p n) = e p n}
  mul_mem' := mulIdentity_551 p
  one_mem' := Eventually.of_forall fun _ => rfl
  inv_mem' := atTopInProof_23 p
def IsNonzeroFinitelySupported (φ : FpDual p) : Prop := φ ≠ 0 ∧ ∀ᶠ n in atTop, φ (e p n) = 0
variable {p}
abbrev toLinearMapOnePoint (g : eventuallyFixingGL p) (φ : FpDual p) : FpDual p := φ ∘ₗ g.1.symm.toLinearMap
def pointVector : OnePoint (ZMod p) → FpSpace p
  | OnePoint.infty => e p 1
  | (s : ZMod p) => e p 0 + s • e p 1
def pointCovector : OnePoint (ZMod p) → FpDual p
  | OnePoint.infty => coordFunctional p 0
  | (s : ZMod p) => s • coordFunctional p 0 - coordFunctional p 1
private theorem fEqG_22 {M : Type*} [AddCommGroup M] [Module (ZMod p) M] {f g : FpSpace p →ₗ[ZMod p] M}
    (h : ∀ n, f (e p n) = g (e p n)) : f = g := by
  refine Finsupp.lhom_ext fun n b => ?_; rw [← Finsupp.smul_single_one, map_smul, map_smul]
  exact congrArg (b • ·) (h n)
private theorem eventuallyFixingGL.fEqG_22 {g h : eventuallyFixingGL p} (H : ∀ n, g.1 (e p n) = h.1 (e p n)) : g = h :=
  Subtype.ext (LinearEquiv.toLinearMap_injective
    (ArithmeticProofFramework.ResidueGeometry.fEqG_22 (f := g.1.toLinearMap) (g := h.1.toLinearMap) H))
private theorem finiteDimensionalZModEq (n : ℕ) (v : FpSpace p) : coordFunctional p n v = v n := rfl
private theorem eventuallyForallGeAtTopEq_2 (g : eventuallyFixingGL p) (φ : FpDual p) (v) : toLinearMapOnePoint g φ v = φ (g.1.symm v) := rfl
private theorem iffLinearEquivSymmApplyApply {g : eventuallyFixingGL p} {φ ψ : FpDual p} : toLinearMapOnePoint g φ = ψ ↔ ∀ v, ψ (g.1 v) = φ v := by
  constructor
  · rintro rfl v; rw [eventuallyForallGeAtTopEq_2, LinearEquiv.symm_apply_apply]
  · intro h
    exact LinearMap.ext fun v => by rw [eventuallyForallGeAtTopEq_2, ← h, LinearEquiv.apply_symm_apply]
private theorem linearMapCongrFunEq_7 {g : eventuallyFixingGL p} {φ ψ : FpDual p} (h : ∀ n, ψ (g.1 (e p n)) = φ (e p n)) :
    toLinearMapOnePoint g φ = ψ :=
  iffLinearEquivSymmApplyApply.2 fun v => LinearMap.congr_fun (fEqG_22 (f := ψ ∘ₗ g.1.toLinearMap) (g := φ) h) v
private theorem mulIdentity_586 (g h : eventuallyFixingGL p) (φ : FpDual p) : toLinearMapOnePoint (g * h) φ = toLinearMapOnePoint g (toLinearMapOnePoint h φ) := rfl
private theorem valueEqZero_426 (v : FpSpace p) : ∀ᶠ n in atTop, v n = 0 := by
  have h : ∀ᶠ n in Filter.cofinite, v n = 0 := Filter.eventually_cofinite.2
    (v.support.finite_toSet.subset fun n hn => Finsupp.mem_support_iff.2 hn)
  rwa [Nat.cofinite_eq_atTop] at h
theorem valueNeZero_3 (n : ℕ) : e p n ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
@[simp] theorem finsuppLapplyIdentity_2 (i j : ℕ) : coordFunctional p i (e p j) = if i = j then 1 else 0 := by
  rw [finiteDimensionalZModEq, e, Finsupp.single_apply]
  split_ifs <;> first | rfl | (exfalso; omega)
theorem eventuallyGtAtTopMono (n : ℕ) : IsNonzeroFinitelySupported p (coordFunctional p n) := by
  refine ⟨fun h => ?_, Filter.eventually_atTop.2 ⟨n + 1, fun m hm => ?_⟩⟩
  · have := LinearMap.congr_fun h (e p n)
    simp at this
  · rw [finsuppLapplyIdentity_2]
    split_ifs <;> first | rfl | (exfalso; omega)
theorem IsNonzeroFinitelySupported.toLinearMapOnePoint {φ : FpDual p} (h : IsNonzeroFinitelySupported p φ) (g : eventuallyFixingGL p) : IsNonzeroFinitelySupported p (toLinearMapOnePoint g φ) := by
  have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2
  refine ⟨fun h0 => h.1 (LinearMap.ext fun v => ?_), ?_⟩
  · have := LinearMap.congr_fun h0 (g.1 v)
    rwa [eventuallyForallGeAtTopEq_2, LinearEquiv.symm_apply_apply] at this
  · filter_upwards [h.2, hg] with n h1 h2
    rw [eventuallyForallGeAtTopEq_2, (LinearEquiv.symm_apply_eq _).2 h2.symm, h1]
theorem IsNonzeroFinitelySupported.smul {φ : FpDual p} (h : IsNonzeroFinitelySupported p φ) {c : ZMod p} (hc : c ≠ 0) : IsNonzeroFinitelySupported p (c • φ)
    := ⟨smul_ne_zero hc h.1, h.2.mono fun n hn => by rw [LinearMap.smul_apply, hn,
      _root_.smul_zero]⟩
private def zMod_161 : (Fin 2 → ZMod p) →ₗ[ZMod p] FpSpace p :=
  (LinearMap.proj 1).smulRight (e p 0) + (LinearMap.proj 0).smulRight (e p 1)
private def zMod_188 : FpSpace p →ₗ[ZMod p] (Fin 2 → ZMod p) := LinearMap.pi ![coordFunctional p 1, coordFunctional p 0]
private theorem zModEqAdd_14 (x : Fin 2 → ZMod p) : zMod_161 x = x 1 • e p 0 + x 0 • e p 1 := rfl
private theorem zModEqX_6 (x : Fin 2 → ZMod p) : zMod_188 (zMod_161 x) = x := by
  ext i; fin_cases i <;> simp [zMod_188, zModEqAdd_14]
private theorem zModEqZero_12 {n : ℕ} (hn : 2 ≤ n) : zMod_188 (e p n) = 0 := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  ext i
  fin_cases i <;> simp [zMod_188, h0.symm, h1.symm]
private theorem finsuppLapplyEqZero_2 {n : ℕ} (hn : 2 ≤ n) (x : Fin 2 → ZMod p) : coordFunctional p n (zMod_161 x) =
    0 := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp [zModEqAdd_14, h0, h1]
private theorem repIdentity_8 (s : OnePoint (ZMod p)) : pointVector s = zMod_161 (GenFrRootJacData_2.rep s) := by
  induction s using OnePoint.rec <;> simp [pointVector, zModEqAdd_14]
private theorem dimIdentity_23 (s : OnePoint (ZMod p)) (v : FpSpace p) :
    pointCovector s v = GenFrRootJacData_2.dimInProof_4 (GenFrRootJacData_2.rep s) (zMod_188 v) := by
  induction s using OnePoint.rec <;> simp [pointCovector, GenFrRootJacData_2.dimInProof_4, zMod_188, finiteDimensionalZModEq]
private theorem iffDimIdentityRepIdentity {s t : OnePoint (ZMod p)} : pointCovector s (pointVector t) = 0 ↔ s = t := by
  rw [dimIdentity_23, repIdentity_8, zModEqX_6, GenFrRootJacData_2.dimIff]
private theorem tNeS (s : OnePoint (ZMod p)) : ∃ t, t ≠ s := by
  induction s using OnePoint.rec
  · exact ⟨((0 : ZMod p) : OnePoint (ZMod p)), OnePoint.coe_ne_infty 0⟩
  · exact ⟨OnePoint.infty, OnePoint.infty_ne_coe _⟩
theorem valueNeZero_5 (s : OnePoint (ZMod p)) : pointVector s ≠ 0 := by
  intro h; obtain ⟨t, ht⟩ := tNeS s; exact ht (iffDimIdentityRepIdentity.1 (by rw [h, map_zero]))
theorem linearMapZeroApply (s : OnePoint (ZMod p)) : IsNonzeroFinitelySupported p (pointCovector s) := by
  obtain ⟨t, ht⟩ := tNeS s
  refine ⟨fun h => ht.symm (iffDimIdentityRepIdentity.1 (by rw [h, LinearMap.zero_apply])),
    Filter.eventually_atTop.2 ⟨2, fun n hn => ?_⟩⟩
  rw [dimIdentity_23, zModEqZero_12 hn]; simp [GenFrRootJacData_2.dimInProof_4]
theorem iffSubgroupZModAtTop {s t : OnePoint (ZMod p)} : pointCovector s (pointVector t) = 0 ↔ s = t := iffDimIdentityRepIdentity
theorem eventuallyFixingGL.finsuppLapplyIdentity_4 (g : eventuallyFixingGL p) : ∀ᶠ n in atTop, toLinearMapOnePoint g (coordFunctional p n) = coordFunctional p n := by
  have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hg
  have hfin : ∀ᶠ n in atTop, ∀ m : Fin N, g.1 (e p m) n = 0 :=
    Filter.eventually_all.2 fun m => valueEqZero_426 _
  filter_upwards [hfin, Filter.eventually_ge_atTop N] with n hn hNBound_4
  refine linearMapCongrFunEq_7 fun m => ?_; rcases lt_or_ge m N with hm | hm
  · rw [finiteDimensionalZModEq, (hn ⟨m, hm⟩ : g.1 (e p m) n = 0), finsuppLapplyIdentity_2]
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [hN m hm]
private theorem eventuallyFixingGL.xIdentity_55 {n : ℕ} (v w : Fin n → FpSpace p) (φ ψ : Fin n → FpDual p)
    (hφ : ∀ i, IsNonzeroFinitelySupported p (φ i)) (hψ : ∀ i, IsNonzeroFinitelySupported p (ψ i))
    (incInProof : ∀ i j, φ i (v j) = if i = j then 1 else 0) (incInProof_3 : ∀ i j, ψ i (w j) = if i = j then 1
        else 0)
    (hφw : ∀ i j, φ i (w j) = 0) (incInProof_2 : ∀ i j, ψ i (v j) = 0) :
    ∃ g : eventuallyFixingGL p, ∀ i, g.1 (v i) = w i ∧ ArithmeticProofFramework.ResidueGeometry.toLinearMapOnePoint g (φ i) = ψ i := by
  obtain ⟨g, hgvImpl, hBallMembership_11, hfix⟩ := GenFrRootJacData_2.xIdentity_55 v w φ ψ incInProof incInProof_3 hφw incInProof_2
  have hmem : g ∈ eventuallyFixingGL p := by
    show ∀ᶠ m in atTop, g (e p m) = e p m
    filter_upwards [Filter.eventually_all.2 fun i => (hφ i).2,
      Filter.eventually_all.2 fun i => (hψ i).2] with m h1 h2
    exact hfix _ h1 h2
  exact ⟨⟨g, hmem⟩, fun i => ⟨hgvImpl i, LinearMap.ext fun x => hBallMembership_11 i x⟩⟩
theorem eventuallyFixingGL.derivationIdentity {n : ℕ} (v : Fin n → FpSpace p) (φ : Fin n → FpDual p)
    (hφ : ∀ i, IsNonzeroFinitelySupported p (φ i)) (h : ∀ i j, φ i (v j) = if i = j then 1 else 0) :
    ∃ g : eventuallyFixingGL p, ∀ i : Fin n, g.1 (e p i) = v i ∧ toLinearMapOnePoint g (coordFunctional p i) = φ i := by
  have logHeightLeFinrank : ∀ᶠ m in atTop, (∀ i, φ i (e p m) = 0) ∧ ∀ j, v j m = 0 :=
    (Filter.eventually_all.2 fun i => (hφ i).2).and
      (Filter.eventually_all.2 fun j => valueEqZero_426 (v j))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 logHeightLeFinrank
  have hδ : ∀ (a : ℕ) (i j : Fin n), coordFunctional p (a + i) (e p (a + j)) = if i = j then 1 else 0 := by
    intro a i j; rw [finsuppLapplyIdentity_2]; by_cases hij : i = j <;> simp [hij, Fin.val_inj]
  have hNeInProof : ∀ a b, a ≠ b → coordFunctional p a (e p b) = 0 := fun a b h => by rw [finsuppLapplyIdentity_2, ite_eq_right h]
  obtain ⟨g₁, hg₁⟩ := eventuallyFixingGL.xIdentity_55 (fun i : Fin n => e p i) (fun i => e p (N + n + i))
    (fun i => coordFunctional p i) (fun i => coordFunctional p (N + n + i)) (fun _ => eventuallyGtAtTopMono _)
    (fun _ => eventuallyGtAtTopMono _) (by simpa using hδ 0) (hδ _)
    (fun i j => hNeInProof _ _ (by have := i.isLt; omega))
    (fun i j => hNeInProof _ _ (by have := j.isLt; omega))
  obtain ⟨g₂, hg₂⟩ := eventuallyFixingGL.xIdentity_55 (fun i : Fin n => e p (N + n + i)) v
    (fun i => coordFunctional p (N + n + i)) φ (fun _ => eventuallyGtAtTopMono _) hφ (hδ _) h
    (fun i j => by rw [finiteDimensionalZModEq]; exact (hN _ (by omega)).2 j)
    (fun i j => (hN _ (by omega)).1 i)
  refine ⟨g₂ * g₁, fun i => ⟨?_, ?_⟩⟩
  · show g₂.1 (g₁.1 (e p i)) = v i; rw [(hg₁ i).1, (hg₂ i).1]
  · rw [mulIdentity_586, (hg₁ i).2, (hg₂ i).2]
private theorem tendstoIdentity_3 (φ : FpDual p) (N : ℕ) : ∃ ψ : FpDual p, (∀ᶠ n in atTop, ψ (e p n) = 0) ∧
    ∀ v : FpSpace p, (∀ n ≥ N, v n = 0) → ψ v = φ v := by
  refine ⟨{ toFun := fun v => φ (v.filter (· < N))
            map_add' := fun v w => by rw [Finsupp.filter_add, map_add]
            map_smul' := fun c v => by rw [Finsupp.filter_smul, map_smul]; rfl },
    Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩, fun v hvImpl => ?_⟩
  · show φ ((e p n).filter (· < N)) = 0
    rw [e, Finsupp.filter_single_of_neg (· < N) (show ¬ n < N by omega), map_zero]
  · show φ (v.filter (· < N)) = φ v
    rw [(Finsupp.filter_eq_self_iff _ _).2 fun x hx => ?_]; by_contra h; exact hx (hvImpl x (by omega))
theorem ringHomEqLamSubmodule {n : ℕ} (v : Fin n → FpSpace p) (hvImpl : LinearIndependent (ZMod p) v) :
    ∃ φ : Fin n → FpDual p, (∀ i, IsNonzeroFinitelySupported p (φ i)) ∧ ∀ i j, φ i (v j) = if i = j then 1 else 0 := by
  obtain ⟨φ, hφ⟩ := GenFrRootJacData_2.mvPolynomialNeAeval_3 v hvImpl
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (Filter.eventually_all.2 fun j => valueEqZero_426 (v j))
  choose ψ hψ using fun i => tendstoIdentity_3 (φ i) N
  have hSpanGtWithLp : ∀ i j, ψ i (v j) = if i = j then 1 else 0 := fun i j => by
    rw [(hψ i).2 _ fun m hm => hN m hm j, hφ]
  exact ⟨ψ, fun i => ⟨fun h0 => by simpa [h0] using hSpanGtWithLp i i, (hψ i).1⟩, hSpanGtWithLp⟩
theorem existsSubgroupZModOnePoint {n : ℕ} (φ : Fin n → FpDual p) (hφ : LinearIndependent (ZMod p) φ) :
    ∃ v : Fin n → FpSpace p, ∀ i j, φ i (v j) = if i = j then 1 else 0 := GenFrRootJacData_2.existsHsurjLinearMap φ hφ
theorem eventuallyFixingGL.finsuppLapplyIdentity_6 {s t u s' t' u' : OnePoint (ZMod p)} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ (g : eventuallyFixingGL p) (γ : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) (π : Equiv.Perm (OnePoint (ZMod
        p))),
      π s = s' ∧ π t = t' ∧ π u = u' ∧ (∀ c, π c = γ • c) ∧
      (∀ n ≥ 2, g.1 (e p n) = e p n ∧ toLinearMapOnePoint g (coordFunctional p n) = coordFunctional p n) ∧
      ∀ c, (∃ r : ZMod p, r ≠ 0 ∧ g.1 (pointVector c) = r • pointVector (π c)) ∧
        ∃ r : ZMod p, r ≠ 0 ∧ toLinearMapOnePoint g (pointCovector c) = r • pointCovector (π c) := by
  obtain ⟨γ, hs, ht, hu⟩ := GenFrRootJacData_2.addEqCoprime h₁ h₂ h₃ h₁' h₂' h₃'
  let L := (Matrix.GeneralLinearGroup.toLin γ).toLinearEquiv
  obtain ⟨ρ, hρ⟩ := GenFrRootJacData_2.incIdentity (K := ZMod p) (inc := zMod_161) (pr := zMod_188)
    zModEqX_6
  have hSubmoduleMatrixEqFam_3 : ∀ n ≥ 2, ρ L (e p n) = e p n := fun n hn => by rw [hρ, zModEqZero_12 hn]; simp
  have hmem : ρ L ∈ eventuallyFixingGL p := show ∀ᶠ n in atTop, ρ L (e p n) = e p n from
    Filter.eventually_atTop.2 ⟨2, hSubmoduleMatrixEqFam_3⟩
  obtain ⟨g, hg⟩ : ∃ g : eventuallyFixingGL p, ∀ v, g.1 v = v + zMod_161 (Matrix.mulVec γ.val (zMod_188 v) -
      zMod_188 v) :=
    ⟨⟨ρ L, hmem⟩, fun v => hρ L v⟩
  have hpr : ∀ v, zMod_188 (g.1 v) = Matrix.mulVec γ.val (zMod_188 v) := fun v => by
    rw [hg, map_add, zModEqX_6]; abel
  have hdetImpl : γ.val.det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det (Units.mul_inv γ)
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this; exact zero_ne_one this
  refine ⟨g, γ, MulAction.toPerm γ, hs, ht, hu, fun c => rfl, fun n hn => ⟨?_, ?_⟩, fun c => ?_⟩
  · rw [hg, zModEqZero_12 hn]; simp
  · exact iffLinearEquivSymmApplyApply.2 fun v => by rw [hg, map_add, finsuppLapplyEqZero_2 hn, add_zero]
  · obtain ⟨r, hr0, hr⟩ := GenFrRootJacData_2.rNeRep γ c
    refine ⟨⟨r, hr0, ?_⟩, γ.val.det⁻¹ * r, mul_ne_zero (inv_ne_zero hdetImpl) hr0,
      iffLinearEquivSymmApplyApply.2 fun v => ?_⟩
    · show g.1 (pointVector c) = r • pointVector (γ • c)
      rw [hg, repIdentity_8, zModEqX_6, hr, repIdentity_8, ← map_add, add_sub_cancel, map_smul]
    · have key : r * pointCovector (γ • c) (g.1 v) = γ.val.det * pointCovector c v := by
        rw [dimIdentity_23, dimIdentity_23, hpr, ← GenFrRootJacData_2.dimEqDet, hr,
          GenFrRootJacData_2.dimIdentity_9]
      show γ.val.det⁻¹ * r * pointCovector (γ • c) (g.1 v) = pointCovector c v
      rw [mul_assoc, key, inv_mul_cancel_left₀ hdetImpl]
theorem finsuppDomLCongr_3 (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) :
    Finsupp.domLCongr (M := ZMod p) (R := ZMod p) σ ∈ eventuallyFixingGL p := by
  show ∀ᶠ n in atTop, Finsupp.domLCongr (M := ZMod p) (R := ZMod p) σ (e p n) = e p n
  filter_upwards [h] with n hn; rw [e, Finsupp.domLCongr_single, hn]
def subgroupZMod_18 (σ : Equiv.Perm ℕ) (h : ∀ᶠ n in atTop, σ n = n) : eventuallyFixingGL p := ⟨_, finsuppDomLCongr_3 σ h⟩
theorem equivEqN (i j : ℕ) : ∀ᶠ n in atTop, Equiv.swap i j n = n := by
  filter_upwards [Filter.eventually_gt_atTop (i + j)] with n hn
  exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
def subgroupZMod_5 (p : ℕ) [Fact p.Prime] (i j : ℕ) : eventuallyFixingGL p := subgroupZMod_18 (Equiv.swap i j) (equivEqN i j)
@[simp] theorem subgroupZMod_9 (σ h n) : (subgroupZMod_18 (p := p) σ h).1 (e p n) = e p (σ n) :=
  Finsupp.domLCongr_single σ n (1 : ZMod p)
@[simp] theorem subgroupZMod_10 (σ h n) : toLinearMapOnePoint (subgroupZMod_18 (p := p) σ h) (coordFunctional p n) = coordFunctional p (σ n) :=
  linearMapCongrFunEq_7 fun m => by simp only [subgroupZMod_9, finsuppLapplyIdentity_2, σ.injective.eq_iff]
def zMod_14 (ι : ℕ ↪ ℕ) : FpSpace p →ₗ[ZMod p] FpSpace p := Finsupp.lmapDomain _ _ ι
def finsuppLcomapDomain (ι : ℕ ↪ ℕ) (φ : FpDual p) : FpDual p := φ ∘ₗ Finsupp.lcomapDomain ι ι.injective
def succSuccInjective : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
@[simp] theorem addIdentity_72 (n : ℕ) : succSuccInjective n = n + 1 := rfl
private def zMod_183 (ι : ℕ ↪ ℕ) : FpSpace p →ₗ[ZMod p] FpSpace p := Finsupp.lcomapDomain ι ι.injective
private theorem zModIdentity_63 (ι : ℕ ↪ ℕ) (v : FpSpace p) (n : ℕ) : zMod_183 ι v n = v (ι n) := rfl
private theorem lamEqT (ι : ℕ ↪ ℕ) (v : FpSpace p) : zMod_183 ι (zMod_14 ι v) = v := by
  ext n; rw [zModIdentity_63]; exact Finsupp.mapDomain_apply_of_injective ι.injective v n
private theorem zModEqZero_15 (ι : ℕ ↪ ℕ) {n : ℕ} (h : n ∉ Set.range ι) : zMod_183 ι (e p n) = 0 := by
  ext m; rw [zModIdentity_63, e, Finsupp.single_apply, ite_eq_right fun hm => h ⟨m, hm.symm⟩]; rfl
private theorem zModIdentity_162 (ι : ℕ ↪ ℕ) (φ : FpDual p) (v : FpSpace p) : finsuppLcomapDomain ι φ v = φ (zMod_183 ι v) := rfl
private theorem valueEqZero_456 (ι : ℕ ↪ ℕ) (φ : FpDual p) {n : ℕ} (h : n ∉ Set.range ι) : finsuppLcomapDomain ι φ (e p n) = 0
    := by rw [zModIdentity_162, zModEqZero_15 ι h, map_zero]
private theorem finsuppLapplyEqZero_3 (ι : ℕ ↪ ℕ) {n : ℕ} (h : n ∉ Set.range ι) (v : FpSpace p) : coordFunctional p n (zMod_14 ι
    v) = 0 := Finsupp.mapDomain_of_notMem_range _ _ h
private theorem atTopInProof_29 (ι : ℕ ↪ ℕ) {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P (ι n))
    (h' : ∀ n ∉ Set.range ι, P n) : ∀ᶠ n in atTop, P n := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  refine Filter.eventually_atTop.2 ⟨(Finset.range N).sup ι + 1, fun m hm => ?_⟩
  by_cases hr : m ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hr
    refine hN k (not_lt.1 fun hk => ?_)
    have := Finset.le_sup (f := (ι : ℕ → ℕ)) (Finset.mem_range.2 hk); omega
  · exact h' m hr
@[simp] theorem zModIdentity_10 (ι : ℕ ↪ ℕ) (n) : zMod_14 ι (e p n) = e p (ι n) := Finsupp.mapDomain_single
@[simp] theorem finsuppLapplyIdentity (ι : ℕ ↪ ℕ) (n) : finsuppLcomapDomain ι (coordFunctional p n) = coordFunctional p (ι n) :=
  LinearMap.ext fun v => by rw [zModIdentity_162, finiteDimensionalZModEq, finiteDimensionalZModEq, zModIdentity_63]
@[simp] theorem zModIdentity_18 (ι : ℕ ↪ ℕ) (φ : FpDual p) (v) : finsuppLcomapDomain ι φ (zMod_14 ι v) = φ v := by
  rw [zModIdentity_162, lamEqT]
theorem injectiveInProof_8 (ι : ℕ ↪ ℕ) : Function.Injective (zMod_14 (p := p) ι) :=
  fun v w hvw => by rw [← lamEqT ι v, hvw, lamEqT]
theorem IsNonzeroFinitelySupported.finsuppLcomapDomain {φ : FpDual p} (h : IsNonzeroFinitelySupported p φ) (ι : ℕ ↪ ℕ) : IsNonzeroFinitelySupported p (finsuppLcomapDomain ι φ) := by
  refine ⟨fun h0 => h.1 (LinearMap.ext fun v => ?_),
    atTopInProof_29 ι ?_ fun n hn => valueEqZero_456 ι φ hn⟩
  · rw [← zModIdentity_18 ι φ v, h0]; rfl
  · filter_upwards [h.2] with n hn
    rw [← zModIdentity_10, zModIdentity_18, hn]
theorem zModIdentity_90 (ι : ℕ ↪ ℕ) : ∃ ρ : eventuallyFixingGL p →* eventuallyFixingGL p, ∀ g,
    (∀ v, (ρ g).1 (zMod_14 ι v) = zMod_14 ι (g.1 v)) ∧ ∀ n ∉ Set.range ι, (ρ g).1 (e p n) = e p n := by
  obtain ⟨ρ₀, hOneBound_25⟩ := GenFrRootJacData_2.incIdentity (K := ZMod p) (inc := zMod_14 (p := p) ι)
    (pr := zMod_183 ι) (lamEqT ι)
  have hfix : ∀ (g : FpSpace p ≃ₗ[ZMod p] FpSpace p) n, n ∉ Set.range ι → ρ₀ g (e p n) = e p n :=
    fun g n hn => by
      rw [hOneBound_25, zModEqZero_15 ι hn]; simp
  have hupImpl : ∀ (g : FpSpace p ≃ₗ[ZMod p] FpSpace p) v, ρ₀ g (zMod_14 ι v) = zMod_14 ι (g v) := fun g v => by
    rw [hOneBound_25, lamEqT, ← map_add, add_sub_cancel]
  have hmem : ∀ g : eventuallyFixingGL p, ρ₀ g.1 ∈ eventuallyFixingGL p := fun g => by
    have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2; show ∀ᶠ n in atTop, ρ₀ g.1 (e p n) = e p n
    refine atTopInProof_29 ι ?_ fun n hn => hfix _ n hn; filter_upwards [hg] with n hn
    rw [← zModIdentity_10, hupImpl, hn]
  exact ⟨(ρ₀.comp (eventuallyFixingGL p).subtype).codRestrict (eventuallyFixingGL p) hmem,
    fun g => ⟨fun v => hupImpl g.1 v, fun n hn => hfix g.1 n hn⟩⟩
def valuationEqOne_7 (p : ℕ) [Fact p.Prime] (ι : ℕ ↪ ℕ) : eventuallyFixingGL p →* eventuallyFixingGL p := (zModIdentity_90 ι).choose
theorem zModIdentity_22 (ι : ℕ ↪ ℕ) (g : eventuallyFixingGL p) (v) : (valuationEqOne_7 p ι g).1 (zMod_14 ι v) = zMod_14 ι (g.1 v) :=
  ((zModIdentity_90 ι).choose_spec g).1 v
theorem subgroupZModRangeEq (ι : ℕ ↪ ℕ) (g : eventuallyFixingGL p) {n} (h : n ∉ Set.range ι) : (valuationEqOne_7 p ι g).1 (e p n) = e p n
    := ((zModIdentity_90 ι).choose_spec g).2 n h
theorem rangeLinearEquivEq (ι : ℕ ↪ ℕ) (g : eventuallyFixingGL p) (φ) : toLinearMapOnePoint (valuationEqOne_7 p ι g) (finsuppLcomapDomain ι φ) = finsuppLcomapDomain ι (toLinearMapOnePoint g φ)
    := by
  refine linearMapCongrFunEq_7 fun n => ?_; by_cases hn : n ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hn
    rw [← zModIdentity_10, zModIdentity_22, zModIdentity_18, zModIdentity_18, eventuallyForallGeAtTopEq_2, LinearEquiv.symm_apply_apply]
  · rw [subgroupZModRangeEq ι g hn, valueEqZero_456 ι _ hn, valueEqZero_456 ι _ hn]
theorem finsuppLapplyIdentity_5 (ι : ℕ ↪ ℕ) (g : eventuallyFixingGL p) {n} (h : n ∉ Set.range ι) :
    toLinearMapOnePoint (valuationEqOne_7 p ι g) (coordFunctional p n) = coordFunctional p n := by
  refine linearMapCongrFunEq_7 fun m => ?_; by_cases hm : m ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hm; rw [← zModIdentity_10, zModIdentity_22, finsuppLapplyEqZero_3 ι h, finsuppLapplyEqZero_3 ι h]
  · rw [subgroupZModRangeEq ι g hm]
private theorem hIdentity_6 {ι : ℕ ↪ ℕ} {g h : eventuallyFixingGL p} (h₁ : ∀ n, h.1 (e p (ι n)) = zMod_14 ι (g.1 (e p n)))
    (h₂ : ∀ n ∉ Set.range ι, h.1 (e p n) = e p n) : valuationEqOne_7 p ι g = h := by
  refine eventuallyFixingGL.fEqG_22 fun n => ?_; by_cases hn : n ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hn; rw [h₁, ← zModIdentity_10, zModIdentity_22]
  · rw [subgroupZModRangeEq ι g hn, h₂ n hn]
theorem subgroupZModIdentity (ι : ℕ ↪ ℕ) (i j) : valuationEqOne_7 p ι (subgroupZMod_5 p i j) = subgroupZMod_5 p (ι i) (ι j) := by
  refine hIdentity_6 (fun n => ?_) fun n hn => ?_
  · rw [subgroupZMod_5, subgroupZMod_5, subgroupZMod_9, subgroupZMod_9, zModIdentity_10, ι.injective.swap_apply]
  · rw [subgroupZMod_5, subgroupZMod_9, Equiv.swap_apply_of_ne_of_ne (fun h => hn ⟨i, h.symm⟩)
      (fun h => hn ⟨j, h.symm⟩)]
private theorem rangeIff_16 {n : ℕ} : n ∉ Set.range succSuccInjective ↔ n = 0 := by
  constructor
  · intro h
    by_contra h0; exact h ⟨n - 1, by rw [addIdentity_72]; omega⟩
  · rintro rfl ⟨k, hk⟩; rw [addIdentity_72] at hk; omega
private theorem zModEqV {v : FpSpace p} (h : coordFunctional p 0 v = 0) : zMod_14 succSuccInjective (zMod_183 succSuccInjective v) = v := by
  ext n; rcases n with _ | k
  · show coordFunctional p 0 (zMod_14 succSuccInjective (zMod_183 succSuccInjective v)) = coordFunctional p 0 v
    rw [finsuppLapplyEqZero_3 succSuccInjective (rangeIff_16.2 rfl), h]
  · exact Finsupp.mapDomain_apply_of_injective succSuccInjective.injective _ k
theorem gIdentity_12 (g : eventuallyFixingGL p) (h : g.1 (e p 0) = e p 0) (h' : toLinearMapOnePoint g (coordFunctional p 0) = coordFunctional
    p 0) :
    ∃ g', valuationEqOne_7 p succSuccInjective g' = g := by
  have hk : ∀ v, coordFunctional p 0 (g.1 v) = coordFunctional p 0 v := iffLinearEquivSymmApplyApply.1 h'
  have hk' : ∀ v, coordFunctional p 0 (g.1.symm v) = coordFunctional p 0 v := fun v => by
    rw [← hk, LinearEquiv.apply_symm_apply]
  have h0 : (0 : ℕ) ∉ Set.range succSuccInjective := rangeIff_16.2 rfl
  have hupImpl : ∀ v, zMod_14 succSuccInjective (zMod_183 succSuccInjective (g.1 (zMod_14 succSuccInjective v))) = g.1 (zMod_14 succSuccInjective v) := fun v =>
    zModEqV (by rw [hk, finsuppLapplyEqZero_3 succSuccInjective h0])
  have hNormIdentity : ∀ v, zMod_14 succSuccInjective (zMod_183 succSuccInjective (g.1.symm (zMod_14 succSuccInjective v))) = g.1.symm (zMod_14 succSuccInjective v) := fun v =>
    zModEqV (by rw [hk', finsuppLapplyEqZero_3 succSuccInjective h0])
  let L : FpSpace p ≃ₗ[ZMod p] FpSpace p := LinearEquiv.ofLinearMap
    (zMod_183 succSuccInjective ∘ₗ g.1.toLinearMap ∘ₗ zMod_14 succSuccInjective) (zMod_183 succSuccInjective ∘ₗ g.1.symm.toLinearMap ∘ₗ zMod_14 succSuccInjective)
    (LinearMap.ext fun v => by
      simp [hNormIdentity, lamEqT])
    (LinearMap.ext fun v => by
      simp [hupImpl, lamEqT])
  have hmem : L ∈ eventuallyFixingGL p := by
    have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2; show ∀ᶠ n in atTop, L (e p n) = e p n
    filter_upwards [(Filter.tendsto_add_atTop_nat 1).eventually hg] with n hn
    show zMod_183 succSuccInjective (g.1 (zMod_14 succSuccInjective (e p n))) = e p n
    rw [zModIdentity_10, addIdentity_72, hn, ← addIdentity_72, ← zModIdentity_10, lamEqT]
  refine ⟨⟨L, hmem⟩, hIdentity_6 (fun n => ?_) fun n hn => ?_⟩
  · show g.1 (e p (succSuccInjective n)) = zMod_14 succSuccInjective (zMod_183 succSuccInjective (g.1 (zMod_14 succSuccInjective (e p n)))); rw [hupImpl, zModIdentity_10]
  · rw [rangeIff_16.1 hn]; exact h
private theorem atTopIdentity_2 (ι : ℕ ↪ ℕ) (n : ℕ) :
    ∃ σ : Equiv.Perm ℕ, (∀ᶠ m in atTop, σ m = m) ∧ ∀ i < n, σ i = ι i := by
  induction n with
  | zero => exact ⟨1, Filter.Eventually.of_forall fun _ => rfl, fun i hi => absurd hi
      (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨σ, hσ, hAlgebraMapIdentity_90⟩ := ih; refine ⟨Equiv.swap (σ n) (ι n) * σ, ?_, fun i hi => ?_⟩
    · filter_upwards [hσ, equivEqN (σ n) (ι n)] with x h1 h2
      rw [Equiv.Perm.mul_apply, h1, h2]
    · rw [Equiv.Perm.mul_apply]
      by_cases hinImpl : i < n
      · rw [hAlgebraMapIdentity_90 i hinImpl]
        refine Equiv.swap_apply_of_ne_of_ne ?_ (ι.injective.ne (by omega)); rw [← hAlgebraMapIdentity_90 i hinImpl]
        exact σ.injective.ne (by omega)
      · obtain rfl : i = n := by omega
        exact Equiv.swap_apply_left _ _
private theorem rangeIdentity_96 {ι : ℕ ↪ ℕ} {n : ℕ} {σ : Equiv.Perm ℕ} (hσ : ∀ i < n, σ i = ι i) {k : ℕ}
    (hk : n ≤ k) :
    σ k ∉ Set.range ι ∨ ∃ j ≥ n, σ k = ι j := by
  by_cases h : σ k ∈ Set.range ι
  · obtain ⟨j, hj⟩ := h
    refine Or.inr ⟨j, not_lt.1 fun hjn => ?_, hj.symm⟩
    have := σ.injective (hj.symm.trans (hσ j hjn).symm); omega
  · exact Or.inl h
private theorem subgroupZModEqZMod_3 {ι : ℕ ↪ ℕ} {n : ℕ} {σ : Equiv.Perm ℕ} (hfin) (hσ : ∀ i < n, σ i = ι i)
    {v : FpSpace p}
    (hvImpl : ∀ m ≥ n, v m = 0) : (subgroupZMod_18 σ hfin).1 v = zMod_14 ι v := by
  have hsupp : ∀ m ∈ v.support, m < n := fun m hm => by
    by_contra h; exact (Finsupp.mem_support_iff.1 hm) (hvImpl m (by omega))
  have hv' : v = v.sum fun m c => c • e p m :=
    (Finsupp.sum_single v).symm.trans (by simp only [e, Finsupp.smul_single_one])
  rw [hv', Finsupp.sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun m hm => ?_
  rw [map_smul, map_smul, subgroupZMod_9, zModIdentity_10, hσ m (hsupp m hm)]
theorem tendstoIdentity (ι : ℕ ↪ ℕ) : ∃ c : ℕ → eventuallyFixingGL p, (∀ v, ∀ᶠ n in atTop, (c n).1 v = zMod_14 ι v) ∧
    (∀ φ, IsNonzeroFinitelySupported p φ → ∀ᶠ n in atTop, toLinearMapOnePoint (c n) φ = finsuppLcomapDomain ι φ) ∧
    (∀ g, ∀ᶠ n in atTop, c n * g * (c n)⁻¹ = valuationEqOne_7 p ι g) ∧
    ∀ m ∉ Set.range ι, ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
      ∀ n, (c n).1 (e p (f n)) = e p m ∧ toLinearMapOnePoint (c n) (coordFunctional p (f n)) = coordFunctional p m := by
  choose σ hToRingEquivDistinct hσ using atTopIdentity_2 ι
  have hinv : ∀ n x, (subgroupZMod_18 (p := p) (σ n) (hToRingEquivDistinct n))⁻¹.1 (e p x) = e p ((σ n).symm x) := by
    intro n x; show (subgroupZMod_18 (σ n) (hToRingEquivDistinct n)).1.symm (e p x) = _
    rw [LinearEquiv.symm_apply_eq, subgroupZMod_9, Equiv.apply_symm_apply]
  have hfarImpl : ∀ n x, x < n → (σ n).symm (ι x) = x := fun n x hx => by
    rw [← hσ n x hx, Equiv.symm_apply_apply]
  have hout : ∀ n m, m ∉ Set.range ι → n ≤ (σ n).symm m := fun n m hm => by
    by_contra hk; have := hσ n _ (not_le.1 hk)
    rw [Equiv.apply_symm_apply] at this; exact hm ⟨_, this.symm⟩
  refine ⟨fun n => subgroupZMod_18 (σ n) (hToRingEquivDistinct n), fun v => ?_, fun φ hφ => ?_, fun g => ?_, fun m hm => ?_⟩
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (valueEqZero_426 v)
    exact Filter.eventually_atTop.2
      ⟨N, fun n hn => subgroupZModEqZMod_3 (hToRingEquivDistinct n) (hσ n) fun m hm => hN m (by omega)⟩
  · obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hφ.2
    refine Filter.eventually_atTop.2 ⟨N, fun n hn => linearMapCongrFunEq_7 fun m => ?_⟩; rw [subgroupZMod_9]
    by_cases hm : m < n
    · rw [hσ n m hm, ← zModIdentity_10, zModIdentity_18]
    · rcases rangeIdentity_96 (hσ n) (not_lt.1 hm) with h | ⟨j, hj, h⟩
      · rw [valueEqZero_456 ι φ h, hN m (by omega)]
      · rw [h, ← zModIdentity_10, zModIdentity_18, hN m (by omega), hN j (by omega)]
  · have hg : ∀ᶠ n in atTop, g.1 (e p n) = e p n := g.2
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hg
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
      (Filter.eventually_all.2 fun k : Fin N => valueEqZero_426 (g.1 (e p k)))
    filter_upwards [Filter.eventually_ge_atTop (N + M)] with n hn
    have hsupp : ∀ m < n, ∀ x ≥ n, g.1 (e p m) x = 0 := fun m hm x hx => by
      rcases lt_or_ge m N with hmN | hmN
      · exact (hM x (by omega) ⟨m, hmN⟩ : g.1 (e p m) x = 0)
      · rw [hN m hmN, e, Finsupp.single_apply]
        split_ifs <;> first | rfl | (exfalso; omega)
    refine (hIdentity_6 (fun m => ?_) fun m hm => ?_).symm
    · show (subgroupZMod_18 (σ n) (hToRingEquivDistinct n)).1 (g.1 ((subgroupZMod_18 (σ n) (hToRingEquivDistinct n))⁻¹.1 (e p (ι m)))) =
        zMod_14 ι (g.1 (e p m))
      rw [hinv]; by_cases hm : m < n
      · rw [hfarImpl n m hm]; exact subgroupZModEqZMod_3 (hToRingEquivDistinct n) (hσ n) (hsupp m hm)
      · have hk : n ≤ (σ n).symm (ι m) := by
          by_contra hk; have := hσ n _ (not_le.1 hk); rw [Equiv.apply_symm_apply] at this
          have := ι.injective this; omega
        rw [hN ((σ n).symm (ι m)) (by omega), subgroupZMod_9, Equiv.apply_symm_apply, hN m (by omega),
            zModIdentity_10]
    · show (subgroupZMod_18 (σ n) (hToRingEquivDistinct n)).1 (g.1 ((subgroupZMod_18 (σ n) (hToRingEquivDistinct n))⁻¹.1 (e p m))) = e p m
      have := hout n m hm; rw [hinv, hN ((σ n).symm m) (by omega), subgroupZMod_9, Equiv.apply_symm_apply]
  · refine ⟨fun n => (σ n).symm m, Filter.tendsto_atTop_mono (fun n => hout n m hm)
      Filter.tendsto_id,
      fun n => ⟨?_, ?_⟩⟩
    · rw [subgroupZMod_9, Equiv.apply_symm_apply]
    · rw [subgroupZMod_10, Equiv.apply_symm_apply]
def finsuppLinearCombination (u : FpSpace p) : FpDual p := Finsupp.linearCombination (ZMod p) u
private theorem eventuallyForallGeAtTopEq_3 (u : FpSpace p) (n : ℕ) : finsuppLinearCombination u (e p n) = u n := by
  show Finsupp.linearCombination (ZMod p) u (Finsupp.single n 1) = u n
  rw [Finsupp.linearCombination_single, one_smul]
private theorem injectiveInProof_152 : Function.Injective (finsuppLinearCombination (p := p)) := by
  intro u w h; refine Finsupp.ext fun n => ?_; have := LinearMap.congr_fun h (e p n)
  rwa [eventuallyForallGeAtTopEq_3, eventuallyForallGeAtTopEq_3] at this
private theorem valueEqZero_637 : finsuppLinearCombination (0 : FpSpace p) = 0 := fEqG_22 fun n => by simp [eventuallyForallGeAtTopEq_3]
private theorem existsCofiniteEqAtTopEventually {φ : FpDual p} (h : ∀ᶠ n in atTop, φ (e p n) = 0) : ∃ u, finsuppLinearCombination u =
    φ := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  refine ⟨Finsupp.ofSupportFinite (fun n => φ (e p n))
    ((Set.finite_Iio N).subset fun n hn => ?_), fEqG_22 fun n => ?_⟩
  · by_contra h'
    exact hn (hN n (by simpa using h'))
  · rw [eventuallyForallGeAtTopEq_3]; rfl
theorem existsImpAbsurd (φ : FpDual p) : ∃ u : FpSpace p, IsNonzeroFinitelySupported p φ → finsuppLinearCombination u = φ := by
  by_cases h : IsNonzeroFinitelySupported p φ
  · obtain ⟨u, hu⟩ := existsCofiniteEqAtTopEventually h.2; exact ⟨u, fun _ => hu⟩
  · exact ⟨0, fun h' => absurd h' h⟩
def injectiveMono_2 (φ : FpDual p) : FpSpace p := (existsImpAbsurd φ).choose
theorem injectiveMonoIdentity_3 {φ : FpDual p} (h : IsNonzeroFinitelySupported p φ) : finsuppLinearCombination (injectiveMono_2 φ) = φ :=
  (existsImpAbsurd φ).choose_spec h
theorem injectiveMono {u : FpSpace p} (h : u ≠ 0) : IsNonzeroFinitelySupported p (finsuppLinearCombination u) := by
  refine ⟨fun h0 => h (injectiveInProof_152 (h0.trans valueEqZero_637.symm)), ?_⟩
  exact (valueEqZero_426 u).mono fun n hn => by rw [eventuallyForallGeAtTopEq_3, hn]
theorem injectiveMonoEqU {u : FpSpace p} (h : u ≠ 0) : injectiveMono_2 (finsuppLinearCombination u) = u :=
  injectiveInProof_152 (injectiveMonoIdentity_3 (injectiveMono h))
theorem injectiveMonoNeZero {φ : FpDual p} (h : IsNonzeroFinitelySupported p φ) : injectiveMono_2 φ ≠ 0 :=
  fun h0 => h.1 (by rw [← injectiveMonoIdentity_3 h, h0, valueEqZero_637])
theorem addIdentity_67 (u v : FpSpace p) : finsuppLinearCombination (u + v) = finsuppLinearCombination u + finsuppLinearCombination v :=
  fEqG_22 fun n => by
    rw [LinearMap.add_apply, eventuallyForallGeAtTopEq_3, eventuallyForallGeAtTopEq_3, eventuallyForallGeAtTopEq_3, Finsupp.add_apply]
theorem finsuppLapplyIfCongrEq (c : ZMod p) (u : FpSpace p) : finsuppLinearCombination (c • u) = c • finsuppLinearCombination u :=
  fEqG_22 fun n => by
    rw [LinearMap.smul_apply, eventuallyForallGeAtTopEq_3, eventuallyForallGeAtTopEq_3, Finsupp.smul_apply]
@[simp] theorem finsuppLapplyIdentity_3 (n) : finsuppLinearCombination (e p n) = coordFunctional p n :=
  fEqG_22 fun m => by rw [eventuallyForallGeAtTopEq_3, finsuppLapplyIdentity_2, e, Finsupp.single_apply]
private def zMod_191 : FpSpace p →ₗ[ZMod p] FpDual p where
  toFun := finsuppLinearCombination
  map_add' := addIdentity_67
  map_smul' := finsuppLapplyIfCongrEq
theorem zModFlipEq (u v : FpSpace p) : finsuppLinearCombination u v = finsuppLinearCombination v u := by
  refine LinearMap.congr_fun
    (fEqG_22 (f := finsuppLinearCombination u) (g := LinearMap.applyₗ u ∘ₗ zMod_191) fun n => ?_) v
  rw [eventuallyForallGeAtTopEq_3]; show u n = finsuppLinearCombination (e p n) u; rw [finsuppLapplyIdentity_3, finiteDimensionalZModEq]
@[simp] theorem injectiveMonoIdentity (n) : injectiveMono_2 (coordFunctional p n) = e p n := by
  rw [← finsuppLapplyIdentity_3, injectiveMonoEqU (valueNeZero_3 n)]
theorem zModIdentity_140 (ι : ℕ ↪ ℕ) (u : FpSpace p) : finsuppLinearCombination (zMod_14 ι u) = finsuppLcomapDomain ι (finsuppLinearCombination u) := by
  refine fEqG_22 fun m => ?_; rw [eventuallyForallGeAtTopEq_3]; by_cases hm : m ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hm
    rw [← zModIdentity_10, zModIdentity_18, eventuallyForallGeAtTopEq_3]; exact Finsupp.mapDomain_apply_of_injective ι.injective u k
  · rw [valueEqZero_456 ι _ hm]; exact finsuppLapplyEqZero_3 ι hm u
private theorem existsZMod_6 (g : eventuallyFixingGL p) :
    ∃ T : FpSpace p →ₗ[ZMod p] FpSpace p, ∀ v, finsuppLinearCombination (T v) = toLinearMapOnePoint g (finsuppLinearCombination v) := by
  let T : FpSpace p →ₗ[ZMod p] FpSpace p :=
    Finsupp.linearCombination (ZMod p) fun n => injectiveMono_2 (toLinearMapOnePoint g (coordFunctional p n))
  have key : zMod_191 ∘ₗ T = g.1.symm.toLinearMap.dualMap ∘ₗ zMod_191 := fEqG_22 fun n => by
    show finsuppLinearCombination (T (e p n)) = toLinearMapOnePoint g (finsuppLinearCombination (e p n))
    have hT : T (e p n) = injectiveMono_2 (toLinearMapOnePoint g (coordFunctional p n)) := by
      simp only [T, e, Finsupp.linearCombination_single, one_smul]
    rw [hT, injectiveMonoIdentity_3 ((eventuallyGtAtTopMono n).toLinearMapOnePoint g), finsuppLapplyIdentity_3]
  exact ⟨T, fun v => LinearMap.congr_fun key v⟩
theorem supportMonomialBound : ∃ τ : eventuallyFixingGL p →* eventuallyFixingGL p, ∀ g u, toLinearMapOnePoint (τ g) (finsuppLinearCombination u) = finsuppLinearCombination (g.1 u) := by
  choose T hT using fun g : eventuallyFixingGL p => existsZMod_6 g
  have hInjectiveIdentity_2 : ∀ g v w, finsuppLinearCombination v = toLinearMapOnePoint g (finsuppLinearCombination w) → T g w = v := fun g v w h =>
    injectiveInProof_152 ((hT g w).trans h.symm)
  have hmul : ∀ g h v, T (g * h) v = T g (T h v) := fun g h v =>
    hInjectiveIdentity_2 _ _ _ (by rw [hT, hT, mulIdentity_586])
  have honeImpl : ∀ v, T 1 v = v := fun v => hInjectiveIdentity_2 1 v v (LinearMap.ext fun _ => rfl)
  let E : eventuallyFixingGL p → (FpSpace p ≃ₗ[ZMod p] FpSpace p) := fun g => LinearEquiv.ofLinearMap (T g) (T g⁻¹)
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, ← hmul, mul_inv_cancel, honeImpl, LinearMap.id_apply])
    (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, ← hmul, inv_mul_cancel, honeImpl, LinearMap.id_apply])
  have hmem : ∀ g, E g ∈ eventuallyFixingGL p := fun g => by
    show ∀ᶠ n in atTop, T g (e p n) = e p n; filter_upwards [eventuallyFixingGL.finsuppLapplyIdentity_4 g] with n hn
    exact hInjectiveIdentity_2 _ _ _ (by rw [finsuppLapplyIdentity_3, hn])
  refine ⟨{ toFun := fun g => ⟨E g, hmem g⟩
            map_one' := Subtype.ext (LinearEquiv.ext fun v => honeImpl v)
            map_mul' := fun g h => Subtype.ext (LinearEquiv.ext fun v => hmul g h v) },
    fun g u => iffLinearEquivSymmApplyApply.2 fun w => ?_⟩
  show finsuppLinearCombination (g.1 u) (T g w) = finsuppLinearCombination u w
  rw [zModFlipEq, hT, eventuallyForallGeAtTopEq_2, LinearEquiv.symm_apply_apply, zModFlipEq]
def rankLeMinpoly (p : ℕ) [Fact p.Prime] : eventuallyFixingGL p →* eventuallyFixingGL p := supportMonomialBound.choose
theorem eventuallyForallGeAtTopEq (g : eventuallyFixingGL p) (u) : toLinearMapOnePoint (rankLeMinpoly p g) (finsuppLinearCombination u) = finsuppLinearCombination (g.1 u) :=
  supportMonomialBound.choose_spec g u
private theorem eventuallyForallGeAtTopEq_4 (g : eventuallyFixingGL p) (v) : finsuppLinearCombination ((rankLeMinpoly p g).1 v) = toLinearMapOnePoint g (finsuppLinearCombination v) := by
  refine LinearMap.ext fun w => ?_; have := iffLinearEquivSymmApplyApply.1 (eventuallyForallGeAtTopEq g (g.1.symm w)) v
  rw [LinearEquiv.apply_symm_apply] at this; rw [zModFlipEq, this, zModFlipEq, eventuallyForallGeAtTopEq_2]
private theorem primesENNRealIdentity {g h : eventuallyFixingGL p} (H : ∀ n, toLinearMapOnePoint g (coordFunctional p n) = finsuppLinearCombination (h.1 (e p n))) : rankLeMinpoly p
    g = h := by
  refine eventuallyFixingGL.fEqG_22 fun n => injectiveInProof_152 ?_; rw [eventuallyForallGeAtTopEq_4, finsuppLapplyIdentity_3, H]
theorem starEqV (g : eventuallyFixingGL p) : rankLeMinpoly p (rankLeMinpoly p g) = g := primesENNRealIdentity fun n => by rw [← finsuppLapplyIdentity_3, eventuallyForallGeAtTopEq]
theorem injectiveMonoIdentity_2 (g : eventuallyFixingGL p) {φ} (h : IsNonzeroFinitelySupported p φ) : (rankLeMinpoly p g).1 (injectiveMono_2 φ) = injectiveMono_2 (toLinearMapOnePoint g φ) :=
  injectiveInProof_152 (by rw [eventuallyForallGeAtTopEq_4, injectiveMonoIdentity_3 h, injectiveMonoIdentity_3 (h.toLinearMapOnePoint g)])
theorem rangeEq (ι : ℕ ↪ ℕ) (g : eventuallyFixingGL p) : rankLeMinpoly p (valuationEqOne_7 p ι g) = valuationEqOne_7 p ι (rankLeMinpoly p g) := by
  refine primesENNRealIdentity fun n => ?_; by_cases hn : n ∈ Set.range ι
  · obtain ⟨k, rfl⟩ := hn
    rw [← finsuppLapplyIdentity, rangeLinearEquivEq, ← zModIdentity_10, zModIdentity_22, zModIdentity_140, eventuallyForallGeAtTopEq_4, finsuppLapplyIdentity_3]
  · rw [finsuppLapplyIdentity_5 ι g hn, subgroupZModRangeEq ι _ hn, finsuppLapplyIdentity_3]
end ArithmeticProofFramework.ResidueGeometry
