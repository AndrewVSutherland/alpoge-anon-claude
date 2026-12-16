import P.PureShimuraVarieties.RootsAndWeights.LieTop

set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialClosureComplexity.R
open Matrix Complex Module PureShimura.L PureShimura.AdelicGaloisAction PureShimura.E PureShimura.LT PureShimura.E.TraceCompCommExtIffMulVecTheory
open LieAlgebra (IsSimple)
open InvariantKernel (matrixInProof_8)
open Submodule (map comap)

section
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [IsSimple ℂ 𝔤] {H : LieSubalgebra ℂ 𝔤}
theorem linearIndependentEqSpan (_ : H.IsCartanSubalgebra) : ∃ r, Nonempty (LieAlgebra.Basis (Fin r) H) := by
  classical
  have : IsAddTorsionFree 𝔤 := .of_isTorsionFree ℂ 𝔤
  obtain ⟨ι, _, ⟨b⟩⟩ : ∃ (ι : Type) (_ : Fintype ι), Nonempty (LieAlgebra.Basis ι H) := ⟨_, inferInstance,
    (LieAlgebra.exists_basis_of_base (LieAlgebra.IsKilling.rootSystem H).nonempty_base.some).nonempty⟩
  have g := (Fintype.equivFin ι).symm
  exact ⟨_, ⟨⟨b.A.submatrix g g, b.h ∘ g, b.e ∘ g, b.f ∘ g, by rw [g.surjective.range_comp]; exact b.5, by
    rw [g.surjective.range_comp, g.surjective.range_comp]; exact b.6, b.7.comp g g.injective, nondegenerate_of_det_ne_zero (by
      rw [det_submatrix_equiv_self]; exact b.8.det_ne_zero), fun _ => b.9 _, fun _ _ => b.10 _ _, fun _ _ => b.11 _ _,
    fun _ _ => b.12 _ _, fun _ _ d => b.13 _ _ (g.injective.ne d)⟩⟩⟩
theorem linearIndependentMemSubmodule (a : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) (a' : ∀ y, (∀ x ∈ H, ⁅x, ⁅x, y⁆⁆ = 0) → y ∈ H) :
    ∃ r, Nonempty (LieAlgebra.Basis (Fin r) H) :=
  have : IsLieAbelian H := ⟨fun x y => Subtype.ext (a _ x.2 _ y.2)⟩
  linearIndependentEqSpan ⟨inferInstance, le_antisymm (fun y m => a' y fun x k =>
    a x k _ ((LieSubalgebra.mem_normalizer_iff' H y).1 m x k)) H.le_normalizer⟩
theorem xMemSpan {r : ℕ} (b : LieAlgebra.Basis (Fin r) H) (s : b.A.IsSymm) {x y : 𝔤} (h : ∀ t : H, (∃ z : ℂ, ⁅t.1, x⁆ = z • x) ∧
    ∃ z : ℂ, ⁅t.1, y⁆ = z • y) (u : x ∉ H) (v : ⁅x, y⁆ ∉ H) : ⁅x, ⁅x, y⁆⁆ = 0 := by_contra fun d => by
  obtain ⟨J, _, B, w, W⟩ := existsBasisSubmodule b
  obtain ⟨N, matrixInProof⟩ := existsPosNeIff (isCartanSubalgebraIsAddTorsionFree b) s
  let P := fun (y : 𝔤) (v : Fin r → ℤ) => ∀ t : H, ⁅t.1, y⁆ = (∑ k, v k * b.baseSupp k t) • y
  have ex : ∀ y ≠ 0, ∃ j, B.repr y j ≠ 0 := fun y n => Finsupp.ne_iff.1 ((map_ne_zero_iff _ B.repr.injective).2 n)
  have p0 : ∀ y ≠ 0, (∀ t : H, ∃ z : ℂ, ⁅t.1, y⁆ = z • y) → ∃ v, P y v := fun y n k => (ex y n).elim fun j m =>
    ⟨w j, fun t => (k t).elim fun z e => W.submoduleEqTop e m ▸ e⟩
  have p1 : ∀ {y y' v v'}, P y v → P y' v' → P ⁅y, y'⁆ (v + v') := fun a a' t => by
    simp only [leibniz_lie t.1, a t, a' t, smul_lie, lie_smul, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, add_smul]
  have p2 : ∀ {y v}, P y v → y ≠ 0 → v ⬝ᵥ b.A *ᵥ v ≤ 2 ∧ (y ∉ H → v ⬝ᵥ b.A *ᵥ v = 2) := fun {y v} a n => by
    obtain ⟨j, m⟩ := ex y n
    by_cases z : v = 0
    · exact ⟨by simp [z], fun k => absurd (coeffMemE (W := H.toSubmodule) B fun j m => W.tor j ((W.wt a m).trans z)) k⟩
    · exact have := matrixInProof.nonnegativeTransEqEq (W.wt a m ▸ W.rtImpl j (W.wt a m ▸ z) :); ⟨this.le, fun _ => this⟩
  have n1 : x ≠ 0 := fun e => u (e ▸ zero_mem H)
  have n2Impl : y ≠ 0 := fun e => d (by simp [e])
  obtain ⟨p, a⟩ := p0 x n1 fun t => (h t).1
  obtain ⟨q, a'⟩ := p0 y n2Impl fun t => (h t).2
  have q1Impl := (p2 a n1).2 u
  have q2Impl := (p2 a' n2Impl).1
  have q3Impl := (p2 (p1 a a') fun e => v (e ▸ zero_mem H)).2 v
  have q4Impl := (p2 (p1 a (p1 a a')) d).1
  simp only [mulVec_add, add_dotProduct, dotProduct_add] at q3Impl q4Impl
  omega
end

variable {n : ℕ} {L : LieLattice n} {S T T₀ : Submodule ℂ (MatrixMvPolynomialCondition n ℂ)} {e ε : FlipCondition n ℂ}
theorem SubringCoeffCondition.top (s : SubringCoeffCondition L S) : SubringCoeffCondition L ⊤ := ⟨fun _ _ _ _ => trivial, fun x k a _ => by
  rw [lamNeZero_2, traceIdentity, show ad L ℂ x = 0 from ext_iff_mulVec.2 fun b => by
    rw [mulVecDotProductEq, show _ *ᵥ x = 0 from k b trivial, neg_zero, zero_mulVec], zero_mul, trace_zero],
  s.inv.imp fun _ h => ⟨h.1, fun _ _ => trivial, h.2.2⟩⟩
theorem subalgebraValuationSubring.lieSub (h : subalgebraValuationSubring L S e) (s : SubringCoeffCondition L S) : ∃ (𝔤 : Type) (_ : LieRing 𝔤) (_ : LieAlgebra ℂ 𝔤) (_ : FiniteDimensional ℂ 𝔤)
    (_ : IsSimple ℂ 𝔤) (j : 𝔤 →ₗ[ℂ] MatrixMvPolynomialCondition n ℂ) (p : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] 𝔤), (∀ x, p (j x) = x) ∧ (∀ a, j (p a) = e *ᵥ a) ∧
      ∀ x y, j ⁅x, y⁆ = colIdentity L (j x) (j y) := by
  letI := mulMemToSubmodule L ℂ
  letI := la L ℂ
  let K : LieSubalgebra ℂ (MatrixMvPolynomialCondition n ℂ) := { LinearMap.eqLocus e.mulVecLin LinearMap.id with
    lie_mem' := fun {a b} (u : e *ᵥ a = a) v => h.colLeSpan a (u ▸ h.le a) b v }
  obtain ⟨x, x1, x2Impl⟩ := h.ex
  refine ⟨K, _, _, inferInstance, ⟨fun I => or_iff_not_imp_left.2 fun d => eq_top_iff.2 fun b _ => ?_, fun a => x2Impl (h.xEqZero_6 s x1
    fun b u => congrArg Subtype.val (a.trivial ⟨b, u⟩ ⟨x, x1⟩))⟩, K.incl.toLinearMap, e.mulVecLin.codRestrict K.toSubmodule h.eeImpl,
    fun x => Subtype.ext x.2, fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨z, z1Impl, z2Impl⟩ := (Submodule.ne_bot_iff I.toSubmodule).1 (mt (LieSubmodule.toSubmodule_eq_bot I).1 d)
  obtain ⟨c, c1, c2⟩ := h.min (I.toSubmodule.map K.incl.toLinearMap) (fun a u _ ⟨c, v, w⟩ t => ⟨⁅(⟨_, h.eeImpl a⟩ : K), c⁆,
    I.lie_mem v, (congrArg (colIdentity L _) w).trans (h.arithmeticActionImpl s (s.sub a u) t).symm⟩) z ⟨z, z1Impl, rfl⟩ z.2 (fun d => z2Impl (Subtype.ext d)) b
  exact (Subtype.ext (c2.trans b.2) : c = b) ▸ c1
variable (L S T) in
def MvPolynomialTotalDegreeCondition : Prop := (∀ t ∈ T, (∀ b ∈ S, colIdentity L t b ∈ S) ∧ ∀ t' ∈ T, colIdentity L t t' = 0) ∧ ∀ z ∈ S, (∀ t ∈ T, colIdentity L t (colIdentity L t z) = 0) → z ∈ T
theorem subalgebraValuationSubring.tor (h : subalgebraValuationSubring L S e) (s : SubringCoeffCondition L S) (c : MvPolynomialTotalDegreeCondition L S T) : ∀ t ∈ T, e *ᵥ t ∈ T := fun t u => c.2 _ (h.le t) fun a v => by
  rw [← h.specIdentity_2 s (c.1 a v).1, (c.1 a v).2 t u, mulVec_zero, colIdentity, mulVec_zero]
theorem subalgebraValuationSubring.linearIndependentMemSubmodule (h : subalgebraValuationSubring L S e) (s : SubringCoeffCondition L S) (c : MvPolynomialTotalDegreeCondition L S T) : ∃ (𝔤 : Type) (_ : LieRing 𝔤) (_ : LieAlgebra ℂ 𝔤)
    (_ : FiniteDimensional ℂ 𝔤) (_ : IsSimple ℂ 𝔤) (j : 𝔤 →ₗ[ℂ] MatrixMvPolynomialCondition n ℂ) (p : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] 𝔤) (H : LieSubalgebra ℂ 𝔤) (r : ℕ)
    (_ : LieAlgebra.Basis (Fin r) H), (∀ x, p (j x) = x) ∧ (∀ a, j (p a) = e *ᵥ a) ∧ (∀ x, e *ᵥ j x = j x) ∧
      (∀ x, x ∈ H ↔ j x ∈ T) ∧ ∀ a, (∀ b ∈ S, colIdentity L a b ∈ S) → ∀ y, j ⁅p a, y⁆ = colIdentity L a (j y) := by
  obtain ⟨𝔤, _, _, _, _, j, p, j1Impl, j2Impl, hValuationSubringGtPowerSeries⟩ := h.lieSub s
  have hPowerSeriesGt : ∀ x, e *ᵥ j x = j x := fun x => by rw [← j2Impl, j1Impl]
  have gcdCondition_10 : ∀ a, (∀ b ∈ S, colIdentity L a b ∈ S) → ∀ y, j ⁅p a, y⁆ = colIdentity L a (j y) := fun a u y => by rw [hValuationSubringGtPowerSeries, j2Impl, ← h.arithmeticActionImpl s u (hPowerSeriesGt y)]
  have hMulLeMulOfNonnegLeftIdentity_7 : ∀ x y, j x ∈ T → j y ∈ T → ⁅x, y⁆ = 0 := fun x y u v => by rw [← j1Impl ⁅x, y⁆, hValuationSubringGtPowerSeries, (c.1 _ u).2 _ v, map_zero]
  obtain ⟨r, ⟨b⟩⟩ := R.linearIndependentMemSubmodule (H := ⟨T.comap j, fun u v => Set.mem_of_eq_of_mem (hMulLeMulOfNonnegLeftIdentity_7 _ _ u v) (zero_mem (T.comap j))⟩)
    (fun x u y v => hMulLeMulOfNonnegLeftIdentity_7 x y u v) fun y k => c.2 _ (hPowerSeriesGt y ▸ h.le _) fun t u => by
      rw [← gcdCondition_10 t (c.1 t u).1, ← gcdCondition_10 t (c.1 t u).1, k _ (show j (p t) ∈ T from j2Impl t ▸ h.tor s c t u), map_zero]
  exact ⟨𝔤, _, _, ‹_›, ‹_›, j, p, _, r, b, j1Impl, j2Impl, hPowerSeriesGt, fun _ => Iff.rfl, gcdCondition_10⟩
variable (L) in
abbrev vAddRingChar (a : MatrixMvPolynomialCondition n ℂ) (z : ℂ) := Module.End.eigenspace (ad L ℂ a).mulVecLin z
variable (L e) in
abbrev distBound_5 := ⨅ a ∈ LinearMap.range e.mulVecLin, LinearMap.ker (ad L ℂ a).mulVecLin
theorem colIdentityIff {a y : MatrixMvPolynomialCondition n ℂ} {z : ℂ} : y ∈ vAddRingChar L a z ↔ colIdentity L a y = z • y := Module.End.mem_eigenspace_iff

theorem colIdentityEqFinrank (ty : SubalgebraEndCondition_2) (minpolyIdentity : Lie.CharZeroCardCondition) (s : SubringCoeffCondition L S) (h : subalgebraValuationSubring L S e) (h₀ : subalgebraValuationSubring L ⊤ ε) (eeImpl : ε * e = e) (c : MvPolynomialTotalDegreeCondition L ⊤ T) (c₀ : MvPolynomialTotalDegreeCondition L S T₀)
    (l : T₀ ≤ T) {m : (ℂ ≃+* ℂ) → MatrixMvPolynomialCondition n ℂ} (m1 : ∀ σ, m σ ∈ T₀ ∧ ∀ y, colIdentity L (m σ) (colIdentity L (m σ) (colIdentity L (m σ) y)) = colIdentity L (m σ) y)
    (sumLeMul : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] Matrix ι ι ℂ), (∀ a, R (e *ᵥ a) = R a) →
      (∀ a, (∀ b ∈ S, colIdentity L a b ∈ S) → ∀ b, R (colIdentity L a b) = R a * R b - R b * R a) →
      (∀ σ, ∃ X, X * X = -1 ∧ ∀ b, X * R b - R b * X = (2 * I) • R (colIdentity L (m σ) b)) → R = 0) :
    (∀ y, (∀ t ∈ T₀, e *ᵥ t = t → colIdentity L t y = 0) → y ∈ LinearMap.range e.mulVecLin ⊔ distBound_5 L e) ∧
    4 ≤ finrank ℂ ↥(LinearMap.range e.mulVecLin ⊓ T₀) ∧ ∃ σ ν, (∀ a b c, ε *ᵥ a = a → (∀ s ∈ T, (∃ z, a ∈ vAddRingChar L s z) ∧
      ∃ z, b ∈ vAddRingChar L s z) → a ∉ T → c = colIdentity L a b → c ∉ T → colIdentity L a c = 0) ∧ ν ∈ T ∧ ε *ᵥ ν = ν ∧ ⨆ i : ℤ, vAddRingChar L ν i = ⊤ ∧
      finrank ℂ ↥(distBound_5 L e ⊓ vAddRingChar L (ε *ᵥ m σ) 1) < finrank ℂ ↥(LinearMap.range e.mulVecLin ⊓ vAddRingChar L (ε *ᵥ m σ) 1) ∧
      ((ε *ᵥ m σ ∈ LinearMap.range e.mulVecLin ∧ ⨆ i : ℤ, vAddRingChar L ν (2 * i) = LinearMap.range e.mulVecLin ⊔ distBound_5 L e) ∨
        ((vAddRingChar L ν 0).map ε.mulVecLin = LinearMap.range e.mulVecLin ⊔ T.map ε.mulVecLin ∧ finrank ℂ (T.map ε.mulVecLin) ≤ 7)) := by
  obtain ⟨𝔤, _, _, _, _, j, p, H, r, b, j1Impl, j2Impl, hValuationSubringGtPowerSeries, hPowerSeriesGt, gcdCondition_10⟩ := h₀.linearIndependentMemSubmodule s.top c
  obtain ⟨𝔰, _, _, _, _, i, q, H', r', b', i1Impl, i2Impl, i3Impl, i4Impl, powBoundInProof_12⟩ := h.linearIndependentMemSubmodule s c₀
  replace gcdCondition_10 := fun a => gcdCondition_10 a fun _ _ => trivial
  have mulIdentity_23 : Function.Injective j := Function.LeftInverse.injective j1Impl
  have ii : Function.Injective i := Function.LeftInverse.injective i1Impl
  have hMulLeMulOfNonnegLeftIdentity_7 : ∀ x y, colIdentity L (j x) y = j ⁅x, p y⁆ := fun x y => by rw [← lie_skew, map_neg, gcdCondition_10, colIdentity, mulVecDotProductEq]
  have powDivisibility : ∀ a, (∀ b ∈ S, colIdentity L a b ∈ S) → ∀ y, q (colIdentity L a y) = ⁅q a, q y⁆ := fun a u y => ii (by rw [powBoundInProof_12 a u, i2Impl, i2Impl, h.specIdentity_2 s u])
  have pairIdentity : ∀ z, j (p (i z)) = i z := fun z => by rw [j2Impl, ← i3Impl, mulVec_mulVec, eeImpl]
  obtain ⟨f, f1⟩ : ∃ f : 𝔰 →ₗ⁅ℂ⁆ 𝔤, ∀ z, j (f z) = i z := ⟨⟨p.comp i, fun {x y} => mulIdentity_23 (show j (p (i _)) = j ⁅p (i x), p (i y)⁆ by
    rw [pairIdentity, gcdCondition_10, pairIdentity, ← powBoundInProof_12 _ (s.sub _ (i3Impl x ▸ h.le _)), i1Impl])⟩, pairIdentity⟩
  have singleMembership : Function.Injective f := fun x y u => ii (by rw [← f1, u, f1])
  have ac : ∀ σ, castInProof_2 f (p (m σ)) (⟨q (m σ), (i4Impl _).2 (i2Impl _ ▸ h.tor s c₀ _ (m1 σ).1)⟩ : H') := fun σ y =>
    mulIdentity_23 (by rw [gcdCondition_10, f1, f1, powBoundInProof_12 _ (c₀.1 _ (m1 σ).1).1])
  have isUnitComap : ∀ σ, LieAlgebra.ad ℂ 𝔤 (p (m σ)) ^ 3 = LieAlgebra.ad ℂ 𝔤 (p (m σ)) := fun σ => LinearMap.ext fun y =>
    mulIdentity_23 (show j ⁅_, ⁅_, ⁅_, y⁆⁆⁆ = j ⁅_, y⁆ by simp only [gcdCondition_10, (m1 σ).2])
  have k1Impl : distBound_5 L e = (commuteCast f).comap p := Submodule.ext fun y => by
    simp only [commuteCast, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.mem_ker, LieAlgebra.ad_apply, ← map_eq_zero_iff j mulIdentity_23,
      ← hMulLeMulOfNonnegLeftIdentity_7, f1]
    exact ⟨fun k z => k _ ⟨_, i3Impl z⟩, fun k _ ⟨a, u⟩ => ((i2Impl a).trans u) ▸ k (q a)⟩
  have k2Impl : LinearMap.range e.mulVecLin = f.range.toSubmodule.map j := le_antisymm (fun _ ⟨a, u⟩ =>
    ⟨_, ⟨q a, rfl⟩, (f1 _).trans ((i2Impl a).trans u)⟩) fun _ ⟨_, ⟨z, u⟩, v⟩ => ⟨i z, (i3Impl z).trans ((f1 z).symm.trans ((congrArg j u).trans v))⟩
  have k3 : ∀ A B : Submodule ℂ 𝔤, A.map j ⊔ B.comap p = (A ⊔ B).comap p := fun A B => le_antisymm (sup_le (fun _ ⟨a, u, v⟩ =>
    v ▸ Submodule.mem_comap.2 ((j1Impl a).symm ▸ Submodule.mem_sup_left u)) (Submodule.comap_mono le_sup_right)) fun y u => by
      obtain ⟨a, v, d, w, t⟩ := Submodule.mem_sup.1 (Submodule.mem_comap.1 u)
      exact Submodule.mem_sup.2 ⟨_, ⟨a, v, rfl⟩, y - j a, Submodule.mem_comap.2 (by
        rwa [map_sub, j1Impl, ← t, add_sub_cancel_left]), add_sub_cancel _ _⟩
  have k4 : ∀ x z, (Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) z).map j ≤ vAddRingChar L (j x) z ∧
      vAddRingChar L (j x) z ≤ (Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) z).comap p := fun x z =>
    ⟨fun _ ⟨y, u, v⟩ => v ▸ colIdentityIff.2 (by rw [hMulLeMulOfNonnegLeftIdentity_7, j1Impl, ← map_smul]; exact congrArg j (Module.End.mem_eigenspace_iff.1 u)),
      fun y u => Module.End.mem_eigenspace_iff.2 (by rw [← map_smul, ← colIdentityIff.1 u, hMulLeMulOfNonnegLeftIdentity_7, j1Impl]; rfl)⟩
  have k5 : ∀ x, ⨆ k : ℤ, vAddRingChar L (j x) k = (Lie.aevalEqU x).comap p := fun x => le_antisymm
    (iSup_le fun k => (k4 x k).2.trans (Submodule.comap_mono (le_iSup (fun k : ℤ => Module.End.eigenspace _ (k : ℂ)) k))) (by
      rw [← sup_bot_eq (Lie.aevalEqU x), ← k3, Lie.aevalEqU, Submodule.map_iSup]
      exact sup_le (iSup_mono fun k => (k4 x k).1) (le_iSup_of_le 0 fun y (u : p y = 0) => colIdentityIff.2 (by simp [hMulLeMulOfNonnegLeftIdentity_7, u])))
  have k6 : ∀ x, vAddRingChar L (j x) 1 = (Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) 1).map j := fun x => le_antisymm (fun y u =>
    ⟨_, (k4 x 1).2 u, by rw [← one_smul ℂ y, ← colIdentityIff.1 u, hMulLeMulOfNonnegLeftIdentity_7, j1Impl]⟩) (k4 x 1).1
  have frameInProof_6 : ∀ A B : Submodule ℂ 𝔤, A.comap p ⊓ B.map j = (A ⊓ B).map j := fun A B => Submodule.ext fun y =>
    ⟨fun ⟨u, z, v, w⟩ => ⟨z, ⟨j1Impl z ▸ w ▸ Submodule.mem_comap.1 u, v⟩, w⟩, fun ⟨z, v, w⟩ =>
      ⟨w ▸ Submodule.mem_comap.2 ((j1Impl z).symm ▸ v.1), z, v.2, w⟩⟩
  have frameInProof_7 : ∀ A : Submodule ℂ 𝔤, finrank ℂ (A.map j) = finrank ℂ A := fun A => (Submodule.equivMapOfInjective j mulIdentity_23 A).finrank_eq.symm
  have frameInProof_21 : T.map ε.mulVecLin = H.toSubmodule.map j := le_antisymm (fun _ ⟨t, u, v⟩ => ⟨p t, (hPowerSeriesGt _).2 (j2Impl t ▸ h₀.tor s.top c t u),
    (j2Impl t).trans v⟩) fun _ ⟨x, u, v⟩ => ⟨j x, (hPowerSeriesGt x).1 u, (hValuationSubringGtPowerSeries x).trans v⟩
  have n1 : ∃ x ∈ Set.range fun σ => p (m σ), x ∉ commuteCast f := by
    by_contra! k
    obtain ⟨x, x1, x2Impl⟩ := h.ex
    have := LinearMap.congr_fun (sumLeMul _ ((matrixInProof_14 L ℂ).comp e.mulVecLin) (fun a => congrArg (ad L ℂ) (h.eeImpl a)) (fun a u y =>
      (congrArg (ad L ℂ) (h.hom s u y)).trans (mulIdentity_3 _ _)) fun σ => ⟨I • 1, by simp [smul_smul], fun y => by
        rw [LinearMap.comp_apply _ _ (colIdentity L _ _), mulVecLin_apply, h.specIdentity_2 s (c₀.1 _ (m1 σ).1).1, ← i2Impl, ← f1, ← gcdCondition_10,
          LT.cenIff.1 (k _ ⟨σ, rfl⟩)]
        simp⟩) x
    exact x2Impl (h.xEqZero_6 s x1 fun y _ => by rw [colIdentity, mulVecDotProductEq, ← x1, show ad L ℂ (e *ᵥ x) = 0 from this, zero_mulVec, neg_zero])
  have n2Impl : ¬ Lie.Ab b'.A (valuationBound_9 (fun i => f (b'.e i)) (Set.range fun σ => p (m σ))) := fun a => by
    obtain ⟨t, ρ, tendstoGtAtTop, r1, r2⟩ := matrixNeMul minpolyIdentity b' a
    refine tendstoGtAtTop (LinearMap.ext fun z => i1Impl z ▸ LinearMap.congr_fun (sumLeMul t (ρ.comp q) (fun a => congrArg ρ (by rw [← i2Impl, i1Impl]))
      (fun a u y => (congrArg ρ (powDivisibility a u y)).trans (r1 _ _)) fun σ => ?_) (i z))
    obtain ⟨μ, v, -⟩ := (ac σ).min (b' := b') singleMembership (isUnitComap σ)
    exact (r2 _ μ ⟨_, ⟨σ, rfl⟩, fun k => ((ac σ).efImpl k).1.trans (by rw [v, Int.cast_smul_eq_zsmul])⟩ v).imp fun X k =>
      ⟨k.1, fun y => (k.2 _).trans (congrArg (fun z => (2 * I) • ρ z) (powDivisibility _ (c₀.1 _ (m1 σ).1).1 y).symm)⟩
  obtain ⟨t1, t2, -, t3Impl, _, ⟨σ, rfl⟩, ν, univPiFinset, ltOfLeOfNeSubAddCancel, powBoundInProof_10, submoduleIffSubalgebra⟩ := ty 𝔤 H r b 𝔰 H' r' b' f _
    (fun z => n1.elim fun x u => u.2 (LT.cenIff.2 fun y => by simp [z]))
    (fun _ ⟨z, u, v⟩ => (hPowerSeriesGt _).2 (((congrArg j v).symm.trans (f1 z)) ▸ l ((i4Impl z).1 u))) (Set.forall_mem_range.2 fun σ =>
      ⟨(hPowerSeriesGt _).2 (j2Impl _ ▸ h₀.tor s.top c _ (l (m1 σ).1)), isUnitComap σ, (LieSubalgebra.mem_normalizer_iff _ _).2 fun _ ⟨z, u⟩ =>
        ⟨_, (ac σ z).symm.trans (congrArg _ u)⟩⟩) n1 n2Impl
  refine ⟨fun y k => ?_, t2.trans ((Submodule.equivMapOfInjective i ii H'.toSubmodule).finrank_eq.trans_le (Submodule.finrank_mono
    fun _ ⟨z, u, v⟩ => v ▸ ⟨⟨_, i3Impl z⟩, (i4Impl z).1 u⟩)), σ, j ν, fun a y d u v w e' w' => ?_, (hPowerSeriesGt ν).1 univPiFinset, hValuationSubringGtPowerSeries ν, ?_, ?_,
    submoduleIffSubalgebra.imp (fun t => ⟨k2Impl.ge ⟨_, t.1, j2Impl _⟩, ?_⟩) fun t => ⟨?_, frameInProof_21 ▸ (frameInProof_7 _).trans_le t.2⟩⟩
  · rw [k1Impl, k2Impl, k3]
    exact t3Impl _ fun x u => mulIdentity_23 (by rw [← hMulLeMulOfNonnegLeftIdentity_7, f1, k _ ((i4Impl x).1 u) (i3Impl x), map_zero])
  · obtain ⟨a, rfl⟩ : ∃ x, j x = a := ⟨p a, (j2Impl a).trans u⟩
    rw [hMulLeMulOfNonnegLeftIdentity_7] at e'
    subst e'
    rw [hMulLeMulOfNonnegLeftIdentity_7, j1Impl, xMemSpan b t1 (fun t => (v _ ((hPowerSeriesGt _).1 t.2)).imp (Exists.imp fun z k => j1Impl a ▸ Module.End.mem_eigenspace_iff.1
      ((k4 _ z).2 k)) (Exists.imp fun z k => Module.End.mem_eigenspace_iff.1 ((k4 _ z).2 k))) (mt (hPowerSeriesGt _).1 w) (mt (hPowerSeriesGt _).1 w'),
      map_zero]
  · rw [k5, ltOfLeOfNeSubAddCancel, Submodule.comap_top]
  · rwa [← j2Impl, k6, k1Impl, k2Impl, frameInProof_6, ← Submodule.map_inf _ mulIdentity_23, frameInProof_7, frameInProof_7]
  · rw [k1Impl, k2Impl, k3, ← t.2, ← k5]
    refine iSup_congr fun k => Submodule.ext fun y => ?_
    rw [colIdentityIff, colIdentityIff, map_smul, colIdentity, colIdentity, matrixMapSmulEq, smul_mulVec, inv_smul_eq_iff₀ two_ne_zero, smul_smul]
  · rw [k2Impl, frameInProof_21, ← Submodule.map_sup, ← t.1, ← Module.End.eigenspace_zero]
    exact le_antisymm (fun _ ⟨y, u, v⟩ => ⟨_, (k4 ν 0).2 u, (j2Impl y).trans v⟩) fun _ ⟨y, u, v⟩ =>
      ⟨_, (k4 ν 0).1 ⟨y, u, rfl⟩, (hValuationSubringGtPowerSeries y).trans v⟩

end PureShimura.SpecialClosureComplexity.R
