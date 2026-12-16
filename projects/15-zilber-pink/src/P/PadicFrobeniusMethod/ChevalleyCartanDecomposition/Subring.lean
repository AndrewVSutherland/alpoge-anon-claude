import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.Trans
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups
open Matrix PureShimura.L
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R]
open Decompositions (ProjectiveVarietiesCondition diagonalFMembershipDiagonal StdIsUnitSepKaData subringPadicAlgCl)
variable {K : Type} [Field K] {S S' S'' : Set ℤ} {h y v : MatrixMvPolynomialCondition n K}

variable (H h) in
def subringInProof_10 (S : Set ℤ) : Submodule K (MatrixMvPolynomialCondition n K) := .span K {v | ∃ j ∈ S, ad H.L K h *ᵥ v = (j : K) • v}
theorem polynomialIdentityEqResidue_2 {j} (a : j ∈ S) (b : ad H.L K h *ᵥ v = (j : K) • v) : v ∈ subringInProof_10 H h S := Submodule.subset_span ⟨j, a, b⟩
theorem evalLeUniv_2 {W : Submodule K (MatrixMvPolynomialCondition n K)} (e : ∀ j ∈ S, ∀ v, ad H.L K h *ᵥ v = (j : K) • v → v ∈ W) : subringInProof_10 H h S ≤ W :=
  Submodule.span_le.2 fun v ⟨j, a, b⟩ => e j a v b
theorem depMemFinsupp_2 (e : S ⊆ S') : subringInProof_10 H h S ≤ subringInProof_10 H h S' := Submodule.span_mono fun _ ⟨j, a, b⟩ => ⟨j, e a, b⟩
theorem evalIdentity_187 {M : Type} [AddCommGroup M] [Module K M] (f : MatrixMvPolynomialCondition n K →ₗ[K] MatrixMvPolynomialCondition n K →ₗ[K] M) {W : Submodule K M}
    (e : ∀ i ∈ S, ∀ j ∈ S', ∀ y v, ad H.L K h *ᵥ y = (i : K) • y → ad H.L K h *ᵥ v = (j : K) • v → f y v ∈ W)
    (hy : y ∈ subringInProof_10 H h S) (hvImpl : v ∈ subringInProof_10 H h S') : f y v ∈ W :=
  evalLeUniv_2 (W := W.comap (f.flip v)) (fun i a y b => evalLeUniv_2 (W := W.comap (f y)) (fun j c v d => e i a j c y v b d) hvImpl) hy
theorem subringMembership_26 (e : ∀ i ∈ S, ∀ j ∈ S', i + j ∈ S'') (hy : y ∈ subringInProof_10 H h S) (hvImpl : v ∈ subringInProof_10 H h S') : ad H.L K y *ᵥ v ∈ subringInProof_10 H h S'' :=
  evalIdentity_187 (mulVecBilin K K ∘ₗ matrixInProof_14 H.L K) (fun i a j b y v c d => polynomialIdentityEqResidue_2 (e i a j b) (by
    have := congrArg (· *ᵥ v) (mulIdentity_3 (L := H.L) h y)
    simp only [c, matrixMapSmulEq, smul_mulVec, sub_mulVec, ← mulVec_mulVec, d, mulVec_smul] at this
    show ad H.L K h *ᵥ ad H.L K y *ᵥ v = _ • ad H.L K y *ᵥ v
    rw [Int.cast_add, add_smul, this, sub_add_cancel])) hy hvImpl
variable [CharZero K]
theorem valueEqZero_835 (e : ∀ i ∈ S, ∀ j ∈ S', i + j ≠ 0) (hy : y ∈ subringInProof_10 H h S) (hvImpl : v ∈ subringInProof_10 H h S') : y ⬝ᵥ isKillingDistinct H.L K *ᵥ v = 0 :=
  (toLinearMap₂'_apply' _ y v).symm.trans (evalIdentity_187 (toLinearMap₂' K (isKillingDistinct H.L K)) (W := ⊥) (fun i a j b y v c d => by
    have := vecMulTransposeDotProductMulVecEq (L := H.L) h y v
    rw [c, d, mulVec_smul, smul_dotProduct, dotProduct_smul, eq_neg_iff_add_eq_zero, ← add_smul, ← Int.cast_add] at this
    exact (toLinearMap₂'_apply' _ y v).trans ((smul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 (e i a j b)))) hy hvImpl)
theorem subringBound_30 : ∃ N : ℕ, ∀ S, subringInProof_10 H h S ≤ subringInProof_10 H h (S ∩ Set.Ioo (-N) N) := by
  obtain ⟨N, hN⟩ := (((Module.End.finite_hasEigenvalue (toLin' (ad H.L K h))).preimage (Int.cast_injective (α := K)).injOn).image Int.natAbs).bddAbove
  refine ⟨N + 1, fun S => evalLeUniv_2 fun j a v b => (em (v = 0)).elim (fun e => e ▸ zero_mem _) fun e => ?_⟩
  have := hN ⟨j, Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 b, e⟩, rfl⟩
  exact polynomialIdentityEqResidue_2 ⟨a, by push_cast; omega, by push_cast; omega⟩ b
theorem StdIsUnitSepData.aevalEqZero_2 (γ : StdIsUnitSepData H K) (t : ∀ v, v ∈ subringInProof_10 H h Set.univ) :
    ∃ k ∈ G H ⊤ (⊤ : Subring K), ∃ ν, ad H.L K (k *ᵥ h) = diagonal fun i => ((H.wt i ⬝ᵥ ν : ℤ) : K) := by
  obtain ⟨N, hN⟩ := subringBound_30 (H := H) (h := h)
  have lo : ∀ v, v ∈ subringInProof_10 H h (Set.Ici (-N)) := fun v => depMemFinsupp_2 (fun _ a => a.2.1.le) (hN _ (t v))
  have hi : ∀ j : ℤ, N ≤ j → ∀ v ∈ subringInProof_10 H h (Set.Ici j), v = 0 := fun j a v b =>
    evalLeUniv_2 (W := ⊥) (fun _ c _ _ => (c.2.2.not_ge (a.trans c.1)).elim) (hN _ b)
  have up : ∀ {z j v}, z ∈ subringInProof_10 H h (Set.Ici 1) → v ∈ subringInProof_10 H h (Set.Ici j) → ad H.L K z *ᵥ v ∈ subringInProof_10 H h (Set.Ici (j + 1)) :=
    subringMembership_26 fun i a e b => by rw [Set.mem_Ici] at *; omega
  have nlImpl : ∀ z ∈ subringInProof_10 H h (Set.Ici 1), IsNilpotent (ad H.L K z) := fun z a => ⟨N + N, Matrix.ext_of_mulVec_single fun b => by
    have : ∀ m : ℕ, ad H.L K z ^ m *ᵥ Pi.single b 1 ∈ subringInProof_10 H h (Set.Ici (-N + m)) := fun m => by
      induction m with
      | zero => simpa using lo _
      | succ m ih => rw [pow_succ', ← mulVec_mulVec, Nat.cast_succ, ← add_assoc]; exact up a ih
    rw [zero_mulVec]; exact hi _ (by push_cast; omega) _ (this _)⟩
  have sp : ∀ (j : ℤ) v, ∃ p ∈ subringInProof_10 H h (Set.Ici j), ∃ q ∈ subringInProof_10 H h (Set.Iio j), p + q = v := fun j v => Submodule.mem_sup.1
    (evalLeUniv_2 (fun i _ v b => (le_or_gt j i).elim (fun c => Submodule.mem_sup_left (polynomialIdentityEqResidue_2 (S := Set.Ici j) c b))
      fun c => Submodule.mem_sup_right (polynomialIdentityEqResidue_2 (S := Set.Iio j) c b)) (t v))
  have st : ∀ (j : ℤ), ∀ v ∈ subringInProof_10 H h (Set.Ici j), ad H.L K h *ᵥ v - (j : K) • v ∈ subringInProof_10 H h (Set.Ici (j + 1)) := fun j v a => by
    have := evalLeUniv_2 (W := (subringInProof_10 H h (Set.Ici (j + 1))).comap (ad H.L K h - (j : K) • 1).mulVecLin) (fun i b v c => by
      rw [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec, c, ← sub_smul]
      exact (eq_or_lt_of_le (Set.mem_Ici.1 b)).elim (fun e => by simp [e]) fun e =>
        Submodule.smul_mem _ _ (polynomialIdentityEqResidue_2 (Set.mem_Ici.2 (Int.add_one_le_of_lt e)) c)) a
    rwa [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec] at this
  obtain ⟨h0, d, hd, c0, d1, -⟩ := γ.idealMemAdjoin
  have r := Decompositions.baseElim (Λ := ⊤) γ.hasFDerivAtIdentity
  obtain ⟨y, y1Impl, y2⟩ := γ.subMemSubmodule_9 r nlImpl (P := subringInProof_10 H h (Set.Ici 0)) (fun v a => by
    obtain ⟨p, p1, q, q1Impl, rfl⟩ := sp 0 v
    rwa [mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 γ.isKillingDistinct) (a₁ := q) (a₂ := 0) (funext fun b => by
      obtain ⟨s, s1, z, z1Impl, e⟩ := sp 1 (Pi.single b 1)
      have := a s s1
      rw [mulVec_add, dotProduct_add, valueEqZero_835 (fun i c j f => by have : 1 ≤ i := c; have : 0 ≤ j := f; omega) s1 p1, zero_add] at this
      rw [mulVec_zero, ← single_one_dotProduct b (_ *ᵥ _), ← e, add_dotProduct, this,
        valueEqZero_835 (fun i c j f => by have : i < 1 := c; have : j < 0 := f; omega) z1Impl q1Impl, zero_add, Pi.zero_apply]), add_zero]) c0
  obtain ⟨u, u1, primrecGtUnpair⟩ := γ.valuationIdentity_10 (Λ := ⊤) (ν := 1) hd c0 (fun a f => d1 a (vNeZero f)) fun a f => y1Impl a fun b => f ⟨trivial, b⟩
  obtain ⟨u', -, wittVector, u4⟩ := γ.invInv u1
  have m := (γ.lamIff.1 u1).1
  have kroneckerMapEqTrace : ∀ v, ad H.L K y *ᵥ v = 0 → u *ᵥ v ∈ submoduleInProof_108 H K {0} := fun v a b c => (d1 b c).mul_right_eq_zero.1 (by
    rw [← mulVec_diagonal, ← hd, ← primrecGtUnpair, ← m.colIdentity, a, mulVec_zero, Pi.zero_apply])
  have s1 : ∀ v ∈ subringInProof_10 H h (Set.Ici 1), (ad H.L K y).mulVecLin v ∈ subringInProof_10 H h (Set.Ici 1) := fun v =>
    subringMembership_26 (fun i a e b => by rw [Set.mem_Ici] at *; omega) y2
  obtain ⟨⟨z, z1Impl⟩, z2Impl⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero ((ad H.L K y).mulVecLin.restrict s1)).2
    fun v a => Subtype.ext (by
      rw [← one_mulVec v.1, ← u4, ← mulVec_mulVec, γ.yEqZero_13 (kroneckerMapEqTrace v.1 (congrArg Subtype.val a)) (isNilpotentInProof_14 m wittVector (nlImpl _ v.2)), mulVec_zero]; rfl))
    ⟨ad H.L K y *ᵥ h, by rw [mulVecDotProductEq]; simpa using st 0 y y2⟩
  have c1 := kroneckerMapEqTrace (h - z) (by rw [mulVec_sub, sub_eq_zero]; exact (congrArg Subtype.val z2Impl).symm)
  obtain ⟨s, hs⟩ := γ.hasFDerivAtIdentity.existsBaseDiagonalIdentity c1
  have q : ∀ (i : ℕ) (j : ℤ), N ≤ j + i → ∀ v ∈ subringInProof_10 H h (Set.Ici j), ∀ a, (u *ᵥ v) a ≠ 0 → ∃ e : ℤ, j ≤ e ∧ (fun k => (H.wt a k : K)) ⬝ᵥ s = e := fun i => by
    induction i with
    | zero => exact fun j a v b c e => (e (by simp [hi j (by simpa using a) v b])).elim
    | succ i ih =>
      refine fun j a v b c e => (em _).elim (fun f => ⟨j, le_rfl, f⟩) fun f =>
        (ih (j + 1) (by push_cast at a; omega) _ (sub_mem (st j v b) (up z1Impl b)) c ?_).imp fun _ p => ⟨by omega, p.2⟩
      rw [sub_right_comm, ← sub_mulVec, ← subIdentity, mulVec_sub, m.colIdentity, hs, ringHomEqSupport, mulVec_smul, Pi.sub_apply, mulVec_diagonal, Pi.smul_apply,
        smul_eq_mul, ← sub_mul]
      exact mul_ne_zero (sub_ne_zero.2 f) e
  choose b hb using γ.hasFDerivAtIdentity.base.1
  choose ν _ hν using fun k => q (N + N) (-N) (by push_cast; omega) _ (lo (u' *ᵥ Pi.single (b k) 1)) (b k) (by simp [mulVec_mulVec, wittVector, -mulVec_single])
  have e : ∀ a, (fun k => (H.wt a k : K)) ⬝ᵥ s = (H.wt a ⬝ᵥ ν : ℤ) := fun a => by simp [dotProduct, ← hν, hb, Pi.single_apply]
  simp only [ringHomEqSupport, e] at hs q
  obtain ⟨w, w1Impl, w2Impl⟩ := γ.valuationIdentity_10 (Λ := ⊤) (ν := ν) (y := u *ᵥ h) hs c1 (fun a f => (Int.cast_ne_zero.2 f.2.ne').isUnit) fun a f => by
    rw [← mulVec_sub, sub_sub_cancel]
    exact by_contra fun p => let ⟨_, p1, p2⟩ := q N 1 (by omega) z z1Impl a p; f ⟨trivial, p1.trans_eq (Int.cast_injective p2).symm⟩
  exact ⟨_, mul_mem (gMembership_2 w1Impl) (gMembership_2 u1), ν, by rw [← mulVec_mulVec, w2Impl, hs]⟩
theorem onePosMvPolynomial_2 : ForAllDataCharZeroCondition := fun n l H σ => ⟨1, one_pos, fun _ K _ _ h t => by
  obtain ⟨c, -, -, hc⟩ := σ.mvPolynomialInProof_10
  have γ := hc c le_rfl K (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit
  rw [valuationIdentityIdentity_5 γ.two]
  exact γ.aevalEqZero_2 fun v => (iSup_le fun j v a => polynomialIdentityEqResidue_2 (Set.mem_univ j) (Module.End.mem_eigenspace_iff.1 a) : _ ≤ subringInProof_10 H h _)
    (t.ge Submodule.mem_top)⟩

end PureShimura.ChevalleyGroups
