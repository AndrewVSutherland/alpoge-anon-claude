import P.PadicFrobeniusMethod.WeightSupportedMatrices.GrpLoc
import P.PadicFrobeniusMethod.WeightSupportedMatrices.CoprimeInvEqRightInv
import P.PadicFrobeniusMethod.WeightSupportedMatrices.SubringCardCondition
import P.PadicFrobeniusMethod.WeightSupportedMatrices.StatementEqProofType

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix Dt
section
variable {n l : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} {Λ : ChevalleyGroups.LtImpl l} {μ : Fin l → ℤ} {R : Type} [CommRing R] {g g' : FlipCondition n R}
theorem blockTriangularIff : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g ↔ g.BlockTriangular fun i => OrderDual.toDual (H.wt i ⬝ᵥ μ) := ⟨fun h i j a => h i j a, fun h _ _ a => h a⟩
theorem AddSubgroupMonoEqZeroOfNegEqZeroOf.mul (h : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g) (h' : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g') : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (g * g') := blockTriangularIff.2 ((blockTriangularIff.1 h).mul (blockTriangularIff.1 h'))
theorem AddSubgroupMonoEqZeroOfNegEqZeroOf.fderivIdentity (h : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g) (u : IsUnit g) : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g⁻¹ :=
  haveI := u.invertible
  blockTriangularIff.2 (blockTriangular_inv_of_blockTriangular (blockTriangularIff.1 h))
theorem AddSubgroupMonoEqZeroOfNegEqZeroOf.map {R' : Type} [CommRing R'] (h : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ g) (f : R →+* R') : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (g.map f) := fun i j a =>
  (congrArg f (h i j a)).trans (map_zero f)
theorem matrixRange (u : IsUnit g) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 :=
  ⟨mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 u), nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 u)⟩
theorem map_inv' {R' : Type} [CommRing R'] (u : IsUnit g) (f : R →+* R') : g⁻¹.map f = (g.map f)⁻¹ :=
  (inv_eq_right_inv (by rw [← Matrix.map_mul, (matrixRange u).1, Matrix.map_one _ (map_zero f) (map_one f)])).symm
variable (H μ) in
def GenDirectSumSubmodulesMatrixSubCases (g g' : FlipCondition n R) : Prop := IsUnit g ∧ ∃ k, IsUnit k ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf H μ k ∧ g' = g * k
theorem GenDirectSumSubmodulesMatrixSubCases.u (h : GenDirectSumSubmodulesMatrixSubCases H μ g g') : IsUnit g' := let ⟨a, _, b, _, e⟩ := h; e ▸ a.mul b
theorem GenDirectSumSubmodulesMatrixSubCases.symm (h : GenDirectSumSubmodulesMatrixSubCases H μ g g') : GenDirectSumSubmodulesMatrixSubCases H μ g' g := let ⟨_, k, b, c, e⟩ := h
  ⟨h.u, k⁻¹, isUnit_nonsing_inv_iff.2 b, c.fderivIdentity b, by rw [e, Matrix.mul_assoc, (matrixRange b).1, Matrix.mul_one]⟩
theorem GenDirectSumSubmodulesMatrixSubCases.trans {g''} (h : GenDirectSumSubmodulesMatrixSubCases H μ g g') (h' : GenDirectSumSubmodulesMatrixSubCases H μ g' g'') : GenDirectSumSubmodulesMatrixSubCases H μ g g'' :=
  let ⟨a, k, b, c, e⟩ := h
  let ⟨_, k', b', c', e'⟩ := h'
  ⟨a, k * k', b.mul b', c.mul c', by rw [e', e, Matrix.mul_assoc]⟩
theorem GenDirectSumSubmodulesMatrixSubCases.subringLinearMap (u : IsUnit g) (u' : IsUnit g') (h : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (g⁻¹ * g')) : GenDirectSumSubmodulesMatrixSubCases H μ g g' :=
  ⟨u, _, (isUnit_nonsing_inv_iff.2 u).mul u', h, by rw [← Matrix.mul_assoc, (matrixRange u).1, Matrix.one_mul]⟩
theorem GenDirectSumSubmodulesMatrixSubCases.f (h : GenDirectSumSubmodulesMatrixSubCases H μ g g') : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (g⁻¹ * g') := by
  obtain ⟨a, k, -, c, rfl⟩ := h
  rwa [← Matrix.mul_assoc, (matrixRange a).2, Matrix.one_mul]
theorem GenDirectSumSubmodulesMatrixSubCases.left {a} (h : GenDirectSumSubmodulesMatrixSubCases H μ g g') (u : IsUnit a) : GenDirectSumSubmodulesMatrixSubCases H μ (a * g) (a * g') :=
  let ⟨b, k, c, d, e⟩ := h
  ⟨u.mul b, k, c, d, by rw [e, Matrix.mul_assoc]⟩
theorem GenDirectSumSubmodulesMatrixSubCases.map {R' : Type} [CommRing R'] (h : GenDirectSumSubmodulesMatrixSubCases H μ g g') (f : R →+* R') : GenDirectSumSubmodulesMatrixSubCases H μ (g.map f) (g'.map f) :=
  let ⟨b, k, c, d, e⟩ := h
  ⟨b.map f.mapMatrix, k.map f, c.map f.mapMatrix, d.map f, by rw [e, Matrix.map_mul]⟩
theorem mapMatrixInProof {R' : Type} [CommRing R'] {Lt : LieLattice n} (h : L.MvPolynomialIsHomogeneousCondition Lt g) (f : R →+* R') : L.MvPolynomialIsHomogeneousCondition Lt (g.map f) := fun y => by
  have e : ∀ x, (ad Lt R x).map f = ad Lt R' (f ∘ x) := fun x => Matrix.ext fun i j => by simp [ad, Matrix.sum_apply]
  rw [pi_eq_sum_univ' y, mulVec_sum, L.sumIdentity_2, L.sumIdentity_2, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := congrArg (·.map f) (h (Pi.single i 1))
  have s : f ∘ Pi.single i 1 = Pi.single i 1 := funext fun j => by simp [Pi.single_apply, apply_ite f]
  simp only [Matrix.map_mul, e, show f ∘ (g *ᵥ Pi.single i 1) = g.map f *ᵥ f ∘ Pi.single i 1 from
    funext (RingHom.map_mulVec f g _), s] at this
  rw [mulVec_smul, L.matrixMapSmulEq, L.matrixMapSmulEq, mul_smul_comm, smul_mul_assoc, this]
theorem isUnitInProof_13 (σ : ChevalleyGroups.Std H) {F : Type} [Field F] [CharZero F] {A : Subring F} {g : FlipCondition n F} (h : g ∈ ChevalleyGroups.G H Λ A) : IsUnit g :=
  IsUnit.of_mul_eq_one _ (emptyMembership σ h).2.1
theorem tendstoGtAtTop_26 {R' : Type} [CommRing R'] (φ : R →+* R') (h : g ∈ ChevalleyGroups.T H ⊤) : g.map φ ∈ ChevalleyGroups.T H ⊤ :=
  (ChevalleyGroups.maxBound fun ν u _ _ => Submonoid.mem_comap.2 ((ChevalleyGroups.mapMatrixEqUnits φ ν u).symm ▸ ChevalleyGroups.submonoidSubsetClosureMem ν trivial trivial) :
    ChevalleyGroups.T H ⊤ ≤ (ChevalleyGroups.T H ⊤).comap φ.mapMatrix) h
theorem subalgebraSubmoduleMatrix_3 (σ : ChevalleyGroups.Std H) {w t : FlipCondition n ℂ} (hw : w ∈ ChevalleyGroups.N H Λ ⊤) (ht : t ∈ ChevalleyGroups.T H ⊤) (τ : ℂ →+* ℂ) : GenDirectSumSubmodulesMatrixSubCases H μ w (t * w.map τ) := by
  obtain ⟨c, hc⟩ := ChevalleyGroups.Decompositions.existsIsUnitFactorial_3 σ
  obtain ⟨-, ω, m, -⟩ := (hc c le_rfl ℂ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit).gMemRangeFilter hw
  have u := isUnitInProof_13 σ hw.1
  refine .subringLinearMap u ((isUnitInProof_13 σ (Λ := Λ) (ChevalleyGroups.gMembership ht)).mul (u.map τ.mapMatrix)) fun i j a => ?_
  exact ChevalleyGroups.Decompositions.ProjectiveVarietiesCondition.mvPolynomialPolynomial_2 (w := ω) ((ChevalleyGroups.Decompositions.reflInProof ht).mul fun a b f => (congrArg τ (m a b f)).trans (map_zero τ)) (m.fderivIdentity (matrixRange u).1) i j
    fun e => by rw [sub_eq_zero.1 e] at a; exact a.false
theorem expIdentity_40 {Z : MatrixMvPolynomialCondition n ℂ} (h : SubmoduleCondition H μ Λ Z) : IsUnit (ex H Z) := by
  have h1 : ∀ i j, ad H.L ℂ Z i j ≠ 0 → H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ := fun i j e => by
    rw [ad, Matrix.sum_apply] at e
    obtain ⟨k, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero e
    rw [H.grImpl k j i fun z => e (by simp [z]), add_dotProduct, (h k (left_ne_zero_of_mul e)).1]
    omega
  have h2 : ∀ i j, H.wt j ⬝ᵥ μ ≤ H.wt i ⬝ᵥ μ → ex H Z i j = (1 : FlipCondition n ℂ) i j := fun i j e => by
    have a : ad H.L ℂ Z i j = 0 := by_contra fun z => (h1 i j z).not_ge e
    have b : (ad H.L ℂ Z ^ 2) i j = 0 := by
      rw [sq, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ => by_contra fun z =>
        ((h1 _ _ (left_ne_zero_of_mul z)).trans (h1 _ _ (right_ne_zero_of_mul z))).not_ge e
    simp [ex, a, b]
  have h3 : (ex H Z).BlockTriangular fun i => H.wt i ⬝ᵥ μ := fun i j a =>
    (h2 i j a.le).trans (one_apply_ne fun e => by rw [e] at a; exact a.false)
  rw [isUnit_iff_isUnit_det, h3.det, Finset.prod_eq_one fun a _ => ?_]
  · exact isUnit_one
  rw [show (ex H Z).toSquareBlock _ a = 1 from Matrix.ext fun i j => (h2 _ _ (j.2.trans i.2.symm).le).trans (by
    simp [Matrix.one_apply, Subtype.ext_iff]), det_one]
end
section
variable {p : ℕ} {e : Loc p} {Λ : ChevalleyGroups.LtImpl e.l} {b h h' : FlipCondition e.s.N e.K}
theorem toRingHomMemToSubring_2 (k : ℕ) : ∀ a ∈ e.W.toSubring, (e.σ ^ k : e.K ≃+* e.K).toRingHom a ∈ e.W.toSubring := by
  induction k with
  | zero => exact fun _ h => h
  | succ k ih => exact fun a h => pow_succ e.σ k ▸ ih _ (e.toRingHomSubtype ⟨a, h⟩).2
theorem toRingHomMemToSubring : ∀ a ∈ e.W.toSubring, e.σ.symm.toRingHom a ∈ e.W.toSubring := fun a h => (e.valuationLePow_2 _).2 (by
  refine ((e.v.fr _).1.symm.trans (congrArg e.v.ν (e.hK.1 (e.σ.symm a)).symm)).trans_le ?_
  rw [e.σ.apply_symm_apply]
  exact (e.valuationLePow_2 _).1 h)
theorem subalgebraToRingHomEq : (e.H.finrankEqSubmodule e.μ e.ϖ).map e.σ = e.H.finrankEqSubmodule e.μ e.ϖ := (ChevalleyGroups.mapMatrixEqUnits e.σ.toRingHom e.μ e.ϖ).trans
  (congrArg _ (Units.ext (show e.σ e.ϖ.1 = e.ϖ.1 by rw [e.hϖ, map_natCast])))
theorem succTwoNeZero (hb : b ∈ ChevalleyGroups.G e.H Λ ⊤) (σb : b.map e.σ = b) (x : e.Xb Λ e.μ b h) (N : ℕ) : e.Xb Λ e.μ b (e.matrixMvPolynomial_3 b N h) := by
  induction N with
  | zero => exact x
  | succ N ih =>
    obtain ⟨a, k, c, k', c', d⟩ := ih
    have m := fun {g} => subalgebraMembership (H := e.H) (Λ := Λ) (g := g) two_ne_zero.isUnit (e.σ ^ 1 : e.K ≃+* e.K).toRingHom (toRingHomMemToSubring_2 1)
    rw [pow_one] at m
    refine ⟨mul_mem hb (subalgebraMembership two_ne_zero.isUnit e.σ.toRingHom (fun _ _ => Subring.mem_top _) a), _, m c, _, m c', ?_⟩
    have := congrArg (·.map e.σ) d
    simp only [Matrix.map_mul, σb, subalgebraToRingHomEq] at this
    rw [Loc.matrixMvPolynomial_3, Matrix.mul_inv_rev, Matrix.mul_assoc _ b⁻¹, (emptyMembership e.hH.1 hb).2.2, Matrix.mul_one, Matrix.map_mul, σb,
      ← Matrix.mul_assoc]
    exact (map_inv' (isUnitInProof_13 e.hH.1 a) e.σ.toRingHom ▸ this :)
theorem subalgebraEqMul (x : e.Xb Λ e.μ b h) : ∃ h' ∈ ChevalleyGroups.G e.H Λ ⊤, e.SubalgebraToSubringCondition h h' ∧
    ∃ k ∈ ChevalleyGroups.G e.H Λ e.W.toSubring, h'⁻¹ * b * h'.map e.σ = k * e.H.finrankEqSubmodule e.μ e.ϖ := by
  obtain ⟨a, k, c, k', c', d⟩ := x
  have m := subalgebraMembership two_ne_zero.isUnit e.σ.symm.toRingHom toRingHomMemToSubring (emptyMembership e.hH.1 c').1
  refine ⟨_, mul_mem a (isEmptyOrNonemptyZeroDivLe le_rfl le_top m), ⟨_, isEmptyOrNonemptyZeroDivLe le_top le_rfl m, rfl⟩, _, mul_mem (emptyMembership e.hH.1 m).1 c, ?_⟩
  rw [Matrix.map_mul, show (k'⁻¹.map e.σ.symm.toRingHom).map e.σ = k'⁻¹ from Matrix.ext fun _ _ => e.σ.apply_symm_apply _,
    Matrix.mul_inv_rev, Matrix.mul_assoc _ h⁻¹, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ k'⁻¹, d, Matrix.mul_assoc _ k',
    (emptyMembership e.hH.1 c').2.1, Matrix.mul_one, Matrix.mul_assoc]
theorem Loc.SubalgebraToSubringCondition.symm (x : e.SubalgebraToSubringCondition h h') : e.SubalgebraToSubringCondition h' h := let ⟨k, a, b⟩ := x
  ⟨k⁻¹, (emptyMembership e.hH.1 a).1, by rw [b, Matrix.mul_assoc, (emptyMembership e.hH.1 a).2.1, Matrix.mul_one]⟩
theorem Loc.SubalgebraToSubringCondition.trans {h''} (x : e.SubalgebraToSubringCondition h h') (y : e.SubalgebraToSubringCondition h' h'') : e.SubalgebraToSubringCondition h h'' :=
  let ⟨k, a, b⟩ := x
  let ⟨k', a', b'⟩ := y
  ⟨k * k', mul_mem a a', by rw [b', b, Matrix.mul_assoc]⟩
theorem Loc.SubalgebraToSubringCondition.isHomogeneousEqMatrix {f : ℕ} (x : e.SubalgebraToSubringCondition h (h.map (e.σ ^ f : e.K ≃+* e.K))) (i : ℕ) :
    e.SubalgebraToSubringCondition h (h.map (e.σ ^ (f * i) : e.K ≃+* e.K)) := by
  induction i with
  | zero => exact ⟨1, one_mem _, (Matrix.mul_one h).symm⟩
  | succ i ih =>
    obtain ⟨k, a, b⟩ := x
    refine ih.trans ⟨_, subalgebraMembership two_ne_zero.isUnit _ (toRingHomMemToSubring_2 (f * i)) a, ?_⟩
    rw [Nat.mul_succ, pow_add]
    exact (congrArg (·.map (e.σ ^ (f * i) : e.K ≃+* e.K)) b).trans Matrix.map_mul
theorem powMemSubalgebra_2 {ϱ : FlipCondition e.s.N ℂ} (u : IsUnit ϱ) {τ : ℂ ≃+* ℂ} (x : ϱ⁻¹ * ϱ.map τ ∈ ChevalleyGroups.T e.H ⊤) (i : ℕ) :
    ϱ⁻¹ * ϱ.map (τ ^ i : ℂ ≃+* ℂ) ∈ ChevalleyGroups.T e.H ⊤ := by
  induction i with
  | zero => exact (show ϱ⁻¹ * ϱ = 1 from (matrixRange u).2).symm ▸ one_mem _
  | succ i ih =>
    have := mul_mem x (tendstoGtAtTop_26 τ.toRingHom ih)
    rw [Matrix.map_mul, map_inv' u, Matrix.mul_assoc, ← Matrix.mul_assoc (ϱ.map τ),
      show ϱ.map τ * (ϱ.map τ.toRingHom)⁻¹ = 1 from (matrixRange (u.map τ.toRingHom.mapMatrix)).1, Matrix.one_mul] at this
    rw [pow_succ']
    exact this
theorem mulLtOne {ϱ : FlipCondition e.s.N ℂ} (u : IsUnit ϱ) {j : FlipCondition e.s.N e.K} (t : e.DetTopCondition ϱ j) (s : e.S ((j - 1) ^ e.s.N)) (i) :
    e.v.ν ((ϱ⁻¹ * e.C j * ϱ) i i - 1) < 1 := by
  obtain ⟨d, hd⟩ := ChevalleyGroups.tEqDiagonal t.2
  let f := (cjImpl (matrixRange u).2 (matrixRange u).1).comp e.K.subtype.mapMatrix
  have h1 : e.C ((j - 1) ^ e.s.N) * ϱ = ϱ * diagonal ((d - 1) ^ e.s.N) := by
    rw [← diagonal_pow, show diagonal (d - 1) = diagonal d - 1 from (diagonal_sub d 1).symm, ← hd,
      show ϱ⁻¹ * e.C j * ϱ = f j from rfl, ← map_one f, ← map_sub, ← map_pow, show f _ = ϱ⁻¹ * e.C _ * ϱ from rfl,
      Matrix.mul_assoc, ← Matrix.mul_assoc, (matrixRange u).1, Matrix.one_mul]
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun k => e.w.V.valuation (ϱ k i)) ⟨i, Finset.mem_univ i⟩
  obtain ⟨k', h0⟩ := ChevalleyGroups.Decompositions.valueNeZero_27 (matrixRange u).1 i
  have h2 : 0 < e.w.V.valuation (ϱ k i) := ((Valuation.pos_iff _).2 h0).trans_le (hk k' (Finset.mem_univ _))
  have h3 : e.w.V.valuation ((e.C ((j - 1) ^ e.s.N) * ϱ) k i) < e.w.V.valuation (ϱ k i) := by
    rw [Matrix.mul_apply]
    refine Valuation.map_sum_lt _ h2.ne' fun l _ => ?_
    exact (e.w.V.valuation.map_mul _ _).trans_lt
      ((mul_le_mul_right (hk l (Finset.mem_univ _)) _).trans_lt (mul_lt_of_lt_one_left h2 (e.valuationStrictBound_2.2 (s k l))))
  rw [h1, mul_diagonal, map_mul, mul_lt_iff_lt_one_right h2, Pi.pow_apply, map_pow] at h3
  rw [hd, diagonal_apply_eq]
  exact e.valuationStrictBound_2.1 (not_le.1 fun a => h3.not_ge (one_le_pow₀ a))
end
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D C p}
theorem RelativeInequalityAt.finrankIdentity {P : Pt e} {c x h} (a : RelativeInequalityAt P c x h) (g) : RelativeInequalityAt (P.finrankIdentity g) c x (e.C g * h) := by
  obtain ⟨a1, a2, Q, ⟨d, c, α, hk, e1, e2, e3Impl⟩, k, E₀, on, e4⟩ := a
  exact ⟨a1, a2, Q.finrankIdentity g, ⟨d, c, α, hk, e1, e2, (Matrix.mul_assoc _ _ _).trans (congrArg _ e3Impl)⟩, k, E₀, on,
    (congrArg _ e4).trans (Matrix.mul_assoc _ _ _).symm⟩
theorem Eq.rfl' (P : Pt e) : Eq P P := ⟨1, Nat.coprime_one_left p, 1, botLtIdentity, (adjoinIff _).symm, by rw [matrixIdentity_22, Matrix.one_mul],
  by rw [singleIdentity_4, Matrix.mul_one]⟩
theorem matrixEqZero_59 {P : Pt e} {c x h} (a : RelativeInequalityAt P c x h) : numberFieldHeight (e.v.σ ^ 0) P P := by
  obtain ⟨i, hy, -⟩ := a.2.1.1
  refine ⟨c, x, x, h, a, a, fun _ => rfl, P.y, fun _ => 1, 1, P.E, (C.one _ hy _ _).2 ⟨1, one_mem _, by simp [arithmeticAction],
    fun _ _ i j => by simp⟩, fun M _ _ => normIff_2.2 fun q => ?_, (Matrix.one_mul P.a).symm ▸ Eq.rfl' P⟩
  rw [show matrixInProof_3.isAlgebraicIff (1 : FlipCondition D.n ℤ) = 1 from K.matrixEqOne_5, matrixIdentity_22]
  exact haPowZero (norm_nonneg _)

omit [Fact p.Prime] in
theorem pass (good : SubMembershipValuationCondition) (grp : AddSubgroupMatrixCondition) (red : SubmoduleIsHomogeneousCondition) (natIdealIdentity : SubringFinrankIdentityCondition) (selGrp : RelativeInequalityAtSubringCondition) (metricStrictBound : SubsemiringDepCondition) (natIdealIdentity_2 : ExistsSingleSubringCondition_2) (isHomogeneousEqSum : PrimesLogCondition) : PolynomialMonotoneCondition :=
    fun D C g selImpl => by
  obtain ⟨cG, hG, good⟩ := good g.tosubmoduleInProof_7
  obtain ⟨c1, -, grp⟩ := grp D C g selImpl
  obtain ⟨c2, -, red⟩ := red D C g selImpl
  obtain ⟨c3Impl, -, natIdealIdentity⟩ := natIdealIdentity D C g selImpl
  obtain ⟨ofNatCond, -, selGrp⟩ := selGrp D C g selImpl
  obtain ⟨ofNatCond_2, -, metricStrictBound⟩ := metricStrictBound D C g selImpl
  obtain ⟨dvdRflAlg, -, natIdealIdentity_2⟩ := natIdealIdentity_2 D C g selImpl
  obtain ⟨dvdRflMk, -, isHomogeneousEqSum⟩ := isHomogeneousEqSum D C g selImpl
  obtain ⟨mvPolynomialInProof, hk0Impl⟩ : ∃ mvPolynomialInProof, mvPolynomialInProof = c1 + c2 + c3Impl + ofNatCond + ofNatCond_2 + dvdRflAlg + dvdRflMk + cG + 3 := ⟨_, rfl⟩
  have hk : 0 < cG * mvPolynomialInProof := Nat.mul_pos hG (by omega)
  have le : mvPolynomialInProof ≤ cG * (cG * mvPolynomialInProof) := (Nat.le_mul_of_pos_left _ hG).trans (Nat.le_mul_of_pos_left _ hG)
  refine ⟨cG * (cG * mvPolynomialInProof), Nat.mul_pos hG hk,
    fun p hp e eg hc c₀ Y depGtSubring Λ P b γ ϱ B ⟨_, ⟨h₀, hW, _, _, m0⟩, σb, hBsInProof, cjImpl, _⟩ submoduleInProof_41 t1 t2 hB => ?_⟩
  have ddImpl := mulDivisibility (p := p) (c := cG) hk
  generalize cG * (cG * mvPolynomialInProof) = c at *
  have gi := (grp p e eg (by omega)).1 _ (.inl (.inr rfl))
  obtain ⟨-, -, addBound⟩ := red p e eg (by omega)
  obtain ⟨n1, n2Impl⟩ := natIdealIdentity p e eg (by omega)
  replace selGrp := selGrp p e eg (by omega)
  have σ := e.hH.1
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  obtain ⟨h₁, x1, sz, fx, ⟨f, pairIdentity, f1, f2, f3Impl⟩, analyticAtId, subInProof_6⟩ := good p e.toLoc (congrArg subgroupInProof_12.tosubmoduleInProof_7 eg) (by omega) Λ b ϱ B submoduleInProof_41 t1 t2 hB
  have hb : b ∈ ChevalleyGroups.G e.H Λ ⊤ := by
    obtain ⟨-, k, a, k', a', d⟩ := submoduleInProof_41
    rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at d
    exact d ▸ mul_mem (mul_mem (isEmptyOrNonemptyZeroDivLe le_rfl le_top a) (ChevalleyGroups.gMembership (ChevalleyGroups.submonoidSubsetClosureMem _ trivial trivial))) (isEmptyOrNonemptyZeroDivLe le_rfl le_top a')
  obtain ⟨Q, y⟩ := depGtSubring.ex (c * (B + 1)) P h₀ b h₁ m0 (let ⟨a, k, c, k', c', d⟩ := x1
    ⟨isEmptyOrNonemptyZeroDivLe le_top le_rfl a, k, isEmptyOrNonemptyZeroDivLe le_top le_rfl c, k', isEmptyOrNonemptyZeroDivLe le_top le_rfl c', d⟩) fun i j => by
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.mul_le_mul_right (B + 1) (show cG ≤ c by omega))
      rw [hr, pow_add, Matrix.mul_apply, Finset.mul_sum]
      exact sum_mem fun k _ => by
        rw [mul_comm (h₀⁻¹ i k), mul_mul_mul_comm]
        exact mul_mem (sz k j) (mul_mem (pow_mem (natCast_mem _ p) r) (ChevalleyGroups.aMembership_3 (e.starIdentity (by omega)) (emptyMembership σ hW).1 i k))
  obtain ⟨h'', mvPolynomialInProof_5, s1⟩ := depGtSubring.mk' _ _ _ _ _ _ m0 y
  obtain ⟨h, hΛ, s2, k, valueEqZero_52, algebraMapIdentity_6⟩ := subalgebraEqMul (succTwoNeZero hb σb x1 (c * (B + 1)))
  obtain ⟨Δ, rfl⟩ := metricStrictBound p e eg (by omega) Λ Q h'' b h mvPolynomialInProof_5 (s1.symm.trans s2) hΛ ⟨k, valueEqZero_52, algebraMapIdentity_6⟩
  obtain ⟨w, hw, subInProof_6⟩ := subInProof_6 (c * (B + 1))
  obtain ⟨z, mvPolynomialInProof_15, elimInProof_5, subringInProof_8⟩ := subInProof_6 _ hΛ s2 ⟨k, isEmptyOrNonemptyZeroDivLe le_top le_rfl valueEqZero_52, algebraMapIdentity_6⟩
  have g0Impl : (0 : ℝ) < cG := Nat.cast_pos.2 hG
  obtain ⟨Z, ev, g', hKMembership_4, instValuationSubringMax, on, fg⟩ := natIdealIdentity_2 p e eg (by omega) Λ Q Δ z (p ^ (-1 / cG : ℝ)) mvPolynomialInProof_15 (fun i =>
    le_of_pow_le_pow_left₀ hG.ne' (by positivity) (by
      rw [← Real.rpow_natCast (p ^ _), ← Real.rpow_mul p.cast_nonneg, div_mul_cancel₀ _ g0Impl.ne', Real.rpow_neg_one]; exact elimInProof_5 i))
    (by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le p1.le (by rw [le_div_iff₀ g0Impl]; linarith [(Nat.one_le_cast (α := ℝ)).2 hG]))
    (by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul p.cast_nonneg]
      refine Real.rpow_lt_rpow_of_exponent_lt p1 ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ g0Impl]
      linarith [(Nat.cast_lt (α := ℝ)).2 (show cG < p - 1 by omega)])
  have az := on.2.2.2.2.2
  have hIsUnitIdentity_9 := isUnitInProof_13 σ t1.1
  have inlInrSubmodule := isUnitInProof_13 σ on.2.2.2.2.1
  have hIsUnitIdentity_4 := ((isUnitInProof_13 σ hΛ).map e.K.subtype.mapMatrix).mul (expIdentity_40 mvPolynomialInProof_15)
  have subfieldInProof_4 : GenDirectSumSubmodulesMatrixSubCases e.H e.μ (ϱ * w) (g' * Δ.k.map fun f => (ev f).1) :=
    ((GenDirectSumSubmodulesMatrixSubCases.subringLinearMap (hIsUnitIdentity_9.mul (isUnitInProof_13 σ hw.1)) hIsUnitIdentity_4 (by rw [← Matrix.mul_assoc]; exact subringInProof_8)).trans (GenDirectSumSubmodulesMatrixSubCases.subringLinearMap inlInrSubmodule hIsUnitIdentity_4 fg).symm).trans
      ⟨inlInrSubmodule, _, Δ.iso.1.1.map (e.w.V.subtype.comp ev).mapMatrix, Δ.iso.2.1.map (e.w.V.subtype.comp ev), rfl⟩
  have hcoordEach : ∀ η ∈ e.subfieldOneMem, ∀ c x h, RelativeInequalityAt (Z.existsDetNatAbs η) c x h → GenDirectSumSubmodulesMatrixSubCases e.H e.μ h (ϱ * w) := fun η m c x h a =>
    let ⟨k, a, b, d⟩ := (addBound _ _ _ _ az).2.2.2.2 η m c x h a
    GenDirectSumSubmodulesMatrixSubCases.trans ⟨isUnit_of_mul_isUnit_left (d ▸ subfieldInProof_4.u), k, isUnitInProof_13 σ a, b, d⟩ subfieldInProof_4.symm
  have hExistsSingleIdentity : ∀ n : ℕ, γ ^ n ∈ e.subfieldOneMem ∧ γ ^ n ∈ existsSingle D p 3 := fun n => by
    have : γ ^ n ∈ existsSingle D p 3 := Nat.rec (pow_zero γ ▸ K.oneMemExistsSingle) (fun n ih => pow_succ γ n ▸ K.mulMemExistsSingle ih hBsInProof) n
    exact ⟨kMembership_2 this, this⟩
  have it : ∀ n : ℕ, ∃ Q', numberFieldHeight (e.v.σ ^ n) Q Q' ∧ Y (c * (B + 1)) (P.existsDetNatAbs (γ ^ n)) (h₁.map (e.σ ^ n : e.K ≃+* e.K)) Q' := fun n => by
    induction n with
    | zero =>
      obtain ⟨-, _, _, a, -⟩ := mvPolynomialInProof_5
      exact ⟨Q, matrixEqZero_59 a, by rw [pow_zero, pIdentity_4]; exact y⟩
    | succ n ih =>
      obtain ⟨Q', a, a'⟩ := ih
      obtain ⟨_, _, _, _, -, a2, -⟩ := id a
      have k1Impl := selGrp 1
      rw [pow_one] at k1Impl
      obtain ⟨Q'', a3⟩ := (k1Impl Q').1 _ _ _ a2
      refine ⟨Q'', ((selGrp n Q).2 _ a).2.2.2.1 _ a3, ?_⟩
      rw [pow_succ', pow_succ', ← mulIdentity_54]
      exact depGtSubring.cjImpl _ _ _ _ _ _ a' (((k1Impl P).2 _ cjImpl).2.1 _ (hExistsSingleIdentity n).1) a3
  refine ⟨f * cG, h₁, Q, Z, Δ, ⟨y, x1⟩, ⟨hKMembership_4, ev, g', on.1, on.2.1, fun i => (on.2.2.1 i).trans (Real.rpow_le_rpow_of_exponent_le p1.le ?_),
    Real.rpow_lt_one_of_one_lt_of_neg p1 (div_neg_of_neg_of_pos neg_one_lt_zero (Nat.cast_pos.2 (by omega))), on.2.2.2.2⟩,
    ⟨_, _, _, az, subfieldInProof_4.u, L.MvPolynomialIsHomogeneousCondition.mul ((intermediateFieldIff σ ℂ).lieInProof_4 on.2.2.2.2.1).2 (mapMatrixInProof Δ.iso.1.2 (e.w.V.subtype.comp ev))⟩, fun η j pp tj => ?_, Nat.mul_pos pairIdentity hG, ?_, (mul_dvd_mul f2 (dvd_mul_right _ _)).trans ddImpl, fun i => ?_⟩
  · rw [neg_div, neg_div]
    exact neg_le_neg (one_div_le_one_div_of_le g0Impl (Nat.cast_le.2 (by omega)))
  · have h1 := depGtSubring.uniq _ _ _ _ _ _ _ (depGtSubring.hk _ _ _ _ η pp.1.1 y) (depGtSubring.fr _ _ _ _ j pp.1.2.1 y) pp.1.2.2 (fx j tj (mulLtOne hIsUnitIdentity_9 tj pp.2.2))
    have h2 := (n1 _ _ ((n1 _ _ (n1 _ _ ((n1 _ _ instValuationSubringMax).2.2.1 η pp.1.1)).1).2.1 _ (.inl h1))).2.1 _ (.inl ((n1 _ _ instValuationSubringMax).2.2.2.1 j))
    obtain ⟨c', x', h', a'⟩ := (addBound _ _ _ _ az).1 η pp.1.1
    have h3 := (subalgebraSubmoduleMatrix_3 (μ := e.μ) σ hw tj.2 (RingHom.id ℂ)).left hIsUnitIdentity_9
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (matrixRange hIsUnitIdentity_9).1, Matrix.one_mul, Matrix.mul_assoc] at h3
    have h4 := ((hcoordEach η pp.1.1 _ _ _ a').trans h3).trans (subfieldInProof_4.left ((isUnitInProof_13 σ pp.1.2.1).map e.K.subtype.mapMatrix))
    exact (n1 _ _ h2).2.2.2.2 _ _ _ _ _ _ a' (az.finrankIdentity j) h4.1 h4.f
  · exact (Nat.mul_le_mul f1 (show cG ≤ p by omega)).trans (pow_succ p cG ▸ Nat.pow_le_pow_right hp.out.pos (by omega))
  · have s3Impl := f3Impl.isHomogeneousEqMatrix (cG * i)
    have t3Impl := powMemSubalgebra_2 hIsUnitIdentity_9 analyticAtId (f * i)
    rw [← pow_mul, mul_left_comm, ← mul_assoc f] at t3Impl
    rw [← mul_assoc] at s3Impl
    generalize f * cG * i = n at *
    obtain ⟨Q', a, a'⟩ := it n
    have h1 := depGtSubring.uniq _ _ _ _ _ _ _ (depGtSubring.hk _ _ _ _ _ (hExistsSingleIdentity n).1 y) a' ((n1 _ _ (n2Impl _ _ _ m0).1).2.2.1 _ (hExistsSingleIdentity n).1) s3Impl
    obtain ⟨Z', z1Impl⟩ := (selGrp n Z).1 _ _ _ az
    have h2 := (n1 _ _ ((n1 _ _ (n1 _ _ ((n1 _ _ instValuationSubringMax).2.2.1 _ (hExistsSingleIdentity n).1)).1).2.1 _ (.inl h1))).2.1 _
      (.inl ((((selGrp n Q).2 _ a).1 _ _ z1Impl).2.2 instValuationSubringMax))
    obtain ⟨c', x', h', a1⟩ := (addBound _ _ _ _ az).1 _ (hExistsSingleIdentity n).1
    obtain ⟨c₂, x₂, x₃, h₂, a2, a3, -, y', u, u', E, m, lieSubalgebraLieSpan, d₂, cd₂, α₂, k₂, e1, e2, -⟩ := z1Impl
    have h3 := (subalgebraSubmoduleMatrix_3 (μ := e.μ) σ hw t3Impl (e.v.σ ^ n : ℂ ≃+* ℂ).toRingHom).left hIsUnitIdentity_9
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (matrixRange hIsUnitIdentity_9).1, Matrix.one_mul] at h3
    have h5 := ((hcoordEach 1 gi.1 _ _ _ (by rw [pIdentity_4]; exact a2)).map (e.v.σ ^ n : ℂ ≃+* ℂ).toRingHom).symm
    rw [Matrix.map_mul] at h5
    have h4 := ((hcoordEach _ (hExistsSingleIdentity n).1 _ _ _ a1).trans h3).trans h5
    obtain ⟨d₁, cd₁, α₁, k₁, e3Impl, e4, -⟩ := (n1 _ _ h2).2.2.2.2 _ _ _ _ _ _ a1 a3 h4.1 h4.f
    have p3Impl : 3 < p := by omega
    obtain ⟨u'', cardMatrix, hUCardMatrix⟩ := isHomogeneousEqSum p e eg (by omega) n _ _ _ m
    obtain rfl : u' = u'' := aEqB_6 hp.out p3Impl fun M l => normIff_2.2 fun q =>
      (normIff_2.1 (lieSubalgebraLieSpan M l.1 l.2.2) q).symm.trans (normIff_2.1 (hUCardMatrix M l.1 l.2.2) q)
    have e5 : matrixInProof_10 p (α₁⁻¹ * α₂) * (u' * Z.a) = Z.a * γ ^ n := by
      rw [matrixIdentity_17, Matrix.mul_assoc, ← show Z'.a = matrixInProof_10 p α₂ * (u' * Z.a) from e2, e4, ← Matrix.mul_assoc, K.matrixEqOne_8 k₁, Matrix.one_mul]
      rfl
    have valuationEqOne_12 := K.mulMemExistsSingle cardMatrix hKMembership_4
    obtain ⟨γ₀, analyticAtInProof, e6⟩ := K.ratLog (K.mulApplyOfRealAdd (K.addIff k₁) k₂) (cd₁.mul_left cd₂) three_pos (K.c3Impl p3Impl) (by
      rw [← Matrix.mul_one (matrixInProof_10 p _), ← K.mulEqOne_4 p3Impl valuationEqOne_12.1, ← Matrix.mul_assoc, e5]
      exact K.mulMemExistsSingle (K.mulMemExistsSingle hKMembership_4 (hExistsSingleIdentity n).2) (K.existsSingleMembership p3Impl valuationEqOne_12))
    have e7Impl : Z.y = arithmeticAction γ₀ y' := by
      rw [← K.arithmeticActionMulIdentity, ← e6, mulIdentity_6, ← show Z'.y = matrixInProof_3.algebraicIndependentEqZero α₂ y' from e1, e3Impl, ← mulIdentity_6, K.mulEqOne_2 k₁, adjoinIff]
      rfl
    refine ⟨fun N => γ₀.1 * u N, matrixInProof_10 p (algebraMapIffMul γ₀) * u', C.mul _ (RingEquiv.refl ℂ) _ _ _ _ (fun _ => γ₀.1) m
      ((C.one _ (C.wf _ _ _ _ m).2.1 _ _).2 ⟨γ₀, analyticAtInProof, e7Impl, fun _ _ i j => by simp⟩), fun M a a' => normIff_2.2 fun q => ?_,
      by rw [← e6, Matrix.mul_assoc, e5]⟩
    rw [show matrixInProof_3.isAlgebraicIff (γ₀.1 * u M) = algebraMapIffMul γ₀ * matrixInProof_3.isAlgebraicIff (u M) from mulIdentity_7 _ _, matrixIdentity_17]
    exact (haPowZero (norm_nonneg _)).coeffMemW (normIff_2.1 (lieSubalgebraLieSpan M a a') q) (norm_nonneg _) (K.matrixInProof_127 _) lieSubalgebraLieSpan.int

end PureShimura.PadicFrobenius
