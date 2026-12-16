import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.MapInvRfl
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.XEqZero
import P.PadicFrobeniusMethod.FrobeniusLiftConnections.LagrangeIsNilpotent
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.TwoToSubring
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.Subring
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.ToSubringSubtype

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius
open Matrix Polynomial ChevalleyGroups
open ToMonoidHomUnderTheory (AddMonoidAlgebraCondition)
section
variable {n : ℕ} {Lt : LieLattice n} {F : Type} [Field F] [CharZero F]
theorem xMemN {h : MatrixMvPolynomialCondition n F} (z : ∃ t : Finset ℤ, aeval (ad Lt F h) (∏ i ∈ t, (X - C i : ℤ[X])) = 0) (N : Submodule F (MatrixMvPolynomialCondition n F))
    (k : ∀ (i : ℤ) x, ad Lt F h *ᵥ x = (i : F) • x → x ∈ N) (x : MatrixMvPolynomialCondition n F) : x ∈ N := by
  obtain ⟨t, z⟩ := z
  refine ExistsMaximalForSubEqSelfTheory.isUnitGtElim (L := Lt) (s := t) (O := {h}) (fun a m => ?_) (fun a m b m' => ?_) N
    (fun χ x w => k _ x (w h (Finset.mem_singleton_self h))) x
  · rw [Finset.mem_singleton.1 m, ExistsMaximalForSubEqSelfTheory.ValuationSubringValuationCondition, ← z, ← aeval_map_algebraMap F _ (∏ i ∈ t, (X - C i : ℤ[X])), Lagrange.nodal_eq,
      Polynomial.map_prod]
    simp
  · rw [Finset.mem_singleton.1 m, Finset.mem_singleton.1 m', L.valueEqZero_5]
    simp
theorem aEqB_13 {h : MatrixMvPolynomialCondition n F} (z : ∃ t : Finset ℤ, aeval (ad Lt F h) (∏ i ∈ t, (X - C i : ℤ[X])) = 0) {A B : FlipCondition n F}
    (k : ∀ (i : ℤ) x, ad Lt F h *ᵥ x = (i : F) • x → A *ᵥ x = B *ᵥ x) : A = B :=
  mulVec_injective (funext (xMemN z (LinearMap.eqLocus A.mulVecLin B.mulVecLin) k))
theorem submoduleMatrix_37 (u : (isKillingDistinct Lt ℚ).det ≠ 0) {y : FlipCondition n F} (a : Lie.IsUnitCondition Lt y) {z : MatrixMvPolynomialCondition n F} (c : Commute y (ad Lt F z)) : y *ᵥ z = z :=
  sub_eq_zero.1 (Jm.subringExtEqCastHom (detNeZero_4 u) (by rw [L.subIdentity, a.1.mul_right_cancel ((a.2 z).symm.trans c.eq), sub_self]))
theorem valueEqZero_1328 {E y : FlipCondition n F} (d : Fin n → ℤ) (h : (diagonal fun a => (d a : F)) * E - E * (diagonal fun a => (d a : F)) = (2 : F) • E)
    (A : ∀ x (k : ℤ), k < 0 → Commute x E → (diagonal fun a => (d a : F)) * x - x * (diagonal fun a => (d a : F)) = (k : F) • x → x = 0)
    (c : Commute y E) (a b) (lt : d a < d b) : y a b = 0 := by
  have h1 : ∀ a b, E a b = 0 ∨ d a = d b + 2 := fun a b => or_iff_not_imp_left.2 fun z => by
    have := congrFun (congrFun h a) b
    rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, mul_comm (E a b), ← sub_mul] at this
    exact_mod_cast eq_add_of_sub_eq' (mul_right_cancel₀ z this)
  have := A (.of fun i j => if d i - d j = d a - d b then y i j else 0) _ (sub_neg.2 lt) (Matrix.ext fun i j => by
    have e := congrFun (congrFun c.eq i) j
    simp only [Matrix.mul_apply, of_apply] at e ⊢
    by_cases f : d i - d j = d a - d b + 2
    · refine (Finset.sum_congr rfl fun l _ => ?_).trans (e.trans (Finset.sum_congr rfl fun l _ => ?_))
      · exact (h1 l j).elim (fun z => by simp [z]) fun z => by rw [if_pos (by omega)]
      · exact (h1 i l).elim (fun z => by simp [z]) fun z => by rw [if_pos (by omega)]
    · refine (Finset.sum_eq_zero fun l _ => ?_).trans (Finset.sum_eq_zero fun l _ => ?_).symm
      · exact (h1 l j).elim (fun z => by simp [z]) fun z => by rw [if_neg (by omega), zero_mul]
      · exact (h1 i l).elim (fun z => by simp [z]) fun z => by rw [if_neg (by omega), mul_zero]) (Matrix.ext fun i j => by
    rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, of_apply]
    split_ifs with f
    · rw [← f, Int.cast_sub, smul_eq_mul]
      ring
    · simp)
  simpa using congrFun (congrFun this a) b
theorem valuationEqOne_36 (A : Subring F) {m : ℕ} (h0 : m ≠ 0) (h : (m : F)⁻¹ ∈ A) : IsUnit (m : A) :=
  IsUnit.of_mul_eq_one ⟨_, h⟩ (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 h0)))
omit [CharZero F] in
theorem lieInProof_65 {F' : Type} [Field F'] (f : F →+* F') {g : FlipCondition n F} (h : Lie.IsUnitCondition Lt (g.map f)) : Lie.IsUnitCondition Lt g := by
  have e : ∀ x, (ad Lt F x).map f = ad Lt F' (f ∘ x) := fun x => Matrix.ext fun i j => by simp [ad, Matrix.sum_apply]
  refine ⟨(isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => ((isUnit_iff_isUnit_det _).1 h.1).ne_zero ?_),
    fun x => Matrix.map_injective f.injective ?_⟩
  · exact (f.map_det g).symm.trans (by rw [z, map_zero])
  · simp only [Matrix.map_mul, e, show f ∘ (g *ᵥ x) = g.map f *ᵥ f ∘ x from funext (RingHom.map_mulVec f g _)]
    exact h.2 _
omit [CharZero F] in
theorem SSImpl.map {F' : Type} [Field F'] (f : F →+* F') {g : FlipCondition n F} (h : SSImpl g) : SSImpl (g.map f) := by
  refine (Separable.map (f := f) h).of_dvd (minpoly.dvd _ _ ?_)
  rw [show g.map f = f.mapMatrix g from rfl, ← map_aeval_eq_aeval_map (RingHom.ext fun a => (diagonal_map (map_zero f)).symm),
    minpoly.aeval, map_zero]
variable {l : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData n l} {Λ : ChevalleyGroups.LtImpl l} {μ ν ρ : Fin l → ℤ} {O : ValuationSubring F} {ϖ : Fˣ} {g : FlipCondition n F}
omit [CharZero F] in
theorem diagonalInProof_3 (d : Fin n → F) : AddSubgroupMonoEqZeroOfNegEqZeroOf H ν (diagonal d) := blockTriangularIff.2 (blockTriangular_diagonal d)
theorem mvPolynomialIff_10 (σ : Std H) {A : Subring F} (r : ∀ a, 0 < H.wt a ⬝ᵥ ρ → 0 ≤ H.wt a ⬝ᵥ ν) (h : g ∈ mvPolynomialInProof_6 H Λ A ρ) : AddSubgroupMonoEqZeroOfNegEqZeroOf H ν g :=
  fun i j a => ((intermediateFieldIff σ F).submoduleBound_7 (C := ⟨⟨{v | 0 ≤ v ⬝ᵥ ν}, fun {x y} (a : 0 ≤ x ⬝ᵥ ν) (b : 0 ≤ y ⬝ᵥ ν) =>
    show 0 ≤ (x + y) ⬝ᵥ ν by rw [add_dotProduct]; exact add_nonneg a b⟩,
    (zero_dotProduct ν).ge⟩) (fun i _ b => r i b.2) h).2 i j fun b => a.not_ge (sub_nonneg.1 (LE.le.trans_eq b (sub_dotProduct _ _ ν)))
theorem zIdentity_37 (δ : Decompositions.StdIsUnitSepKaData H O.toSubring) (a : Lie.IsUnitCondition H.L g) (evalEqOne : ¬ SSImpl g) : ∃ k ∈ G H ⊤ O.toSubring, ∃ ν, ∃ z ≠ 0,
    (∀ y, Commute y g → AddSubgroupMonoEqZeroOfNegEqZeroOf H ν (k * y * k⁻¹)) ∧ (∀ i, (k *ᵥ z) i ≠ 0 → 0 < H.wt i ⬝ᵥ ν) ∧
    ∀ y, Lie.IsUnitCondition H.L y → Commute y g → y *ᵥ z = z := by
  have σ := δ.hasFDerivAtIdentity
  have u := (intermediateFieldIff σ ℚ).isKillingDistinct.ne_zero
  obtain ⟨s, z, h, j1Impl, j2Impl, -, -, -, -, hValuationSubringGtPowerSeries, hPowerSeriesGt, gcdCondition_10⟩ := xEqZero_19 u a
  obtain ⟨_, -, nil⟩ := onePosMvPolynomial_2 _ _ H σ
  obtain ⟨k, k1Impl, ν, k2Impl⟩ := nil ⊤ F h (eq_top_iff.2 fun x _ => xMemN j1Impl _ (fun i x b =>
    Submodule.mem_iSup_of_mem i (Module.End.mem_eigenspace_iff.2 b)) x)
  rw [valuationIdentityIdentity_5 two_ne_zero.isUnit] at k1Impl
  obtain ⟨ρ, r1, r2, -⟩ := σ.refine ν
  obtain ⟨v, v1, t, t1, k₀, k3, e⟩ := δ.matrixEqSubmodule (fun a b _ => r1 a b) k1Impl
  obtain ⟨-, i1Impl, i2Impl⟩ := emptyMembership σ k1Impl
  have hm := ((intermediateFieldIff σ F).lieInProof_4 k1Impl).2
  have f : AddSubgroupMonoEqZeroOfNegEqZeroOf H ν (v * t) := (mvPolynomialIff_10 σ r2 v1).mul (let ⟨d, b⟩ := tEqDiagonal t1; b ▸ diagonalInProof_3 d)
  have submoduleEqM : IsUnit (v * t) := isUnit_of_mul_isUnit_left (e ▸ isUnitInProof_13 σ k1Impl)
  have e0 : k₀ = (v * t)⁻¹ * k := by rw [e, ← Matrix.mul_assoc, (matrixRange submoduleEqM).2, Matrix.one_mul]
  have e1 : ad H.L F (k *ᵥ h) *ᵥ k *ᵥ z = (2 : F) • k *ᵥ z := by rw [← L.MvPolynomialIsHomogeneousCondition.colIdentity hm, j2Impl, mulVec_smul]
  have e2 : ∀ x, cjImpl i2Impl i1Impl (ad H.L F (k *ᵥ x)) = ad H.L F x := fun x => by
    rw [show cjImpl i2Impl i1Impl _ = k⁻¹ * _ * k from rfl, Matrix.mul_assoc, ← hm, ← Matrix.mul_assoc, i2Impl, Matrix.one_mul]
  refine ⟨k₀, k3, ν, z, mt hValuationSubringGtPowerSeries evalEqOne, fun y c => ?_, fun i b => ?_, fun y b c => submoduleMatrix_37 u b (hPowerSeriesGt y c)⟩
  · rw [show k₀⁻¹ = k⁻¹ * (v * t) from inv_eq_left_inv (by rw [Matrix.mul_assoc, ← e, i2Impl]), e0, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ k, Matrix.mul_assoc _ _ k⁻¹]
    refine ((f.fderivIdentity submoduleEqM).mul (valueEqZero_1328 (E := ad H.L F (k *ᵥ z)) _ (by rw [← k2Impl, ← L.mulIdentity_3, e1, L.matrixMapSmulEq]) (fun x c c0 b d => ?_)
      (L.MvPolynomialIsHomogeneousCondition.singleIdentity_3 hm i1Impl z ▸ (hPowerSeriesGt y c).map (cjImpl i1Impl i2Impl)))).mul f
    have := gcdCondition_10 (cjImpl i2Impl i1Impl x) c c0 (e2 z ▸ b.map _) (by
      rw [← e2 h, ← map_mul, ← map_mul, ← map_sub, k2Impl, d, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul])
    rw [← Matrix.one_mul x, ← Matrix.mul_one (1 * x), ← i1Impl, Matrix.mul_assoc k, ← Matrix.mul_assoc _ k, Matrix.mul_assoc k,
      show k⁻¹ * x * k = 0 from this, Matrix.mul_zero, Matrix.zero_mul]
  · rw [e0, ← mulVec_mulVec, mulVec, dotProduct] at b
    obtain ⟨j, -, b⟩ := Finset.exists_ne_zero_of_sum_ne_zero b
    have := congrFun e1 j
    rw [k2Impl, mulVec_diagonal] at this
    have h2 : H.wt j ⬝ᵥ ν = 2 := by exact_mod_cast mul_right_cancel₀ (right_ne_zero_of_mul b) this
    have := mt (f.fderivIdentity submoduleEqM i j) (left_ne_zero_of_mul b)
    omega
theorem mulMemToSubring (δ : Decompositions.StdIsUnitSepKaData H O.toSubring) (h : ϖ.1 ∈ O.toSubring) (a : g ∈ G H Λ O.toSubring) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf H ν g) :
    H.finrankEqSubmodule ν ϖ * g * H.finrankEqSubmodule (-ν) ϖ ∈ G H Λ O.toSubring := δ.int
  (mul_mem (mul_mem (gMembership (Decompositions.subringMembership_5 _ _)) (isEmptyOrNonemptyZeroDivLe le_rfl le_top a)) (gMembership (Decompositions.subringMembership_5 _ _))) fun i j => by
    rw [SubgroupZModCondition.SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, SubgroupZModCondition.SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, mul_diagonal, diagonal_mul]
    by_cases b : H.wt i ⬝ᵥ ν < H.wt j ⬝ᵥ ν
    · rw [f i j b, mul_zero, zero_mul]
      exact zero_mem _
    · rw [mul_right_comm, ← Units.val_mul, ← _root_.zpow_add]
      exact mul_mem (Decompositions.powMemA h (by rw [dotProduct_neg]; omega)) (aMembership_3 δ.two a i j)
theorem mulLePow_8 {A : Subring F} [IsLocalRing A] (γ : StdIsUnitSepData H A) (δ : Decompositions.StdIsUnitSepKaData H A) (h : ϖ.1 ∈ A)
    (hm : ∀ a ∈ IsLocalRing.maximalIdeal A, ϖ⁻¹.1 * a.1 ∈ A) (m : ∀ i, H.wt i ⬝ᵥ μ ≤ 1) (ν) (hg : AddMonoidAlgebraCondition H Λ A ϖ μ g) :
    ∃ μ', ChevalleyGroups.numberFieldHeight H Λ μ μ' ∧ ∃ k ∈ G H Λ A, AddSubgroupMonoEqZeroOfNegEqZeroOf H ν k ∧ ∃ k' ∈ G H Λ A, g = k * H.finrankEqSubmodule μ' ϖ * k' := by
  obtain ⟨_, mvPolynomialInProof, k', k2Impl, rfl⟩ := hg
  obtain ⟨k, k1Impl, rfl⟩ := Decompositions.gEqSubtype γ.two mvPolynomialInProof
  obtain ⟨ρ, r1, r2, -⟩ := γ.hasFDerivAtIdentity.refine ν
  obtain ⟨η, e1, e2, -⟩ := γ.hasFDerivAtIdentity.refine (-μ)
  obtain ⟨u, u1, s, ⟨s1, w, s2, s3Impl⟩, y, y1Impl, v, v1, y2, rfl⟩ := γ.submonoidEqMul_3 δ (fun a b _ => r1 a b) (fun a b _ => e1 a b) k1Impl
  obtain ⟨μ', hμ⟩ := Decompositions.evalIdentity_3 w μ
  obtain ⟨-, z, z1Impl, z2Impl⟩ := intermediateFieldIffIsAlgebraic_2.1 (mul_mem (Submonoid.mem_comap.1 (γ.cardEqLinearMap δ (IsLocalRing.residue A) (M := (submonoidInProof_2 H μ Λ A ϖ).comap A.subtype.mapMatrix)
    (fun i a b c d => Submonoid.mem_comap.2 (mapMatrixIdentity_3 A.subtype γ.two i c ▸ submonoidMembership_4 a b c.2 (by
      have := mul_mem (Decompositions.powMemA h (sub_nonneg.2 (m i))) (hm c ((IsLocalRing.residue_eq_zero_iff c).1 d))
      rwa [← mul_assoc, ← Units.val_mul, ← _root_.zpow_sub_one, sub_sub_cancel_left] at this)))
    (fun t a _ => evalGtLeSubmonoid (Decompositions.generalLinearGroupMembership γ.two (gMembership a))) y1Impl y2)) (mvPolynomialLeSubmonoid_2 h e2 (Decompositions.subtypeMemMvPolynomial γ.two v1)))
  refine ⟨μ', ⟨_, s3Impl, hμ⟩, _, gMembership_2 (Decompositions.subtypeMemMvPolynomial γ.two u1), mvPolynomialIff_10 γ.hasFDerivAtIdentity r2 (Decompositions.subtypeMemMvPolynomial γ.two u1), _,
    mul_mem (mul_mem (Decompositions.generalLinearGroupMembership γ.two s1) z1Impl) k2Impl, ?_⟩
  rw [mul_assoc (u * s), map_mul, map_mul, map_mul, mul_assoc (_ * A.subtype.mapMatrix s), z2Impl, ← mul_assoc, mul_assoc _ _ (H.finrankEqSubmodule μ ϖ),
    (mapMatrixInProof_4 A.subtype s2).finrankEqSubmodule hμ]
  simp only [mul_assoc]
theorem toSubringInProof_10 (γ : StdIsUnitSepData H O.toSubring) (δ : Decompositions.StdIsUnitSepKaData H O.toSubring) (d : IsNoetherianRingMaximalIdeal O ϖ) (m : ∀ i, H.wt i ⬝ᵥ μ ≤ 1)
    (w : AddMonoidAlgebraCondition H Λ O.toSubring ϖ μ g) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf H ν g) : AddMonoidAlgebraCondition H Λ O.toSubring ϖ μ (H.finrankEqSubmodule ν ϖ * g * H.finrankEqSubmodule (-ν) ϖ) := by
  obtain ⟨-, h, d⟩ := d
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨μ', c, k, k1Impl, k2Impl, k', k3, rfl⟩ := mulLePow_8 γ δ h (fun a b => by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 (d.le b)
    exact (Units.inv_mul_cancel_left ϖ r.1).symm ▸ r.2) m ν w
  obtain ⟨s, s1, s2⟩ := γ.mulIdentity_356 c
  have f' := AddSubgroupMonoEqZeroOfNegEqZeroOf.mul (g := H.finrankEqSubmodule (-μ') ϖ) (diagonalInProof_3 _) ((k2Impl.fderivIdentity (isUnitInProof_13 γ.hasFDerivAtIdentity k1Impl)).mul f)
  rw [← Matrix.mul_assoc k⁻¹, ← Matrix.mul_assoc k⁻¹, (emptyMembership γ.hasFDerivAtIdentity k1Impl).2.2, Matrix.one_mul, ← Matrix.mul_assoc, mulEqOne_24,
    Matrix.one_mul] at f'
  refine ⟨_, mul_mem (mulMemToSubring δ h k1Impl k2Impl) s1, _, mul_mem (emptyMembership γ.hasFDerivAtIdentity s1).1 (mulMemToSubring δ h k3 f'), ?_⟩
  rw [Matrix.mul_assoc _ s, s2]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc s, (emptyMembership γ.hasFDerivAtIdentity s1).2.1, Matrix.one_mul, ← Matrix.mul_assoc _ (H.finrankEqSubmodule μ' ϖ) (H.finrankEqSubmodule ν ϖ * _), singleEqMul,
    ← Matrix.mul_assoc _ (H.finrankEqSubmodule ν ϖ), singleEqMul, neg_add_cancel_comm]
end
theorem Loc.S.aevalEqU {p n : ℕ} {e : Loc p} {M : FlipCondition n e.K} (s : e.S M) {w : MatrixMvPolynomialCondition n e.K} (h : M *ᵥ w = w) : w = 0 := funext fun i => by
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun k => e.w.V.valuation (w k)) ⟨i, Finset.mem_univ i⟩
  by_contra h0
  have h2 : 0 < e.w.V.valuation (w k) := ((Valuation.pos_iff _).2 fun z => h0 (Subtype.ext z)).trans_le (hk i (Finset.mem_univ _))
  refine (congrArg (fun x : e.K => e.w.V.valuation x) (congrFun h k)).not_lt ?_
  rw [mulVec, dotProduct, AddSubmonoidClass.coe_finset_sum]
  exact Valuation.map_sum_lt _ h2.ne' fun l _ => (e.w.V.valuation.map_mul _ _).trans_lt
    ((mul_le_mul_right (hk l (Finset.mem_univ _)) _).trans_lt (mul_lt_of_lt_one_left h2 (e.valuationStrictBound_2.2 (s k l))))
def CommuteToSubringCondition : Prop := CharZeroCondition_3 fun e _ => ∀ x b j : FlipCondition e.s.N e.K, x ∈ G e.H ⊤ ⊤ → x.map e.σ = x → b.map e.σ = b → j.map e.σ = j →
  Commute b x → Commute j x → e.Xb ⊤ e.μ b 1 → j ∈ G e.H ⊤ e.W.toSubring → ¬ SSImpl x → ∃ h : ℕ → FlipCondition e.s.N e.K, ∀ i,
    (h i).map e.σ = h i ∧ e.Xb ⊤ e.μ b (h i) ∧ e.SubalgebraToSubringCondition (h i) (j * h i) ∧
    ∀ i', i < i' → ∀ g ∈ G e.H ⊤ ⊤, g.map e.σ = g → Commute g x → ¬ e.SubalgebraToSubringCondition (h i) (g * h i')
theorem evalEqSum_2 (elimBound : SubringCountableCondition) : CommuteToSubringCondition := fun s => by
  obtain ⟨c, c0, existsIsUnitFactorial⟩ := s.hH.1.existsIsUnitFactorial
  refine ⟨c, c0, fun p e mvPolynomialSubring hc x b j x1 x2Impl b2Impl j2Impl b3Impl hValuationSubringGtPowerSeries submoduleInProof_41 j1Impl evalEqOne => ?_⟩
  subst mvPolynomialSubring
  have σ := e.hH.1
  have natDegreeBound := (elimBound.2 p e).1
  have hϖ : e.ϖ.1 ∈ e.W.toSubring := natDegreeBound.2.1
  let F := RingHom.eqLocusField e.σ.toRingHom (RingHom.id _)
  have up : ∀ y : FlipCondition e.s.N e.K, y.map e.σ = y → ∃ y₀ : FlipCondition e.s.N F, y = y₀.map F.subtype := fun y h =>
    ⟨.of fun i j => ⟨y i j, congrFun (congrFun h i) j⟩, rfl⟩
  have cm : ∀ {y y' : FlipCondition e.s.N F}, Commute (y.map F.subtype) (y'.map F.subtype) → Commute y y' := fun h =>
    Matrix.map_injective F.subtype.injective (Matrix.map_mul.trans (h.eq.trans Matrix.map_mul.symm))
  have u : e.v.ν (c.factorial : ℂ)⁻¹ ≤ 1 := by
    rw [map_inv₀, e.isUnitIffEval (e.v.hp.1.coprime_iff_not_dvd.2 (mt e.v.hp.1.dvd_factorial.1 hc.not_ge)).symm, inv_one]
  obtain ⟨γ, δ⟩ := existsIsUnitFactorial c le_rfl _ (valuationEqOne_36 e.W.toSubring c.factorial_ne_zero ((e.valuationLePow_2 _).2 u))
  obtain ⟨x, rfl⟩ := up x x2Impl
  obtain ⟨k₀, mvPolynomialInProof, ν, z, z0, p1, p2, p3Impl⟩ := zIdentity_37 (O := e.W.comap F.subtype) (existsIsUnitFactorial c le_rfl _ (valuationEqOne_36
    (e.W.comap F.subtype).toSubring c.factorial_ne_zero
    ((e.valuationLePow_2 _).2 u))).2 (lieInProof_65 _ ((intermediateFieldIff σ _).lieInProof_4 x1)) (mt (SSImpl.map _) evalEqOne)
  have k1Impl : k₀.map F.subtype ∈ G e.H ⊤ e.W.toSubring := subalgebraMembership two_ne_zero.isUnit _ (fun _ h => h) mvPolynomialInProof
  have k2Impl : (k₀.map F.subtype).map e.σ = k₀.map F.subtype := Matrix.ext fun i j => (k₀ i j).2
  have q1Impl : ∀ (i : ℕ) y, y.map e.σ = y → Commute y (x.map F.subtype) →
      AddSubgroupMonoEqZeroOfNegEqZeroOf e.H ((i : ℤ) • ν) (k₀.map F.subtype * y * (k₀.map F.subtype)⁻¹) := fun i y a b => by
    obtain ⟨y, rfl⟩ := up y a
    rw [← map_inv' (isUnitInProof_13 σ mvPolynomialInProof), ← Matrix.map_mul, ← Matrix.map_mul]
    refine fun a a' f => (p1 y (cm b)).map _ a a' ?_
    rw [dotProduct_smul, dotProduct_smul] at f
    exact lt_of_mul_lt_mul_left f i.cast_nonneg
  have q2Impl : ∀ i, (k₀.map F.subtype *ᵥ F.subtype ∘ z) i ≠ 0 → 0 < e.H.wt i ⬝ᵥ ν := fun i a => p2 i fun f => a
    ((RingHom.map_mulVec _ _ _ i).symm.trans (by rw [f, map_zero]))
  generalize k₀.map F.subtype = k at k1Impl k2Impl q1Impl q2Impl
  obtain ⟨i0, i1Impl, i2Impl⟩ := emptyMembership σ k1Impl
  have lieLeNorm : ∀ ν, k⁻¹ * e.H.finrankEqSubmodule (-ν) e.ϖ * (e.H.finrankEqSubmodule ν e.ϖ * k) = 1 := fun ν => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ k, mulEqOne_24, Matrix.one_mul, i2Impl]
  have hσ : ∀ ν, (k⁻¹ * e.H.finrankEqSubmodule ν e.ϖ).map e.σ = k⁻¹ * e.H.finrankEqSubmodule ν e.ϖ := fun ν => Matrix.map_mul.trans (congrArg₂ _
    ((map_inv' (isUnitInProof_13 σ k1Impl) e.σ.toRingHom).trans (congrArg _ k2Impl)) ((mapMatrixEqUnits e.σ.toRingHom ν e.ϖ).trans
      (congrArg _ (Units.ext (show e.σ e.ϖ.1 = e.ϖ.1 by rw [e.hϖ, map_natCast])))))
  refine ⟨fun i => k⁻¹ * e.H.finrankEqSubmodule (-((i : ℤ) • ν)) e.ϖ, fun i => ⟨hσ _, ⟨mul_mem (isEmptyOrNonemptyZeroDivLe le_rfl le_top i0) (gMembership (Decompositions.subringMembership_5 _ _)), ?_⟩,
    ⟨_, mulMemToSubring δ hϖ (mul_mem (mul_mem k1Impl j1Impl) i0) (q1Impl i j j2Impl hValuationSubringGtPowerSeries), ?_⟩, fun i' lt g g1 g2 continuousLinearMapInProof ⟨r, r1, r2⟩ => z0 ?_⟩⟩
  · obtain ⟨-, a, a1, a', a2, f⟩ := submoduleInProof_41
    rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at f
    have := toSubringInProof_10 (μ := e.μ) γ δ natDegreeBound (fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; omega)
      ⟨_, mul_mem k1Impl a1, _, mul_mem a2 i0, by rw [f]; simp only [Matrix.mul_assoc]⟩ (q1Impl i b b2Impl b3Impl)
    rw [hσ, inv_eq_right_inv (lieLeNorm _)]
    simpa only [Matrix.mul_assoc] using this
  · rw [← Matrix.one_mul (j * _), ← lieLeNorm ((i : ℤ) • ν)]
    simp only [Matrix.mul_assoc]
  · obtain ⟨g, rfl⟩ := up g g2
    have h1 : g.map F.subtype *ᵥ F.subtype ∘ z = F.subtype ∘ z := funext fun a => (RingHom.map_mulVec _ _ _ a).symm.trans
      (by rw [p3Impl g (lieInProof_65 _ ((intermediateFieldIff σ _).lieInProof_4 g1)) (cm continuousLinearMapInProof)]; rfl)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt lt
    let d : Fin e.s.N → e.K := fun a => if 0 < e.H.wt a ⬝ᵥ ν then (e.ϖ ^ ((m + 1) * e.H.wt a ⬝ᵥ ν)).1 else 0
    have h2 : diagonal d *ᵥ (e.H.finrankEqSubmodule ((i : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z =
        (e.H.finrankEqSubmodule (((i + m + 1 : ℕ) : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z := funext fun a => by
      simp only [← mulVec_mulVec, SubgroupZModCondition.SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, mulVec_diagonal, d]
      split_ifs with f
      · rw [← mul_assoc, ← Units.val_mul, ← _root_.zpow_add, dotProduct_smul, dotProduct_smul]
        congr 3
        push_cast
        simp only [smul_eq_mul]
        ring
      · rw [not_not.1 (mt (q2Impl a) f), mul_zero, mul_zero, mul_zero]
    have h3 := Loc.S.aevalEqU (Loc.S.mul (aMembership_3 δ.two r1) (g' := diagonal d) fun a a' => by
      rw [diagonal_apply]
      simp only [d]
      split_ifs with f f'
      · rw [Units.val_zpow_eq_zpow_val, e.hϖ]
        refine lt_of_eq_of_lt (congrArg e.v.ν (map_zpow₀ e.K.subtype _ _)) ?_
        rw [map_zpow₀, map_natCast]
        exact zpow_lt_one₀ (e.v.ν.pos (Nat.cast_ne_zero.2 e.v.hp.1.ne_zero)) (e.valuationStrictBound_2.1 e.w.lt) (by positivity)
      all_goals simp) (w := (e.H.finrankEqSubmodule ((i : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z) (by
      rw [← mulVec_mulVec, h2, mulVec_mulVec, ← Matrix.one_mul r, ← mul_eq_one_comm.1 (lieLeNorm ((i : ℤ) • ν)), Matrix.mul_assoc _ _ r,
        ← r2, Matrix.mul_assoc, Matrix.mul_assoc (g.map _), lieLeNorm, Matrix.mul_one, ← mulVec_mulVec, h1])
    suffices F.subtype ∘ z = 0 from funext fun a => F.subtype.injective (congrFun this a)
    rw [← one_mulVec (_ ∘ z), ← lieLeNorm ((i : ℤ) • ν), ← mulVec_mulVec, h3, mulVec_zero]

end PureShimura.PadicFrobenius
