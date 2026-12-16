import P.PureShimuraVarieties.AdelicGaloisAction.StarRingAutCartanMatrix
import P.PureShimuraVarieties.AdelicGaloisAction.StarMemSInf
import P.SpecialClosureComplexity.Eigenspaces.BaseSupportEquivBaseSupp

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.Top.U
open Matrix LieAlgebra LieModule LieSubalgebra PureShimura.LT PureShimura.LT.A PureShimura.Lie

section
variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {r : ℕ}
theorem existsLieSubalgebraBasis {A : Matrix (Fin r) (Fin r) ℤ} (dA : A.det ≠ 0) (two : ∀ i, A i i = 2) {e f : Fin r → 𝔤} (e0 : ∀ i, e i ≠ 0)
    (he : ∀ i j, ⁅⁅e j, f j⁆, e i⁆ = A i j • e i) (hf : ∀ i j, ⁅⁅e j, f j⁆, f i⁆ = -A i j • f i)
    (efImpl : ∀ i j, i ≠ j → ⁅e i, f j⁆ = 0) (g : lieSpan ℂ 𝔤 (Set.range e ∪ Set.range f) = ⊤) :
    ∃ (H : LieSubalgebra ℂ 𝔤) (b : Basis (Fin r) H), b.A = A ∧ b.e = e ∧ b.f = f := by
  have li : LinearIndependent ℂ fun i => ⁅e i, f i⁆ := Fintype.linearIndependent_iff.2 fun c h => congrFun
    (eq_zero_of_mulVec_eq_zero (M := A.map (Int.cast : ℤ → ℂ)) (by rw [← Int.cast_det]; exact Int.cast_ne_zero.2 dA)
      (funext fun i => (smul_eq_zero.1 (show (∑ j, (A i j : ℂ) * c j) • e i = 0 by
        have := congrArg (fun x => ⁅x, e i⁆) h
        simp only [sum_lie, smul_lie, he, zero_lie, ← Int.cast_smul_eq_zsmul ℂ, smul_smul, ← Finset.sum_smul] at this
        simpa only [mul_comm] using this)).resolve_right (e0 i)))
  refine ⟨_, ⟨A, fun i => ⁅e i, f i⁆, e, f, rfl, g, li, nondegenerate_of_det_ne_zero dA, fun i => ⟨li.ne_zero i, rfl, ?_, ?_⟩,
    fun i j => ?_, he, hf, efImpl⟩, rfl, rfl, rfl⟩
  · rw [he, two, two_smul, two_smul]
  · rw [hf, two, neg_smul, two_smul, two_smul]
  · rw [leibniz_lie, he, hf]; simp
variable [FiniteDimensional ℂ 𝔤] [IsKilling ℂ 𝔤]
theorem isKillingInProof (K : LieIdeal ℂ 𝔤) : IsKilling ℂ K := ⟨eq_bot_iff.2 fun x a => Subtype.ext
  ((LieSubmodule.mem_bot _).1 (K.isCompl_killingCompl.inf_eq_bot.le ⟨x.2, (LieIdeal.mem_killingCompl ℂ _ _).2 fun y b => by
    have := (LieIdeal.mem_killingCompl ℂ _ _).1 a ⟨y, b⟩ trivial
    rwa [LieIdeal.killingForm_eq] at this⟩))⟩
theorem killingComplIdentity (K : LieIdeal ℂ 𝔤) : ∃ p : 𝔤 →ₗ[ℂ] 𝔤, (∀ x, p x ∈ K ∧ x - p x ∈ K.killingCompl ℂ 𝔤) ∧ (∀ x ∈ K, p x = x) ∧
    ∀ x y : 𝔤, p ⁅x, y⁆ = ⁅x, p y⁆ := by
  have c := LieSubmodule.isCompl_toSubmodule.2 K.isCompl_killingCompl
  have a : ∀ x ∈ K, Submodule.projection _ _ c x = x := fun x h => Submodule.projection_apply_left c ⟨x, h⟩
  have b : ∀ x, Submodule.projection _ _ c x ∈ K ∧ x - Submodule.projection _ _ c x ∈ K.killingCompl ℂ 𝔤 := fun x =>
    ⟨Submodule.projection_apply_mem c x, (Submodule.projection_apply_eq_zero_iff c).1 (by
      rw [map_sub, a _ (Submodule.projection_apply_mem c x), sub_self])⟩
  refine ⟨_, b, a, fun x y => ?_⟩
  rw [← a _ (K.lie_mem (b y).1), ← sub_eq_zero, ← map_sub, ← lie_sub]
  exact (Submodule.projection_apply_eq_zero_iff c).2 (LieSubmodule.lie_mem _ (b y).2)
theorem isSimpleInProof {H : LieSubalgebra ℂ 𝔤} (b : Basis (Fin r) H) (tendstoGtAtTop : 0 < r) (two : ∀ i, b.A i i = 2)
    (con : ∀ S : Set (Fin r), S.Nonempty → (∀ i ∈ S, ∀ j, b.A i j ≠ 0 → j ∈ S) → S = Set.univ) : IsSimple ℂ 𝔤 := by
  have h : ∀ (K : LieIdeal ℂ 𝔤) i, b.e i ∈ K → b.h i ∈ K := fun K i a => (b.sl2 i).lie_e_f ▸ lie_mem_left ℂ 𝔤 K _ _ a
  have z : ∀ (K : LieIdeal ℂ 𝔤) (c : ℤ) x, c ≠ 0 → c • x ∈ K → x ∈ K := fun K c x a m =>
    (K.toSubmodule.smul_mem_iff (Int.cast_ne_zero (α := ℂ).2 a)).1 (by rwa [Int.cast_smul_eq_zsmul])
  have t : ∀ K : LieIdeal ℂ 𝔤, (∀ i, b.e i ∈ K) → K = ⊤ := fun K a => eq_top_iff.2 fun x _ =>
    lieSpan_le (K := K.toLieSubalgebra).2 (Set.union_subset (Set.range_subset_iff.2 a) (Set.range_subset_iff.2 fun i =>
      z K (-b.A i i) _ (by rw [two]; decide) (b.lie_h_f i i ▸ lie_mem_left ℂ 𝔤 K _ _ (h K i (a i)))))
      (b.span_ef.ge trivial)
  refine ⟨fun K => or_iff_not_imp_right.2 fun k => ?_, fun a => (b.sl2 ⟨0, tendstoGtAtTop⟩).h_ne_zero
    ((b.sl2 _).lie_e_f.symm.trans (trivial_lie_zero _ _ _ _))⟩
  have s := con {i | b.e i ∉ K} (not_forall.1 (mt (t K) k)) fun i a j d m =>
    a (z K _ _ d (b.lie_h_e i j ▸ lie_mem_left ℂ 𝔤 K _ _ (h K j m)))
  obtain ⟨p, p1, -, p3Impl⟩ := killingComplIdentity K
  refine eq_bot_of_isCompl_top (t _ (fun i => ?_) ▸ K.isCompl_killingCompl)
  obtain ⟨c, e⟩ := yIdentity_42 b (i := i) (y := p (b.e i)) fun x => by
    rw [← p3Impl, ← map_smul, b.baseSupp_apply_smul_e]; rfl
  have c0 : c = 0 := by_contra fun c0 => (s.ge trivial : b.e i ∉ K) ((K.toSubmodule.smul_mem_iff c0).1 (e ▸ (p1 _).1))
  simpa [← e, c0] using (p1 (b.e i)).2
end

variable {n r : ℕ} {L : LieLattice n} {J : MatrixMvPolynomialCondition n ℝ} {E : dualNumber} {A : Matrix (Fin r) (Fin r) ℤ} (P : IntermediateFieldMatrixSubmoduleData L J E A ⊤) (hJImpl : J ∈ pts L)
theorem integralBoundEqTop (x : MatrixMvPolynomialCondition n ℂ) : x ∈ integralBound ⊤ := PureShimura.L.toCMemIntegralBound.2 fun _ => trivial
theorem detNeZero_3 (h : TwoNegPosLieSubalgebraData A) : A.det ≠ 0 := fun z => by
  obtain ⟨d, -, p⟩ := h.pos
  have := p.det_pos
  rw [det_mul, z, zero_mul] at this
  exact this.false
include P hJImpl
theorem isPullbackSpec : ∃ (𝔤 : Type) (_ : LieRing 𝔤) (_ : LieAlgebra ℂ 𝔤) (_ : FiniteDimensional ℂ 𝔤) (_ : IsSimple ℂ 𝔤) (_ : IsKilling ℂ 𝔤)
    (H : LieSubalgebra ℂ 𝔤) (b : Basis (Fin r) H) (j : 𝔤 →ₗ[ℂ] MatrixMvPolynomialCondition n ℂ) (p : FlipCondition n ℂ), b.A = A ∧ Function.Injective j ∧
    (∀ x y, j ⁅x, y⁆ = B L (j x) (j y)) ∧ (∀ i, j (b.e i) = P.e i ∧ j (b.f i) = P.f i) ∧ LinearMap.range j = submoduleInProof_24 L P.e P.f ∧
    (∀ x, p *ᵥ x ∈ submoduleInProof_24 L P.e P.f ∧ p * PureShimura.ad L ℂ x = PureShimura.ad L ℂ x * p) ∧ ∀ x ∈ submoduleInProof_24 L P.e P.f, p *ᵥ x = x := by
  letI := mulMemToSubmodule L ℂ
  letI := la L ℂ
  have := letIInProof_2 L ℂ hJImpl
  let K : LieIdeal ℂ (MatrixMvPolynomialCondition n ℂ) := { submoduleInProof_24 L P.e P.f with lie_mem := fun h => colLeSpan P (integralBoundEqTop _) h }
  have := isKillingInProof K
  have t := triImpl P
  obtain ⟨H, b, b1Impl, b2Impl, b3Impl⟩ := existsLieSubalgebraBasis (𝔤 := K) (detNeZero_3 P.aevalIff_3.1) P.aevalIff_3.1.two (e := fun i => ⟨P.e i, submoduleMembership_5 i⟩)
    (f := fun i => ⟨P.f i, submoduleMembership_9 i⟩) (fun i z => t.e0 i (congrArg Subtype.val z)) (fun i j => Subtype.ext (P.rel i j).1)
    (fun i j => Subtype.ext ((t.relIndexIdentity i j).trans (by rw [← Int.cast_neg, Int.cast_smul_eq_zsmul]; rfl)))
    (fun i j d => Subtype.ext (t.efImpl i j d)) (eq_top_iff.2 fun x _ => by
      obtain ⟨y, a, e⟩ := powBoundInProof_71 (W := (LieSubalgebra.map K.incl (lieSpan ℂ K (Set.range (fun i => ⟨P.e i, submoduleMembership_5 i⟩) ∪
        Set.range fun i => ⟨P.f i, submoduleMembership_9 i⟩))).toSubmodule) (fun _ a _ b => LieSubalgebra.lie_mem _ a b)
        (fun i => ⟨⟨_, subset_lieSpan (.inl ⟨i, rfl⟩), rfl⟩, _, subset_lieSpan (.inr ⟨i, rfl⟩), rfl⟩) x.2
      exact (Subtype.ext e : y = x) ▸ a)
  obtain ⟨p, p1, p2, p3Impl⟩ := killingComplIdentity K
  refine ⟨K, _, _, inferInstance, isSimpleInProof b P.aevalIff_3.2 (b1Impl ▸ P.aevalIff_3.1.two) (b1Impl ▸ P.aevalIff_3.1.con), this, H, b, K.incl.toLinearMap,
    LinearMap.toMatrix' p, b1Impl, Subtype.val_injective, fun _ _ => rfl, fun i => by rw [b2Impl, b3Impl]; exact ⟨rfl, rfl⟩,
    Submodule.range_subtype _, fun x => ⟨?_, ext_of_mulVec_single fun i => ?_⟩, fun x a => ?_⟩ <;>
    simp only [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  exacts [(p1 x).1, p3Impl _ _, p2 x a]
theorem xEqZero_4 {x : MatrixMvPolynomialCondition n ℂ} (h : ∀ σ i, B L x (S σ (P.e i)) = 0) : x = 0 :=
  PureShimura.L.xEqZero_2 hJImpl (ext_of_mulVec_single fun i => (LinearMap.mem_ker.1 (LT.A.gen P (W := LinearMap.ker (B L x)) (fun u a v b => by
    rw [LinearMap.mem_ker] at a b ⊢
    exact (evalInProof x u v).trans (by rw [a, b]; simp)) h (integralBoundEqTop _))).trans (zero_mulVec _).symm)
theorem posOfNeZeroMem : SubmoduleColIdentityCondition L := by
  refine ⟨Nat.pos_of_ne_zero fun z => (P.mem ⟨0, P.aevalIff_3.2⟩).1 (funext fun i => (Fin.cast z i).elim0), fun U h => ?_⟩
  obtain ⟨𝔤, _, _, _, _, _, H, b, j, -, -, -, j1Impl, j2Impl, hValuationSubringGtPowerSeries, -⟩ := isPullbackSpec P hJImpl
  have c : ∀ x, ∀ y ∈ integralBound U, B L x y ∈ integralBound U := fun x y a => Submodule.span_le (p := (integralBound U).comap ((B L).flip y)).2 (by
    rintro _ ⟨u, -, rfl⟩
    refine Submodule.span_le (p := (integralBound U).comap (B L (subIffIdeal ℂ u))).2 ?_ a
    rintro _ ⟨v, w, rfl⟩
    exact Submodule.subset_span ⟨_, h u v w, ((congrArg (· *ᵥ subIffIdeal ℂ v) (mvPolynomialIdentity_24 u)).trans (mvPolynomialIdentity_22 _ v)).symm⟩) (integralBoundEqTop x)
  refine (IsSimple.eq_bot_or_eq_top (R := ℂ) (L := 𝔤) { (integralBound U).comap j with
    lie_mem := fun a => (congrArg (· ∈ integralBound U) (j1Impl _ _)).mpr (c _ _ a) }).imp (fun e => eq_bot_iff.2 fun u a => ?_)
    fun e => eq_top_iff.2 fun u _ => ?_
  · have : subIffIdeal ℂ u = 0 := xEqZero_4 P hJImpl fun σ i => by
      obtain ⟨y, hy⟩ := hValuationSubringGtPowerSeries.ge (colLeSpan P (integralBoundEqTop (subIffIdeal ℂ u)) (submoduleMembership_5 i))
      have z : y = 0 := (LieSubmodule.mem_bot _).1 (e.le (show j y ∈ integralBound U by
        rw [hy, evalEqCoeff_2]; exact neg_mem (c _ _ (Submodule.subset_span ⟨u, a, rfl⟩))))
      rw [show subIffIdeal ℂ u = S σ (subIffIdeal ℂ u) from funext fun k => (map_ratCast σ _).symm, ← mulVecDotProductEq_2, ← hy, z, map_zero, map_zero]
    exact funext fun k => Rat.cast_eq_zero.1 (congrFun this k)
  · obtain ⟨φ, t⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
    have := LT.A.gen P (W := integralBound U) (fun x _ => c x) (fun σ i => PureShimura.L.toCMemIntegralBound.2 fun φ => PureShimura.L.toCMemIntegralBound.1
      ((j2Impl i).1 ▸ (e.ge trivial : j (b.e i) ∈ integralBound U)) (φ ∘ₗ σ.toAddMonoidHom.toRatLinearMap)) (integralBoundEqTop (subIffIdeal ℂ u))
    exact (congrArg (· ∈ U) (funext fun i => LinearMap.congr_fun t _)).mp (PureShimura.L.toCMemIntegralBound.1 this φ)
theorem mulDistinct_8 (cm : FiniteDimensionalStarCondition E) (F : P.FullImpl) (h : 3 ≤ Module.finrank ℚ E) :
    ∃ ω : FlipCondition n ℚ, (∀ z, ω * PureShimura.ad L ℚ z = PureShimura.ad L ℚ z * ω) ∧ ∀ q : ℚ, ω ≠ q • 1 := by
  obtain ⟨𝔤, _, _, _, _, _, H, b, j, p, -, -, -, -, -, p1, p2⟩ := isPullbackSpec P hJImpl
  by_contra! a
  choose q hq using fun φ : ℂ →ₗ[ℚ] ℚ => a (p.map φ) fun z => Matrix.ext fun i k => by
    have := congrArg φ (congrFun₂ (p1 (subIffIdeal ℂ z)).2 i k)
    simp only [mvPolynomialIdentity_24, mvPolynomialInProof_5, mul_apply, map_apply, map_sum, mul_comm (p _ _), ← Rat.smul_def, map_smul] at this
    simpa only [mul_apply, map_apply, mul_comm (φ _), smul_eq_mul] using this
  have i₀ : Fin r := ⟨0, P.aevalIff_3.2⟩
  have k₀ : Fin n := ⟨0, (posOfNeZeroMem P hJImpl).1⟩
  have e : p = p k₀ k₀ • 1 := Matrix.ext fun i k => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
    have x : φ (p i k) = _ := congrFun₂ (hq φ) i k
    have y : φ (p k₀ k₀) = _ := congrFun₂ (hq φ) k₀ k₀
    rw [map_sub, x]
    by_cases d : i = k <;> simp [y, one_apply, d])
  have o : p k₀ k₀ = 1 := smul_left_injective ℂ (P.mem i₀).1 (by
    have := p2 _ (submoduleMembership_5 i₀)
    rwa [e, smul_mulVec, one_mulVec, ← one_smul ℂ (P.e i₀), smul_smul, mul_one] at this)
  rw [o, one_smul] at e
  have := cm.1
  obtain ⟨t, t1, t2⟩ := overSpec (fun L c => (SiegelModularVarieties.F.cardinalInProof L c).1) (bot_le (a := E)) (n := 3)
    (by rwa [IntermediateField.finrank_bot, mul_one]) id
  have s : ∀ k, k = t (.refl ℂ) ∨ k = t cjImpl := fun k => by
    obtain ⟨σ, -, rfl : _ = k⟩ := t2 (.refl ℂ) k
    refine (valuationSubringInProof.starIdentity cm (σ := .refl ℂ) (ρ := σ) fun a x y => ((F σ).resolve_right (fun z => valueNeZero_22 (σ := σ) (P.mem i₀).1
      (xEqZero_4 P hJImpl fun ρ i => ?_)) a x y).symm).imp (t1 _ _) (t1 _ _)
    have := iffSubmoduleMemIInf_3.1 (valueNonneg_61 (L := L) (W := ⊥) (x := S σ (P.e i₀)) (fun v _ w (c : w = 0) => by rw [c, map_zero]; rfl) (z i₀)) _
      (p1 (S ρ (P.e i))).1
    rwa [e, one_mulVec] at this
  revert s
  generalize t (.refl ℂ) = x, t cjImpl = y
  revert x y
  decide
end PureShimura.Top.U
