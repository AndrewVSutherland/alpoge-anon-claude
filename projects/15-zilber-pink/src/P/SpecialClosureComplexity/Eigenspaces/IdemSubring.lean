import P.SpecialClosureComplexity.Eigenspaces.PadicValuationMul
import P.SpecialClosureComplexity.Eigenspaces.DetNeAlgebraMap
set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialClosureComplexity.dualNumber
open Matrix Set PureShimura.ChevalleyGroups.Jm Filter Topology
open IsNilpotent (exp)
open E (subfieldInProof_2 subringInProof_13 canonicalHeights_3)
variable {n : ℕ}
section
variable {K : Type} [Field K] [CharZero K] {A A' : submoduleInProof_29 n K} {B B' g ω ε T : FlipCondition n K} {h s y : MatrixMvPolynomialCondition n K}
theorem linearIndependentMemSubmodule {κ : Type} {W : κ → Submodule K (MatrixMvPolynomialCondition n K)} (t : ⨆ k, W k = ⊤) : ∃ B B' : FlipCondition n K, B * B' = 1 ∧ ∀ b, ∃ k, B *ᵥ Pi.single b 1 ∈ W k := by
  rw [Submodule.iSup_eq_span] at t
  obtain ⟨f, f1, -, f2⟩ := Submodule.exists_fun_fin_finrank_span_eq K (⋃ k, (W k : Set (MatrixMvPolynomialCondition n K)))
  have e : n = Module.finrank K (Submodule.span K (⋃ k, (W k : Set (MatrixMvPolynomialCondition n K)))) := by rw [t]; simp
  obtain ⟨B', q⟩ := (linearIndependent_cols_iff_isUnit (A := (of (f ∘ Fin.cast e))ᵀ).1 (f2.comp _ (Fin.cast_injective e))).exists_right_inv
  exact ⟨_, B', q, fun b => by rw [mulVec_single_one]; exact mem_iUnion.1 (f1 (Fin.cast e b))⟩
theorem detNeZero_2 (k : ∀ b, ∃ c : ℤ, T *ᵥ B *ᵥ Pi.single b 1 = (c : K) • B *ᵥ Pi.single b 1) : ∃ c, B * totalDegreeEqElim K c = T * B := by
  choose c hc using k
  exact ⟨c, Matrix.ext_of_mulVec_single fun b => by rw [← mulVec_mulVec, ← mulVec_mulVec, hc, totalDegreeEqElim, diagonalEqSingle, mulVec_smul]⟩
theorem TotalDegreeValuationSubringCondition.singleEqDiagonal (t : TotalDegreeValuationSubringCondition T) : ∃ B B' c, B * B' = 1 ∧ B * totalDegreeEqElim K c = T * B :=
  let ⟨B, B', e, k⟩ := linearIndependentMemSubmodule t; let ⟨c, f⟩ := detNeZero_2 fun b => (k b).imp fun _ => Module.End.mem_eigenspace_iff.1; ⟨B, B', c, e, f⟩
theorem TotalDegreeValuationSubringCondition.gen (t : TotalDegreeValuationSubringCondition T) {μ : K} (a : y ∈ Module.End.maxGenEigenspace T.mulVecLin μ) : ∃ c : ℤ, T *ᵥ y = (c : K) • y := by
  obtain ⟨B, B', c, e, f⟩ := t.singleEqDiagonal
  obtain ⟨k, a⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 a
  obtain ⟨w, rfl⟩ : ∃ w, y = B *ᵥ w := ⟨B' *ᵥ y, by rw [mulVec_mulVec, e, one_mulVec]⟩
  have : ∀ k : ℕ, ((T.mulVecLin - μ • 1 : Module.End K _) ^ k) (B *ᵥ w) = B *ᵥ fun b => (c b - μ) ^ k * w b := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, LinearMap.sub_apply, mulVecLin_apply, mulVec_mulVec, ← f, ← mulVec_mulVec, LinearMap.smul_apply,
        Module.End.one_apply, ← mulVec_smul, ← mulVec_sub]
      congr 1; funext b
      rw [Pi.sub_apply, totalDegreeEqElim, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]; ring
  have z := congrArg (B' *ᵥ ·) ((this k).symm.trans a)
  simp only [mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec, mulVec_zero] at z
  have q : ∀ b, w b ≠ 0 → (c b : K) = μ := fun b p => sub_eq_zero.1 (pow_eq_zero_iff'.1 ((mul_eq_zero.1 (congrFun z b)).resolve_right p)).1
  by_cases finsuppStrictBound : w = 0
  · exact ⟨0, by simp [finsuppStrictBound]⟩
  obtain ⟨b, p⟩ := Function.ne_iff.1 finsuppStrictBound
  exact ⟨c b, by rw [mulVec_mulVec, ← f, ← mulVec_mulVec, submoduleIff_56.1 (show w ∈ submoduleInProof_32 K c {c b} from fun a r => by_contra fun t =>
    r (Int.cast_injective ((q a t).trans (q b p).symm))), mulVec_smul]⟩
theorem submoduleInProof_19.mulIdentity_1210 (l : submoduleInProof_19 A) (h : MatrixMvPolynomialCondition n K) : ∃ B B' : FlipCondition n K, B * B' = 1 ∧ ∀ s, subgroupInProof_8 A h s → ∃ c, B * totalDegreeEqElim K c = A s * B := by
  have hh : A h *ᵥ h = 0 := funext fun a => self_eq_neg.1 (congrFun (l.alt h h) a)
  obtain ⟨B, B', e, k⟩ := linearIndependentMemSubmodule (Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo
    (fun s : {s // subgroupInProof_8 A h s} => (A s.1).mulVecLin) (fun s t μ => Module.End.mapsTo_maxGenEigenspace_of_comm (LinearMap.ext fun v => by
      show A t.1 *ᵥ A s.1 *ᵥ v = A s.1 *ᵥ A t.1 *ᵥ v
      rw [mulVec_mulVec, mulVec_mulVec, sub_eq_zero.1 ((l.colIdentity _ _).symm.trans (by
        rw [t.2.2 s.1 (by rw [l.alt, s.2.2 h hh, neg_zero]), map_zero]))]) μ)
    fun s => eq_top_iff.2 (s.2.1.ge.trans (iSup_le fun i => le_iSup_of_le (i : K) Module.End.eigenspace_le_maxGenEigenspace)))
  exact ⟨B, B', e, fun s p => detNeZero_2 fun b => let ⟨_, q⟩ := k b; p.1.gen ((Submodule.mem_iInf _).1 q ⟨s, p⟩)⟩
def cjImpl (e : B * B' = 1) : FlipCondition n K →+* FlipCondition n K where
  toFun g := B' * g * B
  map_one' := by rw [mul_one, mul_eq_one_comm.1 e]
  map_mul' a b := by rw [mul_assoc (B' * a), ← mul_assoc B, ← mul_assoc B, e, one_mul, mul_assoc, mul_assoc, mul_assoc]
  map_zero' := by simp
  map_add' a b := by rw [mul_add, add_mul]
section
variable {e : B * B' = 1}
theorem powIdentity_202 (g) : cjImpl e g = B' * g * B := rfl
theorem powIdentityMulVecMulVecEq (g y) : cjImpl e g *ᵥ B' *ᵥ y = B' *ᵥ g *ᵥ y := by rw [powIdentity_202, mulVec_mulVec, mul_assoc, e, mul_one, mulVec_mulVec]
theorem zIdentity_13 {e' : B' * B = 1} (g) : cjImpl e' (cjImpl e g) = g := by rw [powIdentity_202, powIdentity_202, ← mul_assoc, ← mul_assoc, e, one_mul, mul_assoc, e, mul_one]
variable (e)
include e
theorem pNeNatDegree_2 (y : MatrixMvPolynomialCondition n K) : B *ᵥ B' *ᵥ y = y := by rw [mulVec_mulVec, e, one_mulVec]
theorem surjectiveMulVec (x : MatrixMvPolynomialCondition n K) : ∃ y, x = B' *ᵥ y := ⟨_, (pNeNatDegree_2 (mul_eq_one_comm.1 e) x).symm⟩
theorem inj {y' : MatrixMvPolynomialCondition n K} (z : B' *ᵥ y = B' *ᵥ y') : y = y' := by rw [← pNeNatDegree_2 e y, z, pNeNatDegree_2 e]
theorem expEqX (z : B' *ᵥ y = 0) : y = 0 := inj e (z.trans (mulVec_zero _).symm)
variable (A A') in
def subalgebraInProof_9 : Prop := ∀ y, A' (B' *ᵥ y) = cjImpl e (A y)
theorem existsSubalgebra (A : submoduleInProof_29 n K) : ∃ A', subalgebraInProof_9 A A' e := ⟨matrixInProof_89 B' (matrixInProof_60 B (endInProof_4 B A)), fun y => by rw [matrixEqMul_15, matrixEqMul_11, toLin'ApplyEndEq, pNeNatDegree_2 e, powIdentity_202, mul_assoc]⟩
variable {e} (ρ : subalgebraInProof_9 A A' e)
include ρ
theorem subalgebraInProof_9.symm (e' : B' * B = 1) : subalgebraInProof_9 A' A e' := fun x => by rw [← pNeNatDegree_2 e' x, ρ, zIdentity_13, pNeNatDegree_2 e']
theorem subalgebraInProof_9.mvPolynomialIsHomogeneous_2 (a : MvPolynomialIsHomogeneousCondition A g) : MvPolynomialIsHomogeneousCondition A' (cjImpl e g) := fun x => by
  obtain ⟨y, rfl⟩ := surjectiveMulVec e x; rw [powIdentityMulVecMulVecEq, ρ, ρ, ← map_mul, ← map_mul, a]
theorem subalgebraInProof_9.prodGt (a : ω ∈ subringMvPolynomial_2 A) : cjImpl e ω ∈ subringMvPolynomial_2 A' := mvPolynomialIff_2.2 fun x => by
  obtain ⟨y, rfl⟩ := surjectiveMulVec e x; rw [ρ, ← map_mul, ← map_mul, mvPolynomialIff_2.1 a]
theorem subalgebraInProof_9.aevalEquivEqMinpoly (a : g ∈ submoduleInProof_31 A ε) : cjImpl e g ∈ submoduleInProof_31 A' (cjImpl e ε) := ⟨submonoidClosureInduction_3 (P := fun g => cjImpl e g ∈ submoduleInProof_69 A') (by rw [map_one]; exact one_mem _)
  (fun z p => Submonoid.subset_closure ⟨B' *ᵥ z, by rw [ρ]; exact ⟨p.map _, p.map_exp _⟩⟩) (fun _ _ p q => by rw [map_mul]; exact mul_mem p q) a.1,
  by rw [← map_one (cjImpl e), ← map_sub, ← map_mul, a.2]⟩
theorem subalgebraInProof_9.valuationLtIsAlgebraic (a : subgroupInProof_8 A h s) : subgroupInProof_8 A' (B' *ᵥ h) (B' *ᵥ s) := by
  obtain ⟨C, C', c, p, q⟩ := a.1.singleEqDiagonal
  refine ⟨eqTopIffOneMulVec (g := B' * C) (g' := C' * B) (c := c) (by rw [mul_assoc, ← mul_assoc C, p, one_mul, mul_eq_one_comm.1 e]) (by
    rw [ρ, powIdentity_202, mul_assoc, q, mul_assoc, ← mul_assoc B, e, one_mul, mul_assoc]), fun x z => ?_⟩
  obtain ⟨y, rfl⟩ := surjectiveMulVec e x
  rw [ρ, powIdentityMulVecMulVecEq] at z ⊢
  rw [a.2 y (expEqX e z), mulVec_zero]
theorem subalgebraInProof_9.la (l : submoduleInProof_19 A) : submoduleInProof_19 A' := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x z => ?_⟩ <;> obtain ⟨x, rfl⟩ := surjectiveMulVec e x
  · obtain ⟨y, rfl⟩ := surjectiveMulVec e y; rw [ρ, ρ, powIdentityMulVecMulVecEq, powIdentityMulVecMulVecEq, l.alt, mulVec_neg]
  · obtain ⟨y, rfl⟩ := surjectiveMulVec e y; rw [ρ, powIdentityMulVecMulVecEq, ρ, ρ, l.colIdentity, map_sub (cjImpl e), map_mul (cjImpl e), map_mul (cjImpl e)]
  · rw [l.nd x fun y => by rw [← z (B' *ᵥ y), ρ, ρ, ← map_mul (cjImpl e), powIdentity_202, trace_mul_cycle, e, one_mul], mulVec_zero]
end
theorem commuteInProof_22 {Λ : LieLattice n} (a : ∀ α : FlipCondition n ℚ, (∀ z, α * ad Λ ℚ z = ad Λ ℚ z * α) → g * α.map Rat.cast = α.map Rat.cast * g)
    (w : ω ∈ subringMvPolynomial_2 (L.matrixInProof_14 Λ K)) : Commute ω g := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ K
  have m : ∀ (φ : K →ₗ[ℚ] ℚ) (q : ℚ) x, φ (q * x) = q * φ x := fun φ q x => by rw [← Rat.smul_def, map_smul, smul_eq_mul]
  rw [show ω = ∑ i ∈ Finset.univ.biUnion fun p : Fin n × Fin n => (b.repr (ω p.1 p.2)).support, b i • (ω.map (b.coord i)).map Rat.cast from
    Matrix.ext fun s t => by
      rw [Matrix.sum_apply, ← b.linearCombination_repr (ω s t), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun p : Fin n × Fin n => (b.repr (ω p.1 p.2)).support) (Finset.mem_univ (s, t))) _ (by simp)]
      exact Finset.sum_congr rfl fun i _ => (Rat.smul_def _ _).trans (mul_comm _ _)]
  refine Commute.sum_left _ _ _ fun i _ => Commute.smul_left (a _ fun z => Matrix.ext fun s t => ?_).symm _
  have e : L.matrixInProof_14 Λ K (fun i => (z i : K)) = (ad Λ ℚ z).map Rat.cast := Matrix.ext fun s t => by
    rw [← L.matrixIdentity_13]; simp [ad, Matrix.sum_apply]
  have := congrArg (b.coord i) (existsNeZeroInjective (e ▸ mvPolynomialIff_2.1 w fun i => (z i : K)) s t)
  simp only [Matrix.mul_apply, map_sum, map_apply, mul_comm (ω _ _), m] at this ⊢
  rw [this]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
end

variable {p : ℕ} [Fact p.Prime]
theorem cardBound_37 (ex : InvariantKernel.CharZeroIsNilpotentCondition) (fx : SubmoduleFinrankCondition_3) {A : submoduleInProof_29 n ℚ_[p]} {ε : FlipCondition n ℚ_[p]} {h : MatrixMvPolynomialCondition n ℚ_[p]} (l : submoduleInProof_19 A) (t : TotalDegreeValuationSubringCondition (A h)) (cenImpl : ε ∈ subringMvPolynomial_2 A)
    (idem : ε * ε = ε) (fix : ε *ᵥ h = h) (detIdentity_2 : ∀ ω ∈ subringMvPolynomial_2 A, ∀ y, ε *ᵥ y = y → y ≠ 0 → ω *ᵥ y = 0 → ω * ε = 0)
    (oneLtLog : ∀ b, ε *ᵥ b = b → A h *ᵥ b = 0 → b ∈ Submodule.span ℚ_[p] {v | ∃ ω ∈ subringMvPolynomial_2 A, ∃ s, subgroupInProof_8 A h s ∧ v = ω *ᵥ s})
    (G : Subgroup (FlipCondition n ℚ_[p])ˣ) (g1 : ∀ g ∈ G, MvPolynomialIsHomogeneousCondition A g.1 ∧ ∀ ω ∈ subringMvPolynomial_2 A, Commute ω g.1)
    (g2 : ∀ g : (FlipCondition n ℚ_[p])ˣ, g.1 ∈ submoduleInProof_31 A ε → g ∈ G) (continuousLinearMapInProof : ∀ g ∈ G, MvPolynomialCardCondition_2 1 ((1 - ε) * g.1)) :
    ∃ C : ℝ, ∀ Δ ≤ G, (∃ R, ∀ g ∈ Δ, MvPolynomialCardCondition_2 R g.1) → ∃ x ∈ submoduleInProof_31 A ε, ∃ x', x * x' = 1 ∧ ∀ g ∈ Δ, MvPolynomialCardCondition_2 C (x * g.1 * x') := by
  obtain ⟨B, B', e, k⟩ := l.mulIdentity_1210 h
  have e' := mul_eq_one_comm.1 e
  obtain ⟨A', ρ⟩ := existsSubalgebra e A
  have ρ' := ρ.symm e'
  have detMatrix : ∀ s, subgroupInProof_8 A h s → ∃ c, A' (B' *ᵥ s) = totalDegreeEqElim _ c := fun s q => (k s q).imp fun c f => by
    rw [ρ, powIdentity_202, mul_assoc, ← f, ← mul_assoc, e', one_mul]
  obtain ⟨d, hd⟩ := detMatrix h ⟨t, fun _ => id⟩
  have σ : submoduleAddSubmonoid A' (cjImpl e ε) (B' *ᵥ h) d := by
    refine ⟨ρ.la l, hd, ρ.prodGt cenImpl, by rw [← map_mul, idem], by rw [powIdentityMulVecMulVecEq, fix], fun ω w y a b c => ?_, fun y a b => ?_, fun y a => ?_⟩ <;>
      obtain ⟨y, rfl⟩ := surjectiveMulVec e y
    · rw [← zIdentity_13 (e := e') (e' := e) ω] at c ⊢
      rw [powIdentityMulVecMulVecEq] at a c
      rw [← map_mul, detIdentity_2 _ (ρ'.prodGt w) y (inj e a) (fun z => b (by rw [z, mulVec_zero])) (expEqX e c), map_zero]
    · rw [ρ] at b
      rw [powIdentityMulVecMulVecEq] at a b
      refine Submodule.span_le.2 ?_ (Submodule.apply_mem_span_image_of_mem_span B'.mulVecLin (oneLtLog y (inj e a) (expEqX e b)))
      rintro _ ⟨_, ⟨ω, w, s, q, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨_, ρ.prodGt w, _, ρ.valuationLtIsAlgebraic q, (powIdentityMulVecMulVecEq ω s).symm⟩
    · exact detMatrix y (by simpa only [pNeNatDegree_2 e] using ρ'.valuationLtIsAlgebraic a)
  obtain ⟨c, b⟩ := measurableConditionIffNorm.1 (MeasurableCondition_2.const (ι := Unit) B)
  obtain ⟨c', b'⟩ := measurableConditionIffNorm.1 (MeasurableCondition_2.const (ι := Unit) B')
  obtain ⟨φ, p1⟩ : ∃ φ : (FlipCondition n ℚ_[p])ˣ →* (FlipCondition n ℚ_[p])ˣ, ∀ g, (φ g).1 = cjImpl e' g.1 := ⟨Units.map (cjImpl e').toMonoidHom, fun _ => rfl⟩
  obtain ⟨ψ, p3Impl⟩ : ∃ φ : (FlipCondition n ℚ_[p])ˣ →* (FlipCondition n ℚ_[p])ˣ, ∀ g, (φ g).1 = cjImpl e g.1 := ⟨Units.map (cjImpl e).toMonoidHom, fun _ => rfl⟩
  have p2 : ∀ g, g.1 = cjImpl e (φ g).1 := fun g => by rw [p1, zIdentity_13]
  have submoduleInProof_8 : ∀ x ∈ submoduleInProof_31 A' (cjImpl e ε), cjImpl e' x ∈ submoduleInProof_31 A ε := fun x q => by have := ρ'.aevalEquivEqMinpoly q; rwa [zIdentity_13] at this
  have toAffinePoint : ∀ {R g}, MvPolynomialCardCondition_2 R g → MvPolynomialCardCondition_2 (n * (n * (c' * R) * c)) (cjImpl e g) := fun q => normNonnegMulApply (normNonnegMulApply (b' ()) q) (b ())
  obtain ⟨C, hC⟩ := σ.sMemEval ex fx (G.comap φ) (fun g q => by
      rw [p2 g]
      refine ⟨ρ.mvPolynomialIsHomogeneous_2 (g1 _ q).1, fun ω w => ?_⟩
      rw [← zIdentity_13 (e := e') (e' := e) ω]
      exact ((g1 _ q).2 _ (ρ'.prodGt w)).map (cjImpl e))
    (fun g q => g2 (φ g) (by rw [p1]; exact submoduleInProof_8 _ q)) (measurableConditionIffNorm.2 ⟨n * (n * (c' * 1) * c), fun g => by
      rw [p2 g.1, ← map_one (cjImpl e), ← map_sub, ← map_mul]
      exact toAffinePoint (continuousLinearMapInProof _ g.2)⟩)
  refine ⟨n * (n * (c * C) * c'), fun Δ q ⟨R, r⟩ => ?_⟩
  obtain ⟨x, x1, x', x2Impl, powBoundInProof_2⟩ := hC (Δ.comap φ) (Subgroup.comap_mono q) ⟨n * (n * (c' * R) * c), fun g a => by rw [p2 g]; exact toAffinePoint (r _ a)⟩
  refine ⟨cjImpl e' x, submoduleInProof_8 x x1, cjImpl e' x', by rw [← map_mul, x2Impl, map_one], fun g a => ?_⟩
  rw [← zIdentity_13 (e := e) (e' := e') g.1, ← map_mul, ← map_mul, ← p3Impl]
  exact normNonnegMulApply (normNonnegMulApply (b ()) (powBoundInProof_2 (ψ g) (by
    rwa [Subgroup.mem_comap, show φ (ψ g) = g from Units.ext (by rw [p1, p3Impl, zIdentity_13])]))) (b' ())
theorem padicIntSubring {a b : FlipCondition n ℚ_[p]} (s : MvPolynomialCardCondition_2 1 a) (t : MvPolynomialCardCondition_2 1 b) : MvPolynomialCardCondition_2 1 (a * b) := normLeCard (S := PadicInt.subring p) s t
theorem padicIntSubring_2 {a b : FlipCondition n ℚ_[p]} (s : MvPolynomialCardCondition_2 1 a) (t : MvPolynomialCardCondition_2 1 b) : MvPolynomialCardCondition_2 1 (a + b) := fun i j => (PadicInt.subring p).add_mem (s i j) (t i j)
theorem oneApplyContinuousAt : MvPolynomialCardCondition_2 1 (1 : FlipCondition n ℚ_[p]) := fun i j => by rw [one_apply]; split_ifs <;> simp
theorem eventuallyAllMetric {F : FlipCondition n ℚ_[p] → FlipCondition n ℚ_[p]} {x} (c : ContinuousAt F x) : ∀ᶠ g in 𝓝 x, MvPolynomialCardCondition_2 1 (F g - F x) :=
  eventually_all.2 fun i => eventually_all.2 fun j => (Metric.tendsto_nhds.1 (((continuous_apply_apply i j).tendsto _).comp c) 1
    one_pos).mono fun _ q => ((dist_eq_norm _ _).symm.trans_lt q).le
theorem memConnectedComponentInMem_5 (oneLtLog : AdelicGaloisAction.MvPolynomialSubgroupCondition) {D : Dt} (s : W.IsStarProjectionCondition D) : E.SubfieldExplicitInequalities D := fun a z => by
  obtain ⟨⟨U, c1, c2, c3Impl⟩, -⟩ := oneLtLog D
  obtain ⟨t, y, -⟩ := c3Impl _ (mem_connectedComponentIn D.mem)
  rcases s.2 U fun x v q => by
    obtain ⟨u, p, w, r, rfl⟩ := Submodule.mem_sup.1 (show x ∈ U ⊔ D.cenImpl U by rw [c1.sup_eq_top]; trivial)
    rw [L.addIdentity_2, add_mulVec, L.mulVecDotProductEq w, L.cenIff.1 r v q, neg_zero, add_zero]
    exact t.1.2.1 u p v q with rfl | rfl
  · exact (s.1 ((L.submoduleIff (W := ⊥)).2 (fun x q => by rw [(Submodule.mem_bot ℚ).1 q]; exact funext fun _ => Rat.cast_zero) y)).elim
  · exact (Submodule.eq_bot_iff _).1 (eq_bot_of_top_isCompl c1) a ((c2 a).2 z)

theorem singleCast {Λ : LieLattice n} {R : Type} [CommRing R] (i) : ad Λ R (Pi.single i 1) = (Λ.c i).map (Int.cast : ℤ → R) := by simp [ad, Pi.single_apply]
theorem idemCen (ex : InvariantKernel.CharZeroIsNilpotentCondition) (fx : SubmoduleFinrankCondition_3) (derivationCondition_2 : E.DerivationCondition) (oneLtLog : AdelicGaloisAction.MvPolynomialSubgroupCondition) : SubgroupZModSubsemiringDepCondition := by
  intro D p _ M ε smImpl M3Impl cp _ ⟨⟨idem, cenImpl, aevalEqZero⟩, be⟩ _ ⟨h, fix, t, sp⟩
  have l : submoduleInProof_19 (L.matrixInProof_14 D.L ℚ_[p]) := ⟨L.mulVecDotProductEq, L.mulIdentity_3, fun y z => mulEqZero (L.detNeZero D.mem) fun x => (L.traceIdentity x y).trans (z x)⟩
  have ce : ε ∈ subringMvPolynomial_2 (L.matrixInProof_14 D.L ℚ_[p]) := mvPolynomialIff_2.2 fun x => (cenImpl x).symm
  have c1 := sub_mem (one_mem _) ce
  have e3Impl : (1 - ε) * (1 - ε) = 1 - ε := by rw [mul_sub, mul_one, sub_mul, idem, one_mul, sub_self, sub_zero]
  have b0Impl : MvPolynomialCardCondition_2 1 (1 - ε) := fun i j => (PadicInt.subring p).sub_mem (oneApplyContinuousAt i j) (be i j)
  have boundedDegreeRename_2 : ∀ {a b : FlipCondition D.n ℚ_[p]}, Commute (1 - ε) a → MvPolynomialCardCondition_2 1 ((1 - ε) * a) → MvPolynomialCardCondition_2 1 ((1 - ε) * b) → MvPolynomialCardCondition_2 1 ((1 - ε) * (a * b)) := fun c s t => by
    have := padicIntSubring s t
    rwa [mul_assoc, ← mul_assoc _ (1 - ε), ← c.eq, ← mul_assoc, ← mul_assoc, e3Impl, mul_assoc] at this
  have auxTerm : ∀ {x x' : FlipCondition D.n ℚ_[p]}, (1 - ε) * x = 1 - ε → x * x' = 1 → (1 - ε) * x' = 1 - ε := fun a b => by
    conv_lhs => rw [← a, mul_assoc, b, mul_one]
  let G : Subgroup (FlipCondition D.n ℚ_[p])ˣ :=
    { carrier := {g | (MvPolynomialIsHomogeneousCondition (L.matrixInProof_14 D.L ℚ_[p]) g.1 ∧ ∀ ω ∈ subringMvPolynomial_2 (L.matrixInProof_14 D.L ℚ_[p]), Commute ω g.1) ∧ MvPolynomialCardCondition_2 1 ((1 - ε) * g.1) ∧ MvPolynomialCardCondition_2 1 ((1 - ε) * g⁻¹.1)}
      one_mem' := ⟨⟨l.evalGtIdentity (one_mem _), fun ω _ => .one_right ω⟩, padicIntSubring b0Impl oneApplyContinuousAt, padicIntSubring b0Impl oneApplyContinuousAt⟩
      mul_mem' := fun a b => ⟨⟨a.1.1.mul b.1.1, fun ω w => (a.1.2 ω w).mul_right (b.1.2 ω w)⟩, boundedDegreeRename_2 (a.1.2 _ c1) a.2.1 b.2.1,
        boundedDegreeRename_2 (b.1.2 _ c1).units_inv_right b.2.2 a.2.2⟩
      inv_mem' := fun {g} a => ⟨⟨a.1.1.fderivIdentity g.mul_inv, fun ω w => (a.1.2 ω w).units_inv_right⟩, a.2.2, a.2.1⟩ }
  obtain ⟨C, hC⟩ := cardBound_37 ex fx l t ce idem fix (fun ω w y a b c => Matrix.ext_of_mulVec_single fun j => by
      rw [← mulVec_mulVec, zero_mulVec]
      refine (aevalEqZero.2 (y := LinearMap.ker ω.mulVecLin ⊓ LinearMap.range ε.mulVecLin) ⟨fun z => b ((Submodule.eq_bot_iff _).1 z y ⟨c, y, a⟩),
        eq_top_iff.2 (le_iInf₂ ?_)⟩ inf_le_right ⟨_, rfl⟩).1
      rintro _ ⟨q, v, rfl⟩ x -
      refine ⟨?_, ad D.L _ v *ᵥ x, (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ x) (l.polynomialEqCastHom ce v).symm)⟩
      show ω *ᵥ L.matrixInProof_14 D.L ℚ_[p] (ε *ᵥ v) *ᵥ x = 0
      rw [mulVec_mulVec, ← l.polynomialEqCastHom w, show ω *ᵥ ε *ᵥ v = 0 from q, map_zero, zero_mulVec])
    (fun b x y => Submodule.span_mono (by
      rintro _ ⟨ω, w, s, s1, -, s2, rfl⟩
      refine ⟨_, mvPolynomialIff_2.2 fun x => ?_, s, ⟨s1, s2⟩, rfl⟩
      rw [singleIdentity_29, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, show L.matrixInProof_14 D.L ℚ_[p] (Pi.single i 1) = E.IsRegularIsAdicCompleteCondition.idealEqFinrank _ (ad D.L ℚ (Pi.single i 1)) by
        rw [← L.matrixIdentity_13, singleCast, singleCast]; ext; simp]
      exact congrArg _ ((map_mul (E.IsRegularIsAdicCompleteCondition.idealEqFinrank _) _ ω).symm.trans ((congrArg _ (w _).symm).trans (map_mul (E.IsRegularIsAdicCompleteCondition.idealEqFinrank _) ω _)))) (sp b x y))
    G (fun _ a => a.1) (fun g a => ⟨⟨l.evalGtIdentity a.1, fun ω => commuteInProof_29 a.1⟩, a.2.symm ▸ b0Impl, (auxTerm a.2 g.mul_inv).symm ▸ b0Impl⟩) fun _ a => a.2.1
  refine ⟨D.n * (D.n * (1 * C) * 1), fun 𝒞 R a => ?_⟩
  obtain ⟨x, x1, x', x2Impl, powBoundInProof_2⟩ := hC 𝒞 (fun g q => ⟨⟨(a g q).1.2, fun ω => commuteInProof_22 (a g q).2.1⟩, (a g q).2.2, (a _ (inv_mem q)).2.2⟩) R
  have cl : x ∈ (E.IsRegularIsAdicCompleteCondition.detNeAlgebraMap p D M).topologicalClosure := submonoidClosureInduction_3 (P := (· ∈ (E.IsRegularIsAdicCompleteCondition.detNeAlgebraMap p D M).topologicalClosure)) (one_mem _)
    (fun z k => (Metric.mem_closure_iff (α := Fin D.n → Fin D.n → ℚ_[p])).2 fun η q => by
      obtain ⟨α, s, r⟩ := derivationCondition_2 D p M z (memConnectedComponentInMem_5 oneLtLog smImpl) (by omega) cp k η q
      exact ⟨_, ⟨α, s, rfl⟩, (dist_pi_lt_iff q).2 fun i => (dist_pi_lt_iff q).2 fun j => (dist_eq_norm' _ _).trans_lt (r i j)⟩)
    (fun _ _ => mul_mem) x1.1
  have ci : ContinuousAt Inv.inv x := continuousAt_matrix_inv x (by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (isUnit_det_of_right_inverse x2Impl).ne_zero)
  obtain ⟨_, ⟨β, s, rfl⟩, r1, r2, addBound, zMod_4⟩ := ((mem_closure_iff_frequently.1 cl).and_eventually ((eventuallyAllMetric continuousAt_id).and ((eventuallyAllMetric ci).and
    ((eventuallyAllMetric (F := (· * x')) (continuousAt_id.mul continuousAt_const)).and (eventuallyAllMetric (F := fun g => x * g⁻¹) (continuousAt_const.mul ci)))))).exists
  obtain ⟨-, β', -, i, -⟩ := (E.IsRegularIsAdicCompleteCondition.isUnitIff (Fact.out : p.Prime).pos).1 s
  have iq : (E.IsRegularIsAdicCompleteCondition.idealEqFinrank ℚ_[p] β)⁻¹ = canonicalHeights_3 β⁻¹ := by
    rw [inv_eq_right_inv i]; exact inv_eq_right_inv ((map_mul (E.IsRegularIsAdicCompleteCondition.idealEqFinrank _) β β').symm.trans (by rw [i, map_one]))
  simp only [iq, inv_eq_right_inv x2Impl, x2Impl, id] at r1 r2 addBound zMod_4
  have valuationIdentity_15 : ∀ {a b : FlipCondition D.n ℚ_[p]}, (1 - ε) * b = 1 - ε → MvPolynomialCardCondition_2 1 (a - b) → MvPolynomialCardCondition_2 1 (ε + (1 - ε) * a) := fun q r => by
    convert padicIntSubring_2 oneApplyContinuousAt (padicIntSubring b0Impl r) using 1; rw [mul_sub, q]; abel
  refine ⟨β, ⟨s, valuationIdentity_15 x1.2 r1, valuationIdentity_15 (auxTerm x1.2 x2Impl) r2⟩, fun g q => ?_⟩
  convert normNonnegMulApply (normNonnegMulApply (padicIntSubring_2 addBound oneApplyContinuousAt) (powBoundInProof_2 g q)) (padicIntSubring_2 zMod_4 oneApplyContinuousAt) using 1
  have powBoundInProof_8 : ∀ a, x' * (x * a) = a := fun a => by rw [← mul_assoc, mul_eq_one_comm.1 x2Impl, one_mul]
  simp only [sub_add_cancel, mul_assoc, powBoundInProof_8]
  rfl

end PureShimura.SpecialClosureComplexity.dualNumber
