import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.ComapSubmodule
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.Restrict
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.CenterInvariant
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups
open Matrix PureShimura.L
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R]
open Decompositions (ProjectiveVarietiesCondition diagonalFMembershipDiagonal StdIsUnitSepKaData subringPadicAlgCl)
variable {i j i' j' : Fin n} {m m' : ℤ} {ν ν' : Fin l → ℤ} {Λ : LtImpl l}

theorem EvalDistinctExpSymCondition.killingFormEqZero_2 (c : EvalDistinctExpSymCondition H i j m ν) (c' : EvalDistinctExpSymCondition H i' j' m' ν') (h : H.wt i' ⬝ᵥ ν = 0) : H.wt i ⬝ᵥ ν' = 0 := by
  have a := c.sumIdentity_21 ν'
  rw [Finset.sum_congr rfl fun a _ => mul_comm _ _, c'.sumIdentity_21, h, mul_zero] at a
  exact (mul_eq_zero.1 a.symm).resolve_left c.aIdentity.ne'
theorem Std.evalIffAeval (σ : Std H) (c : EvalDistinctExpSymCondition H i j m ν) (c' : EvalDistinctExpSymCondition H i' j' m' ν') (h : H.wt i' ⬝ᵥ ν = 2) (h' : H.wt i ⬝ᵥ ν' = 2) : i' = i := by
  obtain ⟨a, e⟩ := (σ.sumIdentity_13 c ⟨i', rfl⟩ (by omega)).1
  refine H.one _ _ (sub_eq_zero.1 (e ▸ by_contra fun z => ?_)) c'.differentiableAtGtIntegral
  obtain ⟨_, _, η, d⟩ := σ.existsTop_2 z
  have := d.two
  rw [e, sub_dotProduct, c.killingFormEqZero_2 d (by rw [e, sub_dotProduct, h, c.two, sub_self]),
    c'.killingFormEqZero_2 d (by rw [e, sub_dotProduct, h', c'.two, sub_self])] at this
  omega
theorem Std.monicEqAlgebraMap (σ : Std H) (hi : H.wt i ≠ 0) : ∃ η, H.wt i ⬝ᵥ η = 1 := by
  have r := Decompositions.baseElim (Λ := ⊤) σ
  have nn : ∀ {a}, ElimInrCondition_2 H 1 ⊤ (H.wt a) → 0 ≤ H.wt a := fun {a} h =>
    (σ.base.2 a).resolve_right fun c => h.2.2.not_ge (Finset.sum_nonpos fun k _ => by simpa using c k)
  have k := fun v => σ.rangeInclusionSingleIdentity r (v := v) (p := fun v => ∃ η, v ⬝ᵥ η = 1) (fun v s => by
    obtain ⟨a, rfl⟩ := s.1.1
    obtain ⟨_, _, η, d⟩ := σ.existsTop_2 s.1.evalIffFilter
    obtain ⟨t, -, ht⟩ := Finset.exists_lt_of_sum_lt (f := fun _ => 0) (g := fun t => H.wt a t * η t) (s := Finset.univ)
      (by rw [Finset.sum_const_zero]; exact two_pos.trans_eq d.two.symm)
    have h1 := pos_of_mul_pos_left ht
    have h2 := pos_of_mul_pos_right ht (nn s.1 t)
    refine ⟨Pi.single t 1, by_contra fun z => s.2 (Pi.single t 1) (-(Pi.single t 1 - H.wt a)) ⟨σ.base.1 t, trivial, by simp⟩
      ⟨σ.rangeMembership_15 (σ.sumIdentity_13 d (σ.base.1 t) (by simpa using h2)).1, trivial, Decompositions.valuePos_14 (fun u => ?_) fun e => z (by
        simp [← sub_eq_zero.1 (neg_eq_zero.1 e)])⟩ (by abel)⟩
    by_cases f : u = t
    · simpa [f] using Int.add_one_le_of_lt (h1 h2.le)
    · simpa [f] using nn s.1 u) fun i j m ν c _ v _ ⟨η, h⟩ => (xEqAlgebraMap (ratFuncEqTop (H.wt i) ν) η).imp fun _ e => by rw [← e, c.rangeInclusion, h]
  exact (σ.triImpl r ⟨i, rfl⟩ trivial hi).elim (k _) fun a => let ⟨η, h⟩ := k _ a; ⟨-η, by simpa using h⟩
theorem singleIdentity_125 (i) (a : R) : x H i a *ᵥ Pi.single i 1 = Pi.single i 1 := by
  simp only [x, add_mulVec, smul_mulVec, pow_two (ad _ _ _), ← mulVec_mulVec, singleEqZero_2, mulVec_zero, smul_zero, add_zero, one_mulVec]
theorem bMemS {M : Type} [Monoid M] [Finite M] {S : Submonoid M} {a b : M} (h : a ∈ S) (e : a * b = 1) (e' : b * a = 1) : b ∈ S :=
  (Submonoid.powers_le (P := S.comap (Units.coeHom M)) (n := ⟨a, b, e, e'⟩)).2 h
    (mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers _)))
variable (i j) in
def matrixInProof_73 (r : R) (h : MatrixMvPolynomialCondition n R) (M : FlipCondition 2 R) : MatrixMvPolynomialCondition n R := M 0 1 • Pi.single i 1 + (M 1 0 * r) • Pi.single j 1 + (M 0 0 - M 1 1) • h
variable (i j) in
def subalgebraInProof_9 (r : R) (h : MatrixMvPolynomialCondition n R) : Submonoid (GL (Fin 2) R × FlipCondition n R) where
  carrier := {a | ∀ M, a.2 *ᵥ matrixInProof_73 i j r h M = matrixInProof_73 i j r h (a.1.1 * M * a.1⁻¹.1)}
  one_mem' := fun M => by simp
  mul_mem' := fun a b M => by simp [← mulVec_mulVec, a _, b _, mul_assoc]
variable {F k : Type} [Field F] [Field k] {g : FlipCondition n F} (γ : StdIsUnitSepData H F) (δ : StdIsUnitSepKaData H F) (c : EvalDistinctExpSymCondition H i j m ν)
  (hΛ : ∀ a, H.wt a ≠ 0 → (H.wt a ∈ Λ ↔ a = i ∨ a = j))
include γ δ c hΛ
theorem StdIsUnitSepData.existsNumberFieldFinrank (hg : g ∈ G H Λ ⊤) (e : ∀ a, a ≠ i → g a i = 0) : ∃ t ∈ T H ⊤, ∃ a, g = t * x H i a := by
  have psImpl : ∀ {a}, H.wt a ∈ Λ → 0 < H.wt a ⬝ᵥ ν → a = i := fun {a} p q =>
    ((hΛ a (Decompositions.valueNeZero_39 q.ne')).1 p).resolve_right fun f => by rw [f, c.j2Impl] at q; omega
  have r : subringPadicAlgCl H Λ ν := fun a p q => ((hΛ a p).1 q).elim (fun f => by rw [f, c.two]; omega) fun f => by rw [f, c.j2Impl]; omega
  have up : ∀ {u : FlipCondition n F}, u ∈ mvPolynomialInProof_6 H Λ ⊤ ν → ∃ a, u = x H i a := Decompositions.submonoidClosureLe (P := fun u => ∃ a, u = x H i a) ⟨0, (oneIdentity_9 i).symm⟩
    (fun a _ p b _ => ⟨b, by rw [psImpl p.1 p.2]⟩) (by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, γ.addIdentity_59 c.differentiableAtGtIntegral a b⟩)
  obtain ⟨u, u1, s, ⟨s1, w, s2, s3Impl⟩, v, v1, f⟩ := γ.submonoidEqMul r r hg
  obtain ⟨a, rfl⟩ := up u1
  obtain ⟨b, rfl⟩ := up v1
  obtain ⟨s', -, s4Impl, -⟩ := γ.mulEqOne s1
  have h1 := congrArg (x H i (-a) *ᵥ ·) (Decompositions.scalarColumnImage e)
  simp only [mulVec_smul, singleIdentity_125] at h1
  rw [mulVec_mulVec, show x H i (-a) * g = s * x H i b by
    rw [f, ← mul_assoc, ← mul_assoc, γ.addIdentity_59 c.differentiableAtGtIntegral, neg_add_cancel, oneIdentity_9, one_mul], ← mulVec_mulVec, singleIdentity_125] at h1
  obtain ⟨z, hz⟩ := Decompositions.valueNeZero_27 s4Impl i
  obtain rfl : z = i := by_contra fun q => hz (by simpa [q] using congrFun h1 z)
  have w1Impl := γ.hasFDerivAtIdentity.oneIdentity_72 r s3Impl fun v p => by
    obtain ⟨y, rfl⟩ := p.1
    obtain rfl := psImpl p.2.1 p.2.2
    exact (not_not.1 (mt (s2 y y) hz) : _ = padicIntIffValuation w _) ▸ p
  obtain ⟨y, -, rfl⟩ := Decompositions.coeffIff.1 (δ.tor (A := ⊤) (γ.submoduleBound_2 s1).1 s4Impl
    (fun p q t => s2 p q fun o => t (sub_eq_zero.2 (o.trans (LinearMap.congr_fun w1Impl _)))) fun _ => trivial)
  exact ⟨_, Decompositions.logBoundMemSubring y, _, by rw [f, Decompositions.logBoundIdentity_6, mul_assoc, γ.addIdentity_59 c.differentiableAtGtIntegral]⟩
theorem StdIsUnitSepData.ev (χ : F →+* k) (hg : g ∈ G H Λ ⊤) (e : ∀ a, a ≠ i → g a i = 0) {v : MatrixMvPolynomialCondition n k} {z : k} (v0 : v ≠ 0) (h : χ.mapMatrix g *ᵥ v = z • v) :
    ∃ y : Fˣ, χ y = z := by
  obtain ⟨_, t, a, rfl⟩ := γ.existsNumberFieldFinrank δ c hΛ hg e
  obtain ⟨y, -, rfl⟩ := Decompositions.coeffIff.1 t
  obtain ⟨b, b1Impl, b2Impl⟩ := Set.exists_min_image {b | v b ≠ 0} (fun b => H.wt b ⬝ᵥ ν) (Set.toFinite _) (Function.ne_iff.1 v0)
  have := submoduleMembership_10 (S'' := {u | H.wt b ⬝ᵥ ν < u ⬝ᵥ ν}) (S' := {u | H.wt b ⬝ᵥ ν ≤ u ⬝ᵥ ν}) (y := v) (subMemSubmodule_7 (S := Bp ν) (i := i) (by simp [Bp, c.two])
    (by simp [Bp, c.two]) (χ a)) (fun p q => by_contra fun f => q (b2Impl p f))
    (fun p s q f => (lt_add_of_pos_of_le s f).trans_eq (add_dotProduct p q ν).symm) b (lt_irrefl (H.wt b ⬝ᵥ ν))
  rw [sub_mulVec, one_mulVec, Pi.sub_apply, sub_eq_zero] at this
  rw [map_mul, mapMatrixIdentity_3 _ γ.two, ← mulVec_mulVec, Decompositions.logBound_4, RingHom.mapMatrix_apply, diagonal_map (map_zero χ)] at h
  have h' := congrFun h b
  rw [mulVec_diagonal, this] at h'
  exact ⟨_, mul_right_cancel₀ b1Impl h'⟩
omit δ hΛ in
theorem StdIsUnitSepData.pderivGt : ∃ (r : F) (h : MatrixMvPolynomialCondition n F), r ≠ 0 ∧ h i = 0 ∧ (∀ a, ∃ A : GL (Fin 2) F, A.1 = !![1, a; 0, 1] ∧ (A, x H i a) ∈ subalgebraInProof_9 i j r h) ∧
    (∀ a, ∃ A : GL (Fin 2) F, A.1 = !![1, 0; a, 1] ∧ A⁻¹.1 = !![1, 0; -a, 1] ∧ (A, x H j (a * r)) ∈ subalgebraInProof_9 i j r h) ∧
    ∀ (u : Fin l → Fˣ) (A : GL (Fin 2) F), A.1.IsDiag → A.1 0 0 = Decompositions.subMemSubmodule u (H.wt i) * A.1 1 1 → (A, Decompositions.logBound_4 H u) ∈ subalgebraInProof_9 i j r h := by
  obtain ⟨p, hp, up⟩ := γ.relIndexIdentity (γ.arithmeticActionIdentity_3 c)
  have p0 := up.ne_zero
  have t0 := γ.two.ne_zero
  have q : ∀ s, ad H.L F (Pi.single s 1) *ᵥ ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1 = -((((H.wt s ⬝ᵥ ν : ℤ) : F) * p) • (Pi.single s 1 : MatrixMvPolynomialCondition n F)) := fun s => by
    rw [mulVecDotProductEq, Decompositions.singleEqDiagonal c γ.two hp, Decompositions.diagonalEqSingle]
  have q1Impl := q i
  have q2Impl := q j
  have q3Impl := mulVecDotProductEq (L := H.L) (R := F) (Pi.single j 1) (Pi.single i 1)
  have q4Impl : ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1 ∈ submoduleInProof_108 H F {0} := submoduleMembership_10 (singleMemSubmodule_2 (S := {H.wt i}) rfl) (singleMemSubmodule_3 (S := {H.wt j}) rfl) (by rintro _ rfl _ rfl; exact c.topInProof)
  rw [c.two] at q1Impl
  rw [c.j2Impl] at q2Impl
  refine ⟨p⁻¹, (2 * p)⁻¹ • ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1, inv_ne_zero p0, by rw [Pi.smul_apply, q4Impl i c.differentiableAtGtIntegral, smul_zero],
    fun a => ⟨⟨!![1, a; 0, 1], !![1, -a; 0, 1], by simp [one_fin_two], by simp [one_fin_two]⟩, rfl, fun M => ?_⟩,
    fun a => ⟨⟨!![1, 0; a, 1], !![1, 0; -a, 1], by simp [one_fin_two], by simp [one_fin_two]⟩, rfl, rfl, fun M => ?_⟩, fun u A d e M => ?_⟩
  iterate 2
    simp only [matrixInProof_73, x, add_mulVec, smul_mulVec, pow_two (ad _ _ _), ← mulVec_mulVec, one_mulVec, mulVec_add, mulVec_smul, mulVec_neg, singleEqZero_2, q1Impl, q2Impl, q3Impl,
      mulVec_zero, Units.inv_mk, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, Ring.inverse_eq_inv']
    match_scalars <;> field_simp <;> ring
  have a1 := d (show (0 : Fin 2) ≠ 1 by decide)
  have a2 := d (show (1 : Fin 2) ≠ 0 by decide)
  have a3 := A.det_ne_zero
  have a4Impl : Decompositions.subMemSubmodule u (H.wt j) = (Decompositions.subMemSubmodule u (H.wt i))⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← Decompositions.addEqMul_4, c.topInProof, Decompositions.oneIdentity_16])
  have ackBound_2 := (Decompositions.subMemSubmodule u (H.wt i)).ne_zero
  rw [det_fin_two, a1, zero_mul, sub_zero] at a3
  have ackBound_3 := right_ne_zero_of_mul a3
  simp only [matrixInProof_73, mulVec_add, mulVec_smul, show Decompositions.logBound_4 H u *ᵥ ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1 = ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1 from funext fun a => by
    by_cases f : H.wt a = 0 <;> simp [Decompositions.logBound_4, mulVec_diagonal, f, Decompositions.oneIdentity_16, q4Impl a, -mulVec_single, -mulVec_mulVec]]
  simp only [Decompositions.logBound_4, Decompositions.diagonalEqSingle, coe_units_inv, inv_def, adjugate_fin_two, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, of_apply,
    cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, a1, a2, e, a4Impl, Units.val_inv_eq_inv_val, Ring.inverse_eq_inv', smul_eq_mul, mul_zero, sub_zero]
  match_scalars <;> field_simp <;> ring
omit γ δ c hΛ
variable {r : F} {h : MatrixMvPolynomialCondition n F} {A : GL (Fin 2) F}
theorem subringInProof_24 (b : (A, g) ∈ subalgebraInProof_9 i j r h) (e : A.1 1 0 = 0) (a) (f : a ≠ i) : g a i = 0 := by
  simpa [matrixInProof_73, Matrix.mul_apply, Fin.sum_univ_two, inv_def, adjugate_fin_two, e, f] using congrFun (b !![0, 1; 0, 0]) a
theorem matrixCons (tendstoGtAtTop : r ≠ 0) (b : (A, g) ∈ subalgebraInProof_9 i j r h) (e : A.1 0 1 = 0) (a) (f : a ≠ j) : g a j = 0 := by
  simpa [matrixInProof_73, Matrix.mul_apply, Fin.sum_univ_two, inv_def, adjugate_fin_two, e, f, tendstoGtAtTop, mulVec_smul] using congrFun (b !![0, 0; 1, 0]) a
theorem mulEqZero (ijImpl : i ≠ j) (h0 : h i = 0) (b : (A, g) ∈ subalgebraInProof_9 i j r h) (e : A.1 = !![1, 1; 0, 1]) (f : g i j = 0) : r = 0 := by
  simpa [matrixInProof_73, e, inv_def, adjugate_fin_two, det_fin_two, mulVec_smul, ijImpl, h0, f] using congrFun (b !![0, 0; 1, 0]) i
theorem mulEqZero_8 {M : FlipCondition 2 F} {s : F} (e : (M - s • (1 : FlipCondition 2 F)).det = 0) (f : M 0 1 ≠ 0) :
    (!![1, 0; -((s - M 0 0) / M 0 1), 1] * M * !![1, 0; (s - M 0 0) / M 0 1, 1]) 1 0 = 0 := by
  simp only [det_fin_two, Matrix.sub_apply, Matrix.smul_apply, one_apply, smul_eq_mul] at e
  simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  norm_num at e
  field_simp
  linear_combination -e
variable (F) in
def SubgroupIsDiagCondition : Prop := ∀ G : Subgroup (GL (Fin 2) F), (∀ g : GL (Fin 2) F, g.1.IsDiag → g ∈ G) →
  (∃ h ∈ G, h.1.trace ≠ 0 ∧ ∀ a : F, (h.1 - a • (1 : FlipCondition 2 F)).det ≠ 0) → G = ⊤
include γ δ c hΛ
theorem rNeDistBound [Finite F] (existsCastSubmatrix : SubgroupIsDiagCondition F) {S : Submonoid (FlipCondition n F)} (h1 : S ≤ G H Λ ⊤) (h2 : T H ⊤ ≤ S) (χ : F →+* k) (hg : g ∈ S) {v : MatrixMvPolynomialCondition n k} {z : k}
    (v0 : v ≠ 0) (hvImpl : χ.mapMatrix g *ᵥ v = z • v) (no : ¬∃ y : Fˣ, χ y = z ^ 2) (a) : x H i a ∈ S := by
  obtain ⟨r, h, tendstoGtAtTop, h0, a1, a2, a3⟩ := γ.pderivGt c
  obtain ⟨η, hη⟩ := γ.hasFDerivAtIdentity.monicEqAlgebraMap c.differentiableAtGtIntegral
  have ijImpl : i ≠ j := fun e => by have := c.j2Impl; rw [← e, c.two] at this; omega
  have hPowIdentity_291 : ¬∃ y : Fˣ, χ y = z := fun ⟨y, e⟩ => no ⟨y ^ 2, by simp [e]⟩
  have matrixIdentity_5 : ∀ {A B g g'}, (A, g) ∈ subalgebraInProof_9 i j r h → (B, g') ∈ subalgebraInProof_9 i j r h → (A * B, g * g') ∈ subalgebraInProof_9 i j r h := fun a b => mul_mem a b
  obtain ⟨A, hA⟩ := Decompositions.submonoidOneIdentity (P := fun g => ∃ A, (A, g) ∈ subalgebraInProof_9 i j r h)
    (fun u _ => ((isUnit_iff_isUnit_det (diagonal ![(Decompositions.subMemSubmodule u (H.wt i)).1, 1])).2 (by simp)).imp fun A e =>
      a3 u A (by rw [e]; exact isDiag_diagonal _) (by simp [e]))
    (fun b p q s _ => ((hΛ b p).1 q).elim (fun e => by rw [e]; exact (a1 s).imp fun _ f => f.2) fun e => by
      rw [e, ← div_mul_cancel₀ s tendstoGtAtTop]; exact (a2 (s / r)).imp fun _ f => f.2.2)
    (fun _ _ ⟨_, p⟩ ⟨_, q⟩ => ⟨_, matrixIdentity_5 p q⟩) (h1 hg)
  obtain ⟨S', hS⟩ : ∃ S' : Subgroup (GL (Fin 2) F), ∀ B, B ∈ S' ↔ ∃ y ∈ S, (B, y) ∈ subalgebraInProof_9 i j r h :=
    ⟨⟨⟨⟨{B | ∃ y ∈ S, (B, y) ∈ subalgebraInProof_9 i j r h}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem a c, matrixIdentity_5 b d⟩⟩, 1, one_mem _, one_mem _⟩,
      fun {B} b => bMemS b (mul_inv_cancel B) (inv_mul_cancel B)⟩, fun _ => .rfl⟩
  have g1 : ∀ B : GL (Fin 2) F, B.1.IsDiag → B ∈ S' := fun B d => by
    have a4Impl := B.det_ne_zero
    rw [det_fin_two, d (show (0 : Fin 2) ≠ 1 by decide), zero_mul, sub_zero] at a4Impl
    exact (hS B).2 ⟨_, h2 (Decompositions.logBoundMemSubring _), a3 (fun s => Units.mk0 _ (div_ne_zero (left_ne_zero_of_mul a4Impl) (right_ne_zero_of_mul a4Impl)) ^ η s) B d
      (by rw [Decompositions.powIdentity_27, hη, _root_.zpow_one, Units.val_mk0, div_mul_cancel₀ _ (right_ne_zero_of_mul a4Impl)])⟩
  have g2 : A.1.trace ≠ 0 := fun e => no (γ.ev δ c hΛ χ (h1 (mul_mem hg hg)) (subringInProof_24 (matrixIdentity_5 hA hA) (by
      rw [trace_fin_two] at e
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination A.1 1 0 * e)) v0 (by rw [map_mul, ← mulVec_mulVec, hvImpl, mulVec_smul, hvImpl, smul_smul, pow_two]))
  have continuousLinearMapInProof : ∀ s : F, (A.1 - s • (1 : FlipCondition 2 F)).det ≠ 0 := fun s e => hPowIdentity_291 (by
    by_cases f : A.1 0 1 = 0
    · exact γ.ev δ c.symm (fun a b => (hΛ a b).trans or_comm) χ (h1 hg) (matrixCons tendstoGtAtTop hA f) v0 hvImpl
    have t := mulEqZero_8 e f
    generalize (s - A.1 0 0) / A.1 0 1 = s at t
    obtain ⟨C, c1, -, c2⟩ := a2 s
    obtain ⟨D, d1, -, d2⟩ := a2 (-s)
    have k := (hΛ j c.valueNeZero_32).2 (Or.inr rfl)
    have e1 := Decompositions.mulEqOne_27 γ.toTwoFamGenSymData c.valueNeZero_32 (s * r)
    rw [← neg_mul] at e1
    exact γ.ev δ c hΛ χ (mul_mem (mul_mem (leSupRightMvPolynomialMem c.valueNeZero_32 k trivial) (h1 hg)) (leSupRightMvPolynomialMem c.valueNeZero_32 k trivial))
      (subringInProof_24 (matrixIdentity_5 (matrixIdentity_5 d2 hA) c2) (by rwa [Units.val_mul, Units.val_mul, c1, d1])) (v := χ.mapMatrix (x H j (-s * r)) *ᵥ v)
      (fun o => v0 (by rw [← one_mulVec v, ← map_one χ.mapMatrix, ← e1, map_mul, ← mulVec_mulVec, o, mulVec_zero]))
      (by rw [mulVec_mulVec, ← map_mul, mul_assoc, e1, mul_one, map_mul, ← mulVec_mulVec, hvImpl, mulVec_smul]))
  obtain ⟨B, b1Impl, -⟩ := a1 1
  obtain ⟨y, y2, y1Impl⟩ := (hS B).1 ((existsCastSubmatrix S' g1 ⟨A, (hS A).2 ⟨g, hg, hA⟩, g2, continuousLinearMapInProof⟩).ge (Subgroup.mem_top B))
  obtain ⟨t, t1, b, rfl⟩ := γ.existsNumberFieldFinrank δ c hΛ (h1 y2) (subringInProof_24 y1Impl (by simp [b1Impl]))
  obtain ⟨t', t2, -, t3Impl⟩ := mulEqOne_12 t1
  have b2Impl := mul_mem (h2 t2) y2
  have b0Impl : b ≠ 0 := fun e => by
    obtain ⟨d, rfl⟩ := tEqDiagonal t1
    exact tendstoGtAtTop (mulEqZero ijImpl h0 y1Impl b1Impl (by rw [e, oneIdentity_9, mul_one, diagonal_apply_ne _ ijImpl]))
  rw [← mul_assoc, t3Impl, one_mul] at b2Impl
  by_cases a0 : a = 0
  · rw [a0, oneIdentity_9]; exact one_mem _
  have := mul_mem (mul_mem (h2 (Decompositions.subringMembership_5 η (Units.mk0 _ (div_ne_zero a0 b0Impl)))) b2Impl) (h2 (Decompositions.subringMembership_5 (-η) (Units.mk0 _ (div_ne_zero a0 b0Impl))))
  rwa [mulEqPow_4, mul_assoc, Decompositions.powIdentity_13, mul_one, hη, _root_.zpow_one, Units.val_mk0, div_mul_cancel₀ _ b0Impl] at this

end PureShimura.ChevalleyGroups
