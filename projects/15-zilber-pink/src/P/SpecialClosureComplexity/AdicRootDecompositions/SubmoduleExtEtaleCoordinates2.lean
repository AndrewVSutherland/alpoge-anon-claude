import Mathlib
import P.SpecialClosureComplexity.AdicCongruenceSubgroups.Val
import P.SpecialClosureComplexity.AdicRootDecompositions.SubringCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdicIndexBounds
open Matrix
open L (MvPolynomialIsHomogeneousCondition)

section sigmaInProof_10
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K]

theorem mEqZero_9 (hk : (isKillingDistinct L K).det ≠ 0) {M : FlipCondition n K} (hM : ∀ x y, M *ᵥ (ad L K x *ᵥ y) = 0) : M = 0 := by
  let D : Submodule K (MatrixMvPolynomialCondition n K) := Submodule.span K (Set.range fun p : MatrixMvPolynomialCondition n K × MatrixMvPolynomialCondition n K => ad L K p.1 *ᵥ p.2)
  have hD : D = ⊤ := by
    by_contra hNeInProof
    obtain ⟨f, rEqZero, hfDImpl⟩ := D.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hNeInProof)
    let w : MatrixMvPolynomialCondition n K := fun i => f (Pi.single i 1)
    have hfw : ∀ v, f v = w ⬝ᵥ v := fun v => by
      conv_lhs => rw [pi_eq_sum_univ' v]
      simp only [map_sum, map_smul, smul_eq_mul, dotProduct, w]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hu := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hk)
    let a : MatrixMvPolynomialCondition n K := (isKillingDistinct L K)⁻¹ *ᵥ w
    have hka : isKillingDistinct L K *ᵥ a = w := by
      simp only [a]; rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hk), one_mulVec]
    have haf : ∀ v, a ⬝ᵥ isKillingDistinct L K *ᵥ v = f v := fun v => by
      rw [PureShimura.L.traceIdentityTraceMulCommEq, hfw, dotProduct_comm, hka]
    have hYIdentity_2 : ∀ x y, a ⬝ᵥ isKillingDistinct L K *ᵥ (ad L K x *ᵥ y) = 0 := fun x y => by
      rw [haf]; exact hfDImpl (Submodule.subset_span ⟨(x, y), rfl⟩)
    have hxa : ∀ x, ad L K x *ᵥ a = 0 := fun x => by
      apply eq_zero_of_mulVec_eq_zero hk
      funext i
      have := PureShimura.L.vecMulTransposeDotProductMulVecEq (L := L) x a (Pi.single i 1)
      rw [hYIdentity_2, neg_zero, PureShimura.L.traceIdentityTraceMulCommEq] at this
      simpa [single_dotProduct] using this
    have hNegZeroIdentity : ad L K a = 0 := aEqB_64 fun y => by rw [PureShimura.L.mulVecDotProductEq, hxa, neg_zero, zero_mulVec]
    have ha0 : a = 0 := by
      apply eq_zero_of_mulVec_eq_zero hk
      funext i
      have := PureShimura.L.traceIdentity (L := L) (Pi.single i 1) a
      rw [hNegZeroIdentity, mul_zero, trace_zero, single_dotProduct, one_mul] at this
      simpa using this
    apply rEqZero
    refine LinearMap.ext fun v => ?_
    rw [← haf, ha0, zero_dotProduct]; rfl
  have hle : D ≤ LinearMap.ker M.mulVecLin := Submodule.span_le.2 fun _ ⟨p, hp⟩ => by
    rw [← hp]; simp [hM]
  apply aEqB_64
  intro y
  have : y ∈ LinearMap.ker M.mulVecLin := hle (hD ▸ Submodule.mem_top)
  simpa using this

theorem mulIdentity_892 (hk : (isKillingDistinct L K).det ≠ 0) {z z' : FlipCondition n K} (hz : z ∈ cenImpl L K) (hz' : z' ∈ cenImpl L K) :
    z * z' = z' * z := by
  have hzcImpl : ∀ x, z * ad L K x = ad L K x * z := hz
  have hZModEqSpan : ∀ x, z' * ad L K x = ad L K x * z' := hz'
  have : z * z' - z' * z = 0 := mEqZero_9 hk fun x y => by
    have e1 : z' *ᵥ (ad L K x *ᵥ y) = ad L K (z' *ᵥ x) *ᵥ y := by rw [mulVec_mulVec, ← mulIdentity_715 hz']
    have e2 : z *ᵥ (ad L K (z' *ᵥ x) *ᵥ y) = ad L K (z' *ᵥ x) *ᵥ (z *ᵥ y) := by
      rw [mulVec_mulVec, hzcImpl, ← mulVec_mulVec]
    have e3Impl : z *ᵥ (ad L K x *ᵥ y) = ad L K x *ᵥ (z *ᵥ y) := by rw [mulVec_mulVec, hzcImpl, ← mulVec_mulVec]
    have e4 : z' *ᵥ (ad L K x *ᵥ (z *ᵥ y)) = ad L K (z' *ᵥ x) *ᵥ (z *ᵥ y) := by rw [mulVec_mulVec, ← mulIdentity_715 hz']
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e1, e2, e3Impl, e4, sub_self]
  exact sub_eq_zero.1 this

theorem iffNegMulVecNegEqIffEqNeg {h y : MatrixMvPolynomialCondition n K} {i : ℤ} : y ∈ wt L (-h) i ↔ y ∈ wt L h (-i) := by
  rw [iffEndMemEigenspaceIff_4, iffEndMemEigenspaceIff_4, PureShimura.L.matrixMapNegEq, neg_mulVec, neg_eq_iff_eq_neg, ← neg_smul]; push_cast; rfl

theorem unfoldEqTopIff_2 {c : ℕ} {h : MatrixMvPolynomialCondition n K} (hz : Zd L c h) : Zd L c (-h) := by
  unfold Zd at *
  refine eq_top_iff.2 (hz ▸ iSup₂_le fun i hi y hy => ?_)
  have hi' : -i ∈ Set.Icc (-c : ℤ) c := ⟨by linarith [hi.2], by linarith [hi.1]⟩
  exact (le_iSup₂ (f := fun j (_ : j ∈ Set.Icc (-c : ℤ) c) => wt L (-h) j) (-i) hi') (iffNegMulVecNegEqIffEqNeg.2 (by simpa using hy))

variable [CharZero K]
theorem isNilpotentEqP {N P : FlipCondition n K} (hN : IsNilpotent N) (h : N * P = 0) : IsNilpotent.exp N * P = P := by
  unfold IsNilpotent.exp
  rw [Finset.sum_mul, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [smul_mul_assoc, pow_succ, mul_assoc, h, mul_zero, smul_zero]
  · intro h0
    have h1 : nilpotencyClass N = 0 := by simpa using h0
    have : (1 : FlipCondition n K) = 0 := by simpa [h1] using pow_nilpotencyClass hN
    simp [show P = 0 by rw [← one_mul P, this, zero_mul]]

theorem isNilpotentEqP_2 {N P : FlipCondition n K} (hN : IsNilpotent N) (h : P * N = 0) : P * IsNilpotent.exp N = P := by
  unfold IsNilpotent.exp
  rw [Finset.mul_sum, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [mul_smul_comm, pow_succ', ← mul_assoc, h, zero_mul, smul_zero]
  · intro h0
    have h1 : nilpotencyClass N = 0 := by simpa using h0
    have : (1 : FlipCondition n K) = 0 := by simpa [h1] using pow_nilpotencyClass hN
    simp [show P = 0 by rw [← one_mul P, this, zero_mul]]

theorem sMembership_56 {A p : FlipCondition n K} (hp : p ∈ Algebra.adjoin ℚ {A}) (S : Submodule K (MatrixMvPolynomialCondition n K))
    (hS : ∀ z ∈ S, A *ᵥ z ∈ S) : ∀ z ∈ S, p *ᵥ z ∈ S := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff] at hx; subst hx; exact hS
  | algebraMap r =>
    intro z hz; rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact S.smul_of_tower_mem r hz
  | add x y _ _ hx hy => intro z hz; rw [add_mulVec]; exact S.add_mem (hx z hz) (hy z hz)
  | mul x y _ _ hx hy => intro z hz; rw [← mulVec_mulVec]; exact hx _ (hy z hz)

end sigmaInProof_10

section valMul_6
variable {R : Type} [Ring R]
theorem addEqOne_27 {g g' e : R} (h1 : g * g' = 1) (h4 : e * g' = g' * e) (h5 : e * e = e) :
    (g * e + (1 - e)) * (g' * e + (1 - e)) = 1 := by
  linear_combination (norm := noncomm_ring) g * h4 * e + h1 * e * e + h5 + h5 - g * h5 - g' * h5 - h4 * e
theorem addIdentity_1230 {g g' e A : R} (h1 : g' * g = 1) (h2 : e * A = A * e) (h3 : e * g = g * e) (h4 : e * g' = g' * e)
    (h5 : e * e = e) : (g * e + (1 - e)) * A = (g * e * A * g' + (1 - e) * A) * (g * e + (1 - e)) := by
  linear_combination (norm := noncomm_ring) g * h2 - g * e * A * h1 * e - g * h2 * e - g * A * h5 - g * e * A * h4 +
    g * A * h5 * g' - g * h2 * (1 - e) * g' + A * g * h5 + A * h3 * e + h2 * g * e - A * h5 - h2 * e
theorem addIdentity_926 {g e z : R} (hMulIdentity_13 : z * g = g * z) (hSubringMemDep : z * e = e * z) :
    z * (g * e + (1 - e)) = (g * e + (1 - e)) * z := by
  linear_combination (norm := noncomm_ring) hMulIdentity_13 * e + g * hSubringMemDep - hSubringMemDep
end valMul_6

section valMul_5
variable {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : SubsemiringDepSubringCondition n l}
  (d : subInProof_13 L l c a β B δ w t)

theorem linearMapIff_4 {y : MatrixMvPolynomialCondition n ℚ_[l]} : y ∈ LinearMap.range d.e.mulVecLin ↔ d.e *ᵥ y = y := by
  constructor
  · rintro ⟨z, rfl⟩; simp only [Matrix.mulVecLin_apply]; rw [mulVec_mulVec, d.ty.1.powMemIdeal.1]
  · intro h; exact ⟨y, by simpa using h⟩

theorem lieSub_11 : Lie.Sub L (LinearMap.range d.e.mulVecLin) := fun x hx y hy => by
  rw [linearMapIff_4] at hx hy ⊢
  show d.e *ᵥ (ad L ℚ_[l] x *ᵥ y) = ad L ℚ_[l] x *ᵥ y
  rw [mulVec_mulVec, ← (d.ty.1.powMemIdeal.2.2 x hx).1, ← mulVec_mulVec, hy]

theorem aEqZero_23 : ∀ a ∈ LinearMap.range d.e.mulVecLin,
    (∀ y ∈ LinearMap.range d.e.mulVecLin, ad L ℚ_[l] a *ᵥ y = 0) → a = 0 := fun a ha h => by
  rw [linearMapIff_4] at ha
  refine (d.ty.1.powMemIdeal.2.2 a ha).2 (aEqB_64 fun z => ?_)
  rw [← mulVec_mulVec, zero_mulVec]; exact h _ ⟨z, rfl⟩

theorem yIdentity_75 {y : MatrixMvPolynomialCondition n ℚ_[l]} (hy : d.e *ᵥ y = y) : d.e₁ *ᵥ y = y := by
  rw [← hy, mulVec_mulVec, d.cut.2.2.1]

theorem mulIdentity_902 {y : MatrixMvPolynomialCondition n ℚ_[l]} (hy : d.e *ᵥ y = y) :
    ad L ℚ_[l] y * (1 - d.e₁) = 0 ∧ (1 - d.e₁) * ad L ℚ_[l] y = 0 := by
  have h1 : ad L ℚ_[l] y = d.e₁ * ad L ℚ_[l] y := by
    conv_lhs => rw [← yIdentity_75 d hy]
    exact mulIdentity_715 d.cut.1 y
  have hc : d.e₁ * ad L ℚ_[l] y = ad L ℚ_[l] y * d.e₁ := d.cut.1 y
  exact ⟨by rw [mul_sub, mul_one, ← hc, ← h1, sub_self], by rw [sub_mul, one_mul, ← h1, sub_self]⟩

theorem mulIdentity_1111 {y : MatrixMvPolynomialCondition n ℚ_[l]} {g : SubsemiringDepSubringCondition n l} (hy : d.e *ᵥ y = y) (hg : matrixInProof_7 L y g) :
    g.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (1 - d.e₁) * g.1 = 1 - d.e₁ := by
  rw [hg.2]; exact ⟨isNilpotentEqP hg.1 (mulIdentity_902 d hy).1, isNilpotentEqP_2 hg.1 (mulIdentity_902 d hy).2⟩

theorem prodIdentity_177 (s : List (SubsemiringDepSubringCondition n l))
    (hs : ∀ g ∈ s, g.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (1 - d.e₁) * g.1 = 1 - d.e₁) :
    s.prod.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (1 - d.e₁) * s.prod.1 = 1 - d.e₁ := by
  induction s with
  | nil => simp
  | cons g s ih =>
    have hg := hs g (by simp)
    have ih' := ih fun x hx => hs x (List.mem_cons_of_mem _ hx)
    refine ⟨?_, ?_⟩
    · rw [List.prod_cons, Units.val_mul, mul_assoc, ih'.1, hg.1]
    · rw [List.prod_cons, Units.val_mul, ← mul_assoc, hg.2, ih'.2]

theorem mulIdentity_824 {c' : ℕ} {h : MatrixMvPolynomialCondition n ℚ_[l]} {r : ℝ} {u : SubsemiringDepSubringCondition n l}
    (hu : subfieldInProof_2 L (subIffIdeal l) c' (LinearMap.range d.e.mulVecLin) h r u) :
    u.1 * (1 - d.e₁) = 1 - d.e₁ ∧ (1 - d.e₁) * u.1 = 1 - d.e₁ := by
  obtain ⟨s, -, rfl, hs⟩ := hu
  exact prodIdentity_177 d s fun g hg => by
    obtain ⟨y, hy, -, hex⟩ := hs g hg
    exact mulIdentity_1111 d ((linearMapIff_4 d).1 (Submodule.mem_inf.1 hy).1) hex

theorem gIdentity_41 {y : MatrixMvPolynomialCondition n ℚ_[l]} {g g' : SubsemiringDepSubringCondition n l} (h1 : matrixInProof_7 L y g) (h2 : matrixInProof_7 L y g') : g = g' :=
  Units.ext (h1.2.trans h2.2.symm)

theorem mulIdentity_518 (hconj : ∀ y g (k : SubsemiringDepSubringCondition n l), matrixInProof_7 L y g → MvPolynomialIsHomogeneousCondition L k.1 → matrixInProof_7 L (k.1 *ᵥ y) (k * g * k⁻¹))
    {c' : ℕ} {h : MatrixMvPolynomialCondition n ℚ_[l]} {r : ℝ} {u : SubsemiringDepSubringCondition n l}
    (hu : subfieldInProof_2 L (subIffIdeal l) c' (LinearMap.range d.e.mulVecLin) h r u) : w * u = u * w := by
  have hwG := (cenIdentity_3 d.ww.1).1.1
  obtain ⟨s, -, rfl, hs⟩ := hu
  have hMulMemAdjoin : ∀ g ∈ s, w * g = g * w := fun g hg => by
    obtain ⟨y, hy, -, hex⟩ := hs g hg
    have hwy : w.1 *ᵥ y = y := by
      rw [← (linearMapIff_4 d).1 (Submodule.mem_inf.1 hy).1, mulVec_mulVec, d.ww.2.1]
    have h3 := hconj y g w hex hwG
    rw [hwy] at h3
    have := gIdentity_41 h3 hex
    calc w * g = w * g * w⁻¹ * w := by group
      _ = g * w := by rw [this]
  clear hs
  induction s with
  | nil => simp
  | cons g s ih =>
    have ih' := ih fun x hx => hMulMemAdjoin x (List.mem_cons_of_mem _ hx)
    calc w * (g :: s).prod = (w * g) * s.prod := by rw [List.prod_cons, mul_assoc]
      _ = g * (w * s.prod) := by rw [hMulMemAdjoin g (by simp), mul_assoc]
      _ = g * (s.prod * w) := by rw [ih']
      _ = (g :: s).prod * w := by rw [List.prod_cons, mul_assoc]

end valMul_5

section sigmaInProof_9
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] {v : Val K}

theorem matrixInProof_667 {M : FlipCondition n K} {ε : ℝ} (h : matrixInProof_25 v ε (M - 1)) (hε : ε ≤ 1) : matrixInProof_25 v 1 M := by
  have := matrixInProof_25.add (matrixInProof_382 h hε) (matrixMatrix_2 (v := v))
  simpa using this

theorem matrixMax {A B : FlipCondition n K} {ε ε' : ℝ} (hA : matrixInProof_25 v 1 A) (hB : matrixInProof_25 v ε (B - 1)) (hA' : matrixInProof_25 v ε' (A - 1))
    (hε : 0 ≤ ε) (hε' : 0 ≤ ε') : matrixInProof_25 v (max ε ε') (A * B - 1) := by
  have e : A * B - 1 = A * (B - 1) + (A - 1) := by noncomm_ring
  rw [e]
  exact matrixInProof_25.add (matrixInProof_382 (by simpa using hA.mul hB zero_le_one hε) (le_max_left _ _)) (matrixInProof_382 hA' (le_max_right _ _))

theorem matrixInProof_668 {r : ℝ} {g : GL (Fin n) K} (h : g ∈ mvPolynomialInProof_23 L v r) : matrixInProof_25 v |r| (g.1 - 1) ∧ matrixInProof_25 v |r| (g⁻¹.1 - 1) := by
  obtain ⟨-, h2⟩ := Subgroup.mem_inf.1 h
  have b := (Submonoid.mem_units_iff _ _).1 h2
  exact ⟨b.1.2, b.2.2⟩

theorem gMemMvPolynomial_6 {r : ℝ} {g : GL (Fin n) K} (hG : g ∈ G L K) (h1 : matrixInProof_25 v 1 g.1) (h2 : matrixInProof_25 v 1 g⁻¹.1)
    (h3 : matrixInProof_25 v |r| (g.1 - 1)) (h4 : matrixInProof_25 v |r| (g⁻¹.1 - 1)) : g ∈ mvPolynomialInProof_23 L v r :=
  Subgroup.mem_inf.2 ⟨hG, (Submonoid.mem_units_iff _ _).2 ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩⟩

theorem gMembership_17 {h : MatrixMvPolynomialCondition n K} {r : ℝ} {g : GL (Fin n) K} (h1 : matrixInProof_25 v 1 g.1) (h2 : matrixInProof_25 v 1 g⁻¹.1)
    (a1 : ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → subringInProof v s x → ∃ y ∈ lo L h i, subringInProof v s y ∧ subringInProof v (|r| * s) (g.1 *ᵥ x - y))
    (a2 : ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → subringInProof v s x → ∃ y ∈ lo L h i, subringInProof v s y ∧ subringInProof v (|r| * s) (g⁻¹.1 *ᵥ x - y)) :
    g ∈ intermediateFieldAlgebraicClosure L v h r := (Submonoid.mem_units_iff _ _).2 ⟨⟨h1, a1⟩, ⟨h2, a2⟩⟩

theorem existsSubring_24 {h : MatrixMvPolynomialCondition n K} {M : FlipCondition n K} {i : ℤ} {x y : MatrixMvPolynomialCondition n K} {s ε : ℝ} (hM : matrixInProof_25 v 1 M) (hs : 0 ≤ s)
    (hx : subringInProof v s x) (hy : y ∈ lo L h i) (he : subringInProof v (ε * s) (M *ᵥ x - y)) (hε : ε ≤ 1) (hε0 : 0 ≤ ε) :
    ∃ y ∈ lo L h i, subringInProof v s y ∧ subringInProof v (ε * s) (M *ᵥ x - y) := by
  refine ⟨y, hy, ?_, he⟩
  have h1 : subringInProof v s (M *ᵥ x) := by simpa using hM.inlIdentity hx zero_le_one hs
  have h2 : subringInProof v s (M *ᵥ x - y) := subringInProof_197 he (by nlinarith)
  have := subringInProof_220 h1 h2
  simpa using this

theorem mulVecMulVecMulVecSmulMem_9 {g g' : FlipCondition n K} (hg : MvPolynomialIsHomogeneousCondition L g) {h y : MatrixMvPolynomialCondition n K} {i : ℤ} (hy : y ∈ wt L h i) :
    g *ᵥ y ∈ wt L (g *ᵥ h) i := by
  rw [iffEndMemEigenspaceIff_4] at *
  rw [mulVec_mulVec, ← hg, ← mulVec_mulVec, hy, mulVec_smul]

theorem comapMulVecLinMem_4 {g : FlipCondition n K} (hg : MvPolynomialIsHomogeneousCondition L g) {h y : MatrixMvPolynomialCondition n K} {i : ℤ} (hy : y ∈ lo L h i) :
    g *ᵥ y ∈ lo L (g *ᵥ h) i := by
  have : lo L h i ≤ (lo L (g *ᵥ h) i).comap g.mulVecLin := iSup₂_le fun j hj z hz => by
    simp only [Submodule.mem_comap, Matrix.mulVecLin_apply]
    exact yMembership_14 hj (mulVecMulVecMulVecSmulMem_9 (g' := g) hg hz)
  exact this hy

theorem unfoldEqTopIff_3 {c : ℕ} {g : GL (Fin n) K} (hg : MvPolynomialIsHomogeneousCondition L g.1) {h : MatrixMvPolynomialCondition n K} (hz : Zd L c h) : Zd L c (g.1 *ᵥ h) := by
  unfold Zd at *
  refine eq_top_iff.2 fun z _ => ?_
  have hle : (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L h i) ≤ (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L (g.1 *ᵥ h) i).comap g.1.mulVecLin :=
    iSup₂_le fun i hi y hy => by
      simp only [Submodule.mem_comap, Matrix.mulVecLin_apply]
      exact (le_iSup₂ (f := fun j (_ : j ∈ Set.Icc (-c : ℤ) c) => wt L (g.1 *ᵥ h) j) i hi) (mulVecMulVecMulVecSmulMem_9 (g' := g.1) hg hy)
  have := hle (by rw [hz]; exact Submodule.mem_top (x := g⁻¹.1 *ᵥ z))
  simpa [Submodule.mem_comap, mulVec_mulVec] using this

end sigmaInProof_9

section valMul_4
variable {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : SubsemiringDepSubringCondition n l}
  (d : subInProof_13 L l c a β B δ w t)

include d in
theorem detNeZero_59 : (isKillingDistinct L ℚ_[l]).det ≠ 0 := by
  intro h0
  have := d.ok.1.2
  rw [h0, mul_zero, AbsoluteValue.map_zero, mul_zero] at this
  exact absurd this (by norm_num)

include d in
theorem lDistinct (h0 : β = 0) : l ≠ 3 := by
  rintro rfl
  have h := d.ok.1.2
  have hc : n + 2 ≤ c := d.ok.1.1
  rw [h0, pow_zero, one_mul] at h
  have e : (isKillingDistinct L ℚ_[3]).det = (((isKillingDistinct L ℤ).det : ℤ) : ℚ_[3]) := (Int.cast_det (isKillingDistinct L ℤ)).symm
  have e2 : ((2 * c).factorial : ℚ_[3]) * (isKillingDistinct L ℚ_[3]).det = ((((2 * c).factorial : ℤ) * (isKillingDistinct L ℤ).det : ℤ) : ℚ_[3]) := by
    rw [e]; push_cast; ring
  have hd : ((3 : ℕ) : ℤ) ∣ ((2 * c).factorial : ℤ) * (isKillingDistinct L ℤ).det :=
    Dvd.dvd.mul_right (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (by norm_num) (by omega))) _
  have hlt := (Padic.norm_intCast_lt_one_iff (p := 3)).2 hd
  change (1 : ℝ) ≤ ‖((2 * c).factorial : ℚ_[3]) * (isKillingDistinct L ℚ_[3]).det‖ at h
  rw [e2] at h
  linarith

theorem normBoundInProof_95 : (l : ℝ)⁻¹ ≤ ‖(3 : ℚ_[l])‖ ∧ ‖(3 : ℚ_[l])‖ ≤ 1 := by
  have hl := (Fact.out : l.Prime)
  have h3 : (3 : ℚ_[l]) = ((3 : ℕ) : ℚ_[l]) := by norm_num
  by_cases e : l = 3
  · subst e; rw [h3, Padic.norm_p]; constructor
    · push_cast; rfl
    · norm_num
  · have : ‖(3 : ℚ_[l])‖ = 1 := by
      rw [h3, Padic.norm_natCast_eq_one_iff, Nat.Prime.coprime_iff_not_dvd hl]
      intro hd
      rcases (Nat.prime_three.eq_one_or_self_of_dvd _ hd) with h | h
      · exact hl.one_lt.ne' h
      · exact e h
    rw [this]
    exact ⟨inv_le_one_of_one_le₀ lBound_9, le_rfl⟩

include d in
theorem powLeNorm_2 (D C : ℕ) (hC : D + 1 ≤ C) : ((l : ℝ) ^ β) ^ D / (l : ℝ) ^ (C * β) ≤ ‖(3 : ℚ_[l])‖ := by
  have hAlgebraMapNeZero : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  rcases Nat.eq_zero_or_pos β with h0 | hβ
  · subst h0
    have : ‖(3 : ℚ_[l])‖ = 1 := by
      have e := lDistinct d rfl
      have hl := (Fact.out : l.Prime)
      have h3 : (3 : ℚ_[l]) = ((3 : ℕ) : ℚ_[l]) := by norm_num
      rw [h3, Padic.norm_natCast_eq_one_iff, Nat.Prime.coprime_iff_not_dvd hl]
      intro hd
      rcases (Nat.prime_three.eq_one_or_self_of_dvd _ hd) with h | h
      · exact hl.one_lt.ne' h
      · exact e h
    simp [this]
  · refine le_trans ?_ (normBoundInProof_95 (l := l)).1
    rw [div_le_iff₀ (pow_pos hAlgebraMapNeZero _), le_inv_mul_iff₀ hAlgebraMapNeZero]
    calc (l : ℝ) * ((l : ℝ) ^ β) ^ D ≤ (l : ℝ) ^ β * ((l : ℝ) ^ β) ^ D := by
          gcongr; exact le_self_pow₀ lBound_9 (by omega)
      _ = (l : ℝ) ^ ((D + 1) * β) := by ring
      _ ≤ (l : ℝ) ^ (C * β) := pow_le_pow_right₀ lBound_9 (by nlinarith)

theorem kMemMvPolynomial {C : ℕ} {k : SubsemiringDepSubringCondition n l} (hk : k ∈ d.P C) : k ∈ mvPolynomialInProof_23 L (subIffIdeal l) ((l : ℝ) ^ (C * β))⁻¹ ∧
    k ∈ comapIffValuation_2 {d.e, w.1} ∧ k ∈ rangeIdentity_2 (d.x - d.e *ᵥ d.x) ∧ k ∈ intermediateFieldAlgebraicClosure L (subIffIdeal l) d.h ((l : ℝ) ^ (a + C * β))⁻¹ ∧
    k ∈ intermediateFieldAlgebraicClosure L (subIffIdeal l) d.h' ((l : ℝ) ^ (a + C * β))⁻¹ := by
  simp only [subInProof_13.P, Subgroup.mem_inf] at hk
  exact ⟨hk.1.1.1.1, hk.1.1.1.2, hk.1.1.2, hk.1.2, hk.2⟩

end valMul_4

section valMul_10
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K]

theorem mulIdentity_1470 {a b : MatrixMvPolynomialCondition n K} (h : ad L K a *ᵥ b = 0) : ad L K a * ad L K b = ad L K b * ad L K a := by
  have := PureShimura.L.mulIdentity_3 (L := L) a b
  rw [h, PureShimura.L.valueEqZero] at this
  exact sub_eq_zero.1 this.symm

theorem mulVecMulVecSmulMulVecMem {c : ℕ} {h : MatrixMvPolynomialCondition n K} (hz : Zd L c h) (ρ : ℤ → FlipCondition n K)
    (hρ : ∀ i j, ∀ y ∈ wt L h j, (j = i → ρ i *ᵥ y = y) ∧ (j ≠ i → ρ i *ᵥ y = 0)) (i : ℤ) (z : MatrixMvPolynomialCondition n K) :
    ρ i *ᵥ z ∈ wt L h i := by
  have : ad L K h * ρ i = (i : K) • ρ i := aEqB_67 hz fun j _ y hy => by
    rw [← mulVec_mulVec, smul_mulVec]
    by_cases hji : j = i
    · subst hji; rw [((hρ j j y hy).1 rfl)]; exact iffEndMemEigenspaceIff_4.1 hy
    · rw [(hρ i j y hy).2 hji, mulVec_zero, smul_zero]
  rw [iffEndMemEigenspaceIff_4, mulVec_mulVec, this, smul_mulVec]

theorem zEqIcc {c : ℕ} {h : MatrixMvPolynomialCondition n K} (hz : Zd L c h) (ρ : ℤ → FlipCondition n K)
    (hρ : ∀ i j, ∀ y ∈ wt L h j, (j = i → ρ i *ᵥ y = y) ∧ (j ≠ i → ρ i *ᵥ y = 0)) (z : MatrixMvPolynomialCondition n K) :
    z = ∑ i ∈ Finset.Icc (-c : ℤ) c, ρ i *ᵥ z := by
  have h1 : (1 : FlipCondition n K) = ∑ i ∈ Finset.Icc (-c : ℤ) c, ρ i := aEqB_67 hz fun j hj y hy => by
    rw [one_mulVec, Matrix.sum_mulVec, Finset.sum_eq_single j]
    · exact ((hρ j j y hy).1 rfl).symm
    · intro i _ hij; exact (hρ i j y hy).2 (Ne.symm hij)
    · intro hj'; exact absurd (Finset.mem_Icc.2 hj) hj'
  conv_lhs => rw [← one_mulVec z, h1]
  rw [Matrix.sum_mulVec]
end valMul_10

section valMul
variable {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : SubsemiringDepSubringCondition n l}
  (d : subInProof_13 L l c a β B δ w t)

theorem mulIdentity_1333 : ad L ℚ_[l] d.x * ad L ℚ_[l] d.h = ad L ℚ_[l] d.h * ad L ℚ_[l] d.x := by
  have h0 : ad L ℚ_[l] d.h *ᵥ d.x = 0 := by simpa [iffEndMemEigenspaceIff_4] using d.ty.1.cardIdentityEqZero.2.2.1
  exact (mulIdentity_1470 h0).symm

theorem linearMapMembership_3 {y : MatrixMvPolynomialCondition n ℚ_[l]} (hy : y ∈ LinearMap.range d.e.mulVecLin) :
    ad L ℚ_[l] d.x *ᵥ y ∈ LinearMap.range d.e.mulVecLin := by
  rw [linearMapIff_4] at hy ⊢
  have : ad L ℚ_[l] d.x *ᵥ y = d.e *ᵥ (ad L ℚ_[l] (d.e *ᵥ d.x) *ᵥ y) := by
    conv_lhs => rw [← hy]
    rw [mulVec_mulVec, mulIdentity_848 d, ← mulVec_mulVec]
  rw [this, mulVec_mulVec, d.ty.1.powMemIdeal.1]

theorem linearMapMembership_2 {y : MatrixMvPolynomialCondition n ℚ_[l]} (hy : y ∈ LinearMap.range d.e.mulVecLin) :
    ad L ℚ_[l] d.h *ᵥ y ∈ LinearMap.range d.e.mulVecLin :=
  lieSub_11 d d.h ((linearMapIff_4 d).2 d.ty.1.mem.1) y hy

theorem yEqZero_35 {RangeStepCondition_2 : ℕ} (hg : SubringAdjoinCondition L l β RangeStepCondition_2 c) {y : MatrixMvPolynomialCondition n ℚ_[l]} {k : ℤ}
    (hyV : y ∈ LinearMap.range d.e.mulVecLin) (uniformPoints_2 : y ∈ lo L (-d.h) (-1)) (hyx : y ∈ wt L d.x k)
    (hk : ¬ |k| ≤ 1) : y = 0 := by
  have hb : subringInProof (subIffIdeal l) ((l : ℝ) ^ β) d.h := d.valuationLePow.1 d.h (by simp)
  choose ρ hρ using fun i : ℤ => hg d.h d.ty.1.cardIdentityEqZero.1 hb {i}
  have hLamBound_4 : ∀ i j, ∀ y ∈ wt L d.h j, (j = i → ρ i *ᵥ y = y) ∧ (j ≠ i → ρ i *ᵥ y = 0) := fun i j y hy =>
    ⟨fun e => ((hρ i).2.2 j y hy).1 (by simp [e]), fun e => ((hρ i).2.2 j y hy).2 (by simpa using e)⟩
  rw [zEqIcc d.ty.1.cardIdentityEqZero.1 ρ hLamBound_4 y]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : ρ i *ᵥ y ∈ LinearMap.range d.e.mulVecLin := sMembership_56 (hρ i).1 _ (fun z hz => linearMapMembership_2 d hz) y hyV
  have h2 : ρ i *ᵥ y ∈ wt L d.x k :=
    sMembership_56 (hρ i).1 (wt L d.x k) (fun z hz => mulVecMulVecMulVecSmulMem_8 (mulIdentity_1333 d).symm hz) y hyx
  have h3 := mulVecMulVecSmulMulVecMem d.ty.1.cardIdentityEqZero.1 ρ hLamBound_4 i y
  by_cases hi : i = 0
  · subst hi
    have hle : lo L (-d.h) (-1) ≤ LinearMap.ker (ρ 0).mulVecLin := iSup₂_le fun j hj z hz => by
      have := (hLamBound_4 0 (-j) z (iffNegMulVecNegEqIffEqNeg.1 hz)).2 (by omega)
      simpa using this
    simpa using hle uniformPoints_2
  · by_contra hNeInProof
    exact hk (d.ty.1.subalgebraGt _ i k ((linearMapIff_4 d).1 h1) h3 h2 hNeInProof hi).1

theorem subringInProof_496 {RangeStepCondition_2 : ℕ} (hg : SubringAdjoinCondition L l β RangeStepCondition_2 c) {y : MatrixMvPolynomialCondition n ℚ_[l]} {r : ℝ} (hr : 0 ≤ r)
    (hyV : y ∈ LinearMap.range d.e.mulVecLin) (uniformPoints_2 : y ∈ lo L (-d.h) (-1)) (hy : subringInProof (subIffIdeal l) r y) :
    subringInProof (subIffIdeal l) ((l : ℝ) ^ a * (((l : ℝ) ^ β) ^ RangeStepCondition_2 * r)) (d.t₀⁻¹.1 *ᵥ y) := by
  obtain ⟨π, hπ⟩ := existsAdjoinMatrix d hg
  have hπ' : ∀ i j, ∀ y ∈ wt L d.x j, (j = i → π i *ᵥ y = y) ∧ (j ≠ i → π i *ᵥ y = 0) :=
    fun i j y hy => (hπ i).2.2 j y hy
  have hs := mEqIcc d π hπ' (fun i => (l : ℚ_[l]) ^ (-((a : ℤ) * i))) (fun j y hy => powIdentity_260 d hy)
  have hxh : ad L ℚ_[l] d.x * ad L ℚ_[l] (-d.h) = ad L ℚ_[l] (-d.h) * ad L ℚ_[l] d.x := by
    rw [PureShimura.L.matrixMapNegEq, mul_neg, neg_mul, mulIdentity_1333 d]
  have hB : (0 : ℝ) ≤ (l : ℝ) ^ a * (((l : ℝ) ^ β) ^ RangeStepCondition_2 * r) := mul_nonneg (by positivity) (mul_nonneg (by positivity) hr)
  rw [hs, Matrix.sum_mulVec]
  intro p
  rw [Finset.sum_apply]
  refine logBound_12 _ hB fun i _ => ?_
  rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, map_mul]
  by_cases hk : |i| ≤ 1
  · have h1 : ‖(l : ℚ_[l]) ^ (-((a : ℤ) * i))‖ ≤ (l : ℝ) ^ a := by
      rw [Padic.norm_p_zpow, neg_neg, ← zpow_natCast]
      apply zpow_le_zpow_right₀ lBound_9
      have := abs_le.1 hk
      have ha : (0 : ℤ) ≤ a := by positivity
      nlinarith
    exact mul_le_mul h1 ((hπ i).2.1.inlIdentity hy (by positivity) hr p) ((subIffIdeal l).ν.nonneg _) (by positivity)
  · have h0 : π i *ᵥ y = 0 := yEqZero_35 d hg
      (sMembership_56 (hπ i).1 _ (fun z hz => linearMapMembership_3 d hz) y hyV)
      (sMembership_56 (hπ i).1 (lo L (-d.h) (-1)) (fun z hz => comapMulVecLinMem_2 hxh (-1) hz) y uniformPoints_2)
      (mulVecMulVecSmulMulVecMem d.ty.1.cardIdentityEqZero.2.1 π hπ' i y) hk
    rw [h0, Pi.zero_apply, AbsoluteValue.map_zero, mul_zero]; exact hB

end valMul

section valMul_2
variable {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : SubsemiringDepSubringCondition n l}
  (d : subInProof_13 L l c a β B δ w t)

theorem commuteInProof_50 {z : MatrixMvPolynomialCondition n ℚ_[l]} {M : FlipCondition n ℚ_[l]} (hz : Commute (ad L ℚ_[l] z) M) {G' : SubsemiringDepSubringCondition n l} (hG' : matrixInProof_7 L z G') :
    Commute G'.1 M := by
  rw [hG'.2]; unfold IsNilpotent.exp
  exact Commute.sum_left _ _ _ fun i _ => (hz.pow_left i).smul_left _

theorem mulIdentity_1016 : t⁻¹.1 * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * t⁻¹.1 := by
  obtain ⟨realInProof_49, intermediateFieldAdjoin_53⟩ := subgroupMemInfMem d
  obtain ⟨⟨-, hCenIdentity_3⟩, -, -⟩ := cenIdentity_3 realInProof_49
  have hPolynomialIdentity_8 : t⁻¹.1 *ᵥ d.h' = d.h' := by
    conv_lhs => rw [← intermediateFieldAdjoin_53]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  rw [hCenIdentity_3, hPolynomialIdentity_8]

theorem mulMembership_23 {RangeStepCondition_2 etaleCoordinates submoduleExt C : ℕ} (hC : etaleCoordinates + RangeStepCondition_2 + submoduleExt + 2 ≤ C) (hg : SubringAdjoinCondition L l β RangeStepCondition_2 c)
    (hgu : subgroupInProof_27 L ℚ_[l] ≤ G L ℚ_[l])
    (hconj : ∀ y g (k : SubsemiringDepSubringCondition n l), matrixInProof_7 L y g → MvPolynomialIsHomogeneousCondition L k.1 → matrixInProof_7 L (k.1 *ᵥ y) (k * g * k⁻¹))
    (hexpImpl : ∀ y, IsNilpotent (ad L ℚ_[l] y) → ∃ g, matrixInProof_7 L y g ∧ matrixInProof_7 L (-y) g⁻¹ ∧ ∀ r, 0 ≤ r → r ≤ (l : ℝ) ^ β →
      subringInProof (subIffIdeal l) r y → matrixInProof_25 (subIffIdeal l) (((l : ℝ) ^ β) ^ etaleCoordinates * r) (g.1 - 1))
    {q : SubsemiringDepSubringCondition n l} {y : MatrixMvPolynomialCondition n ℚ_[l]} (hyV : y ∈ LinearMap.range d.e.mulVecLin) (uniformPoints_2 : y ∈ lo L (-d.h) (-1))
    (hy : subringInProof (subIffIdeal l) (((l : ℝ) ^ β) ^ submoduleExt * ((l : ℝ) ^ (a + C * β))⁻¹) y) (hq : matrixInProof_7 L y q) :
    t⁻¹ * q * t ∈ d.K' := by
  have hAlgebraMapNeZero : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have integerInProof_23 : (l : ℝ) ≠ 0 := hAlgebraMapNeZero.ne'
  have hb0Impl : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  obtain ⟨realInProof_49, intermediateFieldAdjoin_53⟩ := subgroupMemInfMem d
  obtain ⟨⟨hHt, hCenIdentity_3⟩, -, -⟩ := cenIdentity_3 realInProof_49
  have hQ : matrixInProof_7 L (t⁻¹.1 *ᵥ y) (t⁻¹ * q * t) := by simpa using hconj y q t⁻¹ hq hCenIdentity_3
  have hti : t⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 := by rw [← Units.val_mul]; congr 1; group
  have hr0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ submoduleExt * ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have hz0Impl : subringInProof (subIffIdeal l) ((l : ℝ) ^ β * ((l : ℝ) ^ a * (((l : ℝ) ^ β) ^ RangeStepCondition_2 * (((l : ℝ) ^ β) ^ submoduleExt *
      ((l : ℝ) ^ (a + C * β))⁻¹)))) (t⁻¹.1 *ᵥ y) := by
    rw [hti, ← mulVec_mulVec]
    exact d.valuationLePow.2.2.2.2.inlIdentity (subringInProof_496 d hg hr0 hyV uniformPoints_2 hy) hb0Impl (by positivity)
  have e1 : (l : ℝ) ^ β * ((l : ℝ) ^ a * (((l : ℝ) ^ β) ^ RangeStepCondition_2 * (((l : ℝ) ^ β) ^ submoduleExt *
      ((l : ℝ) ^ (a + C * β))⁻¹))) = ((l : ℝ) ^ β) ^ (RangeStepCondition_2 + submoduleExt + 1) / (l : ℝ) ^ (C * β) := by
    rw [pow_add (l : ℝ) a]; field_simp; ring
  have hz : subringInProof (subIffIdeal l) (((l : ℝ) ^ β) ^ (RangeStepCondition_2 + submoduleExt + 1) / (l : ℝ) ^ (C * β)) (t⁻¹.1 *ᵥ y) := e1 ▸ hz0Impl
  have boundedDegree_142 : ((l : ℝ) ^ β) ^ (RangeStepCondition_2 + submoduleExt + 1) / (l : ℝ) ^ (C * β) ≤ (l : ℝ) ^ β := by
    rw [div_le_iff₀ (pow_pos hAlgebraMapNeZero _)]
    calc ((l : ℝ) ^ β) ^ (RangeStepCondition_2 + submoduleExt + 1) = (l : ℝ) ^ β * (l : ℝ) ^ ((RangeStepCondition_2 + submoduleExt) * β) := by ring
      _ ≤ (l : ℝ) ^ β * (l : ℝ) ^ (C * β) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ lBound_9 (by nlinarith)) hb0Impl
  have kInProof : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ (RangeStepCondition_2 + submoduleExt + 1) / (l : ℝ) ^ (C * β) := by positivity
  obtain ⟨g', hDetEqOne, hHgIdentity_2, hHmono_3⟩ := hexpImpl _ hQ.1
  have hEuclideanDomainIdentity_2 : t⁻¹ * q * t = g' := gIdentity_41 hQ hDetEqOne
  obtain ⟨g'', hGNeg, -, hGNeg_2⟩ := hexpImpl (-(t⁻¹.1 *ᵥ y)) (by rw [PureShimura.L.matrixMapNegEq]; exact hQ.1.neg)
  have hQi : (t⁻¹ * q * t)⁻¹ = g'' := by rw [hEuclideanDomainIdentity_2]; exact gIdentity_41 hHgIdentity_2 hGNeg
  have hε : ((l : ℝ) ^ β) ^ etaleCoordinates * (((l : ℝ) ^ β) ^ (RangeStepCondition_2 + submoduleExt + 1) / (l : ℝ) ^ (C * β)) ≤ ‖(3 : ℚ_[l])‖ := by
    rw [← mul_div_assoc, ← pow_add]; exact powLeNorm_2 d _ C (by omega)
  have hn3 := normBoundInProof_95 (l := l)
  have h3a : |‖(3 : ℚ_[l])‖| = ‖(3 : ℚ_[l])‖ := abs_of_nonneg (norm_nonneg _)
  have hQ1Impl : matrixInProof_25 (subIffIdeal l) |‖(3 : ℚ_[l])‖| ((t⁻¹ * q * t).1 - 1) := by
    rw [h3a, hEuclideanDomainIdentity_2]; exact matrixInProof_382 (hHmono_3 _ kInProof boundedDegree_142 hz) hε
  have hQ2Impl : matrixInProof_25 (subIffIdeal l) |‖(3 : ℚ_[l])‖| ((t⁻¹ * q * t)⁻¹.1 - 1) := by
    rw [h3a, hQi]; exact matrixInProof_382 (hGNeg_2 _ kInProof boundedDegree_142 (fun i => by simpa using hz i)) hε
  have hMvPolynomialIdentity_37 : matrixInProof_25 (subIffIdeal l) 1 (t⁻¹ * q * t).1 := matrixInProof_667 hQ1Impl (by rw [h3a]; exact hn3.2)
  have hLeFloorIdentity : matrixInProof_25 (subIffIdeal l) 1 (t⁻¹ * q * t)⁻¹.1 := matrixInProof_667 hQ2Impl (by rw [h3a]; exact hn3.2)
  have hQBound_3 : q ∈ G L ℚ_[l] := hgu (Subgroup.subset_closure ⟨y, hq⟩)
  have hMvPolynomialIdentity_14 : t⁻¹ * q * t ∈ G L ℚ_[l] := mul_mem (mul_mem (inv_mem realInProof_49) hQBound_3) realInProof_49
  have hPowBound_80 : t⁻¹ * q * t ∈ subgroupInProof_7 L l := show _ ∈ mvPolynomialInProof_23 L (subIffIdeal l) ‖(3 : ℚ_[l])‖ from
    gMemMvPolynomial_6 hMvPolynomialIdentity_14 hMvPolynomialIdentity_37 hLeFloorIdentity hQ1Impl hQ2Impl
  have hMemUnitsIff_2 : ad L ℚ_[l] d.h' *ᵥ (t⁻¹.1 *ᵥ y) = 0 := by
    have hy1 : d.e₁ *ᵥ y = y := yIdentity_75 d ((linearMapIff_4 d).1 hyV)
    rw [mulVec_mulVec, ← mulIdentity_1016 d, ← mulVec_mulVec, ← hy1, mulVec_mulVec (M := ad L ℚ_[l] d.h'), mulEqZero_49 d,
      zero_mulVec, mulVec_zero]
  have c1 : Commute (t⁻¹ * q * t).1 (ad L ℚ_[l] d.h') :=
    commuteInProof_50 (show Commute (ad L ℚ_[l] d.h') _ from mulIdentity_1470 hMemUnitsIff_2).symm hQ
  have hMatrixIdentity_24 : matrixInProof_7 L (-(t⁻¹.1 *ᵥ y)) (t⁻¹ * q * t)⁻¹ := by rw [hEuclideanDomainIdentity_2]; exact hHgIdentity_2
  have hMulVecNegIdentity_2 : ad L ℚ_[l] d.h' *ᵥ (-(t⁻¹.1 *ᵥ y)) = 0 := by rw [mulVec_neg, hMemUnitsIff_2, neg_zero]
  have c2 : Commute (t⁻¹ * q * t)⁻¹.1 (ad L ℚ_[l] d.h') :=
    commuteInProof_50 (show Commute (ad L ℚ_[l] d.h') _ from mulIdentity_1470 hMulVecNegIdentity_2).symm hMatrixIdentity_24
  have hKpImpl : t⁻¹ * q * t ∈ intermediateFieldAlgebraicClosure L (subIffIdeal l) d.h' ((l : ℝ) ^ a)⁻¹ := gMembership_17 hMvPolynomialIdentity_37 hLeFloorIdentity
    (fun i x hx s hs hxs => ⟨_, comapMulVecLinMem_2 c1.eq i hx, by simpa using hMvPolynomialIdentity_37.inlIdentity hxs zero_le_one hs,
      by rw [sub_self]; exact subringInProof_274 (mul_nonneg (abs_nonneg _) hs)⟩)
    (fun i x hx s hs hxs => ⟨_, comapMulVecLinMem_2 c2.eq i hx, by simpa using hLeFloorIdentity.inlIdentity hxs zero_le_one hs,
      by rw [sub_self]; exact subringInProof_274 (mul_nonneg (abs_nonneg _) hs)⟩)
  exact Subgroup.mem_inf.2 ⟨hPowBound_80, hKpImpl⟩

end valMul_2

section valMul_7
variable {R : Type} [Ring R]
theorem addEqOne_9 {k k' e : R} (h1 : k * k' = 1) (h3 : e * k = k * e) (h5 : e * e = e) :
    (e + (1 - e) * k) * (e + (1 - e) * k') = 1 := by
  linear_combination (norm := noncomm_ring) h5 - h5 * k' - k * h5 - h3 * e + (1 - e) * h1 + h5 * k * k' +
    (1 - e) * h3 * k'
theorem addIdentity_380 {g g' e k : R} (h1 : g' * g = 1) (h3 : e * g = g * e) (hE : (1 - e) * g = (1 - e) * k) :
    (g' * e + (1 - e)) * g = e + (1 - e) * k := by
  linear_combination (norm := noncomm_ring) h1 * e + g' * h3 + hE
theorem addIdentity_501 {u k e : R} (hu1 : e * u = u * e) (hAddLeLog : (1 - e) * k = k * (1 - e)) (squarefreeInProof_10 : (1 - e) * u = 1 - e)
    (algebraMapRatFunc_6 : u * (1 - e) = 1 - e) : (e + (1 - e) * k) * u = u * (e + (1 - e) * k) := by
  linear_combination (norm := noncomm_ring) hu1 + hAddLeLog * u + k * squarefreeInProof_10 - algebraMapRatFunc_6 * k - hAddLeLog
theorem addEqSub_14 {g e : R} (h5 : e * e = e) : (g * e + (1 - e)) * (1 - e) = 1 - e := by
  linear_combination (norm := noncomm_ring) h5 - g * h5
end valMul_7

section valMul_9
variable {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : SubsemiringDepSubringCondition n l}
  (d : subInProof_13 L l c a β B δ w t)

theorem commuteInProof_49 : Commute (d.t₀⁻¹ * t).1 (ad L ℚ_[l] d.h') ∧ Commute (d.t₀⁻¹ * t)⁻¹.1 (ad L ℚ_[l] d.h') := by
  obtain ⟨realInProof_49, intermediateFieldAdjoin_53⟩ := subgroupMemInfMem d
  obtain ⟨⟨hHt, -⟩, -, -⟩ := cenIdentity_3 realInProof_49
  have hCommuteIdentity_3 : Commute t.1 (ad L ℚ_[l] d.h') := by show _ = _; rw [hHt, intermediateFieldAdjoin_53]
  have hCommuteIdentity_5 : Commute t⁻¹.1 (ad L ℚ_[l] d.h') := mulIdentity_1016 d
  have hCommuteIdentity_6 := commuteInProof_28 d (M := ad L ℚ_[l] d.h') (mulIdentity_842 d).symm
  refine ⟨?_, ?_⟩
  · rw [Units.val_mul]; exact hCommuteIdentity_6.2.mul_left hCommuteIdentity_3
  · rw [_root_.mul_inv_rev, inv_inv, Units.val_mul]; exact hCommuteIdentity_5.mul_left hCommuteIdentity_6.1

theorem prodIdentity_71 (s : List (SubsemiringDepSubringCondition n l)) (x : SubsemiringDepSubringCondition n l) : x⁻¹ * s.prod * x = (s.map fun q => x⁻¹ * q * x).prod := by
  induction s with
  | nil => simp
  | cons q s ih => rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]; group

theorem subfieldInProof_90 {c' : ℕ} {V : Submodule ℚ_[l] (MatrixMvPolynomialCondition n ℚ_[l])} {h : MatrixMvPolynomialCondition n ℚ_[l]} {r r' : ℝ} {u : SubsemiringDepSubringCondition n l}
    (hu : subfieldInProof_2 L (subIffIdeal l) c' V h r u) (hr : r ≤ r') : subfieldInProof_2 L (subIffIdeal l) c' V h r' u := by
  obtain ⟨s, h1, h2, h3⟩ := hu
  exact ⟨s, h1, h2, fun g hg => by obtain ⟨y, hy, hyr, hex⟩ := h3 g hg; exact ⟨y, hy, subringInProof_197 hyr hr, hex⟩⟩

end valMul_9

section valMul_3
variable {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : SubsemiringDepSubringCondition n l}
  (d : subInProof_13 L l c a β B δ w t)

theorem matrixSubring_16 {C : ℕ} (hC : 4 ≤ C) {κ Y : SubsemiringDepSubringCondition n l} (hMem_37 : κ ∈ intermediateFieldAlgebraicClosure L (subIffIdeal l) d.h' ((l : ℝ) ^ (a + C * β))⁻¹)
    (hOneStrictBound_3 : matrixInProof_25 (subIffIdeal l) |((l : ℝ) ^ (C * β))⁻¹| (κ.1 - 1))
    (hY : Y.1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ.1) * (d.t₀⁻¹ * t).1) :
    matrixInProof_25 (subIffIdeal l) 1 Y.1 ∧ matrixInProof_25 (subIffIdeal l) |‖(3 : ℚ_[l])‖| (Y.1 - 1) ∧
    ∀ i, ∀ x ∈ lo L d.h' i, ∀ s, 0 ≤ s → subringInProof (subIffIdeal l) s x → ∃ y ∈ lo L d.h' i, subringInProof (subIffIdeal l) s y ∧
      subringInProof (subIffIdeal l) (|((l : ℝ) ^ a)⁻¹| * s) (Y.1 *ᵥ x - y) := by
  have hAlgebraMapNeZero : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hb1 := powBoundInProof_255 (l := l) β
  have hb0Impl : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  have hm := d.valuationLePow.2.2.2.1
  have hmi := d.valuationLePow.2.2.2.2
  have hEb : matrixInProof_25 (subIffIdeal l) ((l : ℝ) ^ β) (1 - d.e₁) := matrixInProof_581 (matrixInProof_382 matrixMatrix_2 hb1) d.valuationLePow.2.2.1
  have hFinrankEqIsIntegralClosure : |((l : ℝ) ^ (C * β))⁻¹| = ((l : ℝ) ^ (C * β))⁻¹ := abs_of_pos (inv_pos.2 (pow_pos hAlgebraMapNeZero _))
  have hHahnSeriesIdentity : Y.1 - 1 = (d.t₀⁻¹ * t)⁻¹.1 * ((1 - d.e₁) * (κ.1 - 1)) * (d.t₀⁻¹ * t).1 := by
    rw [hY, show d.e₁ + (1 - d.e₁) * κ.1 = 1 + (1 - d.e₁) * (κ.1 - 1) by noncomm_ring, mul_add, add_mul, mul_one,
      Units.inv_mul, add_sub_cancel_left]
  have coeffInProof_53 : ((l : ℝ) ^ β) ^ 3 * ((l : ℝ) ^ (C * β))⁻¹ ≤ 1 := by
    rw [mul_inv_le_iff₀ (pow_pos hAlgebraMapNeZero _), one_mul, ← pow_mul]
    exact pow_le_pow_right₀ lBound_9 (by nlinarith)
  have hbnd : matrixInProof_25 (subIffIdeal l) ((l : ℝ) ^ β * ((l : ℝ) ^ β * |((l : ℝ) ^ (C * β))⁻¹|) * (l : ℝ) ^ β) (Y.1 - 1) := by
    rw [hHahnSeriesIdentity]; exact (hmi.mul (hEb.mul hOneStrictBound_3 hb0Impl (abs_nonneg _)) hb0Impl (by positivity)).mul hm (by positivity) hb0Impl
  have h3 := powLeNorm_2 d 3 C (by omega)
  have hle3 : (l : ℝ) ^ β * ((l : ℝ) ^ β * |((l : ℝ) ^ (C * β))⁻¹|) * (l : ℝ) ^ β ≤ ‖(3 : ℚ_[l])‖ := by
    rw [hFinrankEqIsIntegralClosure]; refine le_trans (le_of_eq ?_) h3; rw [div_eq_mul_inv]; ring
  have h3a : |‖(3 : ℚ_[l])‖| = ‖(3 : ℚ_[l])‖ := abs_of_nonneg (norm_nonneg _)
  have hSubringBound_7 : matrixInProof_25 (subIffIdeal l) |‖(3 : ℚ_[l])‖| (Y.1 - 1) := by rw [h3a]; exact matrixInProof_382 hbnd hle3
  have hBallMembership_6 : matrixInProof_25 (subIffIdeal l) 1 Y.1 := matrixInProof_667 hSubringBound_7 (by rw [h3a]; exact (normBoundInProof_95 (l := l)).2)
  refine ⟨hBallMembership_6, hSubringBound_7, fun i x hx s hs hxs => ?_⟩
  obtain ⟨hCommuteEqMulLeft, hCommuteEqMulLeft_2⟩ := commuteInProof_49 d
  have hmxImpl := comapMulVecLinMem_2 hCommuteEqMulLeft.eq i hx
  obtain ⟨y₁, hy₁, -, hHeq_2⟩ := subringInProof_182 hMem_37 i _ hmxImpl ((l : ℝ) ^ β * s) (mul_nonneg hb0Impl hs) (hm.inlIdentity hxs hb0Impl hs)
  have ce : d.e₁ * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * d.e₁ := d.cut.1 d.h'
  have subalgebraMatrixOfReal : (1 - d.e₁) * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * (1 - d.e₁) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, ce]
  have hy₀ : (d.t₀⁻¹ * t)⁻¹.1 *ᵥ (d.e₁ *ᵥ ((d.t₀⁻¹ * t).1 *ᵥ x) + (1 - d.e₁) *ᵥ y₁) ∈ lo L d.h' i :=
    comapMulVecLinMem_2 hCommuteEqMulLeft_2.eq i (Submodule.add_mem _ (comapMulVecLinMem_2 ce i hmxImpl) (comapMulVecLinMem_2 subalgebraMatrixOfReal i hy₁))
  have hErrBound : Y.1 *ᵥ x - (d.t₀⁻¹ * t)⁻¹.1 *ᵥ (d.e₁ *ᵥ ((d.t₀⁻¹ * t).1 *ᵥ x) + (1 - d.e₁) *ᵥ y₁) =
      (d.t₀⁻¹ * t)⁻¹.1 *ᵥ ((1 - d.e₁) *ᵥ (κ.1 *ᵥ ((d.t₀⁻¹ * t).1 *ᵥ x) - y₁)) := by
    rw [hY]; simp only [← mulVec_mulVec, add_mulVec, mulVec_sub, mulVec_add]; abel
  have hMulEqJ := hmi.inlIdentity (hEb.inlIdentity hHeq_2 hb0Impl (mul_nonneg (abs_nonneg _) (mul_nonneg hb0Impl hs))) hb0Impl
    (mul_nonneg hb0Impl (mul_nonneg (abs_nonneg _) (mul_nonneg hb0Impl hs)))
  have hra : |((l : ℝ) ^ a)⁻¹| = ((l : ℝ) ^ a)⁻¹ := abs_of_pos (inv_pos.2 (pow_pos hAlgebraMapNeZero _))
  have isAlgebraicInProof_152 : |((l : ℝ) ^ (a + C * β))⁻¹| = ((l : ℝ) ^ a)⁻¹ * ((l : ℝ) ^ (C * β))⁻¹ := by
    rw [abs_of_pos (inv_pos.2 (pow_pos hAlgebraMapNeZero _)), pow_add, mul_inv]
  have hfin : (l : ℝ) ^ β * ((l : ℝ) ^ β * (|((l : ℝ) ^ (a + C * β))⁻¹| * ((l : ℝ) ^ β * s))) ≤
      |((l : ℝ) ^ a)⁻¹| * s := by
    rw [isAlgebraicInProof_152, hra]
    calc _ = (((l : ℝ) ^ β) ^ 3 * ((l : ℝ) ^ (C * β))⁻¹) * (((l : ℝ) ^ a)⁻¹ * s) := by ring
      _ ≤ 1 * (((l : ℝ) ^ a)⁻¹ * s) := mul_le_mul_of_nonneg_right coeffInProof_53 (mul_nonneg (inv_nonneg.2 (by positivity)) hs)
      _ = _ := one_mul _
  rw [← hErrBound] at hMulEqJ
  exact existsSubring_24 hBallMembership_6 hs hxs hy₀ (subringInProof_197 hMulEqJ hfin)
    (by rw [hra]; exact inv_le_one_of_one_le₀ (one_le_pow₀ lBound_9)) (abs_nonneg _)

end valMul_3

section valMul_8
variable {n : ℕ} {L : LieLattice n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : SubsemiringDepSubringCondition n l}
  (d : subInProof_13 L l c a β B δ w t)

theorem subgroupEqAdd {g : SubsemiringDepSubringCondition n l} (hDerivativeIdentity_2 : g ∈ G L ℚ_[l]) (hgh : g.1 *ᵥ d.h = d.h) (hEvalEqZero : w * g = g * w) {ε : ℝ}
    (hε0 : 0 ≤ ε) (h1 : matrixInProof_25 (subIffIdeal l) ε (g.1 - 1)) (h2 : matrixInProof_25 (subIffIdeal l) ε (g⁻¹.1 - 1))
    (hε : ε * (l : ℝ) ^ β ≤ ‖(3 : ℚ_[l])‖) :
    ∃ m₁ : SubsemiringDepSubringCondition n l, m₁ ∈ subgroupInProof_7 L l ⊓ comapIffValuation_2 {δ.1, w.1} ∧ m₁⁻¹.1 = g⁻¹.1 * d.e₁ + (1 - d.e₁) := by
  obtain ⟨⟨carrierInProof_20, hCenIdentity_5⟩, hgcImpl, hContinuousAtEqContinuousApply⟩ := cenIdentity_3 hDerivativeIdentity_2
  have he : d.e₁ * d.e₁ = d.e₁ := d.cut.2.1
  have c1 : d.e₁ * g.1 = g.1 * d.e₁ := hgcImpl _ d.cut.1
  have c2 : d.e₁ * g⁻¹.1 = g⁻¹.1 * d.e₁ := hContinuousAtEqContinuousApply _ d.cut.1
  let m₁ : SubsemiringDepSubringCondition n l := ⟨g.1 * d.e₁ + (1 - d.e₁), g⁻¹.1 * d.e₁ + (1 - d.e₁), addEqOne_27 (Units.mul_inv g) c2 he,
    addEqOne_27 (Units.inv_mul g) c1 he⟩
  have hCenEqBy_2 : (1 - d.e₁) ∈ cenImpl L ℚ_[l] := by
    intro x; rw [sub_mul, mul_sub, one_mul, mul_one, d.cut.1 x]
  have hCoeffEqZero : MvPolynomialIsHomogeneousCondition L m₁.1 := fun x => by
    have hx : ad L ℚ_[l] (m₁.1 *ᵥ x) = g.1 * d.e₁ * ad L ℚ_[l] x * g⁻¹.1 + (1 - d.e₁) * ad L ℚ_[l] x := by
      show ad L ℚ_[l] ((g.1 * d.e₁ + (1 - d.e₁)) *ᵥ x) = _
      rw [add_mulVec, PureShimura.L.addIdentity_2, ← mulVec_mulVec, carrierInProof_20.singleIdentity_3 (Units.mul_inv g), mulIdentity_715 d.cut.1, mulIdentity_715 hCenEqBy_2]
      simp only [mul_assoc]
    rw [hx]
    exact addIdentity_1230 (Units.inv_mul g) (d.cut.1 x) c1 c2 he
  have hFderivIdentityIdentity_6 : MvPolynomialIsHomogeneousCondition L m₁⁻¹.1 := hCoeffEqZero.fderivIdentity (Units.mul_inv m₁)
  have hcz : ∀ z ∈ cenImpl L ℚ_[l], z * m₁.1 = m₁.1 * z := fun z hz =>
    addIdentity_926 (hgcImpl z hz) (mulIdentity_892 (detNeZero_59 d) hz d.cut.1)
  have hMulIdentity_471 : ∀ z ∈ cenImpl L ℚ_[l], z * m₁⁻¹.1 = m₁⁻¹.1 * z := fun z hz =>
    addIdentity_926 (hContinuousAtEqContinuousApply z hz) (mulIdentity_892 (detNeZero_59 d) hz d.cut.1)
  have realInProof_59 : m₁ ∈ G L ℚ_[l] := Subgroup.mem_inf.2 ⟨(Submonoid.mem_units_iff _ _).2 ⟨hCoeffEqZero, hFderivIdentityIdentity_6⟩,
    (Submonoid.mem_units_iff _ _).2 ⟨Submonoid.mem_centralizer_iff.2 hcz, Submonoid.mem_centralizer_iff.2 hMulIdentity_471⟩⟩
  have hb0Impl : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  have hEb := d.valuationLePow.2.2.1
  have hm1 : m₁.1 - 1 = (g.1 - 1) * d.e₁ := by show g.1 * d.e₁ + (1 - d.e₁) - 1 = _; noncomm_ring
  have hm2Impl : m₁⁻¹.1 - 1 = (g⁻¹.1 - 1) * d.e₁ := by show g⁻¹.1 * d.e₁ + (1 - d.e₁) - 1 = _; noncomm_ring
  have h3a : |‖(3 : ℚ_[l])‖| = ‖(3 : ℚ_[l])‖ := abs_of_nonneg (norm_nonneg _)
  have b1Impl : matrixInProof_25 (subIffIdeal l) |‖(3 : ℚ_[l])‖| (m₁.1 - 1) := by rw [hm1, h3a]; exact matrixInProof_382 (h1.mul hEb hε0 hb0Impl) hε
  have b2Impl : matrixInProof_25 (subIffIdeal l) |‖(3 : ℚ_[l])‖| (m₁⁻¹.1 - 1) := by rw [hm2Impl, h3a]; exact matrixInProof_382 (h2.mul hEb hε0 hb0Impl) hε
  have toNNRealSubmodule := (normBoundInProof_95 (l := l)).2
  have subgroupInProof_124 : m₁ ∈ subgroupInProof_7 L l := show _ ∈ mvPolynomialInProof_23 L (subIffIdeal l) ‖(3 : ℚ_[l])‖ from
    gMemMvPolynomial_6 realInProof_59 (matrixInProof_667 b1Impl (by rw [h3a]; exact toNNRealSubmodule)) (matrixInProof_667 b2Impl (by rw [h3a]; exact toNNRealSubmodule)) b1Impl b2Impl
  have hAlgebraMapBound_7 : m₁.1 * (1 - d.e₁) = 1 - d.e₁ := addEqSub_14 he
  have hYIdentityIdentity : d.e₁ *ᵥ d.h = d.h := yIdentity_75 d d.ty.1.mem.1
  have hMemUnitsIff : g⁻¹.1 *ᵥ d.h = d.h := by
    conv_lhs => rw [← hgh]
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  have hfx : m₁ ∈ rangeIdentity_2 d.h := (Submonoid.mem_units_iff _ _).2
    ⟨by show (g.1 * d.e₁ + (1 - d.e₁)) *ᵥ d.h = d.h
        rw [add_mulVec, ← mulVec_mulVec, hYIdentityIdentity, hgh, sub_mulVec, one_mulVec, hYIdentityIdentity, sub_self, add_zero],
     by show (g⁻¹.1 * d.e₁ + (1 - d.e₁)) *ᵥ d.h = d.h
        rw [add_mulVec, ← mulVec_mulVec, hYIdentityIdentity, hMemUnitsIff, sub_mulVec, one_mulVec, hYIdentityIdentity, sub_self, add_zero]⟩
  have hδ : m₁ ∈ comapIffValuation_2 {δ.1} := (d.ww.2.2 m₁ realInProof_59).1 hAlgebraMapBound_7 hfx
  have hwG := (cenIdentity_3 d.ww.1).2
  have hwe : w.1 * d.e₁ = d.e₁ * w.1 := (hwG.1 _ d.cut.1).symm
  have hMem_25 : w.1 * g.1 = g.1 * w.1 := by rw [← Units.val_mul, hEvalEqZero, Units.val_mul]
  have hMulIdentity_394 : w.1 * g⁻¹.1 = g⁻¹.1 * w.1 := by
    have : w * g⁻¹ = g⁻¹ * w := by rw [mul_inv_eq_iff_eq_mul, mul_assoc, hEvalEqZero, inv_mul_cancel_left]
    rw [← Units.val_mul, this, Units.val_mul]
  have hw1 : w.1 * m₁.1 = m₁.1 * w.1 := addIdentity_926 hMem_25 hwe
  have hw2Impl : w.1 * m₁⁻¹.1 = m₁⁻¹.1 * w.1 := addIdentity_926 hMulIdentity_394 hwe
  have traceInProof_6 := mulIdentity_404 hδ
  have hcmImpl : m₁ ∈ comapIffValuation_2 {δ.1, w.1} := (Submonoid.mem_units_iff _ _).2
    ⟨Submonoid.mem_centralizer_iff.2 fun z hz => by
      rcases hz with rfl | hz
      · exact traceInProof_6.1 _ rfl
      · rw [Set.mem_singleton_iff] at hz; subst hz; exact hw1,
    Submonoid.mem_centralizer_iff.2 fun z hz => by
      rcases hz with rfl | hz
      · exact traceInProof_6.2 _ rfl
      · rw [Set.mem_singleton_iff] at hz; subst hz; exact hw2Impl⟩
  exact ⟨m₁, Subgroup.mem_inf.2 ⟨subgroupInProof_124, hcmImpl⟩, rfl⟩

end valMul_8

theorem submoduleExtEtaleCoordinates (distCone : MvPolynomialSubringCondition_2) (hU : MvPolynomialSubringCondition_4) (hE : MvPolynomialSubgroupCondition_2) (hG : FinrankValuationConditionCondition) : MatrixLieCondition := by
  intro c
  obtain ⟨submoduleExt, hCF⟩ := distCone c
  obtain ⟨prodMapInProof, hCUImpl⟩ := hU c
  obtain ⟨etaleCoordinates, hCE⟩ := hE c
  obtain ⟨RangeStepCondition_2, inclInProof_2⟩ := hG c
  refine ⟨2 * (etaleCoordinates + RangeStepCondition_2 + submoduleExt + prodMapInProof + 4), fun C hC => ⟨0, fun n L l _ a β B δ w t d => ?_⟩⟩
  have hF := hCF n L ℚ_[l] (subIffIdeal l) _ d.ok.1
  have hU' := hCUImpl n L ℚ_[l] (subIffIdeal l) _ d.ok.1
  have hEImpl := hCE n L ℚ_[l] (subIffIdeal l) _ d.ok.1
  have hg : SubringAdjoinCondition L l β RangeStepCondition_2 c := inclInProof_2 n L ℚ_[l] (subIffIdeal l) _ d.ok.1
  intro k hk
  have hAlgebraMapNeZero : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hLogEqLogNonneg_7 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := powBoundInProof_255 β
  have hb0Impl : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  have hUnderIdentity : (0 : ℝ) < (l : ℝ) ^ (C * β) := pow_pos hAlgebraMapNeZero _
  obtain ⟨hMulNonneg, hMemUnitsIff_3, -, hValMul, hValMul_5⟩ := kMemMvPolynomial d hk
  obtain ⟨hKMembership_2, hk1Impl, hki⟩ := gMemMatrix hMulNonneg
  obtain ⟨hPowEqBy_40, hMatrix_36⟩ := matrixInProof_668 hMulNonneg
  obtain ⟨⟨hLinearMapEqInfEqRight, hCenIdentity⟩, realInProof_40, hCenIdentity_2⟩ := cenIdentity_3 hKMembership_2
  have hce := mulIdentity_404 hMemUnitsIff_3
  have hMulEqCommute : d.e * k⁻¹.1 = k⁻¹.1 * d.e := hce.2 _ (by simp)
  have complexInProof_8 : w.1 * k.1 = k.1 * w.1 := hce.1 _ (by simp)
  have tendstoInProof_16 : subringInProof (subIffIdeal l) ((l : ℝ) ^ β) d.h := d.valuationLePow.1 d.h (by simp)
  have hDistLeMul : d.h ∈ LinearMap.range d.e.mulVecLin := (linearMapIff_4 d).2 d.ty.1.mem.1
  have hz := d.ty.1.cardIdentityEqZero.1
  have hFinrankEqIsIntegralClosure : |((l : ℝ) ^ (C * β))⁻¹| = ((l : ℝ) ^ (C * β))⁻¹ := abs_of_pos (inv_pos.2 hUnderIdentity)
  have hz2 : Zd L c (k⁻¹.1 *ᵥ d.h) := unfoldEqTopIff_3 (g := k⁻¹) hCenIdentity hz
  have hLinearMapIdentity_2 : k⁻¹.1 *ᵥ d.h ∈ LinearMap.range d.e.mulVecLin := (linearMapIff_4 d).2 (by
    rw [mulVec_mulVec, hMulEqCommute, ← mulVec_mulVec, d.ty.1.mem.1])
  have hkkImpl : k.1 *ᵥ (k⁻¹.1 *ᵥ d.h) = d.h := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  have basisInProof_18 : subringInProof (subIffIdeal l) (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) (k⁻¹.1 *ᵥ d.h - d.h) := by
    have := hMatrix_36.inlIdentity tendstoInProof_16 (abs_nonneg _) hb0Impl
    rw [hFinrankEqIsIntegralClosure, sub_mulVec, one_mulVec] at this; exact this
  have hr0 : (0 : ℝ) ≤ ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have hrs : ((l : ℝ) ^ (a + C * β))⁻¹ ≤ ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β :=
    (inv_anti₀ hUnderIdentity (pow_le_pow_right₀ lBound_9 (by omega))).trans (le_mul_of_one_le_right (by positivity) hb1)
  have hsbImpl : ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β ≤ (l : ℝ) ^ β :=
    mul_le_of_le_one_left hb0Impl (inv_le_one_of_one_le₀ (one_le_pow₀ lBound_9))
  have hSubmoduleExtEqBy : ((l : ℝ) ^ β) ^ submoduleExt ≤ (l : ℝ) ^ (C * β) := by
    rw [← pow_mul]; exact pow_le_pow_right₀ lBound_9 (by rw [mul_comm C β]; exact Nat.mul_le_mul_left β (by omega))
  have hbrImpl : ((l : ℝ) ^ β) ^ submoduleExt * ((l : ℝ) ^ (a + C * β))⁻¹ < 1 := by
    rw [mul_inv_lt_iff₀ (pow_pos hAlgebraMapNeZero _), one_mul]
    exact hSubmoduleExtEqBy.trans_lt (pow_lt_pow_right₀ hLogEqLogNonneg_7 (by have := d.ok.2; omega))
  have argumentInProof_6 : ∀ i, CondSuccCondition (subIffIdeal l) ((l : ℝ) ^ (a + C * β))⁻¹
      (LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i) (lo L d.h i) ∧
      Module.finrank ℚ_[l] ↥(LinearMap.range d.e.mulVecLin ⊓ lo L d.h i) ≤
        Module.finrank ℚ_[l] ↥(LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i) := fun i => by
    refine ⟨fun x hx s hs hxs => ?_, ?_⟩
    · have hkx : k.1 *ᵥ x ∈ lo L d.h i := by
        have := comapMulVecLinMem_4 hLinearMapEqInfEqRight (Submodule.mem_inf.1 hx).2; rwa [hkkImpl] at this
      obtain ⟨y, hy, hysImpl, hyeImpl⟩ := subringInProof_182 (inv_mem hValMul) i _ hkx s hs (by simpa using hk1Impl.inlIdentity hxs zero_le_one hs)
      refine ⟨y, hy, hysImpl, ?_⟩
      rw [mulVec_mulVec, Units.inv_mul, one_mulVec, abs_of_nonneg hr0] at hyeImpl; exact hyeImpl
    · have hinj : Function.Injective k⁻¹.1.mulVecLin := fun u v huv => by
        have := congrArg k.1.mulVecLin huv
        simpa [mulVec_mulVec] using this
      have hle : (LinearMap.range d.e.mulVecLin ⊓ lo L d.h i).map k⁻¹.1.mulVecLin ≤
          LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
        refine Submodule.mem_inf.2 ⟨(linearMapIff_4 d).2 ?_, comapMulVecLinMem_4 hCenIdentity hx2⟩
        simp only [Matrix.mulVecLin_apply]
        rw [mulVec_mulVec, hMulEqCommute, ← mulVec_mulVec, (linearMapIff_4 d).1 hx1]
      rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)]
      exact Submodule.finrank_mono hle
  obtain ⟨u, u', hu, hu', hh2Impl⟩ := (hF _ d.h (k⁻¹.1 *ᵥ d.h) _ _ hz tendstoInProof_16 (lieSub_11 d) hDistLeMul hr0 hrs hsbImpl).1
    (aEqZero_23 d) hz2 hLinearMapIdentity_2 basisInProof_18 hbrImpl argumentInProof_6

  have hSubmoduleExtIdentity_2 : ((l : ℝ) ^ β) ^ submoduleExt * ((l : ℝ) ^ (a + C * β))⁻¹ ≤ (l : ℝ) ^ β := hbrImpl.le.trans hb1
  have hCoeffIdentity_12 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ submoduleExt * ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have hLamEqBy_5 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ submoduleExt * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) := by positivity
  have hSubIdentity_15 : ((l : ℝ) ^ β) ^ submoduleExt * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) ≤ (l : ℝ) ^ β := by
    rw [← mul_assoc]; exact mul_le_of_le_one_left hb0Impl (by rw [mul_inv_le_iff₀ hUnderIdentity, one_mul]; exact hSubmoduleExtEqBy)
  have hSubringIdentity_15 : subringInProof (subIffIdeal l) ((l : ℝ) ^ β) (-d.h) := fun i => by simpa using tendstoInProof_16 i
  have hUuImpl := (hU' _ d.h _ hz tendstoInProof_16 (lieSub_11 d) hDistLeMul hCoeffIdentity_12 hSubmoduleExtIdentity_2).2 u hu
  have hHUIdentity_2 := (hU' _ (-d.h) _ (unfoldEqTopIff_2 hz) hSubringIdentity_15 (lieSub_11 d) (neg_mem hDistLeMul) hLamEqBy_5 hSubIdentity_15).2 u' hu'
  have hHUIdentity_4 := (hU' _ d.h _ hz tendstoInProof_16 (lieSub_11 d) hDistLeMul hCoeffIdentity_12 hSubmoduleExtIdentity_2).2 u⁻¹ hUuImpl.2.2.1
  have hHUIdentity_3 := (hU' _ (-d.h) _ (unfoldEqTopIff_2 hz) hSubringIdentity_15 (lieSub_11 d) (neg_mem hDistLeMul) hLamEqBy_5 hSubIdentity_15).2 u'⁻¹ hHUIdentity_2.2.2.1
  have huG : u ∈ G L ℚ_[l] := hEImpl.1 hUuImpl.1
  have hHEIdentity_3 : u' ∈ G L ℚ_[l] := hEImpl.1 hHUIdentity_2.1
  have hDerivativeIdentity_2 : k * u * u' ∈ G L ℚ_[l] := mul_mem (mul_mem hKMembership_2 huG) hHEIdentity_3
  have hgh : (k * u * u').1 *ᵥ d.h = d.h := by
    rw [mul_assoc, Units.val_mul, ← mulVec_mulVec, ← hh2Impl, hkkImpl]
  have hwk : w * k = k * w := Units.ext (by simpa using complexInProof_8)
  have e1 : w * (k * u * u') = k * (w * u) * u' := by
    rw [show w * (k * u * u') = (w * k) * u * u' by group, hwk]; group
  have e2 : k * (w * u) * u' = k * u * (w * u') := by rw [mulIdentity_518 d hEImpl.2.1 hu]; group
  have e3Impl : k * u * (w * u') = k * u * u' * w := by rw [mulIdentity_518 d hEImpl.2.1 hu']; group
  have hEvalEqZero : w * (k * u * u') = (k * u * u') * w := e1.trans (e2.trans e3Impl)
  have hPowStrictBound_2 : ((l : ℝ) ^ β) ^ (prodMapInProof + submoduleExt + 1) * ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β ≤ ‖(3 : ℚ_[l])‖ := by
    have := powLeNorm_2 d (prodMapInProof + submoduleExt + 2) C (by omega)
    rw [div_eq_mul_inv] at this
    exact le_trans (le_of_eq (by ring)) this
  have hε0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ (prodMapInProof + submoduleExt + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by positivity
  have hIsCoprimeIffSupEq : ((l : ℝ) ^ β) ^ (prodMapInProof + submoduleExt + 1) * ((l : ℝ) ^ (C * β))⁻¹ ≤ 1 :=
    (le_mul_of_one_le_right hε0 hb1).trans (hPowStrictBound_2.trans (normBoundInProof_95 (l := l)).2)
  have hSubMemPow : ((l : ℝ) ^ β) ^ prodMapInProof * (((l : ℝ) ^ β) ^ submoduleExt * ((l : ℝ) ^ (a + C * β))⁻¹) ≤
      ((l : ℝ) ^ β) ^ (prodMapInProof + submoduleExt + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by
    calc _ ≤ ((l : ℝ) ^ β) ^ prodMapInProof * (((l : ℝ) ^ β) ^ submoduleExt * ((l : ℝ) ^ (C * β))⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (inv_anti₀ hUnderIdentity (pow_le_pow_right₀ lBound_9 (by omega))) (by positivity)) (by positivity)
      _ ≤ _ := by
          rw [show ((l : ℝ) ^ β) ^ (prodMapInProof + submoduleExt + 1) * ((l : ℝ) ^ (C * β))⁻¹ =
            ((l : ℝ) ^ β) ^ prodMapInProof * (((l : ℝ) ^ β) ^ submoduleExt * ((l : ℝ) ^ (C * β))⁻¹) * (l : ℝ) ^ β by ring]
          exact le_mul_of_one_le_right (by positivity) hb1
  have hε2 : ((l : ℝ) ^ β) ^ prodMapInProof * (((l : ℝ) ^ β) ^ submoduleExt * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β)) =
      ((l : ℝ) ^ β) ^ (prodMapInProof + submoduleExt + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by ring
  have hPowEqMinLeRight : |((l : ℝ) ^ (C * β))⁻¹| ≤ ((l : ℝ) ^ β) ^ (prodMapInProof + submoduleExt + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by
    rw [hFinrankEqIsIntegralClosure]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hb1)
  have hu1 := matrixInProof_382 hUuImpl.2.1 hSubMemPow
  have hPlaceIdentity_3 : matrixInProof_25 (subIffIdeal l) (((l : ℝ) ^ β) ^ (prodMapInProof + submoduleExt + 1) * ((l : ℝ) ^ (C * β))⁻¹) (u'.1 - 1) := by
    have := hHUIdentity_2.2.1; rw [hε2] at this; exact this
  have hk1' := matrixInProof_382 hPowEqBy_40 hPowEqMinLeRight
  have hku : matrixInProof_25 (subIffIdeal l) (((l : ℝ) ^ β) ^ (prodMapInProof + submoduleExt + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u).1 - 1) := by
    rw [Units.val_mul]; simpa using matrixMax hk1Impl hu1 hk1' hε0 hε0
  have hg1 : matrixInProof_25 (subIffIdeal l) (((l : ℝ) ^ β) ^ (prodMapInProof + submoduleExt + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u * u').1 - 1) := by
    rw [Units.val_mul (k * u) u']; simpa using matrixMax (matrixInProof_667 hku hIsCoprimeIffSupEq) hPlaceIdentity_3 hku hε0 hε0
  have hv1 : matrixInProof_25 (subIffIdeal l) (((l : ℝ) ^ β) ^ (prodMapInProof + submoduleExt + 1) * ((l : ℝ) ^ (C * β))⁻¹) (u'⁻¹.1 - 1) := by
    have := hHUIdentity_3.2.1; rw [hε2] at this; exact this
  have hv2Impl := matrixInProof_382 hHUIdentity_4.2.1 hSubMemPow
  have hOneIdentity_14 := matrixInProof_382 hMatrix_36 hPowEqMinLeRight
  have hvu : matrixInProof_25 (subIffIdeal l) (((l : ℝ) ^ β) ^ (prodMapInProof + submoduleExt + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((u'⁻¹ * u⁻¹).1 - 1) := by
    rw [Units.val_mul]; simpa using matrixMax (matrixInProof_667 hv1 hIsCoprimeIffSupEq) hv2Impl hv1 hε0 hε0
  have hDir_3 : matrixInProof_25 (subIffIdeal l) (((l : ℝ) ^ β) ^ (prodMapInProof + submoduleExt + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u * u')⁻¹.1 - 1) := by
    rw [show (k * u * u')⁻¹ = (u'⁻¹ * u⁻¹) * k⁻¹ by group, Units.val_mul]
    simpa using matrixMax (matrixInProof_667 hvu hIsCoprimeIffSupEq) hOneIdentity_14 hvu hε0 hε0
  obtain ⟨m₁, hm₁, hValMul_6⟩ := subgroupEqAdd d hDerivativeIdentity_2 hgh hEvalEqZero hε0 hg1 hDir_3 hPowStrictBound_2
  have hSubmoduleExtEqBy_2 : ((l : ℝ) ^ β) ^ submoduleExt * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) ≤ ((l : ℝ) ^ (C / 2 * β))⁻¹ := by
    have hh : C / 2 + (submoduleExt + 1) ≤ C := by omega
    have key : (l : ℝ) ^ (C / 2 * β) * ((l : ℝ) ^ β) ^ (submoduleExt + 1) ≤ (l : ℝ) ^ (C * β) := by
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ lBound_9 (by
        calc C / 2 * β + β * (submoduleExt + 1) = (C / 2 + (submoduleExt + 1)) * β := by ring
          _ ≤ C * β := Nat.mul_le_mul_right β hh)
    calc _ = ((l : ℝ) ^ β) ^ (submoduleExt + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by ring
      _ ≤ _ := by rw [mul_inv_le_iff₀ hUnderIdentity, le_inv_mul_iff₀ (pow_pos hAlgebraMapNeZero _)]; exact key
  have hUn := subfieldInProof_90 hHUIdentity_2.2.2.1 hSubmoduleExtEqBy_2

  obtain ⟨realInProof_49, -⟩ := subgroupMemInfMem d
  have hgcImpl := (cenIdentity_3 hDerivativeIdentity_2).2.1
  have hAddLeLog : (1 - d.e₁) * k.1 = k.1 * (1 - d.e₁) := by rw [sub_mul, mul_sub, one_mul, mul_one, realInProof_40 _ d.cut.1]
  have hMulEqSubMul : (1 - d.e₁) * k⁻¹.1 = k⁻¹.1 * (1 - d.e₁) := by rw [sub_mul, mul_sub, one_mul, mul_one, hCenIdentity_2 _ d.cut.1]
  have squarefreeInProof_10 := (mulIdentity_824 d hu).2
  have hScIdentity_7 := mulIdentity_824 d hu'
  have naturalInProof_39 : (1 - d.e₁) * (k * u * u').1 = (1 - d.e₁) * k.1 := by
    rw [Units.val_mul, Units.val_mul, ← mul_assoc, ← mul_assoc, hAddLeLog, mul_assoc k.1, squarefreeInProof_10, mul_assoc, hScIdentity_7.2]
  obtain ⟨k₂, hValMul_3, hValMul_2⟩ : ∃ k₂ : SubsemiringDepSubringCondition n l, k₂.1 = d.e₁ + (1 - d.e₁) * k.1 ∧ k₂⁻¹.1 = d.e₁ + (1 - d.e₁) * k⁻¹.1 :=
    ⟨⟨_, _, addEqOne_9 (Units.mul_inv k) (realInProof_40 _ d.cut.1) d.cut.2.1, addEqOne_9 (Units.inv_mul k) (hCenIdentity_2 _ d.cut.1) d.cut.2.1⟩,
      rfl, rfl⟩
  have hMulEqUnits_2 : m₁⁻¹ * (k * u * u') = k₂ := Units.ext (by
    rw [Units.val_mul, hValMul_6, hValMul_3]; exact addIdentity_380 (Units.inv_mul _) (hgcImpl _ d.cut.1) naturalInProof_39)
  have hMulEqUnits_5 : k₂ * u' = u' * k₂ := Units.ext (by
    rw [Units.val_mul, Units.val_mul, hValMul_3]
    exact addIdentity_501 ((cenIdentity_3 hHEIdentity_3).2.1 _ d.cut.1) hAddLeLog hScIdentity_7.2 hScIdentity_7.1)
  have hX : (m₁ * u'⁻¹ * t)⁻¹ * (k * t) = (t⁻¹ * k₂ * t) * (t⁻¹ * u⁻¹ * t) := by
    have h1 : k = (k * u * u') * u'⁻¹ * u⁻¹ := by group
    calc (m₁ * u'⁻¹ * t)⁻¹ * (k * t) = t⁻¹ * (u' * (m₁⁻¹ * (k * u * u')) * u'⁻¹) * u⁻¹ * t := by
          conv_lhs => rw [h1]
          group
      _ = t⁻¹ * k₂ * u⁻¹ * t := by rw [hMulEqUnits_2, ← hMulEqUnits_5, mul_inv_cancel_right]
      _ = _ := by group
  have ht : t.1 = d.t₀.1 * (d.t₀⁻¹ * t).1 := by rw [← Units.val_mul, mul_inv_cancel_left]
  have hti : t⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 := by rw [← Units.val_mul]; congr 1; group
  have filterMembership_4 := (commuteInProof_28 d (d.cut.1 d.x)).1
  have zeroRe := (mulIdentity_407 d).1
  have hIndepGt_2 : (1 - d.e₁) * d.t₀.1 = 1 - d.e₁ := ((Commute.one_left _).sub_left filterMembership_4.symm).eq.trans zeroRe
  have hMulIdentity_180 : ∀ κ : FlipCondition n ℚ_[l], (1 - d.e₁) * κ = κ * (1 - d.e₁) →
      (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * (d.t₀.1 * (d.t₀⁻¹ * t).1) =
        (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * (d.t₀⁻¹ * t).1 := fun κ algebraMapK => by
    have l1 : d.t₀.1 * (d.e₁ + (1 - d.e₁) * κ) = d.e₁ * d.t₀.1 + (1 - d.e₁) * κ := by
      rw [mul_add, ← mul_assoc, filterMembership_4.eq, zeroRe]
    have l2Impl : (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1 = d.e₁ * d.t₀.1 + (1 - d.e₁) * κ := by
      rw [add_mul, algebraMapK, mul_assoc, hIndepGt_2]
    have hAddIdentity_154 : d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1 = d.e₁ + (1 - d.e₁) * κ := by
      rw [mul_assoc, l2Impl, ← l1, ← mul_assoc, Units.inv_mul, one_mul]
    calc _ = (d.t₀⁻¹ * t)⁻¹.1 * (d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1) * (d.t₀⁻¹ * t).1 := by
          simp only [mul_assoc]
      _ = _ := by rw [hAddIdentity_154]
  have hvImpl : (t⁻¹ * k₂ * t).1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * k.1) * (d.t₀⁻¹ * t).1 := by
    rw [Units.val_mul, Units.val_mul, ht, hti, hValMul_3]; exact hMulIdentity_180 _ hAddLeLog
  have hviImpl : (t⁻¹ * k₂ * t)⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * k⁻¹.1) * (d.t₀⁻¹ * t).1 := by
    rw [show (t⁻¹ * k₂ * t)⁻¹ = t⁻¹ * k₂⁻¹ * t by group, Units.val_mul, Units.val_mul, ht, hti, hValMul_2]
    exact hMulIdentity_180 _ hMulEqSubMul
  have A1 := matrixSubring_16 d (C := C) (by omega) hValMul_5 hPowEqBy_40 hvImpl
  have A2 := matrixSubring_16 d (C := C) (by omega) (κ := k⁻¹) (inv_mem hValMul_5) hMatrix_36 hviImpl
  have hSubgroupIdentity_4 : m₁ ∈ G L ℚ_[l] := (gMemMatrix (Subgroup.mem_inf.1 hm₁).1).1
  have hMulMemIdentity_5 : k₂ ∈ G L ℚ_[l] := hMulEqUnits_2 ▸ mul_mem (inv_mem hSubgroupIdentity_4) hDerivativeIdentity_2
  have hA : t⁻¹ * k₂ * t ∈ d.K' := Subgroup.mem_inf.2
    ⟨show _ ∈ mvPolynomialInProof_23 L (subIffIdeal l) ‖(3 : ℚ_[l])‖ from
      gMemMvPolynomial_6 (mul_mem (mul_mem (inv_mem realInProof_49) hMulMemIdentity_5) realInProof_49) A1.1 A2.1 (by rw [abs_of_nonneg (norm_nonneg _)] at A1 ⊢; exact A1.2.1)
        (by rw [abs_of_nonneg (norm_nonneg _)] at A2 ⊢; exact A2.2.1),
     gMembership_17 A1.1 A2.1 A1.2.2 A2.2.2⟩
  have hB : t⁻¹ * u⁻¹ * t ∈ d.K' := by
    obtain ⟨s, -, hs, hEquivIdentity⟩ := hUuImpl.2.2.1
    rw [hs, prodIdentity_71]
    refine d.K'.list_prod_mem fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    obtain ⟨y, hy, hyr, hex⟩ := hEquivIdentity q hq
    exact mulMembership_23 d (by omega) hg hEImpl.1 hEImpl.2.1 hEImpl.2.2 (Submodule.mem_inf.1 hy).1 (Submodule.mem_inf.1 hy).2 hyr hex
  refine ⟨m₁, hm₁, u'⁻¹, hUn, ?_⟩
  rw [hX]; exact mul_mem hA hB

end PureShimura.AdicIndexBounds
