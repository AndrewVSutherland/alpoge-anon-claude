import P.PureShimuraVarieties.SymplecticEmbeddings.ValuationMulPadic
import P.PureShimuraVarieties.SymplecticEmbeddings.IsMaximalIffAlgebraMap
import P.PureShimuraVarieties.SymplecticEmbeddings.MatrixMulApplyCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.SymplecticEmbeddings
open Matrix Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι]
section
variable {K : Type} [Field K] {𝒢 : Set (Matrix ι ι K)} {n n' a a' : Matrix ι ι K}
structure matrixInProof_2 (𝒢 : Set (Matrix ι ι K)) (n n' : Matrix ι ι K) : Prop where
  m : n ∈ Algebra.adjoin K 𝒢
  m' : n' ∈ Algebra.adjoin K 𝒢
  i : n * n' = 1
  g : ∀ g ∈ 𝒢, n * g * n' ∈ 𝒢 ∧ n' * g * n ∈ 𝒢
theorem matrixInProof_2.symm (h : matrixInProof_2 𝒢 n n') : matrixInProof_2 𝒢 n' n := ⟨h.m', h.m, mul_eq_one_comm.1 h.i, fun g m => (h.g g m).symm⟩
theorem matrixInProof_2.mul (h : matrixInProof_2 𝒢 n n') (k : matrixInProof_2 𝒢 a a') : matrixInProof_2 𝒢 (n * a) (a' * n') :=
  ⟨mul_mem h.m k.m, mul_mem k.m' h.m', by rw [mul_assoc, ← mul_assoc a, k.i, one_mul, h.i], fun g m => by
    simpa only [mul_assoc] using And.intro (h.g _ (k.g g m).1).1 (k.g _ (h.g g m).2).2⟩
theorem matrixInProof_946 (h : a ∈ subalgebraMatrix (Algebra.adjoin K 𝒢)) (h' : a' ∈ Algebra.adjoin K 𝒢) (e : a * a' = 1) : matrixInProof_2 𝒢 a a' :=
  ⟨h.1, h', e, fun g m => by
    have := h.2 g (Algebra.subset_adjoin m)
    rw [mul_assoc a', this, ← mul_assoc, mul_eq_one_comm.1 e, ← this, mul_assoc, e, mul_one, one_mul]; exact ⟨m, m⟩⟩
theorem matrixInProof_2.isAlgClosedIsLocalRing (h : matrixInProof_2 𝒢 n n') {o : Matrix ι ι K} (m : o ∈ Submonoid.closure 𝒢) : n * o * n' ∈ Submonoid.closure 𝒢 := by
  induction m using Submonoid.closure_induction with
  | mem g m => exact Submonoid.subset_closure (h.g g m).1
  | one => rw [mul_one, h.i]; exact one_mem _
  | mul x y _ _ a b => simpa only [mul_assoc, ← mul_assoc n' n, h.symm.i, one_mul] using mul_mem a b
structure idealMvPolynomial_6 (A : Subalgebra K (Matrix ι ι K)) {Λ : Type} [Fintype Λ] (ε : Λ → Matrix ι ι K) : Prop where
  card : Fintype.card Λ ≤ Fintype.card ι
  sum : ∑ i, ε i = 1
  pm : ∀ i, matrixInProof_40 A (ε i)
  killingFormEqZero : Pairwise fun i j => ε i * ε j = 0
theorem existsMatrix_9 [CharZero K] (A : Subalgebra K (Matrix ι ι K)) : ∃ (Λ : Type) (_ : Fintype Λ) (ε : Λ → Matrix ι ι K), idealMvPolynomial_6 A ε := by
  by_cases z : (1 : Matrix ι ι K) = 0
  · exact ⟨Empty, inferInstance, nofun, by simp, by rw [z]; exact Finset.sum_of_isEmpty _, nofun, nofun⟩
  obtain ⟨Λ, _, ε, a, b, c, d⟩ := traceLeCard _ 1 (one_mem (subalgebraMatrix A)) (one_mul 1) z trace_one
  exact ⟨Λ, inferInstance, ε, a, b, fun i => (c i).1, d⟩
end
variable {l : ℕ} [Fact l.Prime] {𝒢 : Set (Matrix ι ι ℚ_[l])} {n n' a a' x y e : Matrix ι ι ℚ_[l]}
theorem matrixInProof_2.evalIffFilter (h : matrixInProof_2 𝒢 n n') (p : matrixInProof_40 (Algebra.adjoin ℚ_[l] 𝒢) e) : (n * e + (1 - e)).det ≠ 0 :=
  (detDistinct_2 p h.m' (by rw [h.i, one_mul])).1
theorem matrixInProof_2.isUnitIffEval (h : matrixInProof_2 𝒢 n n') (k : matrixInProof_2 𝒢 a a') (p : matrixInProof_40 (Algebra.adjoin ℚ_[l] 𝒢) e) : maxBound_2 e (n * a) = maxBound_2 e n + maxBound_2 e a :=
  mulMemNonunits_2 p k.m (h.evalIffFilter p) (k.evalIffFilter p)
theorem powIdentity_38 {c : ℚ_[l]} (h : c ∈ PadicInt.subring l) (m : x ∈ subringMatrix_5 l) : c • x ∈ subringMatrix_5 l :=
  fun i j => (PadicInt.subring l).mul_mem h (m i j)
def subfieldInProof (𝒢 : Set (Matrix ι ι ℚ_[l])) : Set (Matrix ι ι ℚ_[l]) := {n | (∃ n', matrixInProof_2 𝒢 n n') ∧ PbImpl n}
structure subInProof_13 (𝒢 : Set (Matrix ι ι ℚ_[l])) {Λ : Type} [Fintype Λ] (ε : Λ → Matrix ι ι ℚ_[l]) : Prop where
  id : idealMvPolynomial_6 (Algebra.adjoin ℚ_[l] 𝒢) ε
  du : ∃ b b' : ι × ι → Matrix ι ι ℚ_[l], AddSubgroupCondition (Algebra.adjoin ℚ_[l] 𝒢).toSubmodule b b'
  valuationLePow : ∃ s : ℕ, ∀ o ∈ Submonoid.closure 𝒢, logDetEqMax s o
variable {Λ : Type} [Fintype Λ] {ε : Λ → Matrix ι ι ℚ_[l]} (L : subInProof_13 𝒢 ε)
include L
theorem subInProof_13.logHeightBound : ∃ s : ℕ, ∀ n n', matrixInProof_2 𝒢 n n' → (∀ i, 0 ≤ maxBound_2 (ε i) n) → logDetEqMax s n := by
  obtain ⟨b, b', d⟩ := L.du
  obtain ⟨s₀, o⟩ := L.valuationLePow
  choose s h using fun i => existsLog (L.id.pm i) d (Algebra.adjoin_eq_span _ _) s₀
  refine ⟨∑ i, s i, fun n n' k v => ?_⟩
  rw [logDetEqMax, ← mul_one n, ← L.id.sum, Finset.mul_sum, Finset.smul_sum]
  exact sum_mem fun i m => spanBound_9 (h i n k.m n' k.m' k.i (fun a m => o _ (k.isAlgClosedIsLocalRing m)) (v i))
    (Int.ofNat_le.2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) m))
theorem subInProof_13.isPullbackSpec (h : matrixInProof_2 𝒢 n n') : PbImpl n ↔ ∀ i, 0 ≤ maxBound_2 (ε i) n := by
  refine ⟨fun k i => maxBoundNonneg (L.id.pm i) h.m (h.evalIffFilter (L.id.pm i)) k, fun v => L.logHeightBound.imp fun s b k => ?_⟩
  suffices H : matrixInProof_2 𝒢 (n ^ k) (n' ^ k) ∧ ∀ i, 0 ≤ maxBound_2 (ε i) (n ^ k) from b _ _ H.1 H.2
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact ⟨matrixInProof_946 (one_mem _) (one_mem _) (one_mul 1), fun i => by simp [maxBound_2]⟩
  | succ k ih =>
    rw [pow_succ, pow_succ']
    exact ⟨ih.1.mul h, fun i => by rw [ih.1.isUnitIffEval h (L.id.pm i)]; exact add_nonneg (ih.2 i) (v i)⟩
theorem subInProof_13.optionEquivLeftEqZero : ∃ s : ℕ, ∀ x ∈ Submonoid.closure (𝒢 ∪ subfieldInProof 𝒢), logDetEqMax s x := by
  obtain ⟨s, b⟩ := L.logHeightBound
  obtain ⟨s₀, o⟩ := L.valuationLePow
  have n1 : matrixInProof_2 𝒢 1 1 ∧ ∀ i, 0 ≤ maxBound_2 (ε i) 1 := ⟨matrixInProof_946 (one_mem _) (one_mem _) (one_mul 1), fun i => by simp [maxBound_2]⟩
  refine ⟨s + s₀, fun x m => ?_⟩
  obtain ⟨n, n', h, w, k, rfl⟩ : ∃ n n', (matrixInProof_2 𝒢 n n' ∧ ∀ i, 0 ≤ maxBound_2 (ε i) n) ∧ ∃ w ∈ Submonoid.closure 𝒢, x = n * w := by
    induction m using Submonoid.closure_induction with
    | mem g m =>
      obtain m | ⟨⟨n', a⟩, c⟩ := m
      exacts [⟨1, 1, n1, g, Submonoid.subset_closure m, (one_mul g).symm⟩, ⟨g, n', ⟨a, (L.isPullbackSpec a).1 c⟩, 1, one_mem _, (mul_one g).symm⟩]
    | one => exact ⟨1, 1, n1, 1, one_mem _, (one_mul 1).symm⟩
    | mul x y _ _ a c =>
      obtain ⟨n, n', h, w, k, rfl⟩ := a
      obtain ⟨u, u', h', w', k', rfl⟩ := c
      exact ⟨_, _, ⟨h.1.mul h'.1, fun i => by rw [h.1.isUnitIffEval h'.1 (L.id.pm i)]; exact add_nonneg (h.2 i) (h'.2 i)⟩, _,
        mul_mem (h'.1.symm.isAlgClosedIsLocalRing k) k', by simp only [mul_assoc, ← mul_assoc u u', h'.1.i, one_mul]⟩
  exact_mod_cast mulMemSmulMulAssoc (b n n' h.1 h.2) (o w k)
theorem subInProof_13.idealInclusion : ∃ f : Matrix ι ι ℚ_[l] → Fin (Fintype.card ι) → Fin (Fintype.card ι + 1), ∀ n n' u u', matrixInProof_2 𝒢 n n' → matrixInProof_2 𝒢 u u' →
    f n = f u → ∃ a ∈ subalgebraMatrix (Algebra.adjoin ℚ_[l] 𝒢), ∃ k', a * (n * u') * k' = 1 ∧ a * (n * u') ∈ subfieldInProof 𝒢 ∧ k' ∈ subfieldInProof 𝒢 := by
  classical
  choose d d0 d1 _ d2 using fun i => cardEqDet (L.id.pm i)
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (L.id.card.trans_eq (Fintype.card_fin _).symm)
  have r : ∀ i (t : ℤ), 0 ≤ t % d i ∧ t % d i < d i := fun i t =>
    ⟨Int.emod_nonneg _ (by have := d0 i; omega), Int.emod_lt_of_pos _ (by have := d0 i; omega)⟩
  refine ⟨fun n => Function.extend j (fun i => ⟨(maxBound_2 (ε i) n % d i).toNat, by have := r i (maxBound_2 (ε i) n); have := d1 i; omega⟩) 0,
    fun n n' u u' h k e => ?_⟩
  have w := h.mul k.symm
  have : ∀ i, ∃ t : ℤ, maxBound_2 (ε i) (n * u') = d i * t := fun i => by
    have := congrFun e (j i)
    simp only [j.injective.extend_apply, Fin.mk.injEq] at this
    rw [h.isUnitIffEval k.symm (L.id.pm i), eq_neg_of_add_eq_zero_right (maxBoundEqZero (L.id.pm i) k.m' (by rw [k.i, one_mul])), ← sub_eq_add_neg]
    exact Int.ModEq.dvd (by have := r i (maxBound_2 (ε i) n); have := r i (maxBound_2 (ε i) u); unfold Int.ModEq; omega)
  choose t ht using this
  have c : ∀ c : Λ → ℚ_[l], ∑ i, c i • ε i ∈ subalgebraMatrix (Algebra.adjoin ℚ_[l] 𝒢) ∧ ∀ i, (∑ i, c i • ε i) * ε i = c i • ε i := fun c =>
    ⟨sum_mem fun i _ => Subalgebra.smul_mem _ (L.id.pm i).1 _, fun i => by
      rw [Finset.sum_mul, Finset.sum_eq_single i (fun j _ n => by rw [smul_mul_assoc, L.id.killingFormEqZero n, smul_zero]) (by simp),
        smul_mul_assoc, (L.id.pm i).2.1]⟩
  have q := (matrixInProof_946 (c fun i => l ^ (-t i)).1 (c fun i => l ^ t i).1.1 (by
    rw [Finset.mul_sum, ← L.id.sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [mul_smul_comm, (c _).2, smul_smul, ← zpow_add₀ analyticAtInProof, add_neg_cancel, _root_.zpow_zero, one_smul])).mul w
  have z : ∀ i, maxBound_2 (ε i) ((∑ i, (l : ℚ_[l]) ^ (-t i) • ε i) * (n * u')) = 0 := fun i => by
    rw [maxBound_2, ← (c _).1.2 _ w.m, mul_assoc, (c _).2, mul_smul_comm, ← smul_mul_assoc, ← maxBound_2, (d2 i _ _ w.m (w.evalIffFilter (L.id.pm i))).2, ht]
    ring
  exact ⟨_, (c _).1, _, q.i, ⟨⟨_, q⟩, (L.isPullbackSpec q).2 fun i => (z i).ge⟩, ⟨_, q.symm⟩, (L.isPullbackSpec q.symm).2 fun i => by
    have := maxBoundEqZero (L.id.pm i) q.m' (by rw [q.i, one_mul])
    rw [z, zero_add] at this; exact this.ge⟩
variable (G : ∀ ⦃x⦄, x ∈ subfieldInProof 𝒢 → x ∈ subringMatrix_5 l)
include G
theorem subInProof_13.existsCastSubmatrix (i : Λ) (m : x ∈ subalgebraMatrix (Algebra.adjoin ℚ_[l] 𝒢)) (n : (x * ε i + (1 - ε i)).det ≠ 0) (v : 0 ≤ maxBound_2 (ε i) x) :
    x * ε i ∈ subringMatrix_5 l := by
  obtain ⟨b, b', d⟩ := L.du
  have p := L.id.pm i
  have k : ∀ x ∈ subalgebraMatrix (Algebra.adjoin ℚ_[l] 𝒢), (x * ε i + (1 - ε i)).det ≠ 0 → 0 ≤ maxBound_2 (ε i) x → x * ε i + (1 - ε i) ∈ subringMatrix_5 l :=
    fun x m n v => by
      have e : (x * ε i + (1 - ε i)) * ε i = x * ε i := by rw [add_mul, sub_mul, mul_assoc, p.2.1, one_mul, sub_self, add_zero]
      obtain ⟨y, y1Impl, y2⟩ := p.fderivIdentity d m fun z => p.2.2.1 (by
        rw [← nonsing_inv_mul_cancel_left _ (ε i) n.isUnit, e, z, mul_zero])
      have o : ∀ x ∈ subalgebraMatrix (Algebra.adjoin ℚ_[l] 𝒢), x * ε i + (1 - ε i) ∈ subalgebraMatrix (Algebra.adjoin ℚ_[l] 𝒢) := fun x m =>
        add_mem (mul_mem m p.1) (sub_mem (one_mem _) p.1)
      have q := (matrixInProof_946 (o y y1Impl) (o x m).1 (by rw [← mulMembership_6 p m.1, y2, p.2.1, add_sub_cancel])).symm
      refine G ⟨⟨_, q⟩, (L.isPullbackSpec q).2 fun j => ?_⟩
      by_cases z : i = j
      · rwa [← z, maxBound_2, e]
      · rw [maxBound_2, add_mul, sub_mul, mul_assoc, L.id.killingFormEqZero z]; simp
  obtain ⟨r, -, -, -, r1⟩ := cardEqDet p
  have u : 1 ≤ ‖(1 : ℚ_[l]) - l‖ := by
    have := Padic.nonarchimedean (1 - l : ℚ_[l]) l
    rw [sub_add_cancel, norm_one, le_max_iff] at this
    exact this.resolve_right (not_le.2 Padic.norm_p_lt_one)
  have := powIdentity_38 (c := (1 - l)⁻¹) ((norm_inv _).trans_le (inv_le_one_of_one_le₀ u)) (sub_mem (k x m n v)
    (k _ (Subalgebra.smul_mem _ m _) (r1 1 x m.1 n).1 (by rw [(r1 1 x m.1 n).2]; positivity)))
  rwa [add_sub_add_right_eq_sub, _root_.zpow_one, smul_mul_assoc, show x * ε i - (l : ℚ_[l]) • (x * ε i) = (1 - l : ℚ_[l]) • (x * ε i) by
    rw [sub_smul, one_smul], inv_smul_smul₀ (norm_pos_iff.1 (one_pos.trans_le u))] at this
theorem subInProof_13.evalIdentity_3 (m : x ∈ subalgebraMatrix (Algebra.adjoin ℚ_[l] 𝒢))
    (h : ∀ y ∈ subalgebraMatrix (Algebra.adjoin ℚ_[l] 𝒢), y ∈ subringMatrix_5 l → (y * x).trace ∈ PadicInt.subring l) (s : ℕ)
    (u : s = 1 ∨ ∀ i, (x * ε i + (1 - ε i)).det ≠ 0 → ∃ t : ℤ, maxBound_2 (ε i) ((l : ℚ_[l]) ^ t • x) = 0) :
    (((Fintype.card ι).factorial * l ^ s : ℕ) : ℚ_[l]) • x ∈ subringMatrix_5 l := by
  obtain ⟨b, b', d⟩ := L.du
  rw [← mul_one x, ← L.id.sum, Finset.mul_sum, Finset.smul_sum]
  refine sum_mem fun i _ => ?_
  by_cases z : x * ε i = 0
  · rw [z, smul_zero]; exact zero_mem _
  have p := L.id.pm i
  obtain ⟨y, y1Impl, y2⟩ := p.fderivIdentity d m z
  obtain ⟨r, tendstoGtAtTop, r1, r2, addBound⟩ := cardEqDet p
  have e : y * x * ε i = ε i := by rw [y2, p.2.1]
  obtain ⟨n1, n2Impl⟩ := detDistinct_2 p m.1 e
  have v := maxBoundEqZero p m.1 e
  obtain ⟨t, t1, t2⟩ : ∃ t : ℤ, t * r + maxBound_2 (ε i) x ≤ 0 ∧ 0 ≤ (t + s) * r + maxBound_2 (ε i) x := by
    obtain rfl | u := u
    · have a := Int.ediv_mul_le (-maxBound_2 (ε i) x) (show (r : ℤ) ≠ 0 by omega)
      have b := Int.lt_ediv_add_one_mul_self (-maxBound_2 (ε i) x) (show (0 : ℤ) < r by omega)
      exact ⟨_, by linarith, by push_cast; linarith⟩
    · obtain ⟨t, a⟩ := u i n2Impl
      rw [(addBound t x m.1 n2Impl).2] at a
      exact ⟨t, a.le, by nlinarith [Int.natCast_nonneg (s * r)]⟩
  have k := h _ (mul_mem (Subalgebra.smul_mem _ y1Impl _) p.1) (L.existsCastSubmatrix G i (Subalgebra.smul_mem _ y1Impl _) (addBound (-t) y y1Impl.1 n1).1
    (by rw [(addBound (-t) y y1Impl.1 n1).2]; linarith))
  rw [mul_assoc, ← p.1.2 x m.1, smul_mul_assoc, ← mul_assoc, e, trace_smul, r2, smul_eq_mul] at k
  obtain ⟨j, f⟩ := Nat.dvd_factorial tendstoGtAtTop r1
  convert powIdentity_38 (mul_mem k (natCast_mem _ j)) (L.existsCastSubmatrix G i (Subalgebra.smul_mem _ m _) (addBound (t + s) x m.1 n2Impl).1
    ((addBound (t + s) x m.1 n2Impl).2 ▸ t2)) using 1
  rw [smul_mul_assoc, smul_smul, f, zpow_add₀ analyticAtInProof, _root_.zpow_neg, _root_.zpow_natCast]
  congr 1; have := zpow_ne_zero t (analyticAtInProof (l := l)); push_cast; field_simp
theorem subInProof_13.existsMvPolynomialTotalDegree (P : BinaryPolynomialImpl.valuationSubringInProof l) (i : Λ) (m : x ∈ subalgebraMatrix (Algebra.adjoin ℚ_[l] 𝒢)) (n : (x * ε i + (1 - ε i)).det ≠ 0)
    (h : ∀ a ∈ spectrum ℂ (x.map P.j), a ≠ 0 → ∃ t : ℤ, P.O.valuation a = P.O.valuation (l : ℂ) ^ t) :
    ∃ t : ℤ, maxBound_2 (ε i) ((l : ℚ_[l]) ^ t • x) = 0 := by
  obtain ⟨b, b', d⟩ := L.du
  have p := L.id.pm i
  obtain ⟨r, tendstoGtAtTop, -, -, addBound⟩ := cardEqDet p
  let f : Matrix ι ι ℚ_[l] →+* Matrix ι ι ℂ := P.j.mapMatrix
  have sp : ∀ {M : Matrix ι ι ℂ} {a : ℂ} {w}, w ≠ 0 → M *ᵥ w = a • w → a ∈ spectrum ℂ M := fun finsuppStrictBound e => by
    rw [← spectrum_toLin']
    exact (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 e, finsuppStrictBound⟩).mem_spectrum
  obtain ⟨w, finsuppStrictBound, w1Impl, w2Impl⟩ := evalGt_6 (Z := f '' subalgebraMatrix (Algebra.adjoin ℚ_[l] 𝒢)) (A := f (ε i)) (a := 1) (by
    rintro _ ⟨A, a, rfl⟩ _ ⟨B, b, rfl⟩; rw [← map_mul, b.2 A a.1, map_mul]) ⟨_, p.1, rfl⟩ (by
      obtain ⟨k, o⟩ : ∃ k, f (ε i) *ᵥ Pi.single k 1 ≠ 0 := by
        by_contra! z
        exact p.2.2.1 (Matrix.map_injective P.j.injective (show f _ = f 0 from ext_of_mulVec_single fun k => by
          rw [z, map_zero, zero_mulVec]))
      exact sp o (by rw [mulVec_mulVec, ← map_mul, p.2.1, one_smul]))
  have polynomialMvPolynomial_3 : P.O.valuation (l : ℂ) < 1 := by
    rw [← inv_inv (l : ℂ), map_inv₀, inv_lt_one₀ (by simpa [pos_iff_ne_zero] using (Fact.out : l.Prime).ne_zero), ← not_le,
      P.O.valuation_le_one_iff, ← map_natCast P.j, ← map_inv₀, P.int, norm_inv, not_le]
    exact (one_lt_inv₀ (norm_pos_iff.2 analyticAtInProof)).2 Padic.norm_p_lt_one
  have v0 : P.O.valuation (l : ℂ) ≠ 0 := by simpa using (Fact.out : l.Prime).ne_zero
  have fs : ∀ (t : ℤ) M, f ((l : ℚ_[l]) ^ t • M) = (l : ℂ) ^ t • f M := fun t M => by ext; simp [f]
  have key : ∀ x ∈ subalgebraMatrix (Algebra.adjoin ℚ_[l] 𝒢), (x * ε i + (1 - ε i)).det ≠ 0 → ∀ a : ℂ, f x *ᵥ w = a • w →
      P.O.valuation a = 1 → maxBound_2 (ε i) x ≤ 0 := fun x m n a e v => by_contra fun c => by
    have k : ∀ k : ℕ, (x ^ k * ε i + (1 - ε i)).det ≠ 0 ∧ maxBound_2 (ε i) (x ^ k) = k * maxBound_2 (ε i) x ∧ f (x ^ k) *ᵥ w = a ^ k • w :=
      fun k => by
        induction k with
        | zero => simp [maxBound_2]
        | succ k ih =>
          rw [pow_succ, mulMemNonunits_2 p m.1 ih.1 n, mulMembership_6 p m.1, det_mul, map_mul, ← mulVec_mulVec, e, mulVec_smul, ih.2.2, ih.2.1,
            smul_smul, pow_succ']
          exact ⟨mul_ne_zero ih.1 n, by push_cast; ring, rfl⟩
    have g := addBound (-1) _ (pow_mem m r).1 (k r).1
    have g := L.existsCastSubmatrix G i (Subalgebra.smul_mem _ (pow_mem m r) _) g.1 (by rw [g.2, (k r).2.1]; nlinarith)
    have e' : f ((l : ℚ_[l]) ^ (-1 : ℤ) • x ^ r * ε i) *ᵥ w = ((l : ℂ)⁻¹ * a ^ r) • w := by
      rw [map_mul, ← mulVec_mulVec, w1Impl, one_smul, fs, smul_mulVec, (k r).2.2, smul_smul, _root_.zpow_neg_one]
    obtain ⟨s, s0⟩ := Function.ne_iff.1 finsuppStrictBound
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => P.O.valuation (w j)) ⟨s, Finset.mem_univ _⟩
    have : P.O.valuation ((l : ℂ)⁻¹ * a ^ r * w j) ≤ P.O.valuation (w j) := (congrArg _ (congrFun e' j)).ge.trans
      (P.O.valuation.map_sum_le fun u _ => by
        rw [map_mul]
        exact (mul_le_of_le_one_left' ((P.O.valuation_le_one_iff _).2 ((P.int _).2 (g j u)))).trans (hj u (Finset.mem_univ _)))
    rw [map_mul, map_mul, map_pow, v, one_pow, mul_one, map_inv₀, mul_le_iff_le_one_left
      (((Valuation.pos_iff _).2 s0).trans_le (hj s (Finset.mem_univ _))), inv_le_one₀ (zero_lt_iff.2 v0)] at this
    exact this.not_gt polynomialMvPolynomial_3
  obtain ⟨y, y1Impl, y2⟩ := p.fderivIdentity d m fun z => p.2.2.1 (by
    rw [← nonsing_inv_mul_cancel_left _ (ε i) n.isUnit, z, zero_add, sub_mul, p.2.1, one_mul, sub_self, mul_zero])
  obtain ⟨a, singleIdentity⟩ := w2Impl _ ⟨x, m, rfl⟩
  obtain ⟨c, polynomialEqMvPolynomial⟩ := w2Impl _ ⟨y, y1Impl, rfl⟩
  have ac : a * c = 1 := smul_left_injective ℂ finsuppStrictBound (by
    change _ • w = _ • w; rw [← w1Impl, ← y2, map_mul, ← mulVec_mulVec, singleIdentity, mulVec_smul, polynomialEqMvPolynomial, smul_smul])
  obtain ⟨t, ht⟩ := h a (sp finsuppStrictBound singleIdentity) (left_ne_zero_of_mul_eq_one ac)
  have e : y * x * ε i = ε i := by rw [y2, p.2.1]
  have q1Impl := addBound (-t) x m.1 n
  have q2Impl := addBound t y y1Impl.1 (detDistinct_2 p m.1 e).1
  have k1Impl := key _ (Subalgebra.smul_mem _ m _) q1Impl.1 _ (by rw [fs, smul_mulVec, singleIdentity, smul_smul])
    (by rw [map_mul, map_zpow₀, ht, ← zpow_add₀ v0, neg_add_cancel, _root_.zpow_zero])
  have k2Impl := key _ (Subalgebra.smul_mem _ y1Impl _) q2Impl.1 _ (by rw [fs, smul_mulVec, polynomialEqMvPolynomial, smul_smul])
    (by rw [map_mul, map_zpow₀, ← ht, ← map_mul, ac, map_one])
  exact ⟨-t, by linarith [q1Impl.2, q2Impl.2, maxBoundEqZero p m.1 e]⟩

end PureShimura.SymplecticEmbeddings
