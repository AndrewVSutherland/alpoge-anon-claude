import P.PureShimuraVarieties.HermitianSymmetricDomains.Shift

set_option autoImplicit false
noncomputable section
namespace PureShimura.N.A
open Module Submodule
variable {G : Type} [LieRing G] [LieAlgebra ℝ G] {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {θ : G →ₗ[ℝ] G} {W : ℤ → Submodule ℝ G}

theorem AddSubgroupIsOpenDifferentiableOn.matrixInProof_58 (C : AddSubgroupIsOpenDifferentiableOn κ θ) (x y : G) : κ x y ^ 2 ≤ matrixInProof_56 κ θ x x * matrixInProof_56 κ θ y y := by
  have := C.integralBound x (θ y)
  rwa [C.matrixIdentity_166, AddSubgroupIsOpenDifferentiableOn.idealIdentity_4, C.sq, neg_sq] at this

theorem AddSubgroupIsOpenDifferentiableOn.matrixLeCard_4 (C : AddSubgroupIsOpenDifferentiableOn κ θ) {ι : Type} {s : Finset ι} {v : ι → G} {A : ℝ} (h : ∀ i ∈ s, matrixInProof_56 κ θ (v i) (v i) ≤ A) :
    matrixInProof_56 κ θ (∑ i ∈ s, v i) (∑ i ∈ s, v i) ≤ s.card ^ 2 * A := by
  rw [LinearMap.map_sum₂]
  refine (Finset.sum_le_card_nsmul _ _ (s.card * A) fun i hi => ?_).trans_eq (by rw [nsmul_eq_mul]; ring)
  rw [map_sum]
  refine (Finset.sum_le_card_nsmul _ _ A fun j hj => ?_).trans_eq (nsmul_eq_mul _ _)
  have := C.valueNonneg_12 (v i - v j)
  simp only [map_sub, LinearMap.sub_apply] at this
  linarith [h i hi, h j hj, C.matrixIdentity_134 (v i) (v j)]

theorem matrixIdentity_39 (c : ℝ) (x : G) : matrixInProof_56 κ θ (c • x) (c • x) = c ^ 2 * matrixInProof_56 κ θ x x := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem AddSubgroupIsOpenDifferentiableOn.addIdentity_46 (C : AddSubgroupIsOpenDifferentiableOn κ θ) (x y : G) : matrixInProof_56 κ θ (x + y) (x + y) ≤ 2 * matrixInProof_56 κ θ x x + 2 * matrixInProof_56 κ θ y y := by
  have := C.valueNonneg_12 (x - y)
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at this ⊢
  linarith

theorem AddSubgroupIsOpenDifferentiableOn.matrixGt_4 (C : AddSubgroupIsOpenDifferentiableOn κ θ) (x y : G) : matrixInProof_56 κ θ (x - y) (x - y) ≤ 2 * matrixInProof_56 κ θ x x + 2 * matrixInProof_56 κ θ y y := by
  have := C.valueNonneg_12 (x + y)
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at this ⊢
  linarith

theorem AddSubgroupIsOpenDifferentiableOn.mulEqZero (C : AddSubgroupIsOpenDifferentiableOn κ θ) {x : G} (h : ∀ u, κ u x = 0) : x = 0 :=
  C.valueEqZero_59 (by rw [AddSubgroupIsOpenDifferentiableOn.idealIdentity_4, C.symm, h, neg_zero])

theorem AddSubgroupIsOpenDifferentiableOn.xEqZero_4 (C : AddSubgroupIsOpenDifferentiableOn κ θ) {x : G} (h : ∀ u : G, ⁅x, u⁆ = 0) : x = 0 := C.mulEqZero fun u => by
  rw [C.tr, show ad x = 0 from LinearMap.ext h, mul_zero, map_zero]

theorem toPIdentity (C : AddSubgroupIsOpenDifferentiableOn κ θ) (F : dualNumber W) (D : Dual κ W) {y E E' : G} (a : E ∈ W 1) (a' : E' ∈ W 1)
    (b : y - (E + θ E) ∈ W 0) (b' : y - (E' + θ E') ∈ W 0) : E = E' := by
  have m := sub_mem a a'
  refine sub_eq_zero.1 (C.valueEqZero_59 (neg_eq_zero.2 ((D 0 _).1 ?_ _ m)))
  rw [neg_zero]
  convert sub_mem (sub_mem b' b) (F.anti zero_le_one m) using 1
  rw [map_sub]
  abel

section
variable [FiniteDimensional ℝ G] (C : AddSubgroupIsOpenDifferentiableOn κ θ) (F : dualNumber W) (D : Dual κ W) {s : Finset ℤ}
  (hR : ∀ b, ∀ x ∈ grImpl W θ b, x ≠ 0 → b ∈ s)
include C F D hR
theorem subringIdentityIdentity_18 (x : G) : ∃ v : ℤ → G, ∑ c ∈ s, v c = x ∧ (∀ c, v c ∈ grImpl W θ c) ∧
    (∀ c ∈ s, matrixInProof_56 κ θ (v c) x = matrixInProof_56 κ θ (v c) (v c)) ∧ ∀ f : ℤ → ℝ,
      matrixInProof_56 κ θ (∑ c ∈ s, f c • v c) (∑ c ∈ s, f c • v c) = ∑ c ∈ s, f c ^ 2 * matrixInProof_56 κ θ (v c) (v c) := by
  obtain ⟨π, -, h2, h3, -⟩ := isReducedCompleteOrthogonal C F D hR
  have k : ∀ (f : ℤ → ℝ), ∀ c ∈ s, matrixInProof_56 κ θ (π c x) (∑ d ∈ s, f d • π d x) = f c * matrixInProof_56 κ θ (π c x) (π c x) := fun f c m => by
    rw [map_sum, Finset.sum_eq_single_of_mem c m fun d _ n => by
      rw [map_smul, matrixEqZero_64 C F D (h3 c x).1 (h3 d x).1 n, smul_zero], map_smul, smul_eq_mul]
  refine ⟨(π · x), h2 x, fun c => (h3 c x).1, fun c m => by
    simpa only [Pi.one_apply, one_smul, h2, one_mul] using k 1 c m, fun f => ?_⟩
  rw [LinearMap.map_sum₂]
  refine Finset.sum_congr rfl fun c m => ?_
  rw [LinearMap.map_smul₂, k f c m, smul_eq_mul]
  ring

theorem xIdentity_6 {g : G →ₗ[ℝ] G} {f : ℤ → ℝ} (hg : ∀ b, ∀ x ∈ grImpl W θ b, g x = f b • x) {b : ℤ} {x : G} (hx : x ∈ W b) {A : ℝ}
    (hA : ∀ c ∈ s, b ≤ c → f c ^ 2 ≤ A) : matrixInProof_56 κ θ (g x) (g x) ≤ A * matrixInProof_56 κ θ x x := by
  obtain ⟨v, e, m, o, q⟩ := subringIdentityIdentity_18 C F D hR x
  have e1 : g x = ∑ c ∈ s, f c • v c := by
    rw [← e, map_sum]
    exact Finset.sum_congr rfl fun c _ => hg c _ (m c)
  have e2 := q 1
  simp only [Pi.one_apply, one_smul, e, one_pow, one_mul] at e2
  rw [e1, q, e2, Finset.mul_sum]
  refine Finset.sum_le_sum fun c k => ?_
  rcases le_or_gt b c with l | l
  · exact mul_le_mul_of_nonneg_right (hA c k l) (C.valueNonneg_12 _)
  · rw [← o c k, C.matrixIdentity_134, matrixEqZero_47 F D (m c) l hx, mul_zero, mul_zero]
end

variable {ι : Type} {bs : Basis ι ℝ G} {a : Option ι → ℤ} {ψ : ℤ → ℝ} {h x : G} {g : ℝ}
theorem submoduleNotMem (i : ι) : bs i ∉ submoduleInProof_29 bs a (a (some i) + 1) := fun m => by
  have := bBound.1 m i (by simp)
  omega

variable (κ θ bs a ψ h g) in
structure TotalDegreeCondition : Prop where
  C : AddSubgroupIsOpenDifferentiableOn κ θ
  F : dualNumber (submoduleInProof_29 bs a)
  D : Dual κ (submoduleInProof_29 bs a)
  p : θ h = -h
  triImpl : ∀ i, ⁅h, bs i⁆ - ψ (a (some i)) • bs i ∈ submoduleInProof_29 bs a (a (some i) + 1)
  z : a none = 0 ∧ ψ 0 = 0 ∧ 0 ≤ g
  completionIdentity : ∀ i j, a j < a i → g ≤ ψ (a i) - ψ (a j)

variable [Fintype ι]
theorem valueEqZero_7 (C : AddSubgroupIsOpenDifferentiableOn κ θ) (F : dualNumber (submoduleInProof_29 bs a)) (D : Dual κ (submoduleInProof_29 bs a)) (b : ℤ) :
    ∀ x ∈ grImpl (submoduleInProof_29 bs a) θ b, x ≠ 0 → b ∈ Finset.univ.image a := fun x m n => by
  simpa only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using bMemRange C F D b x m n

namespace TotalDegreeCondition
variable (S : TotalDegreeCondition κ θ bs a ψ h g)
include S
omit [Fintype ι] in
theorem mono {i j : Option ι} (l : a j ≤ a i) : ψ (a j) ≤ ψ (a i) :=
  l.eq_or_lt.elim (fun e => e ▸ le_rfl) fun k => by linarith [S.completionIdentity i j k, S.z.2.2]

theorem aevalIdentity_2 (b : ℤ) : ∀ x ∈ submoduleInProof_29 bs a b, ⁅h, x⁆ - ψ b • x ∈ submoduleInProof_29 bs a (b + 1) := fun _ m =>
  mem_comap.1 <| submoduleLeP (P := (submoduleInProof_29 bs a (b + 1)).comap (ad h - ψ b • LinearMap.id)) (fun i l => by
    show ⁅h, bs i⁆ - ψ b • bs i ∈ submoduleInProof_29 bs a (b + 1)
    rcases l.eq_or_lt with rfl | k
    · exact S.triImpl i
    · convert add_mem (antitoneSubmodule (show b + 1 ≤ _ by omega) (S.triImpl i))
        (smul_mem _ (ψ (a (some i)) - ψ b) (antitoneSubmodule (show b + 1 ≤ _ by omega) (submoduleMembership_8 i))) using 1
      module) m

theorem subgroupInProof_5 (b : ℤ) : SubalgebraInsertCondition h (submoduleInProof_29 bs a b) := fun x m => by
  simpa using add_mem (antitoneSubmodule (le_add_of_nonneg_right zero_le_one) (S.aevalIdentity_2 b x m)) (smul_mem _ (ψ b) m)

theorem ac (b : ℤ) : ∀ x ∈ grImpl (submoduleInProof_29 bs a) θ b, ⁅h, x⁆ = ψ b • x := fun x m => by
  have k := S.aevalIdentity_2 b x m.1
  refine sub_eq_zero.1 (S.C.valueEqZero_59 ?_)
  have e1 := matrixEqZero_47 S.F S.D m (lt_add_one b) k
  have e2 := matrixEqZero_47 S.F S.D m (lt_add_one b) (S.subgroupInProof_5 _ _ k)
  rw [S.C.valueEqZero_159, S.p, neg_lie, map_neg, neg_neg] at e2
  generalize hz : ⁅h, x⁆ - ψ b • x = z at e1 e2 ⊢
  nth_rw 2 [← hz]
  rw [map_sub, map_smul, e1, e2, smul_zero, sub_zero]

theorem mulEqDiagonal_2 {l : ℝ} (e : ⁅h, x⁆ = l • x) (n : x ≠ 0) : ∃ i, l = ψ (a i) ∧ x ∈ submoduleInProof_29 bs a (a i) := by
  obtain ⟨i, m, k⟩ := (bs.repr x).support.exists_min_image (fun i => a (some i)) (by simpa using n)
  have w : x ∈ submoduleInProof_29 bs a (a (some i)) := bBound.2 fun j u => k j (Finsupp.mem_support_iff.2 u)
  refine ⟨some i, by_contra fun u => ?_, w⟩
  have := S.aevalIdentity_2 _ x w
  rw [e, ← sub_smul, smul_mem_iff _ (sub_ne_zero.2 u)] at this
  have := bBound.1 this i (Finsupp.mem_support_iff.1 m)
  omega

theorem aIdentity {l : ℝ} (e : ⁅h, x⁆ = l • x) (analyticAtInProof : 0 < l) : x ∈ submoduleInProof_29 bs a 1 ∧ (x ≠ 0 → g ≤ l) := by
  by_cases n : x = 0
  · exact ⟨n ▸ zero_mem _, fun k => absurd n k⟩
  obtain ⟨i, rfl, m⟩ := S.mulEqDiagonal_2 e n
  have k : a none < a i := lt_of_not_ge fun k => by
    have := S.mono k
    rw [S.z.1, S.z.2.1] at this
    linarith
  have := S.completionIdentity _ _ k
  rw [S.z.1] at this k
  exact ⟨antitoneSubmodule k m, fun _ => by rwa [S.z.2.1, sub_zero] at this⟩

theorem evalGt (g0Impl : 0 < g) (e : ⁅h, x⁆ = 0) : x ∈ submoduleInProof_29 bs a 0 := by
  by_cases n : x = 0
  · exact n ▸ zero_mem _
  obtain ⟨i, k, m⟩ := S.mulEqDiagonal_2 (l := 0) (by rw [e, zero_smul]) n
  refine antitoneSubmodule (le_of_not_gt fun u => ?_) m
  have := S.completionIdentity none i (S.z.1 ▸ u)
  rw [S.z.1, S.z.2.1, ← k] at this
  linarith

variable [FiniteDimensional ℝ G]
theorem zMemSubmodule (i : Option ι) : ∃ j, a j = -a i ∧ ψ (a j) = -ψ (a i) := by
  rcases i with _ | i
  · exact ⟨none, by simp [S.z.1, S.z.2.1]⟩
  obtain ⟨v, m, k⟩ := addMembership_10 S.C S.F S.D _ _ (submoduleMembership_8 i)
  have n : θ v ≠ 0 := fun z => submoduleNotMem i (by rwa [← S.C.sq v, z, map_zero, sub_zero] at k)
  obtain ⟨j, e⟩ := bMemRange S.C S.F S.D _ _ (matrixNegEqZeroMem S.C m) n
  exact ⟨j, e, e ▸ aEqB_45 n (S.ac _ _ (matrixNegEqZeroMem S.C m)) (S.C.lieNegLieEq S.p (S.ac _ _ m))⟩

theorem aevalEqU {t : G →ₗ[ℝ] G} (injectiveIdentity : Function.Surjective t) (t1 : ∀ x y, t ⁅x, y⁆ = ⁅t x, t y⁆) (t2 : ∀ x, t (θ x) = θ (t x))
    (t3Impl : ∀ i j, 0 < a (some i) + a (some j) → κ (bs j) (t (bs i)) = 0) : t h = h := by
  have k : ∀ b, submoduleInProof_29 bs a b ≤ (submoduleInProof_29 bs a b).comap t := fun b => submoduleLeP fun i l => by
    have := (S.D (-b) (t (bs i))).2 fun u m =>
      submoduleLeP (P := LinearMap.ker (κ.flip (t (bs i)))) (fun j r => t3Impl i j (by omega)) m
    rwa [neg_neg] at this
  refine sub_eq_zero.1 (S.C.xEqZero_4 (injectiveIdentity.forall.2 (iSupLeLinearMapEq (topEqFinrankIdentity S.C S.F S.D) (A := ad (t h - h) ∘ₗ t) (B := 0) fun b x m => ?_)))
  show ⁅t h - h, t x⁆ = 0
  rw [sub_lie, ← t1, S.ac b x m, S.ac b (t x) ⟨k _ m.1, mem_comap.2 (t2 x ▸ k _ m.2)⟩, map_smul, sub_self]
end TotalDegreeCondition

theorem sumIdentity_337 (C : AddSubgroupIsOpenDifferentiableOn κ θ) {d : ι → G} {Δ : ℝ} (ddImpl : ∀ x i, κ x (d i) = Δ * bs.repr x i) (x : G) :
    Δ • x = ∑ i, κ (bs i) x • d i := sub_eq_zero.1 (C.mulEqZero fun u => by
  rw [map_sub, map_sum, map_smul, sub_eq_zero]
  conv_lhs => rw [← bs.sum_repr u, LinearMap.map_sum₂, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, ddImpl, LinearMap.smul_apply]
  simp only [smul_eq_mul]
  ring)

variable [FiniteDimensional ℝ G] {χ : Option ι → ℝ} {u Δ : ℝ} {d : ι → G} (C : AddSubgroupIsOpenDifferentiableOn κ θ) (u1 : 1 ≤ u) (pos : ∀ i, 0 < χ i)
  (up : ∀ i j, |matrixInProof_56 κ θ (bs i) (bs j)| ≤ u * χ (some i)) (lo : ∀ x i, χ (some i) * bs.repr x i ^ 2 ≤ u * matrixInProof_56 κ θ x x)
include C u1 pos up lo
theorem submoduleDual (h0 : χ none = 1) (a0 : a none = 0) (val : ∀ i j k l, χ k * χ l ≤ u ^ 4 * (χ i * χ j) → a i + a j ≤ a k + a l)
    (z1Impl : ∀ i j k, ∃ m : ℤ, bs.repr ⁅bs i, bs j⁆ k = m) (z2Impl : ∀ i j, ∃ m : ℤ, κ (bs i) (bs j) = m)
    (powMemAddSubmonoid : ∀ i k, ∃ m : ℤ, bs.repr (d i) k = m) (ddImpl : ∀ x i, κ x (d i) = Δ * bs.repr x i) (d0 : Δ ≠ 0) (d1 : Δ ^ 2 ≤ u ^ 2) :
    dualNumber (submoduleInProof_29 bs a) ∧ Dual κ (submoduleInProof_29 bs a) := by
  have u0 : 0 < u := by linarith
  have z : ∀ {r : ℝ}, (∃ m : ℤ, r = m) → r ≠ 0 → 1 ≤ r ^ 2 := by
    rintro _ ⟨m, rfl⟩ n
    exact_mod_cast sq_pos_of_ne_zero (Int.cast_ne_zero.1 n)
  have sz : ∀ x k, (∃ m : ℤ, bs.repr x k = m) → bs.repr x k ≠ 0 → χ (some k) ≤ u * matrixInProof_56 κ θ x x := fun x k m n =>
    (le_mul_of_one_le_right (pos _).le (z m n)).trans (lo x k)
  have two : ∀ i j, matrixInProof_56 κ θ (bs i) (bs i) * matrixInProof_56 κ θ (bs j) (bs j) ≤ u ^ 2 * (χ (some i) * χ (some j)) := fun i j =>
    (mul_le_mul (le_of_abs_le (up i i)) (le_of_abs_le (up j j)) (C.valueNonneg_12 _) (mul_pos u0 (pos _)).le).trans_eq (by ring)
  have finrankEqSubmodule : ∀ {k : ℕ} i j, k ≤ 4 → u ^ k * (χ i * χ j) ≤ u ^ 4 * (χ i * χ j) := fun i j l =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ u1 l) (mul_pos (pos _) (pos _)).le
  obtain ⟨B, hB⟩ := (Set.finite_range fun i => |a i|).bddAbove
  replace hB := fun i => abs_le.1 (hB ⟨some i, rfl⟩)
  refine ⟨⟨antitoneSubmodule, ⟨B + 1, le_bot_iff.1 (submoduleLeP fun i h => by have := hB i; omega),
    top_le_iff.1 fun x _ => bBound.2 fun i _ => by have := hB i; omega⟩, fun b b' x hx z hz => ?_⟩,
    fun b x => ⟨fun hx u hu => ?_, fun h => ?_⟩⟩
  · refine submoduleLeP (P := (submoduleInProof_29 bs a (b + b')).comap (ad x)) (fun j hj => ?_) hz
    show ⁅x, bs j⁆ ∈ submoduleInProof_29 bs a (b + b')
    rw [← lie_skew, neg_mem_iff]
    refine submoduleLeP (P := (submoduleInProof_29 bs a (b + b')).comap (ad (bs j))) (fun i hi => bBound.2 fun k n => ?_) hx
    have := val (some j) (some i) (some k) none (by
      rw [h0, mul_one]
      exact ((sz _ k (z1Impl j i k) n).trans ((mul_le_mul_of_nonneg_left ((C.mvPowerSeriesDvdDiagonal _ _).trans (two j i)) u0.le).trans_eq
        (by ring))).trans (finrankEqSubmodule (k := 3) _ _ (by norm_num)))
    omega
  · refine submoduleLeP (P := LinearMap.ker (κ u)) (fun j hj => ?_) hx
    refine submoduleLeP (P := LinearMap.ker (κ.flip (bs j))) (fun i hi => by_contra fun n : κ (bs i) (bs j) ≠ 0 => ?_) hu
    have := val (some i) (some j) none none (by
      rw [h0, mul_one]
      exact (z (z2Impl i j) n).trans ((C.matrixInProof_58 _ _).trans ((two i j).trans (finrankEqSubmodule _ _ (by norm_num)))))
    omega
  · rw [← smul_mem_iff _ d0, sumIdentity_337 C ddImpl]
    refine sum_mem fun i _ => ?_
    by_cases l : b + 1 ≤ a (some i)
    · rw [h _ (antitoneSubmodule l (submoduleMembership_8 i)), zero_smul]
      exact zero_mem _
    refine smul_mem _ _ (bBound.2 fun k n => ?_)
    have k1Impl := sz _ k (powMemAddSubmonoid i k) n
    have k2Impl := lo (θ (d i)) i
    have k3 : matrixInProof_56 κ θ (d i) (d i) = -(Δ * bs.repr (θ (d i)) i) := by rw [AddSubgroupIsOpenDifferentiableOn.idealIdentity_4, C.symm, ddImpl]
    have q0 : 0 < matrixInProof_56 κ θ (d i) (d i) := (mul_pos_iff_of_pos_left u0).1 ((pos _).trans_le k1Impl)
    rw [C.matrixIdentity_166] at k2Impl
    have k4 : χ (some i) * matrixInProof_56 κ θ (d i) (d i) ≤ u ^ 3 := le_of_mul_le_mul_right (by
      calc _ = Δ ^ 2 * (χ (some i) * bs.repr (θ (d i)) i ^ 2) := by rw [k3]; ring
        _ ≤ u ^ 2 * (u * matrixInProof_56 κ θ (d i) (d i)) := mul_le_mul d1 k2Impl (mul_nonneg (pos _).le (sq_nonneg _)) (sq_nonneg _)
        _ = _ := by ring) q0
    have := val none none (some k) (some i) (by
      rw [h0, mul_one, mul_one]
      calc _ ≤ u * matrixInProof_56 κ θ (d i) (d i) * χ (some i) := mul_le_mul_of_nonneg_right k1Impl (pos _).le
        _ = u * (χ (some i) * matrixInProof_56 κ θ (d i) (d i)) := by ring
        _ ≤ u * u ^ 3 := mul_le_mul_of_nonneg_left k4 u0.le
        _ = _ := by ring)
    omega

theorem powUnboundedOfOneLtOneLtTwo (S : TotalDegreeCondition κ θ bs a ψ h g) {B : ℝ} (constantZeroImpl : 0 ≤ B) (hB : ∀ i, Real.exp (ψ (a i)) ^ 2 * χ i ≤ B)
    (cd : (Fintype.card ι : ℝ) + 1 ≤ u) {e : G →ₗ[ℝ] G} (he : ∀ (c : ℝ) v, ⁅h, v⁆ = c • v → e v = Real.exp c • v) (i : ι) :
    matrixInProof_56 κ θ (e (bs i)) (e (bs i)) ≤ u ^ 6 * B := by
  have u0 : 0 < u := by linarith
  obtain ⟨v, e0, m, o, q⟩ := subringIdentityIdentity_18 C S.F S.D (valueEqZero_7 C S.F S.D) (bs i)
  have e1 : e (bs i) = ∑ c ∈ Finset.univ.image a, Real.exp (ψ c) • v c := by
    rw [← e0, map_sum]
    exact Finset.sum_congr rfl fun c _ => he _ _ (S.ac c _ (m c))
  rw [e1, q]
  refine (Finset.sum_le_card_nsmul _ _ (u ^ 5 * B) fun c hc => ?_).trans ?_
  · have k := o c hc
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
    replace m := (m (a j)).1
    generalize v (a j) = w at k m
    rcases (C.valueNonneg_12 w).eq_or_lt with z | z
    · rw [← z, mul_zero]
      positivity
    refine le_of_mul_le_mul_right ?_ z
    have k1Impl : Real.exp (ψ (a j)) * matrixInProof_56 κ θ w w = ∑ l, Real.exp (ψ (a j)) * (bs.repr w l * matrixInProof_56 κ θ (bs l) (bs i)) := by
      rw [← k, ← Finset.mul_sum]
      conv_lhs => rw [← bs.sum_repr w, LinearMap.map_sum₂]
      simp only [LinearMap.map_smul₂, smul_eq_mul]
    have k2Impl : ∀ l ∈ Finset.univ, (Real.exp (ψ (a j)) * (bs.repr w l * matrixInProof_56 κ θ (bs l) (bs i))) ^ 2 ≤ u ^ 3 * B * matrixInProof_56 κ θ w w :=
      fun l _ => by
        by_cases n : bs.repr w l = 0
        · rw [n, zero_mul, mul_zero, zero_pow two_ne_zero]
          positivity
        have p := (pos (some l)).le
        have r1 := sq_le_sq' (abs_le.1 (up l i)).1 (abs_le.1 (up l i)).2
        have r2 := Real.exp_le_exp.2 (S.mono (i := some l) (bBound.1 m l n))
        calc _ = Real.exp (ψ (a j)) ^ 2 * bs.repr w l ^ 2 * matrixInProof_56 κ θ (bs l) (bs i) ^ 2 := by ring
          _ ≤ Real.exp (ψ (a (some l))) ^ 2 * bs.repr w l ^ 2 * (u * χ (some l)) ^ 2 := by gcongr
          _ = u ^ 2 * (Real.exp (ψ (a (some l))) ^ 2 * χ (some l)) * (χ (some l) * bs.repr w     l ^ 2) := by ring
          _ ≤ u ^ 2 * B * (u * matrixInProof_56 κ θ w w) := 
            mul_le_mul (mul_le_mul_of_nonneg_left (hB _) (sq_nonneg _)) (lo _ _) (by positivity) (by positivity)
          _ = _ := by ring
    have k3 := Finset.sum_le_card_nsmul _ _ _ k2Impl
    have hContDiffOnEqBy : (Fintype.card ι : ℝ) ≤ u := by linarith
    rw [nsmul_eq_mul, Finset.card_univ] at k3
    calc _ = (Real.exp (ψ (a j)) * matrixInProof_56 κ θ w w) ^ 2 := by ring
      _ ≤ Fintype.card ι * (Fintype.card ι * (u ^ 3 * B *      matrixInProof_56 κ θ w w)) := by
        rw [k1Impl]
        exact sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left k3 (Nat.cast_nonneg _))
      _ ≤ u * (u * (u ^ 3 * B * matrixInProof_56 κ θ w w)) := by gcongr
      _ = _ := by ring
  · have : ((Finset.univ.image a).card : ℝ) ≤ u := le_trans (by
      exact_mod_cast Finset.card_image_le.trans_eq (Finset.card_univ.trans Fintype.card_option)) cd
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right this (by positivity)).trans_eq (by ring)

end PureShimura.N.A
