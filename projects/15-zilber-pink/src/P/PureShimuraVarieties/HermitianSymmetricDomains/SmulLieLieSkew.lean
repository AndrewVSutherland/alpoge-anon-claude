import P.PureShimuraVarieties.HermitianSymmetricDomains.GrindSumLie

set_option autoImplicit false

noncomputable section
namespace PureShimura.N.A
open Module Submodule
variable {G : Type} [LieRing G] [LieAlgebra ℝ G]

structure AddSubgroupIsOpenDifferentiableOn (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ : G →ₗ[ℝ] G) : Prop where
  tr : ∀ x y, κ x y = LinearMap.trace ℝ G (ad x * ad y)
  sq : ∀ x, θ (θ x) = x
  lie : ∀ x y, θ ⁅x, y⁆ = ⁅θ x, θ y⁆
  iso : ∀ x y, κ (θ x) y = κ x (θ y)
  pos : ∀ x, x ≠ 0 → κ x (θ x) < 0
def matrixInProof_56 (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ : G →ₗ[ℝ] G) : G →ₗ[ℝ] G →ₗ[ℝ] ℝ := -κ.compl₂ θ

namespace AddSubgroupIsOpenDifferentiableOn
variable {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {θ : G →ₗ[ℝ] G}
theorem idealIdentity_4 (x y : G) : matrixInProof_56 κ θ x y = -κ x (θ y) := rfl
variable (C : AddSubgroupIsOpenDifferentiableOn κ θ)
include C
theorem symm (x y : G) : κ x y = κ y x := by rw [C.tr, C.tr, LinearMap.trace_mul_comm]
theorem fderivIdentity (a x y : G) : κ ⁅a, x⁆ y = -κ x ⁅a, y⁆ := by
  rw [C.tr, C.tr]
  exact LieModule.traceForm_apply_lie_apply' ℝ G G a x y
theorem matrixIdentity_134 (x y : G) : matrixInProof_56 κ θ x y = matrixInProof_56 κ θ y x := by rw [idealIdentity_4, idealIdentity_4, C.symm, C.iso]
theorem matrixIdentity_166 (x y : G) : matrixInProof_56 κ θ (θ x) (θ y) = matrixInProof_56 κ θ x y := by rw [idealIdentity_4, idealIdentity_4, C.iso, C.sq]
theorem valueEqZero_159 (a x y : G) : matrixInProof_56 κ θ ⁅a, x⁆ y = -matrixInProof_56 κ θ x ⁅θ a, y⁆ := by rw [idealIdentity_4, idealIdentity_4, C.fderivIdentity, C.lie, C.sq]
theorem invPosOutLt {x : G} (h : x ≠ 0) : 0 < matrixInProof_56 κ θ x x := neg_pos.2 (C.pos x h)
theorem valueNonneg_12 (x : G) : 0 ≤ matrixInProof_56 κ θ x x := (eq_or_ne x 0).elim (fun e => by simp [e]) fun h => (C.invPosOutLt h).le
theorem valueEqZero_59 {x : G} (h : matrixInProof_56 κ θ x x = 0) : x = 0 := by_contra fun n => (C.invPosOutLt n).ne' h
theorem integralBound (x y : G) : matrixInProof_56 κ θ x y ^ 2 ≤ matrixInProof_56 κ θ x x * matrixInProof_56 κ θ y y := by
  have := discrim_le_zero (a := matrixInProof_56 κ θ x x) (b := 2 * matrixInProof_56 κ θ x y) (c := matrixInProof_56 κ θ y y) fun t => by
    have := C.valueNonneg_12 (t • x + y)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, C.matrixIdentity_134 y x] at this
    linarith
  rw [discrim] at this
  linarith
theorem lieNegLieEq {h x : G} {c : ℝ} (p : θ h = -h) (e : ⁅h, x⁆ = c • x) : ⁅h, θ x⁆ = -c • θ x := by
  have := congrArg θ e
  rw [C.lie, p, neg_lie, map_smul] at this
  rw [neg_smul, ← this, neg_neg]
theorem supportIdentity {h x y : G} {a b : ℝ} (p : θ h = -h) (hx : ⁅h, x⁆ = a • x) (hy : ⁅h, y⁆ = b • y) (n : a ≠ b) :
    matrixInProof_56 κ θ x y = 0 := by
  have := C.valueEqZero_159 h x y
  simp only [p, hx, hy, neg_lie, map_neg, map_smul, LinearMap.smul_apply, smul_eq_mul, neg_neg] at this
  exact (mul_eq_mul_right_iff.1 this).resolve_left n
theorem matrixNonneg_47 {e u : G} (h : ⁅e, u⁆ = 0) : 0 ≤ matrixInProof_56 κ θ ⁅(-4 : ℝ) • ⁅e, θ e⁆, u⁆ u := by
  rw [smul_lie, lie_lie, h, lie_zero, sub_zero, map_smul, LinearMap.smul_apply, C.valueEqZero_159, smul_eq_mul]
  linarith [C.valueNonneg_12 ⁅θ e, u⁆]

@[reducible] def sMemEval : InnerProductSpace.Core ℝ G where
  inner x y := matrixInProof_56 κ θ x y
  conj_inner_symm x y := C.matrixIdentity_134 y x
  re_inner_nonneg := C.valueNonneg_12
  add_left x y z := by simp
  smul_left x y r := by simp
  definite _ := C.valueEqZero_59

variable [FiniteDimensional ℝ G]
theorem singleEqDiagonal {h : G} (p : θ h = -h) : SubmoduleCenCondition h := by
  letI := C.sMemEval.toNormedAddCommGroup
  letI : InnerProductSpace ℝ G := InnerProductSpace.ofCore C.sMemEval.toCore
  exact orthogonal_eq_bot_iff.1 (LinearMap.IsSymmetric.orthogonalComplement_iSup_eigenspaces_eq_bot (T := ad h)
    fun x y => (C.valueEqZero_159 h x y).trans (by rw [p, neg_lie, map_neg, neg_neg]; rfl))

theorem proj (S : Submodule ℝ G) (x : G) : ∃ r ∈ S, ∀ u ∈ S, matrixInProof_56 κ θ u (x - r) = 0 := by
  letI := C.sMemEval.toNormedAddCommGroup
  letI : InnerProductSpace ℝ G := InnerProductSpace.ofCore C.sMemEval.toCore
  obtain ⟨r, a, z, b, rfl⟩ := S.exists_add_mem_mem_orthogonal x
  exact ⟨r, a, fun u h => by rw [add_sub_cancel_left]; exact b u h⟩

theorem mvPowerSeriesDvdDiagonal (x y : G) : matrixInProof_56 κ θ ⁅x, y⁆ ⁅x, y⁆ ≤ matrixInProof_56 κ θ x x * matrixInProof_56 κ θ y y := by
  letI := C.sMemEval.toNormedAddCommGroup
  letI : InnerProductSpace ℝ G := InnerProductSpace.ofCore C.sMemEval.toCore
  let b := stdOrthonormalBasis ℝ G
  have e : matrixInProof_56 κ θ x x = ∑ i, inner ℝ ⁅θ x, b i⁆ ⁅θ x, b i⁆ := by
    rw [idealIdentity_4, C.tr, LinearMap.trace_eq_sum_inner _ b, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => neg_eq_iff_eq_neg.2 ((C.matrixIdentity_134 _ _).trans (C.valueEqZero_159 _ _ _))
  rw [e, Finset.sum_mul]
  refine (b.sum_inner_mul_inner ⁅x, y⁆ ⁅x, y⁆).ge.trans (Finset.sum_le_sum fun i _ => ?_)
  have := C.integralBound y ⁅θ x, b i⁆
  show matrixInProof_56 κ θ _ _ * matrixInProof_56 κ θ _ _ ≤ matrixInProof_56 κ θ _ _ * _
  rw [C.matrixIdentity_134 (b i), C.valueEqZero_159]
  linarith
end AddSubgroupIsOpenDifferentiableOn

theorem evalNeZero_8 [FiniteDimensional ℝ G] {h : G} {S P : Submodule ℝ G} (d : SubmoduleCenCondition h) (s : SubalgebraInsertCondition h S)
    (H : ∀ (c : ℝ), ∀ x ∈ S, x ≠ 0 → ⁅h, x⁆ = c • x → x ∈ P) : S ≤ P := valuationLtOne_2 d s fun c x a b => by
  by_cases n : x = 0
  exacts [n ▸ P.zero_mem, H c x a n b]

theorem aevalIdentity_8 {w a b c : G} (ha : ⁅w, a⁆ = (2 : ℝ) • a) (hb : ⁅w, b⁆ = (-2 : ℝ) • b) (hc : ⁅w, c⁆ = 0)
    (h : a + b + c = 0) : a = 0 ∧ c = 0 := by
  have h1 := congrArg (⁅w, ·⁆) h
  have h2 := congrArg (⁅w, ·⁆) h1
  simp only [lie_add, ha, hb, hc, lie_zero, lie_smul] at h1 h2
  exact ⟨by linear_combination (norm := module) (1 / 4 : ℝ) • h1 + (1 / 8 : ℝ) • h2,
    by linear_combination (norm := module) h - (1 / 4 : ℝ) • h2⟩

structure Or (θ : G →ₗ[ℝ] G) (y : G) {r : ℕ} (e : Fin r → G) : Prop where
  eeImpl : ∀ i j, ⁅e i, e j⁆ = 0
  efImpl : ∀ i j, i ≠ j → ⁅e i, θ (e j)⁆ = 0
  sumMemSubmodule_2 : ∀ i, ⁅y - ∑ j, (e j + θ (e j)), e i⁆ = 0
  he : ∀ i, ⁅prodMemF e (θ ∘ e) i, e i⁆ = (2 : ℝ) • e i
structure SubfieldIntermediateFieldCondition (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ : G →ₗ[ℝ] G) (y : G) (p : ∀ r, (Fin r → G) → Prop) : Prop extends AddSubgroupIsOpenDifferentiableOn κ θ where
  fix : θ y = y
  cenImpl : ∀ v, θ v = v → ⁅y, v⁆ = 0
  spec : ∀ H, θ H = -H → ∃ (r : ℕ) (e : Fin r → G) (l : Fin r → ℝ), StrictAnti l ∧ (∀ i, 0 < l i ∧ e i ≠ 0) ∧ p r e ∧
    Or θ y e ∧ H = frameInProof.mvPowerSeriesDvdDiagonal e (θ ∘ e) l
structure ConstVarSaturationData (θ : G →ₗ[ℝ] G) (y E w : G) : Prop where
  eq : w = (-4 : ℝ) • ⁅E, θ E⁆
  top : ⁅w, E⁆ = (2 : ℝ) • E
  mid : ⁅w, y - (E + θ E)⁆ = 0
  factorialBound : ∀ (c : ℝ) (x : G), 2 < |c| → ⁅w, x⁆ = c • x → x = 0

section
variable {κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ} {θ : G →ₗ[ℝ] G} {y E w N : G} {p : ∀ r, (Fin r → G) → Prop} {r : ℕ} {e : Fin r → G}

theorem Or.valueNeZero_32 (O : Or θ y e) (i j : Fin r) : ⁅prodMemF e (θ ∘ e) i, e j⁆ = (if i = j then (2 : ℝ) else 0) • e j := by
  split_ifs with n
  · exact n ▸ O.he i
  · rw [zero_smul]
    exact valueEqZero_583 (O.eeImpl i j) (by rw [← lie_skew, Function.comp_apply, O.efImpl j i (Ne.symm n), neg_zero])
theorem Or.constantZeroNumberField (O : Or θ y e) (l : Fin r → ℝ) (j : Fin r) : ⁅frameInProof.mvPowerSeriesDvdDiagonal e (θ ∘ e) l, e j⁆ = (2 * l j) • e j := by
  simpa [mul_comm] using frameInProof.sumIdentity_211 (fun i => O.valueNeZero_32 i j) l
theorem Or.mvPolynomialGtBit (O : Or θ y e) (s : Finset (Fin r)) (a b : Fin r → ℝ) :
    (-4 : ℝ) • ⁅∑ i ∈ s, a i • e i, θ (∑ i ∈ s, b i • e i)⁆ = ∑ i ∈ s, (a i * b i) • prodMemF e (θ ∘ e) i := by
  rw [sum_lie, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_sum, lie_sum, Finset.sum_eq_single_of_mem i hi fun j _ n => by simp [O.efImpl i j n.symm]]
  simp only [map_smul, smul_lie, lie_smul, prodMemF, Function.comp_apply]
  module
theorem Or.canonicalHeights_2 (P : SubfieldIntermediateFieldCondition κ θ y p) (O : Or θ y e) (i : Fin r) : ⁅prodMemF e (θ ∘ e) i, y - ∑ j, (e j + θ (e j))⁆ = 0 := by
  have := congrArg θ (O.sumMemSubmodule_2 i)
  simp only [P.lie, map_sub, map_sum, map_add, P.fix, P.sq, map_zero, add_comm (θ _)] at this
  exact valueEqZero_583 (by rw [← lie_skew, O.sumMemSubmodule_2, neg_zero]) (by rw [← lie_skew, Function.comp_apply, this, neg_zero])

def pImpl (y N : G) : G := (2 : ℝ) • ⁅N, y⁆
def addSubgroupToAffine (κ : G →ₗ[ℝ] G →ₗ[ℝ] ℝ) (θ : G →ₗ[ℝ] G) (y w : G) (c : ℝ) : Set G :=
  {N | N ∈ ev w 2 ∧ ∀ u ∈ ev w 2, c * matrixInProof_56 κ θ u u ≤ matrixInProof_56 κ θ ⁅pImpl y N, u⁆ u}
def idealInProof_4 (U : Submodule ℝ G) : Set G := {N | ∀ u ∈ U, ∃ v, u = ⁅N, ⁅N, v⁆⁆}

theorem ConstVarSaturationData.differentiableOnIdentity (T : ConstVarSaturationData θ y E w) {u v : G} (a : u ∈ ev w 2) (b : v ∈ ev w 2) : ⁅u, v⁆ = 0 :=
  T.factorialBound _ _ (by norm_num) (addIdentity_108 (jMemSubmoduleMatrix.1 a) (jMemSubmoduleMatrix.1 b))

variable (P : SubfieldIntermediateFieldCondition κ θ y p) (T : ConstVarSaturationData θ y E w)
include P T
theorem ConstVarSaturationData.existsCharZeroIsAlgClosed : θ w = -w := by rw [T.eq, map_smul, P.lie, P.sq, ← lie_skew, smul_neg]

theorem ConstVarSaturationData.analyticAtInProof (h : N ∈ ev w 2) : ⁅N, y - (E + θ E)⁆ = 0 ∧ ⁅N, y⁆ = ⁅N, θ E⁆ := by
  have n := T.existsCharZeroIsAlgClosed P
  have a := P.cenImpl (N + θ N) (by rw [map_add, P.sq, add_comm])
  have b := T.differentiableOnIdentity (jMemSubmoduleMatrix.2 T.top) h
  have b' := congrArg θ b
  rw [P.lie, map_zero] at b'
  have m := T.mid.trans (zero_smul ℝ (y - (E + θ E))).symm
  have k := (aevalIdentity_8 (w := w) (a := ⁅y - (E + θ E), N⁆) (b := ⁅y - (E + θ E), θ N⁆) (c := ⁅E, θ N⁆ + ⁅θ E, N⁆)
    (by simpa only [zero_add] using addIdentity_108 m (jMemSubmoduleMatrix.1 h))
    (by simpa only [zero_add] using addIdentity_108 m (P.lieNegLieEq n (jMemSubmoduleMatrix.1 h)))
    (by rw [lie_add, addIdentity_108 T.top (P.lieNegLieEq n (jMemSubmoduleMatrix.1 h)), addIdentity_108 (P.lieNegLieEq n T.top) (jMemSubmoduleMatrix.1 h)]; simp) (by
      simp only [sub_lie, add_lie, lie_add, b, b'] at a ⊢
      linear_combination (norm := module) a)).1
  rw [← lie_skew, neg_eq_zero] at k
  refine ⟨k, ?_⟩
  rwa [lie_sub, lie_add, T.differentiableOnIdentity h (jMemSubmoduleMatrix.2 T.top), zero_add, sub_eq_zero] at k

theorem ConstVarSaturationData.expLeY (h : N ∈ ev w 2) : θ (pImpl y N) = -pImpl y N ∧ ⁅pImpl y N, E⁆ = -N ∧ ⁅pImpl y N, y - (E + θ E)⁆ = 0 ∧
    ⁅w, pImpl y N⁆ = 0 := by
  obtain ⟨a, b⟩ := T.analyticAtInProof P h
  have c := congrArg θ (T.analyticAtInProof P (jMemSubmoduleMatrix.2 T.top)).1
  rw [P.lie, map_sub, map_add, P.fix, P.sq, add_comm, map_zero] at c
  have d := P.cenImpl (N + θ N) (by rw [map_add, P.sq, add_comm])
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← lie_skew, neg_eq_zero, add_lie] at d
    rw [pImpl, map_smul, P.lie, P.fix, eq_neg_of_add_eq_zero_right d, smul_neg]
  · have := jMemSubmoduleMatrix.1 h
    rw [T.eq, smul_lie, ← lie_skew, ← lie_skew E, lie_neg] at this
    rw [pImpl, b, smul_lie, lie_lie, T.differentiableOnIdentity h (jMemSubmoduleMatrix.2 T.top), lie_zero]
    linear_combination (norm := module) (-1 / 2 : ℝ) • this
  · rw [pImpl, b, smul_lie, lie_lie, a, c]
    simp
  · rw [pImpl, b, lie_smul, addIdentity_108 (jMemSubmoduleMatrix.1 h) (P.lieNegLieEq (T.existsCharZeroIsAlgClosed P) T.top)]
    simp

theorem ConstVarSaturationData.mvPolynomialIdentity : (-2 : ℝ) • E ∈ addSubgroupToAffine κ θ y w 2 := ⟨smul_mem _ _ (jMemSubmoduleMatrix.2 T.top), fun u hu => by
  have : pImpl y ((-2 : ℝ) • E) = w := by
    rw [pImpl, smul_lie, (T.analyticAtInProof P (jMemSubmoduleMatrix.2 T.top)).2, T.eq]
    module
  rw [this]
  simp [jMemSubmoduleMatrix.1 hu]⟩

variable [FiniteDimensional ℝ G]
theorem ConstVarSaturationData.split {c : ℝ} (c0 : 0 ≤ c) (h : N ∈ addSubgroupToAffine κ θ y w c) : ∃ (r : ℕ) (e : Fin r → G) (t : Fin r → ℝ), p r e ∧ Or θ y e ∧
    (∀ k, c ≤ 2 * (t k - 1) ∧ e k ≠ 0 ∧ e k ∈ ev w 2) ∧ E = ∑ k, e k ∧ N = ∑ k, (-2 * (t k - 1)) • e k ∧
    w = ∑ k, prodMemF e (θ ∘ e) k ∧ pImpl y N = ∑ k, (t k - 1) • prodMemF e (θ ∘ e) k ∧
    matrixInProof_56 κ θ (∑ k, (t k)⁻¹ • e k) (∑ k, (t k)⁻¹ • e k) ≤ matrixInProof_56 κ θ E E := by
  obtain ⟨a1, a2, a3, a4Impl⟩ := T.expLeY P h.1
  have n : θ (w + pImpl y N) = -(w + pImpl y N) := by rw [map_add, T.existsCharZeroIsAlgClosed P, a1, neg_add]
  obtain ⟨r, e, t, -, t0, valuationLtOne_3, O, hH⟩ := P.spec _ n
  have lo : ∀ u ∈ ev w 2, (2 + c) * matrixInProof_56 κ θ u u ≤ matrixInProof_56 κ θ ⁅w + pImpl y N, u⁆ u := fun u hu => by
    simpa [jMemSubmoduleMatrix.1 hu, add_mul] using h.2 u hu
  have lo' : ∀ u ∈ ev w 2, u ≠ 0 → ∀ s : ℝ, ⁅w + pImpl y N, u⁆ = s • u → 2 + c ≤ s := fun u hu u0 s b =>
    le_of_mul_le_mul_right (by simpa [b, -add_lie] using lo u hu) (P.invPosOutLt u0)
  have algebraMapIdentity_6 : ∀ k, ⁅w + pImpl y N, e k⁆ = (2 * t k) • e k := fun k => hH ▸ O.constantZeroNumberField t k
  have e1 : E = ∑ k, e k := by
    let S := ⨆ s : {s : ℝ // 0 < s}, ev (w + pImpl y N) s
    have d1 : E - ∑ k, e k ∈ S := sub_mem (evalNeZero_8 (S := ev w 2) (P := S) (P.singleEqDiagonal n)
      (addIdentityZeroSmul (by rw [lie_add, lie_self, a4Impl, add_zero]) 2) (fun s x a x0 b => mem_iSup_of_mem
        ⟨s, by linarith [lo' x a x0 s b]⟩ (jMemSubmoduleMatrix.2 b)) (jMemSubmoduleMatrix.2 T.top))
      (sum_mem fun k _ => mem_iSup_of_mem ⟨2 * t k, by linarith [(t0 k).1]⟩ (jMemSubmoduleMatrix.2 (algebraMapIdentity_6 k)))
    have oneMemPow : ∀ (x : G) (s : ℝ), s ≤ 0 → ⁅w + pImpl y N, x⁆ = s • x → S ≤ LinearMap.ker (matrixInProof_56 κ θ x) := fun x s a b =>
      iSup_le fun s' z hz => P.supportIdentity n b (jMemSubmoduleMatrix.1 hz) (a.trans_lt s'.2).ne
    have powBoundInProof : S ≤ LinearMap.ker ((matrixInProof_56 κ θ (E - ∑ k, e k)).comp θ) := iSup_le fun s z hz =>
      (P.matrixIdentity_134 _ _).trans (oneMemPow _ _ (neg_nonpos.2 s.2.le) (P.lieNegLieEq n (jMemSubmoduleMatrix.1 hz)) d1)
    have oneBound : matrixInProof_56 κ θ _ _ = 0 := oneMemPow ((y - ∑ j, (e j + θ (e j))) - (y - (E + θ E))) 0 le_rfl (by
      rw [lie_sub, add_lie _ _ (y - (E + θ E)), T.mid, a3, hH, frameInProof.sumIdentity_211 (m := 0) (by simpa [-lie_sub] using O.canonicalHeights_2 P)]
      simp) d1
    have mulBoundInProof_4 : matrixInProof_56 κ θ _ (θ _) = 0 := powBoundInProof d1
    rw [show y - ∑ j, (e j + θ (e j)) - (y - (E + θ E)) = (E - ∑ k, e k) + θ (E - ∑ k, e k) by
      rw [Finset.sum_add_distrib, map_sub, map_sum]; abel, map_add, LinearMap.add_apply, P.matrixIdentity_134 (θ _), mulBoundInProof_4,
      add_zero] at oneBound
    exact sub_eq_zero.1 (P.valueEqZero_59 oneBound)
  have e2 : w = ∑ k, prodMemF e (θ ∘ e) k := by simpa [-map_sum, ← e1, T.eq] using O.mvPolynomialGtBit Finset.univ 1 1
  have e3Impl : ∀ k, e k ∈ ev w 2 := fun k => jMemSubmoduleMatrix.2 (by simpa [e2, frameInProof.mvPowerSeriesDvdDiagonal] using O.constantZeroNumberField 1 k)
  have e4 : ∀ a : Fin r → ℝ, ⁅w + pImpl y N, ∑ k, a k • e k⁆ = ∑ k, (a k * (2 * t k)) • e k := fun a => by
    simp only [lie_sum, lie_smul, algebraMapIdentity_6, smul_smul]
  refine ⟨r, e, t, valuationLtOne_3, O, fun k => ⟨by linarith [lo' _ (e3Impl k) (t0 k).2 _ (algebraMapIdentity_6 k)], (t0 k).2, e3Impl k⟩, e1, ?_, e2, ?_, ?_⟩
  · have := e4 1
    simp only [Pi.one_apply, one_smul, one_mul, ← e1, add_lie, T.top, a2] at this
    simp only [mul_sub, sub_smul, Finset.sum_sub_distrib, neg_mul, neg_smul, Finset.sum_neg_distrib, ← this, mul_one,
      ← Finset.smul_sum, ← e1]
    module
  · simp only [sub_smul, Finset.sum_sub_distrib, one_smul, ← e2]
    exact eq_sub_of_add_eq' hH
  · have k := lo (∑ k, (t k)⁻¹ • e k) (sum_mem fun k _ => smul_mem _ _ (e3Impl k))
    rw [e4] at k
    simp only [mul_left_comm _ (2 : ℝ), fun k => inv_mul_cancel₀ (t0 k).1.ne', mul_one] at k
    rw [← Finset.smul_sum, ← e1, map_smul, LinearMap.smul_apply, smul_eq_mul] at k
    generalize ∑ k, (t k)⁻¹ • e k = v at k ⊢
    have := P.valueNonneg_12 (E - v)
    simp only [map_sub, LinearMap.sub_apply, P.matrixIdentity_134 v E] at this
    nlinarith [P.valueNonneg_12 v, P.integralBound E v, P.valueNonneg_12 E]

theorem ConstVarSaturationData.jjImpl {c : ℝ} (c0 : 0 < c) (h : N ∈ addSubgroupToAffine κ θ y w c) : N ∈ idealInProof_4 (ev w 2) := fun u hu => by
  obtain ⟨r, e, t, -, O, a1, -, a2, a3, -⟩ := T.split P c0.le h
  have k := O.mvPolynomialGtBit Finset.univ (fun k => -2 * (t k - 1)) fun k => (-2 * (t k - 1))⁻¹
  rw [← a2] at k
  simp only [fun k => mul_inv_cancel₀ (by linarith [(a1 k).1] : -2 * (t k - 1) < 0).ne, one_smul, ← a3] at k
  have m := P.lieNegLieEq (T.existsCharZeroIsAlgClosed P) (x := ∑ k, (-2 * (t k - 1))⁻¹ • e k) (jMemSubmoduleMatrix.1 (sum_mem fun k _ =>
    smul_mem _ _ (a1 k).2.2))
  generalize θ (∑ k, (-2 * (t k - 1))⁻¹ • e k) = F at k m
  have k1Impl := jMemSubmoduleMatrix.1 hu
  have k2Impl := addIdentity_108 m k1Impl
  rw [← k, smul_lie, lie_lie] at k1Impl k2Impl
  rw [T.differentiableOnIdentity h.1 hu, lie_zero, sub_zero] at k1Impl
  have k3 : ⁅N, ⁅F, u⁆⁆ = (-1 / 2 : ℝ) • u := by linear_combination (norm := module) (-1 / 4 : ℝ) • k1Impl
  rw [k3, lie_smul] at k2Impl
  have k4 : ⁅N, ⁅F, ⁅F, u⁆⁆⁆ = (-1 / 2 : ℝ) • ⁅F, u⁆ := by linear_combination (norm := module) (-1 / 4 : ℝ) • k2Impl
  refine ⟨(4 : ℝ) • ⁅F, ⁅F, u⁆⁆, ?_⟩
  rw [lie_smul, k4, lie_smul, lie_smul, k3]
  module

theorem ConstVarSaturationData.valuationBound_6 (h : N ∈ addSubgroupToAffine κ θ y w 0) (j : N ∈ idealInProof_4 (ev w 2)) : ∃ c, 0 < c ∧ N ∈ addSubgroupToAffine κ θ y w c := by
  obtain ⟨r, e, t, -, O, a1, -, a2, a3, a4Impl, -⟩ := T.split P le_rfl h
  obtain ⟨c, c0, hc⟩ := Pi.exists_forall_pos_add_lt (x := fun _ => (1 : ℝ)) (y := t) fun k =>
    lt_of_le_of_ne (by linarith [(a1 k).1]) fun q => (a1 k).2.1 (P.valueEqZero_59 (by
      obtain ⟨v, hvImpl⟩ := j _ (a1 k).2.2
      have : ⁅N, θ (e k)⁆ = 0 := by
        rw [a2, sum_lie]
        exact Finset.sum_eq_zero fun i _ => (eq_or_ne i k).elim (fun z => by simp [z, ← q]) fun z => by simp [O.efImpl i k z]
      rw [AddSubgroupIsOpenDifferentiableOn.idealIdentity_4]
      nth_rw 1 [hvImpl]
      rw [P.fderivIdentity, this, map_zero, neg_neg]))
  refine ⟨2 * c, by positivity, h.1, fun u hu => ?_⟩
  have k : 2 * matrixInProof_56 κ θ u u = matrixInProof_56 κ θ ⁅w, u⁆ u := by simp [jMemSubmoduleMatrix.1 hu]
  have k2Impl := fun i => P.matrixNonneg_47 (T.differentiableOnIdentity (a1 i).2.2 hu)
  rw [mul_right_comm, k, a4Impl, a3]
  simp only [sum_lie, map_sum, LinearMap.sum_apply, Finset.sum_mul, smul_lie, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_le_sum fun i _ => (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right (by linarith [hc i]) (k2Impl i))

theorem ConstVarSaturationData.up {E' w' : G} (T' : ConstVarSaturationData θ y E' w') (le : ev w 2 ≤ ev w' 2) (h : N ∈ addSubgroupToAffine κ θ y w 0) : N ∈ addSubgroupToAffine κ θ y w' 0 := by
  obtain ⟨r, e, t, -, O, a1, -, -, -, a4Impl, -⟩ := T.split P le_rfl h
  refine ⟨le h.1, fun u hu => ?_⟩
  rw [zero_mul, a4Impl]
  simp only [sum_lie, map_sum, LinearMap.sum_apply, smul_lie, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [(a1 i).1]) (P.matrixNonneg_47 (T'.differentiableOnIdentity (le (a1 i).2.2) hu))

omit T in
theorem matrixSmulLieMem {c : ℝ} (c0 : 0 < c) (h : N ∈ addSubgroupToAffine κ θ y w c) {N' : G} (m : N' ∈ ev w 2)
    (d : 16 * (matrixInProof_56 κ θ (N' - N) (N' - N) * matrixInProof_56 κ θ y y) < c ^ 2) : N' ∈ addSubgroupToAffine κ θ y w (c / 2) := ⟨m, fun u hu => by
  have a := h.2 u hu
  have e : matrixInProof_56 κ θ ⁅pImpl y N', u⁆ u = matrixInProof_56 κ θ ⁅pImpl y N, u⁆ u + 2 * matrixInProof_56 κ θ ⁅⁅N' - N, y⁆, u⁆ u := by
    simp only [pImpl, smul_lie, sub_lie, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
    ring
  have u0 := P.valueNonneg_12 u
  have b := (P.integralBound ⁅⁅N' - N, y⁆, u⁆ u).trans (mul_le_mul_of_nonneg_right ((P.mvPowerSeriesDvdDiagonal _ _).trans
    (mul_le_mul_of_nonneg_right (P.mvPowerSeriesDvdDiagonal _ _) u0)) u0)
  have := abs_le_of_sq_le_sq' (b.trans (show _ ≤ (c / 4 * matrixInProof_56 κ θ u u) ^ 2 by nlinarith [mul_nonneg u0 u0])) (by positivity)
  linarith [this.1]⟩
end

end PureShimura.N.A
