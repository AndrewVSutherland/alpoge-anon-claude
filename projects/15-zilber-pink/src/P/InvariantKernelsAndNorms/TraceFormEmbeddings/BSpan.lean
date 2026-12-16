import P.SpecialClosureComplexity.AuxiliaryModularForms.LogLeAdd
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.ToLinAlgEquivMulVecInjective
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.FintypeLinearCombinationInjectiveHasDerivAt
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.SupIdentity
import P.InvariantKernelsAndNorms.TraceFormEmbeddings.MvPolynomialIdentity
set_option autoImplicit false
noncomputable section

namespace PureShimura.AlgebraicCoordinates.T
open Matrix PureShimura.IsAlgebraicSubringCondition_2.Q PureShimura.AlgebraicCoordinates.K
open W (aevalIff_2 matrixInProof_6 PrimeMatrixCondition IsStarProjectionCondition SubmoduleMvPolynomialCondition PowLePowRightOneLeTwoCondition CardCondition KeepKeepData RankMatrixCondition SubringLamCondition_2 submoduleAddSubmonoid matrixInProof_7 DenMatrixCondition TrdegOverCondition_2 submoduleRatFunc)
open InvariantKernel (KInProof Span submonoidInProof_4)
open FixedLocusForms.Bc (impDenIdentity denIdentity impGcongrSubset)
open W.BaseChangeLmulCharpolyBaseChangeTheory (mvPolynomialLin)

def subalgebraInProof_3 (C : ℕ) (s : ℕ → ℕ) : Prop := ∀ i j, i < j → (6 * s i + 2) ^ (C + 6) ≤ s j
def cardEqA (C Y : ℕ) : ℕ → ℕ
  | 0 => Y
  | k + 1 => (6 * cardEqA C Y k + 2) ^ (C + 6)
section
variable {C C' Y a c : ℕ} {s s' : ℕ → ℕ}
theorem subalgebraInProof_3.p (q : subalgebraInProof_3 C s) (i j : ℕ) (ha : a ≤ 6 * s i + 2) (hc : c ≤ C + 6 := by omega) (h : i < j := by omega) : a ^ c ≤ s j :=
  ((Nat.pow_le_pow_left ha c).trans (Nat.pow_le_pow_right (by omega) hc)).trans (q i j h)
theorem subalgebraInProof_3.submatrixIdentity (q : subalgebraInProof_3 C s) (i j : ℕ) (h : i < j := by omega) : 6 * s i + 2 ≤ s j := (pow_one _).symm.trans_le (q.p i j le_rfl)
theorem subalgebraInProof_3.m (q : subalgebraInProof_3 C s) (i j : ℕ) {b : ℕ} (ha : a ≤ 6 * s i + 2) (hb : b ≤ 6 * s i + 2) (h : i < j := by omega) : a * b ≤ s j :=
  ((Nat.mul_le_mul ha hb).trans_eq (sq _).symm).trans (q.p i j le_rfl)
theorem subalgebraInProof_3.totalDegreeIffEval (q : subalgebraInProof_3 C s) (h : C' ≤ C := by omega) : subalgebraInProof_3 C' s := fun i j _ => q.p i j le_rfl
theorem subalgebraInProof_3.mvPolynomialPolynomial_2 (q : subalgebraInProof_3 C s) (a : ℕ) : subalgebraInProof_3 C fun k => s (a + k) := fun _ _ h => q _ _ (by omega)
theorem subalgebraInProof_3.normLeBoundedContinuousFunction (q : subalgebraInProof_3 C s) (q' : subalgebraInProof_3 C s') (l : ∀ k, s k ≤ s' k) (a b : ℕ) (h : a ≤ b := by omega) :
    subalgebraInProof_3 C fun k => if k < 6 then s (a + k) else s' (b + k) := fun i j m => by
  beta_reduce
  split_ifs
  exacts [q _ _ (by omega), (q _ _ (by omega)).trans (l _), by omega, q' _ _ (by omega)]
theorem subalgebraInProof_64 : subalgebraInProof_3 C (cardEqA C Y) := fun _ _ h => monotone_nat_of_le_succ (f := cardEqA C Y) (fun k =>
  le_trans (by omega) (Nat.le_self_pow (n := C + 6) (by omega) (6 * cardEqA C Y k + 2))) (Nat.succ_le_of_lt h)
theorem subalgebraInProof_3.oneLeFinrank (q : subalgebraInProof_3 C s) (h : Y ≤ s 0) : ∀ k, cardEqA C Y k ≤ s k
  | 0 => h
  | k + 1 => q.p k (k + 1) (by have := q.oneLeFinrank h k; omega) le_rfl
theorem gMembership_9 (C a k : ℕ) : ∃ c : ℕ, ∀ (X : ℕ) (L : ℝ), 0 ≤ L → (cardEqA C (X + a + ⌈L⌉₊) k : ℝ) ≤ (X + L + 2) ^ c := by
  induction k with
  | zero => exact ⟨0 + (a + 1) * 1, fun X L l => le_trans (by
      rw [cardEqA]; push_cast; linarith [Nat.ceil_lt_add_one l]) (powBoundInProof_29 (t := X + L + 2) (le_add_of_nonneg_left (by positivity)) a 0 1)⟩
  | succ k ih =>
    obtain ⟨c, h⟩ := ih
    refine ⟨(7 + c) * (C + 6), fun X L l => ?_⟩
    have t : (2 : ℝ) ≤ X + L + 2 := le_add_of_nonneg_left (by positivity)
    have u := one_le_pow₀ (n := c) (one_le_two.trans t)
    have v := mul_le_mul_of_nonneg_right (uniformPoints_5 t 7) (zero_le_one.trans u)
    rw [cardEqA, pow_mul, pow_add _ 7]
    push_cast at v ⊢
    exact pow_le_pow_left₀ (by positivity) (by linarith [h X L l]) _
end

section
variable {A κ κ' realInProof_77 : Type} [Fintype κ] [Fintype κ'] [Fintype realInProof_77] {X : Set A} {B B' : ℝ} {d d' : ℂ} {w w' v v' : ℕ}
  {a : A → κ → ℂ} {b : A → κ' → ℂ} {c : A → realInProof_77 → ℂ}
theorem coeffMulHouseSumLeSumHouse {f : A → ℂ} (h : SubmoduleMvPolynomialCondition X B w f b) (z : PowLePowRightOneLeTwoCondition B' d) : SubmoduleMvPolynomialCondition X (B + B') w (fun x => d * f x) b :=
  (mvPolynomialLin _ _ κ' _ _ B' _ 1 _ _ 0 one_pos h).2.2.2.1 d z
theorem bInProof_2 (h : KeepKeepData X B d w w' a b) (z : PowLePowRightOneLeTwoCondition B' d') {B'' : ℝ} (l : B + B' ≤ B'') : KeepKeepData X B'' (d' * d) w w' a b :=
  ⟨fun i => generalPositionDominates (coeffMulHouseSumLeSumHouse (h.1 i) z) l fun _ _ => mul_assoc _ _ _, fun i => generalPositionDominates (coeffMulHouseSumLeSumHouse (h.2 i) z) l fun _ _ => mul_assoc _ _ _⟩
theorem leRflMulPow (h : KeepKeepData X B d w w' a b) (l : B ≤ B') : KeepKeepData X B' d w w' a b :=
  ⟨fun i => generalPositionDominates (h.1 i) l fun _ _ => rfl, fun i => generalPositionDominates (h.2 i) l fun _ _ => rfl⟩
theorem powLeExp_3 (h : KeepKeepData X B d w w' a b) (v0 : 0 < v) : KeepKeepData X (v * B) (d ^ v) (w * v) (w' * v) a b :=
  ⟨fun i => generalPositionDominates (mvPolynomialLin _ _ κ _ _ 0 _ _ _ _ 0 v0 (h.1 i)).2.2.1 le_rfl fun _ _ => by rw [mul_pow, pow_mul],
    fun i => generalPositionDominates (mvPolynomialLin _ _ κ _ _ 0 _ _ _ _ 0 v0 (h.2 i)).2.2.1 le_rfl fun _ _ => by rw [mul_pow, pow_mul]⟩
theorem onePosLeRflGt (h : KeepKeepData X B d w w' a b) {σ τ : A → ℂ} (e : ∀ x, σ x ^ w = τ x ^ w') :
    KeepKeepData X B d w w' (fun x => σ x • a x) fun x => τ x • b x :=
  ⟨fun i => generalPositionDominates ((mvPolynomialLin _ _ κ _ _ 0 _ _ _ _ 0 one_pos (h.1 i)).2.2.2.2 τ) le_rfl fun x _ => by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, e, mul_left_comm], fun i => generalPositionDominates
    ((mvPolynomialLin _ _ κ _ _ 0 _ _ _ _ 0 one_pos (h.2 i)).2.2.2.2 σ) le_rfl fun x _ => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, e, mul_left_comm]⟩
theorem mulMemOfReal {f : A → ℂ} (h : SubmoduleMvPolynomialCondition X B w' (fun x => d * f x ^ w) b) (h' : ∀ i, SubmoduleMvPolynomialCondition X B v' (fun x => d' * b x i ^ v) c) (z : PowLePowRightOneLeTwoCondition B d)
    (z' : PowLePowRightOneLeTwoCondition B d') (v0 : 0 < v) (v1 : 0 < v') : SubmoduleMvPolynomialCondition X ((v + v' : ℕ) * B + (w + w' : ℕ) * B) (w' * v')
      (fun x => d ^ (v + v') * d' ^ (w + w') * f x ^ (w * v)) c :=
  generalPositionDominates (coeffMulHouseSumLeSumHouse (addGtPow (ρ := 1) (d := d') h (fun i => generalPositionDominates (h' i) le_rfl fun _ _ => by simp only [one_smul]) v0 v1)
    (W.ConsInjectiveIffLinearIndependentTheory.mul (W.ConsInjectiveIffLinearIndependentTheory.pow z v') (W.ConsInjectiveIffLinearIndependentTheory.pow z' w))) (le_of_eq (by push_cast; ring)) fun _ _ => by ring
theorem mulCommLeOfEq (h : KeepKeepData X B d w w' a b) (h' : KeepKeepData X B d' v v' b c) (z : PowLePowRightOneLeTwoCondition B d) (z' : PowLePowRightOneLeTwoCondition B d') (finsuppStrictBound : 0 < w) (w1Impl : 0 < w')
    (v0 : 0 < v) (v1 : 0 < v') :
    KeepKeepData X ((v + v' : ℕ) * B + (w + w' : ℕ) * B) (d ^ (v + v') * d' ^ (w + w')) (w * v) (w' * v') a c :=
  ⟨fun i => mulMemOfReal (h.1 i) h'.1 z z' v0 v1, fun i => mul_comm v w ▸ generalPositionDominates (mulMemOfReal (h'.2 i) h.2 z' z w1Impl finsuppStrictBound)
    (le_of_eq (by push_cast; ring)) fun _ _ => by ring⟩
theorem cardCondition_20 (h : KeepKeepData X B d w w' a b) (d0 : d ≠ 0) (finsuppStrictBound : 0 < w) (constantZeroImpl : 0 ≤ B + w' * B') {x : A} (m : x ∈ X) (p : CardCondition B' (b x)) :
    CardCondition (B + w' * B') (a x) := by
  obtain ⟨n, s, s0, p⟩ := p
  obtain ⟨t, e⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ w' * d) finsuppStrictBound
  refine ⟨fun o => ?_, t, ne_zero_pow finsuppStrictBound.ne' (e.trans_ne (mul_ne_zero (pow_ne_zero _ s0) d0)), fun i => natAbsInProof_3 finsuppStrictBound constantZeroImpl (by
    rw [mul_pow, e, mul_assoc]; exact actSmulExpAdd (valueNonposIsIntegral (h.1 i) m) p)⟩
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  have := (valueNonposIsIntegral (h.2 i) m).2 (.refl ℂ)
  rw [o, show (RingEquiv.refl ℂ) ∘ (0 : κ → ℂ) = 0 from rfl, norm_zero, zero_pow finsuppStrictBound.ne', mul_zero] at this
  exact mul_ne_zero d0 (pow_ne_zero _ n) (norm_le_zero_iff.1 this)
omit [Fintype κ]
theorem cardCondition_29 {z : κ → ℂ} (h : CardCondition B (d • z)) : CardCondition B z := let ⟨n, s, s0, p⟩ := h
  ⟨right_ne_zero_of_smul n, s * d, mul_ne_zero s0 (left_ne_zero_of_smul n), fun i => by rw [mul_assoc]; exact p i⟩
theorem cardCondition_22 {z : κ → ℂ} (h : CardCondition B z) (d0 : d ≠ 0) : CardCondition B (d • z) := cardCondition_29 (d := d⁻¹) (by rwa [inv_smul_smul₀ d0])
end

variable {D₀ D E : Dt} {t : Fin 2 → FlipCondition D.n ℚ} {M M' B B' K K' N N' X X' w r : ℕ} {P P' : MatrixMvPolynomialCondition D.n ℝ → Prop} {z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ}
theorem denIdentityRankMulLeRight {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {p : Matrix (Fin E.n) (Fin D.n) ℚ} (s : IsStarProjectionCondition D) (a : PrimeMatrixCondition D₀ D ι N X)
    (b : PrimeMatrixCondition D E p N' X') : PrimeMatrixCondition D₀ E (p * ι) (N' * N) X' := by
  refine ⟨denIdentity b.1 a.1, ((rank_mul_le_right _ _).trans_eq a.2.1).antisymm ?_, fun x => by
    rw [Matrix.mul_assoc, a.2.2.1, ← Matrix.mul_assoc, b.2.2.1, mulVec_mulVec, Matrix.mul_assoc],
    fun y m => aevalIffIdentity p ι y ▸ b.2.2.2.1 _ (a.2.2.2.1 y m), b.2.2.2.2.1, fun v _ => FixedLocusForms.Bc.gen b (fun ω o x =>
      (Submodule.mem_comap (f := ω.mulVecLin ∘ₗ p.mulVecLin)).1 (FixedLocusForms.Bc.gen a (fun ω' o' x => Submodule.mem_comap.2 ?_) x)) v⟩
  · have := p.mulVecLin.finrank_range_add_finrank_ker
    rw [show Module.finrank ℚ (LinearMap.range p.mulVecLin) = D.n from b.2.1, Module.finrank_fin_fun, add_eq_left,
      Submodule.finrank_eq_zero, LinearMap.ker_eq_bot] at this
    refine a.2.1.symm.trans_le ?_
    rw [rank, rank, mulVecLin_mul, LinearMap.range_comp]
    exact (Submodule.equivMapOfInjective _ this _).finrank_eq.le
  · obtain ⟨ω₁, o₁, e⟩ := FixedLocusForms.Bc.mulIdentity_102 s b o'
    refine Submodule.subset_span ⟨ω * ω₁, x, fun u => by rw [mul_assoc, o₁ u, ← mul_assoc, o u, mul_assoc], ?_⟩
    show ω *ᵥ p *ᵥ ω' *ᵥ ι *ᵥ x = _
    rw [mulVec_mulVec _ p, e]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
theorem sumProdMatrix {α : FlipCondition D.n ℚ} (h : D.subsemiringDep D α) (d : DenMatrixCondition N α) (k : |(isKillingDistinct D.L ℤ).det| ≤ X) : PrimeMatrixCondition D D α N X :=
  let ⟨_, p, _, e⟩ := d; ⟨d, h.1, h.2.2.1, h.2.2.2, k, (detNatAbs_2 h p e).2.2.2.2.2⟩
theorem sumProd {a b c : ℕ} {α : Matrix (Fin a) (Fin b) ℚ} {β : Matrix (Fin b) (Fin c) ℚ} (p : 0 < N) (p' : 0 < N')
    (h : ∀ i j, (α i j).den ∣ N) (h' : ∀ i j, (β i j).den ∣ N') (i j) : ((α * β) i j).den ∣ N * N' := (denIffCastRingHom (mul_pos p p')).2 (by
  rw [mul_apply, Finset.mul_sum, Nat.cast_mul]
  exact sum_mem fun l _ => mul_mul_mul_comm (N : ℚ) _ _ _ ▸ mul_mem ((denIffCastRingHom p).1 (h i l)) ((denIffCastRingHom p').1 (h' l j)))
theorem padicAlgClEquiv {η : Matrix (Fin D.n) (Fin E.n) ℚ} {a : FlipCondition E.n ℚ} (h : E.subsemiringDep D η) (i : E.subsemiringDep E a) : E.subsemiringDep D (η * a) :=
  ⟨(rank_mul_eq_left_of_isUnit_det a η (Z.subringInProof.isUnitDet_4 i)).trans h.1, h.2.1, fun x => by
    rw [Matrix.mul_assoc, i.2.2.1, ← Matrix.mul_assoc, h.2.2.1, mulVec_mulVec, Matrix.mul_assoc],
    fun y m => (congrArg (· ∈ D.X) (aevalIffIdentity η a y)).mpr (h.2.2.2 _ (i.2.2.2 y m))⟩

def subringInProof_3 (D : Dt) (t : Fin 2 → FlipCondition D.n ℚ) (B : ℕ) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop := ∃ l, KInProof D B (t 0) l ∧ aevalIff_2 l y = y ∧ submoduleAddSubmonoid D B y
theorem subringInProof_3.mono {y} (h : subringInProof_3 D t B y) (l : B ≤ B') : subringInProof_3 D t B' y :=
  h.imp fun _ a => ⟨a.1.imp fun _ b => ⟨⟨b.1.1, b.1.2.1, impDenIdentity b.1.2.2 l⟩, b.2⟩, a.2.1, impGcongrSubset a.2.2 l⟩
theorem subringInProof_3.valuationStrictBound {y a} (h : subringInProof_3 D t B y) (i : submonoidInProof_4 D N a) (k : |(isKillingDistinct D.L ℤ).det| ≤ X) (l : N * B ≤ B') (l' : B * (X * N) ^ 2 * N ≤ B') :
    subringInProof_3 D t B' (aevalIff_2 a y) := by
  obtain ⟨f, ⟨α, b, e⟩, e', s⟩ := h
  have u := Z.subringInProof.isUnitDet_4 i.1
  exact ⟨a * f * a⁻¹, ⟨a * α, ⟨FixedLocusForms.Bc.subsemiringDep_2 i.1 b.1, (congrArg (· ∈ W.subgroupInProof_4 D) (show matrixInProof_6 (a * α) = matrixInProof_6 a * matrixInProof_6 α from
    Matrix.map_mul (f := Rat.castHom ℝ))).mpr (((InvariantKernel.A.mvPolynomialIdentity_8 D).2.2.1 _ i.2.1).2.2 _ b.2.1), impDenIdentity (denIdentity i.2.2 b.2.2) l⟩, by
      rw [mul_assoc, nonsing_inv_mul_cancel_left _ _ u, mul_assoc, e, mul_assoc]⟩, by
    rw [← aevalIffIdentity, nonsing_inv_mul_cancel_right _ _ u, aevalIffIdentity, e'],
    impGcongrSubset (FixedLocusForms.Bc.aevalIff_21 i.1 i.2.2 (FixedLocusForms.Bc.memDet i.1 k i.2.2) s) l'⟩
def TotalDegreeCondition (D : Dt) (t : Fin 2 → FlipCondition D.n ℚ) (M B K : ℕ) (P : MatrixMvPolynomialCondition D.n ℝ → Prop) : Prop :=
  ∃ k ≤ K, ∃ v, D.subringInProof_4 M k v ∧ (∃ y ∈ D.X, v y ≠ 0) ∧ ∀ y, subringInProof_3 D t B y → v y ≠ 0 → P y
theorem TotalDegreeCondition.instMaxInProof (h : TotalDegreeCondition D t M B K P) (d : M ∣ M') (l : B' ≤ B) (l' : K ≤ K') (i : ∀ y ∈ D.X, P y → P' y) : TotalDegreeCondition D t M' B' K' P' :=
  let ⟨k, a, v, b⟩ := h
  ⟨k, a.trans l', v, subringInProof_38 b.1 d, b.2.1, fun y o n => i y o.choose_spec.2.2.1.1 (b.2.2 y (o.mono l) n)⟩
theorem vanishingIdealEqIdeal_2 (colIdentity : ElimMvPolynomialCondition) {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (h : D.OpensDifferentiableAtToMulData f) (h' : D.OpensDifferentiableAtToMulData g) (n : ∃ y ∈ D.X, g y ≠ 0) (e : ∀ y ∈ D.X, f y * g y = 0) :
    ∀ y ∈ D.X, f y = 0 := let ⟨_, b⟩ := (colIdentity D).1; let ⟨_, c⟩ := ex colIdentity b; let ⟨y, m, n⟩ := n
  (c.vanishingIdealEqIdeal_2 h h' e).resolve_right fun o => n (o y m)
theorem TotalDegreeCondition.depGt (colIdentity : ElimMvPolynomialCondition) (h : TotalDegreeCondition D t M B K P) (h' : TotalDegreeCondition D t M B K' P') : TotalDegreeCondition D t M B (K + K') fun y => P y ∧ P' y := by
  obtain ⟨k, l, v, f, ⟨y, m, n⟩, p⟩ := h
  obtain ⟨k', l', v', f', n', p'⟩ := h'
  refine ⟨_, add_le_add l l', _, subringGtMul f f', ?_, fun y o n => ⟨p y o (left_ne_zero_of_mul n), p' y o (right_ne_zero_of_mul n)⟩⟩
  by_contra! o
  exact n (vanishingIdealEqIdeal_2 colIdentity f.1.1 f'.1.1 n' o y m)
def MvPolynomialMemEvalIsPrimeData (D : Dt) (M w : ℕ) {r : ℕ} (z : MatrixMvPolynomialCondition D.n ℝ → Fin r → ℂ) : Prop :=
  LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ Span D D.X (D.subringInProof_4 M w) z
theorem MvPolynomialMemEvalIsPrimeData.iff (h : MvPolynomialMemEvalIsPrimeData D M w z) (f) : D.subringInProof_4 M w f ↔ ∃ a, ∀ y ∈ D.X, f y = a ⬝ᵥ z y :=
  ⟨h.2.2 f, fun ⟨a, e⟩ => subringInProof_61 (sumIdentity_26 Finset.univ fun i _ => subringGtMul_2 (a i) (h.2.1 i)) e⟩
theorem lamImp {S} (h : SubringLamCondition_2 D M K S) (l : K' ≤ K) : SubringLamCondition_2 D M K' S := ⟨h.1, fun k q => h.2 k (q.trans l)⟩
theorem lamInProof_32 {β lam} {H H' : ℝ} (h : submoduleRatFunc D M w z β lam K H) (l : K' ≤ K) (l' : H ≤ H') : submoduleRatFunc D M w z β lam K' H' :=
  ⟨h.1, h.2.1, h.2.2.imp fun _ a => ⟨lamImp a.1 l, fun y m => (a.2 y m).imp fun _ b =>
    ⟨b.1, fun i => W.ConsInjectiveIffLinearIndependentTheory.mono (b.2.1 i) l', fun J => W.ConsInjectiveIffLinearIndependentTheory.mono (b.2.2 J) l'⟩⟩⟩
open MvPolynomial W in
theorem pderivDivisibility_6 {β cd} (c : subalgebraInProof_5 D β cd) {s : MatrixMvPolynomialCondition D.n ℝ → Fin (existsFderivContDiff D + 1) → ℂ} (h : ∀ j, D.OpensDifferentiableAtToMulData (s · j)) : D.OpensDifferentiableAtToMulData (pderivDivisibility D β s) := by
  have : pderivDivisibility D β s = ∑ τ : Equiv.Perm (Fin (existsFderivContDiff D + 1)), ((Equiv.Perm.sign τ : ℤ) : _ → ℂ) *
      ∏ i, (Fin.cons (s · (τ i)) fun a => pderivEqTotalDegree D (β a) (s · (τ i)) : Fin (existsFderivContDiff D + 1) → _ → ℂ) i := funext fun y => by
    rw [pderivDivisibility, det_apply', Finset.sum_apply]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Pi.mul_apply, Finset.prod_apply]
    refine congrArg₂ _ rfl (Finset.prod_congr rfl fun i _ => ?_)
    cases i using Fin.cases <;> rfl
  rw [this]
  refine (submoduleInProof_44 D).sum_mem fun τ _ => (submoduleInProof_44 D).mul_mem (intCast_mem _ _) ((submoduleInProof_44 D).prod_mem fun i _ => ?_)
  cases i using Fin.cases
  exacts [h _, c.fderivDifferentiableOn (h _) _]
open MvPolynomial W in
theorem totalDegreeEqZeroIffEqCLeZero {β cd y} (c : subalgebraInProof_5 D β cd) {s : MatrixMvPolynomialCondition D.n ℝ → Fin (existsFderivContDiff D + 1) → ℂ} (h : ∀ j, D.OpensDifferentiableAtToMulData (s · j)) (hy : y ∈ D.X) (h0 : pderivDivisibility D β s y ≠ 0) : AlgebraicIndependentIntermediate D.X s := by
  intro n
  induction n with
  | zero =>
    intro P hP e
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hP.totalDegree_le)] at e ⊢
    rw [← eval_C (f := s y) (P.coeff 0), e y hy, map_zero]
  | succ n ih =>
    intro P hP e
    have h1 : ∀ j, pderiv j P = 0 := fun j => ih _ hP.pderiv ((c.vanishingIdealEqIdeal_2 (pderivDivisibility_6 c h) (analyticOnNhdGtEval (RingHom.id ℂ) h _) fun x hx => by
      refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun hw => congrFun (Matrix.eq_zero_of_vecMul_eq_zero hw
        (v := fun j => eval (s x) (pderiv j P)) (funext fun a => ?_)) j)
      cases a using Fin.cases with
      | zero => simpa [vecMul, dotProduct, e x hx, mul_comm] using congrArg (eval (s x)) hP.sum_X_mul_pderiv
      | succ a => exact (c.evalIdentity_75 h P hx a).symm.trans ((c.derivIdentityEventuallyEqEq e hx a).trans (deriv_const _ _))).resolve_left
        fun e => h0 (e y hy))
    have h2 := hP.sum_X_mul_pderiv
    simp only [h1, mul_zero, Finset.sum_const_zero] at h2
    exact (smul_eq_zero.1 h2.symm).resolve_left n.succ_ne_zero
theorem existsColIdentityImm (colIdentity : ElimMvPolynomialCondition) {Δ} (h : RankMatrixCondition D M w z Δ) : ∃ I : Fin (W.existsFderivContDiff D + 1) → _, W.AlgebraicIndependentIntermediate D.X fun y => z y ∘ I :=
  let ⟨β, b⟩ := (colIdentity D).1; let ⟨_, c⟩ := ex colIdentity b
  (h.imm β b _ AutomorphicForms.P.mvPolynomialEqSum).imp fun I n => totalDegreeEqZeroIffEqCLeZero c (fun j => (h.isHomogeneousIdentity (I j)).1.1) AutomorphicForms.P.mvPolynomialEqSum n

end PureShimura.AlgebraicCoordinates.T
