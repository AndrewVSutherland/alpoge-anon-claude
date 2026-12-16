import Mathlib
import P.SpecialClosureComplexity.AuxiliaryModularForms.SubgroupEvalAlgHom
import P.SpecialClosureComplexity.AuxiliaryModularForms.ZeroMemClassCondition
import P.SpecialClosureComplexity.AuxiliaryModularForms.AddIdentityLie

set_option autoImplicit false
noncomputable section
namespace PureShimura.AuxiliaryModularForms
open MvPolynomial Classical
open SpecialClosureComplexity (ArithmeticActionCastGtCondition MatrixZModCondition)
open W (EtaleCoordinates BsImpl pderivDivisibility pderivEqTotalDegree existsFderivContDiff SubmoduleMvPolynomialCondition RankMatrixCondition PowLePowRightOneLeTwoCondition ZsImpl CardCondition)

section detUpdateRowSmul_2
variable {D : Dt}

theorem sumGt_66 {ι : Type} (Γ : Subgroup (memPts D.n)) {k : ℕ} (s : Finset ι) (c : ι → ℂ)
    (g : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ) (hg : ∀ i, ArithmeticActionCastGtCondition D Γ k (g i)) : ArithmeticActionCastGtCondition D Γ k (fun y => ∑ i ∈ s, c i * g i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zeroMemClass_3 Γ k
  | @insert a s ha ih =>
    have e : (fun y => ∑ i ∈ insert a s, c i * g i y) = c a • g a + fun y => ∑ i ∈ s, c i * g i y := by
      funext y; simp [Finset.sum_insert ha]
    rw [e]; exact addMembershipMulAdd Γ (smulApplySmulEqMul_9 Γ _ (hg a)) ih

theorem evalIdentity_418 {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {n : ℕ} (hP : P.IsHomogeneous n) (t : ℂ)
    (v : ι → ℂ) : eval (fun i => t * v i) P = t ^ n * eval v P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hdegImpl : ∑ i, e i = n := by
    have := hP (mem_support_iff.1 he)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

def matrixInProof_891 (s : MatrixMvPolynomialCondition D.n ℝ → mvPolynomialSubring_2 D → ℂ) (β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) : Matrix (mvPolynomialSubring_2 D) (mvPolynomialSubring_2 D) ℂ :=
  Matrix.of fun j => (Fin.cons (s y j) fun a => pderivEqTotalDegree D (β a) (s · j) y : mvPolynomialSubring_2 D → ℂ)

theorem colIdentityEqMatrix_2 (s : MatrixMvPolynomialCondition D.n ℝ → mvPolynomialSubring_2 D → ℂ) (β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ) (i : mvPolynomialSubring_2 D) (k : ℕ) (f : MatrixMvPolynomialCondition D.n ℝ → ℂ)
    (y : MatrixMvPolynomialCondition D.n ℝ) : colIdentity β s i k f y = ((matrixInProof_891 s β y).updateRow i (Fin.cons (k * f y) fun a => pderivEqTotalDegree D (β a) f y)).det :=
  rfl

theorem colIdentityEqPderivDivisibility (s : MatrixMvPolynomialCondition D.n ℝ → mvPolynomialSubring_2 D → ℂ) (β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ) (i : mvPolynomialSubring_2 D) (y : MatrixMvPolynomialCondition D.n ℝ) :
    colIdentity β s i 1 (s · i) y = pderivDivisibility D β s y := by
  rw [colIdentityEqMatrix_2]
  have : (Fin.cons (((1 : ℕ) : ℂ) * s y i) fun a => pderivEqTotalDegree D (β a) (s · i) y : mvPolynomialSubring_2 D → ℂ) = matrixInProof_891 s β y i := by
    simp only [Nat.cast_one, one_mul]; rfl
  rw [this, Matrix.updateRow_eq_self]; rfl

theorem colIdentityEqZero_9 (s : MatrixMvPolynomialCondition D.n ℝ → mvPolynomialSubring_2 D → ℂ) (β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ) {i l : mvPolynomialSubring_2 D} (hl : l ≠ i)
    (y : MatrixMvPolynomialCondition D.n ℝ) : colIdentity β s i 1 (s · l) y = 0 := by
  rw [colIdentityEqMatrix_2]
  have : (Fin.cons (((1 : ℕ) : ℂ) * s y l) fun a => pderivEqTotalDegree D (β a) (s · l) y : mvPolynomialSubring_2 D → ℂ) = matrixInProof_891 s β y l := by
    simp only [Nat.cast_one, one_mul]; rfl
  rw [this]; exact Matrix.det_updateRow_eq_zero hl

def consDeriv (β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ) (F : D.X × ℂ → ℂ) (p : D.X × ℂ) : mvPolynomialSubring_2 D → ℂ :=
  Fin.cons (p.2 * deriv (fun u => F (p.1, u)) p.2) fun a => pderivEqTotalDegree D (β a) (zeroMemClass_2 F p.2) p.1

def matrixUpdateRow_4 (s : MatrixMvPolynomialCondition D.n ℝ → mvPolynomialSubring_2 D → ℂ) (β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ) (h : MatrixMvPolynomialCondition D.n ℝ → ℂ) (d : ℕ) (i : mvPolynomialSubring_2 D)
    (F : D.X × ℂ → ℂ) : D.X × ℂ → ℂ :=
  fun p => p.2 ^ d * h p.1 * ((matrixInProof_891 s β p.1).updateRow i (consDeriv β F p)).det

def EqOnCondition (D : Dt) (β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ) : Prop := ∀ a f g (c : ℂ), D.OpensDifferentiableAtToMulData f → D.OpensDifferentiableAtToMulData g → ∀ y ∈ D.X,
  pderivEqTotalDegree D (β a) (f * g) y = f y * pderivEqTotalDegree D (β a) g y + g y * pderivEqTotalDegree D (β a) f y ∧
    ∀ u, Set.EqOn u (c • f + g) D.X → pderivEqTotalDegree D (β a) u y = c * pderivEqTotalDegree D (β a) f y + pderivEqTotalDegree D (β a) g y

theorem addIdentity_1209 {β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ} (hc : EqOnCondition D β) {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hf : D.OpensDifferentiableAtToMulData f)
    (hg : D.OpensDifferentiableAtToMulData g) {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) (a : Fin (existsFderivContDiff D)) (c : ℂ) (u : MatrixMvPolynomialCondition D.n ℝ → ℂ)
    (hu : Set.EqOn u (c • f + g) D.X) : pderivEqTotalDegree D (β a) u y = c * pderivEqTotalDegree D (β a) f y + pderivEqTotalDegree D (β a) g y :=
  (hc a f g c hf hg y hy).2 u hu

theorem valueEqZero_1454 (v : MatrixMvPolynomialCondition D.n ℂ) (c : ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) : pderivEqTotalDegree D v (fun _ => c) y = 0 := by simp [pderivEqTotalDegree]

theorem addIdentity_918 (F G : D.X × ℂ → ℂ) (t : ℂ) : zeroMemClass_2 (F + G) t = zeroMemClass_2 F t + zeroMemClass_2 G t := by
  funext y; by_cases hy : y ∈ D.X <;> simp [zeroMemClass_2, hy]

theorem mulIdentity_1538 (F G : D.X × ℂ → ℂ) (t : ℂ) : zeroMemClass_2 (F * G) t = zeroMemClass_2 F t * zeroMemClass_2 G t := by
  funext y; by_cases hy : y ∈ D.X <;> simp [zeroMemClass_2, hy]

theorem detUpdateRowSmulEq (c : ℂ) (F : D.X × ℂ → ℂ) (t : ℂ) : zeroMemClass_2 (c • F) t = c • zeroMemClass_2 F t := by
  funext y; by_cases hy : y ∈ D.X <;> simp [zeroMemClass_2, hy]

theorem detUpdateRowSmulEq_2 (F : D.X × ℂ → ℂ) (y : D.X) (t : ℂ) : zeroMemClass_2 F t y = F (y, t) := by
  simp [zeroMemClass_2, y.2]

theorem differentiableGt_10 {F : D.X × ℂ → ℂ} (hF : ZeroMemClassCondition D F) (y : D.X) : Differentiable ℂ (fun u => F (y, u)) := by
  obtain ⟨ι, _, e, g, -, hF⟩ := hF
  have : (fun u => F (y, u)) = fun u => ∑ i, u ^ e i * g i y := funext fun u => hF (y, u)
  rw [this]
  have h' := Differentiable.sum (u := Finset.univ) (A := fun i (u : ℂ) => u ^ e i * g i y)
    fun i _ => ((differentiable_pow (e i) : Differentiable ℂ fun u : ℂ => u ^ e i)).mul_const (g i y)
  convert h' using 1
  funext u; simp [Finset.sum_apply]

theorem detUpdateRowSmul {F : D.X × ℂ → ℂ} (hF : ZeroMemClassCondition D F) (t : ℂ) : D.OpensDifferentiableAtToMulData (zeroMemClass_2 F t) := (univSumMembershipMem hF t).1

variable (s : MatrixMvPolynomialCondition D.n ℝ → mvPolynomialSubring_2 D → ℂ) {β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ} (h : MatrixMvPolynomialCondition D.n ℝ → ℂ) (d : ℕ)

theorem addIdentity_946 (hc : EqOnCondition D β) {F G : D.X × ℂ → ℂ} (hF : ZeroMemClassCondition D F) (hG : ZeroMemClassCondition D G) (i : mvPolynomialSubring_2 D) :
    matrixUpdateRow_4 s β h d i (F + G) = matrixUpdateRow_4 s β h d i F + matrixUpdateRow_4 s β h d i G := by
  funext ⟨y, t⟩
  have hvImpl : consDeriv β (F + G) (y, t) = consDeriv β F (y, t) + consDeriv β G (y, t) := by
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp only [consDeriv, Fin.cons_zero, Pi.add_apply]
      first
        | rw [deriv_fun_add ((differentiableGt_10 hF y) _) ((differentiableGt_10 hG y) _)]
        | rw [show (fun u => (F + G) (y, u)) = fun u => F (y, u) + G (y, u) from rfl,
            deriv_fun_add ((differentiableGt_10 hF y) _) ((differentiableGt_10 hG y) _)]
      ring
    · simp only [consDeriv, Fin.cons_succ, Pi.add_apply]
      have := addIdentity_1209 hc (detUpdateRowSmul hF t) (detUpdateRowSmul hG t) y.2 a 1 (zeroMemClass_2 (F + G) t)
        (by intro z _; simp [addIdentity_918])
      rw [this, one_mul]
  simp only [matrixUpdateRow_4, Pi.add_apply, hvImpl, Matrix.det_updateRow_add]
  ring

end detUpdateRowSmul_2

section detUpdateRowSmul_3
variable {D : Dt} {M w : ℕ} (s : MatrixMvPolynomialCondition D.n ℝ → mvPolynomialSubring_2 D → ℂ) {β : Fin (existsFderivContDiff D) → MatrixMvPolynomialCondition D.n ℂ} (h : MatrixMvPolynomialCondition D.n ℝ → ℂ) (d : ℕ)

theorem consDerivConsZeroEq (hc : EqOnCondition D β) {F : D.X × ℂ → ℂ} (hF : ZeroMemClassCondition D F) (c : ℂ) (i : mvPolynomialSubring_2 D) :
    matrixUpdateRow_4 s β h d i (c • F) = c • matrixUpdateRow_4 s β h d i F := by
  funext ⟨y, t⟩
  have hvImpl : consDeriv β (c • F) (y, t) = c • consDeriv β F (y, t) := by
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp only [consDeriv, Fin.cons_zero, Pi.smul_apply, smul_eq_mul]
      first
        | rw [deriv_const_mul c ((differentiableGt_10 hF y) _)]
        | rw [show (fun u => (c • F) (y, u)) = fun u => c * F (y, u) from rfl,
            deriv_const_mul c ((differentiableGt_10 hF y) _)]
      ring
    · simp only [consDeriv, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
      have := addIdentity_1209 hc (detUpdateRowSmul hF t) (differentiableOnConstGt (D := D) 0) y.2 a c (zeroMemClass_2 (c • F) t)
        (by intro z _; simp [detUpdateRowSmulEq])
      rw [this]; simp [valueEqZero_1454]
  simp only [matrixUpdateRow_4, Pi.smul_apply, hvImpl, Matrix.det_updateRow_smul, smul_eq_mul]
  ring

theorem mulEqAdd_142 (hc : EqOnCondition D β) {F G : D.X × ℂ → ℂ} (hF : ZeroMemClassCondition D F) (hG : ZeroMemClassCondition D G) (i : mvPolynomialSubring_2 D) :
    matrixUpdateRow_4 s β h d i (F * G) = F * matrixUpdateRow_4 s β h d i G + G * matrixUpdateRow_4 s β h d i F := by
  funext ⟨y, t⟩
  have hvImpl : consDeriv β (F * G) (y, t) = F (y, t) • consDeriv β G (y, t) + G (y, t) • consDeriv β F (y, t) := by
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp only [consDeriv, Fin.cons_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      first
        | rw [deriv_fun_mul ((differentiableGt_10 hF y) _) ((differentiableGt_10 hG y) _)]
        | rw [show (fun u => (F * G) (y, u)) = fun u => F (y, u) * G (y, u) from rfl,
            deriv_fun_mul ((differentiableGt_10 hF y) _) ((differentiableGt_10 hG y) _)]
      ring
    · simp only [consDeriv, Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [mulIdentity_1538, (hc a _ _ 0 (detUpdateRowSmul hF t) (detUpdateRowSmul hG t) y y.2).1, detUpdateRowSmulEq_2, detUpdateRowSmulEq_2]
  simp only [matrixUpdateRow_4, Pi.add_apply, Pi.mul_apply, hvImpl, Matrix.det_updateRow_add, Matrix.det_updateRow_smul]
  ring

theorem valueEqZero_1190 (hc : EqOnCondition D β) (c : ℂ) (i : mvPolynomialSubring_2 D) : matrixUpdateRow_4 s β h d i (fun _ => c) = 0 := by
  funext ⟨y, t⟩
  have hvImpl : consDeriv β (fun _ => c) (y, t) = 0 := by
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp [consDeriv]
    · simp only [consDeriv, Fin.cons_succ, Pi.zero_apply]
      have := addIdentity_1209 hc (differentiableOnConstGt (D := D) 0) (differentiableOnConstGt (D := D) c) y.2 a 0
        (zeroMemClass_2 (fun _ => c) t) (by intro z hz; simp [zeroMemClass_2, hz])
      rw [this]; simp [valueEqZero_1454]
  simp only [matrixUpdateRow_4, hvImpl, Pi.zero_apply]
  rw [Matrix.det_eq_zero_of_row_eq_zero i (fun j => by simp), mul_zero]

theorem colIdentityIdentity_27 (hc : EqOnCondition D β) {k : ℕ} {g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (hg : D.OpensDifferentiableAtToMulData g) (i : mvPolynomialSubring_2 D) :
    matrixUpdateRow_4 s β h d i (hat D k g) = hat D (k + d) (fun y => h y * colIdentity β s i k g y) := by
  funext ⟨y, t⟩
  have hvImpl : consDeriv β (hat D k g) (y, t) = t ^ k • (Fin.cons (k * g y) fun a => pderivEqTotalDegree D (β a) g y : mvPolynomialSubring_2 D → ℂ) := by
    funext j
    refine Fin.cases ?_ (fun a => ?_) j
    · simp only [consDeriv, Fin.cons_zero, Pi.smul_apply, smul_eq_mul, hat]
      rw [deriv_mul_const ((differentiable_pow k : Differentiable ℂ fun u : ℂ => u ^ k) t), deriv_pow_field]
      rcases k with _ | k
      · simp
      · simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]; ring
    · simp only [consDeriv, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
      have := addIdentity_1209 hc hg (differentiableOnConstGt (D := D) 0) y.2 a (t ^ k) (zeroMemClass_2 (hat D k g) t)
        (by intro z hz; simp [zeroMemClass_2, hz, hat])
      rw [this]; simp [valueEqZero_1454]
  simp only [matrixUpdateRow_4, hvImpl, Matrix.det_updateRow_smul, hat, colIdentityEqMatrix_2]
  ring

theorem unfoldAdjoinInductionMem (hc : EqOnCondition D β) (i : mvPolynomialSubring_2 D)
    (hform : ∀ k f, D.subringInProof_4 M (w * k) f → D.subringInProof_4 M (w * (k + d)) (fun y => h y * colIdentity β s i k f y))
    {F : D.X × ℂ → ℂ} (hF : F ∈ subringPadicAlgCl D M w) : matrixUpdateRow_4 s β h d i F ∈ subringPadicAlgCl D M w := by
  unfold subringPadicAlgCl at hF
  induction hF using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨k, f, hf, rfl⟩ := hx
    rw [colIdentityIdentity_27 s h d hc hf.1.1]
    exact subsetAdjoinMem_3 (hform k f hf)
  | algebraMap c =>
    have e : algebraMap ℂ (D.X × ℂ → ℂ) c = fun _ => c := by funext _; simp
    rw [e, valueEqZero_1190 s h d hc]
    exact zero_mem _
  | add x y hx hy ihx ihy =>
    rw [addIdentity_946 s h d hc (unfoldAdjoinInduction hx) (unfoldAdjoinInduction hy)]; exact add_mem ihx ihy
  | mul x y hx hy ihx ihy =>
    rw [mulEqAdd_142 s h d hc (unfoldAdjoinInduction hx) (unfoldAdjoinInduction hy)]
    exact add_mem (mul_mem hx ihy) (mul_mem hy ihx)

def derivationInProof_77 (hc : EqOnCondition D β) (i : mvPolynomialSubring_2 D)
    (hform : ∀ k f, D.subringInProof_4 M (w * k) f → D.subringInProof_4 M (w * (k + d)) (fun y => h y * colIdentity β s i k f y)) :
    Derivation ℂ (subringPadicAlgCl D M w) (subringPadicAlgCl D M w) :=
  Derivation.mk'
    { toFun := fun r => ⟨matrixUpdateRow_4 s β h d i r.1, unfoldAdjoinInductionMem s h d hc i hform r.2⟩
      map_add' := fun a b => Subtype.ext (addIdentity_946 s h d hc (unfoldAdjoinInduction a.2) (unfoldAdjoinInduction b.2) i)
      map_smul' := fun c a => Subtype.ext (consDerivConsZeroEq s h d hc (unfoldAdjoinInduction a.2) c i) }
    fun a b => Subtype.ext (mulEqAdd_142 s h d hc (unfoldAdjoinInduction a.2) (unfoldAdjoinInduction b.2) i)

theorem derivationIdentity_116 (hc : EqOnCondition D β) (i : mvPolynomialSubring_2 D)
    (hform : ∀ k f, D.subringInProof_4 M (w * k) f → D.subringInProof_4 M (w * (k + d)) (fun y => h y * colIdentity β s i k f y)) (r : subringPadicAlgCl D M w) :
    (derivationInProof_77 s h d hc i hform r).1 = matrixUpdateRow_4 s β h d i r.1 := rfl

theorem aevalEqEval_71 {σ : Type} (x : σ → subringPadicAlgCl D M w) (P : MvPolynomial σ ℂ) (p : D.X × ℂ) :
    (aeval x P : subringPadicAlgCl D M w).1 p = eval (fun j => (x j).1 p) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.aeval_C]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P j hP => simp [hP]

end detUpdateRowSmul_3

variable (S : EvenAevalIdentityValuationData)

theorem hchHchart_2 (h5 : F.LieSubmoduleCondition) (hB : SubringCharZeroCondition_5)
    (hint : ∀ (D : Dt) Γ M w Ξ Y s 𝔇 β h, HasDerivAtCondition S D Γ M w Ξ Y s 𝔇 β h → ∀ x : mvPolynomialSubring_2 D → subringPadicAlgCl D M w,
      (∀ i, (x i).1 = hat D 1 (s · i)) → ∀ r, ValuationSubringValuationCondition x ⊤ r) : UniformBoundsSubringCondition S := by
  intro D Γ M w Ξ Y s 𝔇 β h hch
  have hch' := hch
  obtain ⟨⟨r, Δ, z, -, hembImpl, -, hchart⟩, ⟨hbs, ⟨m, houseInProof_8, hm⟩, hWr⟩, ⟨⟨-, -, hUpdate_6, hRealIdentity_2⟩, -, -, powerSeriesCoeff_13, b, hb, -⟩⟩ := hch
  obtain ⟨⟨A, -, hsA⟩, -, -, hhom, cardFinset, hNeInProof, -⟩ := hchart
  have hM3 : D.subMembership M ≤ D.subMembership 3 := hUpdate_6.trans hRealIdentity_2
  set T := 𝔇.totalDegree with hT
  set d := T - 1 with hd
  have T1 : T = d + 1 := by
    rcases Nat.eq_zero_or_pos T with h0 | h0
    · rw [h0, mul_zero] at hm; simp at hm
    · omega
  have hEquivIdentity : ∀ j, ArithmeticActionCastGtCondition D (D.subMembership 3) w (s · j) := by
    intro j
    have e : (s · j) = fun y => ∑ i, ((A j i : ℤ) : ℂ) * z y i := by
      funext y; rw [hsA y]; simp [Matrix.mulVec, dotProduct]
    rw [e]; exact sumGt_66 (D.subMembership 3) Finset.univ (fun i => ((A j i : ℤ) : ℂ)) (fun i y => z y i) hembImpl.isHomogeneousIdentity
  have hAevalNeRightNeZeroOfMul_2 : ArithmeticActionCastGtCondition D (D.subMembership 3) m h := houseInProof_8
  have hw : ∀ k, m + (w * (k + existsFderivContDiff D) + 1) = w * (k + d) := by
    intro k; rw [T1] at hm; simp only [mul_add, mul_one] at hm ⊢; first | omega | linarith
  have hform : ∀ (Γ' : Subgroup (memPts D.n)), Γ' ≤ D.subMembership 3 → ∀ i k f, ArithmeticActionCastGtCondition D Γ' (w * k) f →
      ArithmeticActionCastGtCondition D Γ' (w * (k + d)) (fun y => h y * colIdentity β s i k f y) := by
    intro Γ' hLe_67 i k f hf
    rw [← hw k]
    exact mulMembershipMulApply Γ' (zeroMemClass _ hLe_67 hAevalNeRightNeZeroOfMul_2)
      ((hB D β hbs).2 Γ' hLe_67 w k s f i (fun j => zeroMemClass _ hLe_67 (hEquivIdentity j)) hf)
  have hc : EqOnCondition D β := fun a f g c hf hg => ((hB D β hbs).1 a f g c hf hg).2
  let x : mvPolynomialSubring_2 D → subringPadicAlgCl D M w := fun i => ⟨hat D 1 (s · i), subsetAdjoinMem_3 (by rw [mul_one]; exact zeroMemClass _ hM3 (hEquivIdentity i))⟩
  let δ : mvPolynomialSubring_2 D → Derivation ℂ (subringPadicAlgCl D M w) (subringPadicAlgCl D M w) := fun i => derivationInProof_77 s h d hc i (hform _ hM3 i)
  have hx : ∀ j (p : D.X × ℂ), (x j).1 p = p.2 * s p.1 j := fun j p => by simp [x, hat]
  refine ⟨x, δ, fun i => ⟨rfl, fun k r hr y hy => ?_⟩, ⟨⟨isDomainInProof_6 (memConnectedComponentInMem_4 h5 D), hint D Γ M w Ξ Y s 𝔇 β h hch' x
      fun i => rfl⟩, ⟨submoduleMembership_76 Γ, fun i => submoduleIffMul_3.2 ⟨(s · i), by rw [mul_one]; exact zeroMemClass _ hRealIdentity_2 (hEquivIdentity i), rfl⟩,
      fun j k a ha b hb => mulMemSubmodule_20 ha hb⟩, fun s' v hvImpl h0 => valueEqZero_800 s' v hvImpl h0, fun i => ⟨?_, ?_, ?_⟩, ?_⟩⟩
  · obtain ⟨hfm, hrrImpl⟩ := (submoduleIffMul_5 hM3 k r).1 hr
    show zeroMemClass_2 (matrixUpdateRow_4 s β h d i r.1) 1 y = _
    rw [hrrImpl, colIdentityIdentity_27 s h d hc hfm.1.1]
    simp [zeroMemClass_2, hy, hat]
  · intro k r hr
    obtain ⟨f, hf, e⟩ := submoduleIffMul_3.1 hr
    refine submoduleIffMul_3.2 ⟨_, hform Γ hRealIdentity_2 i k f hf, ?_⟩
    show matrixUpdateRow_4 s β h d i r.1 = _
    rw [e, colIdentityIdentity_27 s h d hc hf.1.1]
  · apply Subtype.ext
    show matrixUpdateRow_4 s β h d i (hat D 1 (s · i)) = _
    rw [colIdentityIdentity_27 s h d hc (hEquivIdentity i).1.1]
    funext ⟨y, t⟩
    rw [aevalEqEval_71]
    have e1 : (fun j => (x j).1 (y, t)) = fun j => t * s y j := funext fun j => hx j (y, t)
    rw [e1, evalIdentity_418 hhom, hWr y y.2]
    simp only [hat, colIdentityEqPderivDivisibility]
    rw [T1]; ring
  · intro l hl
    apply Subtype.ext
    show matrixUpdateRow_4 s β h d i (hat D 1 (s · l)) = _
    rw [colIdentityIdentity_27 s h d hc (hEquivIdentity l).1.1]
    funext ⟨y, t⟩
    simp [hat, colIdentityEqZero_9 s β hl]
  · refine ⟨by rw [← T1]; exact hhom, fun h0 => ?_, fun μ => ?_⟩
    · have hb' : b ∈ D.X := powerSeriesCoeff_13 (Finset.mem_coe.2 hb)
      have := congrArg (fun q : subringPadicAlgCl D M w => q.1 (⟨b, hb'⟩, 1)) h0
      simp only [aevalEqEval_71, hx, one_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at this
      exact hNeInProof b hb this
    · exact Subalgebra.mem_toSubring.2 ((mem_integralClosure_iff ℤ ℂ).2 (cardFinset μ).1)

theorem evalEqZero_187 {D : Dt} {M w : ℕ} {κ : Type} [Fintype κ] {k : ℕ} (P : Polynomial (MvPolynomial κ ℂ))
    (hP : ∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k)) (a : MatrixMvPolynomialCondition D.n ℝ → ℂ) (bbImpl : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ)
    (hrel : ∀ y ∈ D.X, P.eval₂ (eval (bbImpl y)) (a y) = 0) (B : κ → subringPadicAlgCl D M w)
    (hB : ∀ j (p : D.X × ℂ), (B j).1 p = p.2 * bbImpl p.1 j) (a' : subringPadicAlgCl D M w) (ha : ∀ p, a'.1 p = p.2 ^ k * a p.1) :
    P.eval₂ (aeval B : MvPolynomial κ ℂ →ₐ[ℂ] subringPadicAlgCl D M w).toRingHom a' = 0 := by
  apply Subtype.ext
  funext ⟨y, t⟩
  let ψ : subringPadicAlgCl D M w →+* ℂ := (mvPolynomialGerm (M := M) (w := w) y t).toRingHom
  have logHeightLeFinrank : ∀ r : subringPadicAlgCl D M w, r.1 (y, t) = ψ r := fun r => rfl
  rw [logHeightLeFinrank, logHeightLeFinrank 0, map_zero, Polynomial.hom_eval₂]
  have hc : ψ.comp (aeval B : MvPolynomial κ ℂ →ₐ[ℂ] subringPadicAlgCl D M w).toRingHom =
      eval (fun j => t * bbImpl y j) := by
    refine RingHom.ext fun q => ?_
    show (aeval B q : subringPadicAlgCl D M w).1 (y, t) = _
    rw [aevalEqEval_71]
    have hBf : (fun j => (B j).1 (y, t)) = fun j => t * bbImpl y j := funext fun j => hB j (y, t)
    rw [hBf]
  rw [hc, ← logHeightLeFinrank a', ha, Polynomial.eval₂_eq_sum_range]
  have e := hrel y y.2
  rw [Polynomial.eval₂_eq_sum_range] at e
  calc ∑ m ∈ Finset.range (P.natDegree + 1), eval (fun j => t * bbImpl y j) (P.coeff m) * (t ^ k * a y) ^ m
      = t ^ (P.natDegree * k) * ∑ m ∈ Finset.range (P.natDegree + 1), eval (bbImpl y) (P.coeff m) * a y ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm' : m ≤ P.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
        rw [evalIdentity_418 (hP m), mul_pow, ← pow_mul]
        have : P.natDegree * k = (P.natDegree - m) * k + k * m := by
          rw [mul_comm k m, ← add_mul, Nat.sub_add_cancel hm']
        rw [this, pow_add]; ring
    _ = 0 := by rw [e, mul_zero]

theorem hchartSubMembershipEq : ∀ (D : Dt) Γ M w Ξ Y s 𝔇 β h, HasDerivAtCondition S D Γ M w Ξ Y s 𝔇 β h → ∀ x : mvPolynomialSubring_2 D → subringPadicAlgCl D M w,
    (∀ i, (x i).1 = hat D 1 (s · i)) → ∀ r, ValuationSubringValuationCondition x ⊤ r := by
  intro D Γ M w Ξ Y s 𝔇 β h hch x hx0
  obtain ⟨⟨tendstoGtAtTop, Δ, z, -, hembImpl, -, hchart⟩, -, ⟨⟨M0, -, hUpdate_6, hRealIdentity_2⟩, -⟩⟩ := hch
  obtain ⟨-, ⟨ddImpl, hHchart_2, -, hdom⟩, -⟩ := hchart
  have hM3 : D.subMembership M ≤ D.subMembership 3 := hUpdate_6.trans hRealIdentity_2
  have hx : ∀ j (p : D.X × ℂ), (x j).1 p = p.2 * s p.1 j := fun j p => by rw [hx0]; simp [hat]
  letI : Algebra (MvPolynomial (mvPolynomialSubring_2 D) (⊤ : Subring ℂ)) (subringPadicAlgCl D M w) := (padicAlgCl_2 x ⊤).toAlgebra
  have hC : ∀ c : ℂ, algebraMap ℂ (subringPadicAlgCl D M w) c =
      algebraMap (MvPolynomial (mvPolynomialSubring_2 D) (⊤ : Subring ℂ)) (subringPadicAlgCl D M w) (C ⟨c, Subring.mem_top c⟩) := by
    intro c; show _ = padicAlgCl_2 x ⊤ _; simp [padicAlgCl_2]
  have indepInProof_40 : ∀ c : ℂ, IsIntegral (MvPolynomial (mvPolynomialSubring_2 D) (⊤ : Subring ℂ)) (algebraMap ℂ (subringPadicAlgCl D M w) c) := fun c => by
    rw [hC]; exact isIntegral_algebraMap
  let e : ℂ →+* (⊤ : Subring ℂ) := (RingHom.id ℂ).codRestrict ⊤ fun c => Subring.mem_top c
  have he : ∀ c, ((e c : (⊤ : Subring ℂ)) : ℂ) = c := fun c => rfl
  have iooCarrier_5 : (padicAlgCl_2 x ⊤).comp (MvPolynomial.map e) =
      (aeval x : MvPolynomial (mvPolynomialSubring_2 D) ℂ →ₐ[ℂ] subringPadicAlgCl D M w).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [padicAlgCl_2, he]
    · intro i; simp [padicAlgCl_2]
  let Z : Fin tendstoGtAtTop → subringPadicAlgCl D M w := fun i =>
    ⟨hat D 1 (z · i), subsetAdjoinMem_3 (by rw [mul_one]; exact zeroMemClass _ hM3 (hembImpl.isHomogeneousIdentity i))⟩
  have hZImpl : ∀ j (p : D.X × ℂ), (Z j).1 p = p.2 * z p.1 j := fun j p => by simp [Z, hat]
  have hAlgebraicIndependentGt : ∀ i, IsIntegral (MvPolynomial (mvPolynomialSubring_2 D) (⊤ : Subring ℂ)) (Z i) := by
    intro i
    obtain ⟨Q, isMaximalInProof_12, multinomialInProof_2, negYInProof, -⟩ := hdom i
    have e0 := evalEqZero_187 Q (fun m => (multinomialInProof_2 m).1) (fun y => ddImpl * z y i) s negYInProof x hx (ddImpl • Z i)
      (fun p => by simp [hZImpl]; try ring)
    have hI : IsIntegral (MvPolynomial (mvPolynomialSubring_2 D) (⊤ : Subring ℂ)) (ddImpl • Z i) := by
      refine ⟨Q.map (MvPolynomial.map e), isMaximalInProof_12.map _, ?_⟩
      rw [Polynomial.eval₂_map,
        show algebraMap (MvPolynomial (mvPolynomialSubring_2 D) (⊤ : Subring ℂ)) (subringPadicAlgCl D M w) = padicAlgCl_2 x ⊤ from rfl, iooCarrier_5]
      exact e0
    have e : Z i = algebraMap ℂ (subringPadicAlgCl D M w) ddImpl⁻¹ * (ddImpl • Z i) := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ hHchart_2, one_smul]
    rw [e]; exact (indepInProof_40 _).mul hI
  let NumberFieldSubalgebraCondition := Algebra.adjoin (MvPolynomial (mvPolynomialSubring_2 D) (⊤ : Subring ℂ)) (Set.range Z)
  haveI : Algebra.IsIntegral (MvPolynomial (mvPolynomialSubring_2 D) (⊤ : Subring ℂ)) NumberFieldSubalgebraCondition :=
    Algebra.IsIntegral.adjoin (by rintro _ ⟨i, rfl⟩; exact hAlgebraicIndependentGt i)
  have hSmem : ∀ q : MvPolynomial (Fin tendstoGtAtTop) ℂ, aeval Z q ∈ NumberFieldSubalgebraCondition := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => rw [MvPolynomial.aeval_C, hC]; exact Subalgebra.algebraMap_mem _ _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p j hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (Algebra.subset_adjoin ⟨j, rfl⟩)
  have hgen : ∀ k f (hf : D.subringInProof_4 M (w * k) f),
      IsIntegral (MvPolynomial (mvPolynomialSubring_2 D) (⊤ : Subring ℂ)) (⟨hat D k f, subsetAdjoinMem_3 hf⟩ : subringPadicAlgCl D M w) := by
    intro k f hf
    obtain ⟨P, hSubringGtMvPolynomial, houseInProof_7, primeInProof_32⟩ := hembImpl.int M k f M0 hf
    have e0 := evalEqZero_187 P (fun m => (houseInProof_7 m).1) f z primeInProof_32 Z hZImpl ⟨hat D k f, subsetAdjoinMem_3 hf⟩ (fun p => rfl)
    let φ : MvPolynomial (Fin tendstoGtAtTop) ℂ →+* NumberFieldSubalgebraCondition :=
      (aeval Z : MvPolynomial (Fin tendstoGtAtTop) ℂ →ₐ[ℂ] subringPadicAlgCl D M w).toRingHom.codRestrict NumberFieldSubalgebraCondition hSmem
    have hI : IsIntegral NumberFieldSubalgebraCondition (⟨hat D k f, subsetAdjoinMem_3 hf⟩ : subringPadicAlgCl D M w) := by
      refine ⟨P.map φ, hSubringGtMvPolynomial.map _, ?_⟩
      rw [Polynomial.eval₂_map, show (algebraMap NumberFieldSubalgebraCondition (subringPadicAlgCl D M w)).comp φ =
        (aeval Z : MvPolynomial (Fin tendstoGtAtTop) ℂ →ₐ[ℂ] subringPadicAlgCl D M w).toRingHom from RingHom.ext fun q => rfl]
      exact e0
    exact isIntegral_trans _ hI
  have key : ∀ (F : D.X × ℂ → ℂ) (hF : F ∈ subringPadicAlgCl D M w),
      IsIntegral (MvPolynomial (mvPolynomialSubring_2 D) (⊤ : Subring ℂ)) (⟨F, hF⟩ : subringPadicAlgCl D M w) := by
    intro F hF
    unfold subringPadicAlgCl at hF
    induction hF using Algebra.adjoin_induction with
    | mem u hu =>
      obtain ⟨k, f, hf, rfl⟩ := hu
      exact hgen k f hf
    | algebraMap c => exact indepInProof_40 c
    | add u v _ _ hu hvImpl => exact hu.add hvImpl
    | mul u v _ _ hu hvImpl => exact hu.mul hvImpl
  intro r
  exact key r.1 r.2

theorem hchHchart (h5 : F.LieSubmoduleCondition) (hB : SubringCharZeroCondition_5) : UniformBoundsSubringCondition S := hchHchart_2 S h5 hB (hchartSubMembershipEq S)

theorem hchHchart_3 (h5 : F.LieSubmoduleCondition) : UniformBoundsSubringCondition S := hchHchart S h5 addIdentityLie

end PureShimura.AuxiliaryModularForms
