import P.MumfordTateHeights.SymplecticBlockEmbeddings.FromBlocksDvdRfl
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.ThetaGaloisAction
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ carrierInProof : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ} {κ : ℂ}

def subMembership (N : ℕ) (c : ι → Fin N) : ι → ℂ := (N : ℂ)⁻¹ • zeroLocusGt fun i => (c i : ℕ)
def subMembershipMatrix_2 (Ω : Matrix ι ι ℤ) (Θ : (ι → ℂ) → ℂ) (N : ℕ) (y : ι → ℂ) (c : ι → Fin N) : ℂ := L Ω (subMembership N c) Θ y
structure MatrixInjAddSubgroupFromBlocksData (Ω : Matrix ι ι ℤ) (Θ : (ι → ℂ) → ℂ) : Prop where
  nz : ∀ y, dEqAdd y → subMembershipMatrix_2 Ω Θ 2 y ≠ 0
  inj : ∀ N, 0 < N → ∀ y y', dEqAdd y → dEqAdd y' → IdealIndRenameBindData (subMembershipMatrix_2 Ω Θ (2 * N) y) (subMembershipMatrix_2 Ω Θ (2 * N) y') →
    ∃ v ∈ addSubgroupInProof_5 ι, y' = y + (2 * N : ℂ) • v
  evalDistinct : ∀ N, 0 < N → ∀ x : (ι → Fin (2 * N)) → ℂ, x ≠ 0 → (∀ k (P : MvPolynomial (ι → Fin (2 * N)) ℂ), P.IsHomogeneous k →
    (∀ y, dEqAdd y → MvPolynomial.eval (subMembershipMatrix_2 Ω Θ (2 * N) y) P = 0) → MvPolynomial.eval x P = 0) →
    ∃ y, dEqAdd y ∧ IdealIndRenameBindData (subMembershipMatrix_2 Ω Θ (2 * N) y) x
omit [Fintype ι] [DecidableEq ι] in
theorem subMembershipMemAddSubgroup {N : ℕ} (hN : 0 < N) (c : ι → Fin N) : (N : ℂ) • subMembership N c ∈ addSubgroupInProof_5 ι := by
  rw [subMembership, smul_inv_smul₀ (by exact_mod_cast hN.ne')]; exact addSubgroupMembership_2 _
omit [Fintype ι] [DecidableEq ι] in
theorem xEqSubMembership {N : ℕ} (hN : 0 < N) {x : ι → ℂ} (hx : (N : ℂ) • x ∈ addSubgroupInProof_5 ι) : ∃ c m, x = subMembership N c + zeroLocusGt m := by
  obtain ⟨a, ha⟩ := hx
  have h0 : (0 : ℤ) < N := by exact_mod_cast hN
  have h1 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have : ∀ i, ∃ (b : Fin N) (k : ℤ), a i = (b : ℕ) + N * k := fun i => by
    have p := Int.emod_nonneg (a i) h0.ne'
    have q := Int.emod_lt_of_pos (a i) h0
    exact ⟨⟨(a i % N).toNat, by omega⟩, a i / N, by rw [Int.toNat_of_nonneg p, Int.emod_add_mul_ediv]⟩
  choose b k e using this
  refine ⟨b, k, smul_right_injective _ h1 ?_⟩
  change (N : ℂ) • x = _
  rw [← ha]; ext i; simp [subMembership, matrixMatrixEq, e i, h1, mul_add]
theorem MatrixInjAddSubgroupFromBlocksData.evalIffFilter (F : MatrixInjAddSubgroupFromBlocksData Ω Θ) (N : ℕ) {y : ι → ℂ} (hy : dEqAdd y) : ∃ x, ((2 * N : ℕ) : ℂ) • x ∈ addSubgroupInProof_5 ι ∧ L Ω x Θ y ≠ 0 :=
  let ⟨c, hc⟩ := Function.ne_iff.1 (F.nz y hy)
  ⟨_, addSubgroupMembership_3 (Dvd.intro _ rfl) (subMembershipMemAddSubgroup two_pos c), hc⟩
theorem mvPolynomialGt_47 {κ' : Type} {f : (ι → ℂ) → κ' → ℂ} (h : ∀ c, ContinuousDifferentiableCondition fun y => f y c) (P : MvPolynomial κ' ℂ) :
    ContinuousDifferentiableCondition fun y => MvPolynomial.eval (f y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using continuousConstDifferentiableConstGt a
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval_X] using hp.mul (h i)
theorem mvPolynomialIdentity_517 {κ' : Type} (σ : ℂ ≃+* ℂ) (x : κ' → ℂ) (P : MvPolynomial κ' ℂ) :
    σ (MvPolynomial.eval x (MvPolynomial.map (σ.symm : ℂ →+* ℂ) P)) = MvPolynomial.eval (fun c => σ (x c)) P := by
  induction P using MvPolynomial.induction_on <;> simp [*, -MvPolynomial.eval_map]
theorem mvPolynomialEqProd_2 {κ' : Type} {P : MvPolynomial κ' ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ' → ℂ) :
    MvPolynomial.eval (fun c => s * x c) P = s ^ k * MvPolynomial.eval x P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← h.degree_eq_sum_deg_support hd]; ring
omit [Fintype ι] [DecidableEq ι] in
theorem dEqAdd.add {x y : ι → ℂ} (hx : dEqAdd x) (hy : dEqAdd y) : dEqAdd (x + y) := fun i => by simp [hx i, hy i]
omit [Fintype ι] [DecidableEq ι] in
theorem dEqAdd.intermediateFieldGt {x y : ι → ℂ} (hx : dEqAdd x) (hy : dEqAdd y) : dEqAdd (x - y) := fun i => by simp [hx i, hy i]
omit [Fintype ι] [DecidableEq ι] in
theorem dEqAdd.evalLePow {x : ι → ℂ} (hx : dEqAdd x) (n : ℕ) : dEqAdd ((n : ℂ)⁻¹ • x) := fun i => by simp [hx i]

def sumBound (ι : Type) [DecidableEq ι] : Matrix ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ℤ :=
  fromBlocks (fromBlocks 1 1 1 (-1)) (fromBlocks 1 1 1 (-1)) (fromBlocks 1 1 1 (-1)) (fromBlocks (-1) (-1) (-1) 1)
theorem sumBoundEqFromBlocks (Ω : Matrix ι ι ℤ) : (sumBound ι)ᵀ * fromBlocks (fromBlocks Ω 0 0 Ω) 0 0 (fromBlocks Ω 0 0 Ω) * sumBound ι =
    (((2 : ℕ) : ℤ) ^ 2) • fromBlocks (fromBlocks Ω 0 0 Ω) 0 0 (fromBlocks Ω 0 0 Ω) := by
  have : (((2 : ℕ) : ℤ) ^ 2) • Ω = Ω + Ω + (Ω + Ω) := by module
  simp only [fromBlocks_smul, this, smul_zero]
  simp [sumBound, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add]
theorem matrixEqFromBlocks_6 (a b c d : Matrix ι ι ℤ) : matrixInProof_6 (fromBlocks a b c d) = fromBlocks (matrixInProof_6 a) (matrixInProof_6 b) (matrixInProof_6 c) (matrixInProof_6 d) := by
  ext (i | i) (j | j) <;> rfl
theorem matrixEqFromBlocks_7 (J : Matrix ι ι ℝ) : matrixInProof_6 (sumBound ι) * fromBlocks (fromBlocks J 0 0 J) 0 0 (fromBlocks J 0 0 J) =
    fromBlocks (fromBlocks J 0 0 J) 0 0 (fromBlocks J 0 0 J) * matrixInProof_6 (sumBound ι) := by
  simp [sumBound, matrixEqFromBlocks_6, fromBlocks_multiply]
theorem fromBlocksEqSumBound (J : Matrix ι ι ℤ) : fromBlocks (fromBlocks J 0 0 J) 0 0 (fromBlocks J 0 0 J) * sumBound ι =
    sumBound ι * fromBlocks (fromBlocks J 0 0 J) 0 0 (fromBlocks J 0 0 J) := by
  simp [sumBound, fromBlocks_multiply]
theorem matrixEqElim_5 (p q : ι → ℂ) : ((2 : ℕ) : ℂ)⁻¹ • matrixInProof_8 (sumBound ι) *ᵥ Sum.elim (Sum.elim p q) (Sum.elim p q) =
    Sum.elim (Sum.elim (p + q) (p - q)) (Sum.elim 0 0) := by
  simp only [sumBound, matrixEqFromBlocks_3, map_neg, map_one, fromBlocks_mulVec, neg_mulVec, one_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr]
  ext ((i | i) | (i | i)) <;> simp <;> ring
def sq2Impl {ι : Type} (Θ : (ι → ℂ) → ℂ) (y : ι ⊕ ι → ℂ) : ℂ := Θ (y ∘ .inl) * Θ (y ∘ .inr)
def dualNumber_4 {ι : Type} (u : ℕ → Matrix ι ι ℤ) (N : ℕ) := fromBlocks (u N) 0 0 (u N)
theorem submonoidFromBlocks {N : ℕ} {y y' q q' : ι → ℂ} {c d : ℂ} (h : submonoidInProof_3 Ω σ Θ carrierInProof u N y y' c) (h' : submonoidInProof_3 Ω σ Θ carrierInProof u N q q' d) :
    submonoidInProof_3 (fromBlocks Ω 0 0 Ω) σ (sq2Impl Θ) (sq2Impl carrierInProof) (dualNumber_4 u) N (Sum.elim y q) (Sum.elim y' q') (c * d) := h.inlMemInr h'
theorem submonoidEqC_2 {N : ℕ} {p p' q q' : ι → ℂ} {c : ℂ}
    (h : submonoidInProof_3 (fromBlocks Ω 0 0 Ω) σ (sq2Impl Θ) (sq2Impl carrierInProof) (dualNumber_4 u) N (Sum.elim p q) (Sum.elim p' q') c)
    (h1 : ∃ x, (N : ℂ) • x ∈ addSubgroupInProof_5 ι ∧ L Ω x Θ p ≠ 0) (h2 : ∃ x, (N : ℂ) • x ∈ addSubgroupInProof_5 ι ∧ L Ω x Θ q ≠ 0) :
    ∃ a b, submonoidInProof_3 Ω σ Θ carrierInProof u N p p' a ∧ submonoidInProof_3 Ω σ Θ carrierInProof u N q q' b ∧ a * b = c := submonoidEqC h h1 h2
theorem MatrixInjAddSubgroupFromBlocksData.addSubgroupNeZero_2 (F : MatrixInjAddSubgroupFromBlocksData Ω Θ) (N : ℕ) {p q : ι → ℂ} (hp : dEqAdd p) (hq : dEqAdd q) : ∃ x, ((2 * N : ℕ) : ℂ) • x ∈ addSubgroupInProof_5 (ι ⊕ ι) ∧
    L (fromBlocks Ω 0 0 Ω) x (sq2Impl Θ) (Sum.elim p q) ≠ 0 := by
  obtain ⟨x, ⟨m, hm⟩, a⟩ := F.evalIffFilter N hp
  obtain ⟨z, ⟨n, hn⟩, b⟩ := F.evalIffFilter N hq
  refine ⟨Sum.elim x z, ⟨Sum.elim m n, ?_⟩, (fromBlocksEqInl Θ Θ _ _).trans_ne (mul_ne_zero a b)⟩
  ext (i | i)
  exacts [congrFun hm i, congrFun hn i]
structure MatrixValFromBlocksData (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ carrierInProof : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) (κ : ℂ) : Prop where
  D : ∃ χ J, BaseRedAlgebraMapOnFunData Ω χ J Θ
  D' : ∃ χ J, BaseRedAlgebraMapOnFunData Ω χ J carrierInProof
  h : MatrixExpSymHNData Ω σ Θ carrierInProof u
  v : Val σ Θ carrierInProof u κ
  F : MatrixInjAddSubgroupFromBlocksData Ω Θ
  F' : MatrixInjAddSubgroupFromBlocksData Ω carrierInProof
namespace MatrixValFromBlocksData
variable (S : MatrixValFromBlocksData Ω σ Θ carrierInProof u κ) {N : ℕ} (hN : 0 < N)
include S hN
theorem existsSubmonoid {y : ι → ℂ} (hy : dEqAdd y) : ∃ y' c, dEqAdd y' ∧ submonoidInProof_3 Ω σ Θ carrierInProof u (2 * N) y y' c := by
  obtain ⟨⟨χ, J, D⟩, ⟨χ', J', D'⟩, h, v, F, F'⟩ := S
  obtain ⟨w, -, hw⟩ := h.fderivIdentity D'
  have hM : 0 < 2 * N := by omega
  have hK : 0 < 2 * (2 * N) ^ 2 := by positivity
  set W := w (2 * (2 * N) ^ 2)
  have torZMod : expSym (2 * (2 * N) ^ 2) (u (2 * (2 * N) ^ 2) * W) 1 := subalgebraIffIdeal.2 (by simpa using (hw _ hK).2)
  have isUnitInProof : expSym (2 * (2 * N) ^ 2) (W * u (2 * (2 * N) ^ 2)) 1 := subalgebraIffIdeal.2 (by simpa using (hw _ hK).1)
  have rat : ∀ t, rangeCast t → ∃ t' a, dEqAdd t' ∧ ∀ z, ((2 * N : ℕ) : ℂ) • z ∈ addSubgroupInProof_5 ι →
      σ (L Ω (matrixInProof_8 W *ᵥ z) Θ t) = a * L Ω z carrierInProof t' := by
    rintro t ⟨n, hn, ht⟩
    have h1 : 0 < n * (2 * N) := by positivity
    have p := ((v.pm h1).algebraicIndependentEqZero h D.form h1 (addSubgroupMembership_3 (Dvd.intro _ rfl) ht)).mulIdentity_10 h D' h1 (Dvd.intro_left _ rfl)
    rw [zero_add, zero_add] at p
    generalize κ * _ / _ = a at p
    refine ⟨_, a, (rangeCast.mul ⟨n, hn, ht⟩ (u (2 * (n * (2 * N)) ^ 2))).rangeInclusion, fun z hz => (p _ (matrixMemAddSubgroup W hz)).trans ?_⟩
    rw [mulVec_mulVec, ← map_mul, D'.matrixIdentity_428 torZMod dvd_rfl hz, map_one, one_mulVec]
  have ext : ∀ x, ((2 * N : ℕ) : ℂ) • x ∈ addSubgroupInProof_5 ι → ∃ (c : _) (ρ : ℂ), L Ω x Θ = ρ • L Ω (matrixInProof_8 W *ᵥ subMembership (2 * N) c) Θ ∧
      L Ω (matrixInProof_8 (u (2 * (2 * N) ^ 2)) *ᵥ x) carrierInProof = σ ρ • L Ω (subMembership (2 * N) c) carrierInProof := fun x hx => by
    have hz := matrixMemAddSubgroup (u (2 * (2 * N) ^ 2)) hx
    obtain ⟨c, m, e⟩ := xEqSubMembership hM hz
    have e1 := D.matrixIdentity_428 isUnitInProof dvd_rfl hx
    rw [map_one, one_mulVec, map_mul, ← mulVec_mulVec] at e1
    rw [← e1]
    have e2 := D.addEqSubringIdentity_4 (matrixInProof_8 W *ᵥ subMembership (2 * N) c) (W *ᵥ m)
    have e3Impl := D'.addEqSubringIdentity_4 (subMembership (2 * N) c) m
    rw [← matrixIdentity_73, ← mulVec_add] at e2
    rw [← e] at e2 e3Impl
    refine ⟨c, _, e2, e3Impl.trans (congrArg (· • _) ?_)⟩
    obtain ⟨t, ht, h0⟩ : ∃ t, rangeCast t ∧ L Ω (matrixInProof_8 W *ᵥ subMembership (2 * N) c) Θ t ≠ 0 := by
      by_contra! hn
      exact valueNeZero_138 _ D.ne (funext ((submoduleMembership_27 D.form D.differentiableAtGtTop _).1.mvPolynomialEqAeval_4 (continuousConstDifferentiableConstGt 0) hn))
    obtain ⟨t', a, -, r⟩ := rat t ht
    have r1 := r _ hz
    rw [← map_ne_zero σ] at h0
    rw [e2, e3Impl, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul σ, mul_left_comm,
      ← r _ (subMembershipMemAddSubgroup hM c)] at r1
    exact (mul_right_cancel₀ h0 r1).symm
  obtain ⟨y', hy', s, -, e⟩ := F'.evalDistinct N hN (fun c => σ (L Ω (matrixInProof_8 W *ᵥ subMembership (2 * N) c) Θ y)) (fun h0 => by
      obtain ⟨x, hx, h1⟩ := F.evalIffFilter N hy
      obtain ⟨c, ρ, e1, -⟩ := ext x hx
      exact h1 (by rw [e1, Pi.smul_apply, (map_eq_zero σ).1 (congrFun h0 c), smul_zero])) fun k P hP h0 => by
    rw [← mvPolynomialIdentity_517, map_eq_zero]
    refine (mvPolynomialGt_47 (fun c => (submoduleMembership_27 D.form D.differentiableAtGtTop _).1) _).mvPolynomialEqAeval_4 (continuousConstDifferentiableConstGt 0) (fun t ht => ?_) y
    obtain ⟨t', a, ht', r⟩ := rat t ht
    rw [← map_eq_zero σ, mvPolynomialIdentity_517]
    simp only [r _ (subMembershipMemAddSubgroup hM _)]
    exact (mvPolynomialEqProd_2 hP a _).trans (mul_eq_zero_of_right _ (h0 t' ht'))
  refine ⟨y', s, hy', fun x hx => ?_⟩
  obtain ⟨c, ρ, e1, e2⟩ := ext x hx
  rw [e2, e1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, congrFun e c, mul_left_comm]; rfl
theorem toPIdentity {y p q : ι → ℂ} {a b : ℂ} (hy : dEqAdd y) (hp : dEqAdd p) (hq : dEqAdd q) (h1 : submonoidInProof_3 Ω σ Θ carrierInProof u (2 * N) y p a)
    (h2 : submonoidInProof_3 Ω σ Θ carrierInProof u (2 * N) y q b) : ∃ v ∈ addSubgroupInProof_5 ι, q = p + (2 * N : ℂ) • v ∧ b = a * ex (-(N * subringIdentity Ω v p)) := by
  obtain ⟨-, ⟨χ', J', D'⟩, h, -, F, F'⟩ := S
  obtain ⟨w, -, hw⟩ := h.fderivIdentity D'
  have hK : 0 < 2 * (2 * N) ^ 2 := by positivity
  have torZMod : expSym (2 * (2 * N) ^ 2) (u (2 * (2 * N) ^ 2) * w (2 * (2 * N) ^ 2)) 1 :=
    subalgebraIffIdeal.2 (by simpa using (hw _ hK).2)
  have b0Impl := (h2.const h2 (F.evalIffFilter N hy)).1
  obtain ⟨v, hvImpl, rfl⟩ := F'.inj N hN p q hp hq ⟨a / b, div_ne_zero (h1.const h1 (F.evalIffFilter N hy)).1 b0Impl, funext fun c => by
    have hz := subMembershipMemAddSubgroup (by omega) c
    have := (h1 _ (matrixMemAddSubgroup (w (2 * (2 * N) ^ 2)) hz)).symm.trans (h2 _ (matrixMemAddSubgroup _ hz))
    rw [mulVec_mulVec, ← map_mul, D'.matrixIdentity_428 torZMod dvd_rfl hz, map_one, one_mulVec] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff b0Impl, mul_comm]; exact this.symm⟩
  exact ⟨v, hvImpl, rfl, (h2.const (h1.shift D' hvImpl) (F.evalIffFilter N hy)).2⟩
omit hN in
theorem evalIff_9 : ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ (N : ℕ) (p q p' q' : ι → ℂ) (a b : ℂ), 0 < N → dEqAdd p → dEqAdd q →
    submonoidInProof_3 Ω σ Θ carrierInProof u (2 * N * N₀) p p' a → submonoidInProof_3 Ω σ Θ carrierInProof u (2 * N * N₀) q q' b → ∃ c d,
      submonoidInProof_3 Ω σ Θ carrierInProof u (2 * N) (p + q) (p' + q') c ∧ submonoidInProof_3 Ω σ Θ carrierInProof u (2 * N) (p - q) (p' - q') d ∧
        c * d * (κ * κ) = a * b * (a * b) := by
  obtain ⟨⟨χ, J, D⟩, ⟨χ', J', D'⟩, h, v, F, -⟩ := S
  have h2 : MatrixExpSymHNData _ σ (sq2Impl Θ) (sq2Impl carrierInProof) (dualNumber_4 u) := h.inlMemInr
  have h4 : MatrixExpSymHNData _ σ (sq2Impl (sq2Impl Θ)) (sq2Impl (sq2Impl carrierInProof)) (dualNumber_4 (dualNumber_4 u)) := h2.inlMemInr
  have D2 : BaseRedAlgebraMapOnFunData _ _ _ (sq2Impl Θ) := D.inlMemInr
  have submonoidCondition : BaseRedAlgebraMapOnFunData _ _ _ (sq2Impl (sq2Impl Θ)) := D2.inlMemInr
  have E2 : BaseRedAlgebraMapOnFunData _ _ _ (sq2Impl carrierInProof) := D'.inlMemInr
  have SubPairwiseCondition : BaseRedAlgebraMapOnFunData _ _ _ (sq2Impl (sq2Impl carrierInProof)) := E2.inlMemInr
  obtain ⟨k, hk⟩ := h4.val
  obtain ⟨N₀, h0, H⟩ := frameSubring submonoidCondition submonoidCondition SubPairwiseCondition SubPairwiseCondition h4 h4 hk hk two_pos
    (sumBoundEqFromBlocks Ω) (matrixEqFromBlocks_7 J) (sumBoundEqFromBlocks Ω) fun N _ => subalgebraIffIdeal.2 (congrArg _ (fromBlocksEqSumBound (u N)))
  refine ⟨N₀, h0, fun N p q p₁ q₁ a b hN hp hq s1 s2 => ?_⟩
  have hM : 0 < 2 * N := by omega
  have H1 := H _ _ _ _ hM (submonoidFromBlocks (submonoidFromBlocks s1 s2) (submonoidFromBlocks s1 s2))
  have tendstoGtAtTop : dEqAdd (0 : ι → ℂ) := fun _ => rfl
  rw [matrixEqElim_5, matrixEqElim_5, mul_div_cancel_right₀ _ hk.1] at H1
  obtain ⟨c₁, c₂, t1, t2, t3Impl⟩ := submonoidEqC_2 H1 (F.addSubgroupNeZero_2 N (hp.add hq) (hp.intermediateFieldGt hq)) (F.addSubgroupNeZero_2 N tendstoGtAtTop tendstoGtAtTop)
  have powBoundInProof_10 := (t2.const (submonoidFromBlocks (v.pm hM) (v.pm hM)) (F.addSubgroupNeZero_2 N tendstoGtAtTop tendstoGtAtTop)).2
  obtain ⟨c, d, univPiFinset, ltOfLeOfNeSubAddCancel, submoduleIffSubalgebra⟩ := submonoidEqC_2 t1 (F.evalIffFilter N (hp.add hq)) (F.evalIffFilter N (hp.intermediateFieldGt hq))
  exact ⟨c, d, univPiFinset, ltOfLeOfNeSubAddCancel, by rw [submoduleIffSubalgebra, ← powBoundInProof_10, t3Impl]⟩
theorem evalIffAeval {p q p' q' : ι → ℂ} {a b : ℂ} (hp : dEqAdd p) (hq : dEqAdd q) (hp' : dEqAdd p') (hq' : dEqAdd q')
    (h1 : submonoidInProof_3 Ω σ Θ carrierInProof u (2 * N) p p' a) (h2 : submonoidInProof_3 Ω σ Θ carrierInProof u (2 * N) q q' b) : ∃ c d,
      submonoidInProof_3 Ω σ Θ carrierInProof u (2 * N) (p + q) (p' + q') c ∧ submonoidInProof_3 Ω σ Θ carrierInProof u (2 * N) (p - q) (p' - q') d ∧
        c * d * κ ^ 2 = a ^ 2 * b ^ 2 := by
  obtain ⟨χ', J', D'⟩ := S.D'
  obtain ⟨N₀, h0, H⟩ := S.evalIff_9
  have h1Impl : 0 < N * N₀ := by positivity
  obtain ⟨p₁, a₁, r1, s1⟩ := S.existsSubmonoid h1Impl hp
  obtain ⟨q₁, b₁, r2, s2⟩ := S.existsSubmonoid h1Impl hq
  obtain ⟨l, hl, rfl, rfl⟩ := S.toPIdentity hN hp r1 hp' (s1.mulIdentity_10 S.h D' (by omega) ⟨N₀, by ring⟩) h1
  obtain ⟨m, hm, rfl, rfl⟩ := S.toPIdentity hN hq r2 hq' (s2.mulIdentity_10 S.h D' (by omega) ⟨N₀, by ring⟩) h2
  rw [← mul_assoc] at s1 s2
  obtain ⟨c, d, univPiFinset, ltOfLeOfNeSubAddCancel, t3Impl⟩ := H N _ _ _ _ _ _ hN hp hq s1 s2
  have powBoundInProof_10 := univPiFinset.shift D' (add_mem hl hm)
  have submoduleIffSubalgebra := ltOfLeOfNeSubAddCancel.shift D' (sub_mem hl hm)
  rw [smul_add, add_add_add_comm] at powBoundInProof_10
  rw [smul_sub, ← add_sub_add_comm] at submoduleIffSubalgebra
  refine ⟨_, _, powBoundInProof_10, submoduleIffSubalgebra, ?_⟩
  have : ex (-(N * subringIdentity Ω (l + m) (p₁ + q₁))) * ex (-(N * subringIdentity Ω (l - m) (p₁ - q₁))) =
      ex (-(N * subringIdentity Ω l p₁)) ^ 2 * ex (-(N * subringIdentity Ω m q₁)) ^ 2 := by
    simp only [pow_two, ← addEqMul, subringIdentity, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]
    congr 1; ring
  linear_combination c * d * κ ^ 2 * this + ex (-(N * subringIdentity Ω l p₁)) ^ 2 * ex (-(N * subringIdentity Ω m q₁)) ^ 2 * t3Impl
def mulMembership : AddSubgroup ((ι → ℂ) × (ι → ℂ)) where
  carrier := {p | dEqAdd p.1 ∧ dEqAdd p.2 ∧ ∃ c, submonoidInProof_3 Ω σ Θ carrierInProof u (2 * N) p.1 p.2 c}
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl, κ, S.v.pm (by omega)⟩
  add_mem' := fun ⟨a, b, _, h⟩ ⟨a', b', _, h'⟩ =>
    let ⟨c, _, h, _⟩ := S.evalIffAeval hN a a' b b' h h'; ⟨a.add a', b.add b', c, h⟩
  neg_mem' := fun ⟨a, b, _, h⟩ => by
    obtain ⟨_, c, -, h, -⟩ := S.evalIffAeval hN (fun _ => rfl) a (fun _ => rfl) b (S.v.pm (by omega)) h
    exact ⟨fun i => by simpa using a i, fun i => by simpa using b i, c, by simpa using h⟩
theorem presheafMemLocalRing {n K : ℕ} (hK : 0 < K) (hd : N * n ∣ K) {y y' : ι → ℂ} (h : (y, y') ∈ S.mulMembership hK) :
    ((n : ℂ)⁻¹ • y, (n : ℂ)⁻¹ • y') ∈ S.mulMembership hN := by
  obtain ⟨a, b, c, h⟩ := h
  obtain ⟨χ', J', D'⟩ := S.D'
  obtain ⟨e, rfl⟩ := hd
  have h0 : (n : ℂ) ≠ 0 := by rw [Nat.cast_ne_zero]; rintro rfl; simp at hK
  obtain ⟨w, d, r, s⟩ := S.existsSubmonoid hK (a.evalLePow n)
  obtain ⟨-, r', d', s'⟩ := (S.mulMembership hK).nsmul_mem (x := (_, w)) ⟨a.evalLePow n, r, d, s⟩ n
  simp only [Prod.smul_mk, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ h0] at r' s'
  obtain ⟨v, hvImpl, e1, -⟩ := S.toPIdentity hK a r' b s' h
  refine ⟨a.evalLePow n, b.evalLePow n, d * ex (-(N * subringIdentity Ω ((e : ℂ) • v) w)), ?_⟩
  convert (s.mulIdentity_10 S.h D' (by omega) (M := 2 * N) ⟨n * e, by ring⟩).shift D' (addSubgroupMembership_4 e hvImpl) using 1
  change _ • y' = _
  rw [show y' = _ from e1, smul_add, inv_smul_smul₀ h0, smul_smul, smul_smul]
  congr 2; push_cast; field_simp
end MatrixValFromBlocksData

theorem mulLeftCancelAddZeroEq {κ' : Type} [Fintype κ'] [DecidableEq κ'] {φ : (κ' → ℤ) → ℂ} (h0 : ∀ x, φ x ≠ 0)
    (h : ∀ x z, φ (x + z) = φ x * φ z) {a : κ' → ℂ} (ha : ∀ i, φ (Pi.single i 1) = ex (a i)) (x : κ' → ℤ) :
    φ x = ex (zeroLocusGt x ⬝ᵥ a) := by
  have z : φ 0 = 1 := mul_left_cancel₀ (h0 0) (by rw [← h, add_zero, mul_one])
  induction x using Pi.single_induction with
  | zero => simp [z, oneIdentity]
  | add x y p q => rw [h, p, q, map_add, add_dotProduct, addEqMul]
  | single i n =>
    have : zeroLocusGt (Pi.single i n) ⬝ᵥ a = n * a i := by simp [dotProduct, matrixMatrixEq, Pi.single_apply]
    rw [this]; clear this
    induction n using Int.induction_on with
    | zero => simp [z, oneIdentity]
    | succ n ih => rw [Pi.single_add, h, ih, ha, ← addEqMul]; congr 1; push_cast; ring
    | pred n ih =>
      refine mul_right_cancel₀ (valueNeZero (a i)) ?_
      rw [← addEqMul, ← ha, ← h, ← Pi.single_add, sub_add_cancel, ih]; congr 1; push_cast; ring
theorem distBound_4 {κ' : Type} [Fintype κ'] [DecidableEq κ'] {f : (κ' → ℤ) → ℂ} (h0 : ∀ x, f x ≠ 0) (h1 : f 0 = 1)
    (h : ∀ x y, f (x + y) * f (x - y) = f x ^ 2 * f y ^ 2) :
    ∃ a : Matrix κ' κ' ℂ, a.IsSymm ∧ ∀ x, f ((4 : ℤ) • x) = ex (zeroLocusGt x ⬝ᵥ a *ᵥ zeroLocusGt x) := by
  have ev : ∀ y, f (-y) = f y := fun y => mul_left_cancel₀ (h0 y) (by simpa [h1, pow_two] using h 0 y)
  have two : ∀ x, f (x + x) = f x ^ 4 := fun x => by have := h x x; rw [sub_self, h1] at this; linear_combination this
  let p : (κ' → ℤ) → (κ' → ℤ) → ℂ := fun x y => f (x + y) / f (x - y)
  have p0 : ∀ x y, p x y ≠ 0 := fun x y => div_ne_zero (h0 _) (h0 _)
  have psImpl : ∀ x y, p x y = p y x := fun x y => by simp only [p]; rw [add_comm, ← ev (x - y), neg_sub]
  have pa : ∀ x z y, p (x + z) y * p (x - z) y = p x y ^ 2 := fun x z y => by
    simp only [p]
    rw [div_mul_div_comm, add_right_comm, sub_add_eq_add_sub, h, add_sub_right_comm, sub_right_comm, h, div_pow,
      mul_div_mul_right _ _ (pow_ne_zero 2 (h0 z))]
  have pd : ∀ x y, p (x + x) y = p x y ^ 2 := fun x y => by
    have := pa x x y
    rwa [sub_self, psImpl 0, show p y 0 = 1 by simp [p, h0], mul_one] at this
  have pb : ∀ x z y, p (x + z) y ^ 4 = p x y ^ 4 * p z y ^ 4 := fun x z y => by
    have := pa (x + z) (x - z) y
    rw [add_add_sub_cancel, add_sub_sub_cancel, pd, pd] at this
    linear_combination -(p (x + z) y ^ 2 + p x y ^ 2 * p z y ^ 2) * this
  have logLeNatAbs : ∀ z : ℂ, z ≠ 0 → z = ex (log z / (2 * Real.pi * I)) := fun z hz => by
    rw [ex, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log hz]
  refine ⟨Matrix.of fun i j => log (p (Pi.single i 1) (Pi.single j 1) ^ 4) / (2 * Real.pi * I),
    by ext i j; simp only [transpose_apply, of_apply, psImpl (Pi.single j 1)], fun x => ?_⟩
  rw [show (4 : ℤ) • x = x + x + (x + x) by module, two, show f (x + x) = p x x by simp [p, h1]]
  refine mulLeftCancelAddZeroEq (φ := fun z => p z x ^ 4) (fun z => pow_ne_zero 4 (p0 _ _)) (fun a b => pb a b x) (fun i => ?_) x
  refine (mulLeftCancelAddZeroEq (φ := fun z => p (Pi.single i 1) z ^ 4) (fun z => pow_ne_zero 4 (p0 _ _))
    (fun a b => by simp only [psImpl (Pi.single i 1), pb]) (fun j => logLeNatAbs _ (pow_ne_zero 4 (p0 _ _))) x).trans ?_
  rw [dotProduct_comm]; rfl

end SiegelModularVarieties.ThetaGaloisAction
