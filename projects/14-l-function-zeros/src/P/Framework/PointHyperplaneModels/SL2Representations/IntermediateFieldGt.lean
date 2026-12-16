module
public import P.Framework.PointHyperplaneModels.SL2Representations.InftyOnePoint

@[expose] public section

open Polynomial
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.NatDegreeCMulLeOnePointTheory

variable {k : Type} [Field k] {A : Type} [CommRing A] [Algebra k A]

def intermediateFieldGt (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) : k[X] :=
  natDegreeIdentity D q (C (γ 0 0) * X + C (γ 0 1)) (C (γ 1 0) * X + C (γ 1 1))

variable (γ : GL (Fin 2) k)

theorem natDegreeLeD_10 (D : ℕ) (q : k[X]) : (intermediateFieldGt γ D q).natDegree ≤ D :=
  natDegreeBound_4 D q natDegree_linear_le natDegree_linear_le

theorem algebraMapIdentity_282 (D : ℕ) (q : k[X]) (x y : A) : natDegreeIdentity D (intermediateFieldGt γ D q) x y =
    natDegreeIdentity D q (algebraMap k A (γ 0 0) * x + algebraMap k A (γ 0 1) * y)
      (algebraMap k A (γ 1 0) * x + algebraMap k A (γ 1 1) * y) := by
  rw [intermediateFieldGt, rangeIdentitySumCongrEq _ _ natDegree_linear_le natDegree_linear_le, addEqAlgebraMap, addEqAlgebraMap]

theorem mulIdentity_514 (γ' : GL (Fin 2) k) (D : ℕ) (q : k[X]) : intermediateFieldGt γ' D (intermediateFieldGt γ D q) = intermediateFieldGt (γ * γ') D q := by
  rw [intermediateFieldGt, algebraMapIdentity_282, intermediateFieldGt]
  congr 1 <;> simp only [Polynomial.algebraMap_eq, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply,
    Fin.sum_univ_two, C_add, C_mul] <;> ring

theorem qIdentity_18 {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : intermediateFieldGt 1 D q = q := by
  simpa [intermediateFieldGt] using qIdentity_4 hq

theorem subMemNonunits {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : intermediateFieldGt γ⁻¹ D (intermediateFieldGt γ D q) = q := by
  rw [mulIdentity_514, mul_inv_cancel, qIdentity_18 hq]

theorem valueEqZero_440 (D : ℕ) : intermediateFieldGt γ D 0 = 0 := by
  show natDegreeIdentity D 0 _ _ = 0
  simpa using subIdentity_80 D (0 : k[X]) 0 (C (γ 0 0) * X + C (γ 0 1)) (C (γ 1 0) * X + C (γ 1 1))

theorem iffNatDegreeLinearLe {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) : intermediateFieldGt γ D q = 0 ↔ q = 0 :=
  ⟨fun h => by rw [← subMemNonunits γ hq, h, valueEqZero_440], fun h => h ▸ valueEqZero_440 γ D⟩

theorem addEqMul_28 {D E : ℕ} {p q : k[X]} (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    intermediateFieldGt γ (D + E) (p * q) = intermediateFieldGt γ D p * intermediateFieldGt γ E q := mulIdentity_68 hp hq _ _

theorem powIdentity_207 {L : k[X]} (hL : L.natDegree ≤ 1) (n : ℕ) : intermediateFieldGt γ n (L ^ n) = intermediateFieldGt γ 1 L ^ n :=
  keyMvPolynomial_2 hL n _ _

private theorem addIdentity_1104 (D : ℕ) (p q : k[X]) : intermediateFieldGt γ D (p + q) = intermediateFieldGt γ D p + intermediateFieldGt γ D q :=
  formEqSym _ _ _ _ _

theorem subIdentity_78 (D : ℕ) (l : OnePoint k) (f g : k[X]) :
    elimVAdd l (intermediateFieldGt γ D f) (intermediateFieldGt γ D g) = intermediateFieldGt γ D (elimVAdd l f g) := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v => simp [elimVAdd, intermediateFieldGt, subIdentity_80, mulEqAlgebraMap, Polynomial.algebraMap_eq]

private theorem matrixNeZero_3 : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by
  simpa [Matrix.det_fin_two] using γ.det_ne_zero

theorem addDistinct_6 {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ 0 0 * x + γ 0 1 * y ≠ 0 ∨ γ 1 0 * x + γ 1 1 * y ≠ 0 := by
  by_contra! H
  refine h.elim (fun hx => hx ?_) fun hy => hy ?_
  · exact (mul_eq_zero.1 (show (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) * x = 0 by
      linear_combination γ 1 1 * H.1 - γ 0 1 * H.2)).resolve_left (matrixNeZero_3 γ)
  · exact (mul_eq_zero.1 (show (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) * y = 0 by
      linear_combination γ 0 0 * H.2 - γ 1 0 * H.1)).resolve_left (matrixNeZero_3 γ)

theorem natDegreeLinearLeNe (s : OnePoint k) : pxImpl s ≠ 0 ∨ pyImpl s ≠ 0 := by
  induction s using OnePoint.rec <;> simp [pxImpl, pyImpl]

variable [DecidableEq k]

theorem matrixIdentityIdentity_21 (s : OnePoint k) :
    γ • s = matrixIdentity_3 (γ 1 0 * pxImpl s + γ 1 1 * pyImpl s) (γ 0 0 * pxImpl s + γ 0 1 * pyImpl s) := by
  induction s using OnePoint.rec with
  | infty => simp [OnePoint.smul_infty_eq_ite, matrixIdentity_3, pxImpl, pyImpl]
  | coe v => simp [OnePoint.smul_some_eq_ite, matrixIdentity_3, pxImpl, pyImpl]

theorem matrixIdentityIdentity_24 {x y : k} (h : x ≠ 0 ∨ y ≠ 0) :
    γ • matrixIdentity_3 x y = matrixIdentity_3 (γ 1 0 * y + γ 1 1 * x) (γ 0 0 * y + γ 0 1 * x) := by
  obtain ⟨c, hc, hy, hx⟩ := cNeMatrixIdentity h
  rw [matrixIdentityIdentity_21]
  refine (aevalAevalIdentity_2 hc _ _).symm.trans (congrArg₂ matrixIdentity_3 ?_ ?_)
  · linear_combination -(γ 1 0) * hy - γ 1 1 * hx
  · linear_combination -(γ 0 0) * hy - γ 0 1 * hx

theorem cNePow_4 (s : OnePoint k) :
    ∃ c : k, c ≠ 0 ∧ ∀ (D : ℕ) (q : k[X]), val D (intermediateFieldGt γ D q) s = c ^ D * val D q (γ • s) := by
  obtain ⟨c, hc, ha, hb⟩ := cNeMatrixIdentity (addDistinct_6 γ (natDegreeLinearLeNe s)).symm
  refine ⟨c, hc, fun D q => ?_⟩
  rw [matrixIdentityIdentity_21]
  unfold val
  rw [algebraMapIdentity_282, ← mulEqPow_13, ← ha, ← hb]
  simp

theorem cNeMul_3 (b : OnePoint k) : ∃ c : k, c ≠ 0 ∧ intermediateFieldGt γ 1 (natDegreeNeEval (γ • b)) = C c * natDegreeNeEval b := by
  obtain ⟨c', -, hc'⟩ := cNePow_4 γ b
  obtain ⟨c, hc⟩ := lEqMul (natDegreeLeD_10 γ 1 _) (by rw [hc', valueEqZero_292, mul_zero])
  refine ⟨c, fun h0 => valueNeZero_37 (γ • b) ?_, hc⟩
  rwa [h0, C_0, zero_mul, NatDegreeCMulLeOnePointTheory.iffNatDegreeLinearLe γ (natDegreeLeOne _)] at hc

theorem vAddBound_6 (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    vAdd (γ • b) D q ≤ vAdd b D (intermediateFieldGt γ D q) := by
  obtain ⟨E, r, hD, hr, hqr⟩ := (vAddIffNatDegree hq h₀).1 le_rfl
  generalize vAdd (γ • b) D q = m at hD hqr ⊢
  obtain ⟨c, -, hc⟩ := cNeMul_3 γ b
  subst hD hqr
  refine (vAddIffNatDegree (natDegreeLeD_10 γ _ _) (mt (NatDegreeCMulLeOnePointTheory.iffNatDegreeLinearLe γ hq).1 h₀)).2
    ⟨E, C (c ^ m) * intermediateFieldGt γ E r, rfl, (natDegree_C_mul_le _ _).trans (natDegreeLeD_10 γ E r), ?_⟩
  rw [addEqMul_28 γ (natDegreeLeN_4 (natDegreeLeOne _) m) hr, powIdentity_207 γ (natDegreeLeOne _),
    hc, mul_pow, ← C_pow]
  ring

theorem vAddIdentity_27 (b : OnePoint k) {D : ℕ} {q : k[X]} (hq : q.natDegree ≤ D) (h₀ : q ≠ 0) :
    vAdd b D (intermediateFieldGt γ D q) = vAdd (γ • b) D q := by
  have := vAddBound_6 γ⁻¹ (γ • b) (natDegreeLeD_10 γ D q) (mt (NatDegreeCMulLeOnePointTheory.iffNatDegreeLinearLe γ hq).1 h₀)
  rw [inv_smul_smul, subMemNonunits γ hq] at this
  exact le_antisymm this (vAddBound_6 γ b hq h₀)

theorem impMulNeZeroNe {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    val (maxNatDegree f g) (intermediateFieldGt γ (maxNatDegree f g) f) s ≠ 0 ∨ val (maxNatDegree f g) (intermediateFieldGt γ (maxNatDegree f g) g) s ≠ 0 := by
  obtain ⟨c, hc, hvImpl⟩ := cNePow_4 γ s
  simpa [hvImpl, hc] using inftyPushNe h (γ • s)

theorem dIdentityEq {f g : k[X]} (h : IsCoprime f g) :
    maxNatDegree (intermediateFieldGt γ (maxNatDegree f g) f) (intermediateFieldGt γ (maxNatDegree f g) g) = maxNatDegree f g :=
  dIdentity_4 (natDegreeLeD_10 γ _ f) (natDegreeLeD_10 γ _ g) (impMulNeZeroNe γ h OnePoint.infty)

omit [DecidableEq k] in
private theorem isCoprimeInProof_19 {P Q w a b : k[X]} (hw : a * P + b * Q = w)
    (h : IsCoprime w P ∨ IsCoprime w Q) : IsCoprime P Q := by
  rcases h with ⟨α, β, h⟩ | ⟨α, β, h⟩
  · exact ⟨α * a + β, α * b, by rw [← h, ← hw]; ring⟩
  · exact ⟨α * a, α * b + β, by rw [← h, ← hw]; ring⟩

theorem isCoprimeInProof_2 {f g : k[X]} (h : IsCoprime f g) :
    IsCoprime (intermediateFieldGt γ (maxNatDegree f g) f) (intermediateFieldGt γ (maxNatDegree f g) g) := by
  obtain ⟨a, b, hab⟩ := id h
  obtain ⟨c, hc0, hc⟩ := cNeMul_3 γ (γ⁻¹ • OnePoint.infty)
  rw [smul_inv_smul] at hc
  change intermediateFieldGt γ 1 1 = _ at hc
  have h1 := powIdentity_207 γ (L := 1) (by simp) (max a.natDegree b.natDegree + maxNatDegree f g)
  rw [one_pow, hc, ← hab, addIdentity_1104, addEqMul_28 γ (le_max_left _ _) (natDegreeBound_3 f g),
    addEqMul_28 γ (le_max_right _ _) (natDegreeBound_2 f g)] at h1
  refine isCoprimeInProof_19 h1 ((impMulNeZeroNe γ h (γ⁻¹ • OnePoint.infty)).imp ?_ ?_) <;>
    intro hvImpl <;>
    exact ((isCoprime_mul_unit_left_left (isUnit_C.2 hc0.isUnit) _ _).2
      (isCoprimeInProof_4 (natDegreeLeD_10 γ _ _) hvImpl)).pow_left

omit [DecidableEq k] in
theorem natDegreeBound_5 (l : OnePoint k) (f g : k[X]) : (elimVAdd l f g).natDegree ≤ maxNatDegree f g := by
  induction l using OnePoint.rec with
  | infty => exact natDegreeBound_3 f g
  | coe v => exact (Polynomial.natDegree_sub_le _ _).trans (max_le (natDegreeBound_2 f g)
      ((natDegree_C_mul_le _ _).trans (natDegreeBound_3 f g)))

theorem stepBoundIdentity_3 (a : ℕ) (b l : OnePoint k) {f g : k[X]} (h : IsCoprime f g) :
    stepBoundInProof_2 a b l (intermediateFieldGt γ (maxNatDegree f g) f) (intermediateFieldGt γ (maxNatDegree f g) g) = stepBoundInProof_2 a (γ • b) l f g := by
  simp only [stepBoundInProof_2, dIdentityEq γ h, subIdentity_78, NatDegreeCMulLeOnePointTheory.iffNatDegreeLinearLe γ (natDegreeBound_5 l f g)]
  by_cases h0 : elimVAdd l f g = 0 <;> simp [h0, vAddIdentity_27 γ b (natDegreeBound_5 l f g)]

theorem powNeZeroEq {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    onePoint_4 (intermediateFieldGt γ (maxNatDegree f g) f) (intermediateFieldGt γ (maxNatDegree f g) g) s = onePoint_4 f g (γ • s) := by
  obtain ⟨c, hc, hvImpl⟩ := cNePow_4 γ s
  rw [matrixIdentityIdentity_3, matrixIdentityIdentity_3, dIdentityEq γ h, hvImpl, hvImpl, aevalAevalIdentity_2 (pow_ne_zero _ hc)]

omit [DecidableEq k] in
theorem aevalAevalEqAlgebraMap (D : ℕ) (a b : k) (f g : k[X]) (s : OnePoint k) :
    val D (C a * g + C b * f) s = a * val D g s + b * val D f s := by
  simp [val, formEqSym, mulEqAlgebraMap]

omit [DecidableEq k] in
theorem natDegreeBound_14 (a b : k) (f g : k[X]) : (C a * g + C b * f).natDegree ≤ maxNatDegree f g :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (natDegreeBound_2 f g))
    ((natDegree_C_mul_le _ _).trans (natDegreeBound_3 f g)))

omit [DecidableEq k] in
theorem addIdentity_241 {f g : k[X]} (h : IsCoprime f g) :
    maxNatDegree (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = maxNatDegree f g :=
  dIdentity_4 (natDegreeBound_14 _ _ f g) (natDegreeBound_14 _ _ f g) (by
    simpa only [aevalAevalEqAlgebraMap] using (addDistinct_6 γ (inftyPushNe h OnePoint.infty).symm).symm)

omit [DecidableEq k] in
theorem isCoprimeInProof_3 {f g : k[X]} (h : IsCoprime f g) :
    IsCoprime (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) := by
  obtain ⟨a, b, hab⟩ := h
  set d := γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0
  have e : C d⁻¹ * (C (γ 0 0) * C (γ 1 1) - C (γ 0 1) * C (γ 1 0)) = 1 := by
    rw [← C_mul, ← C_mul, ← C_sub, ← C_mul, inv_mul_cancel₀ (matrixNeZero_3 γ), C_1]
  refine ⟨C d⁻¹ * (C (γ 0 0) * a - C (γ 0 1) * b), C d⁻¹ * (C (γ 1 1) * b - C (γ 1 0) * a), ?_⟩
  linear_combination (C d⁻¹ * (C (γ 0 0) * C (γ 1 1) - C (γ 0 1) * C (γ 1 0))) * hab + e

theorem cNeAdd (l : OnePoint k) (f g : k[X]) : ∃ c : k, c ≠ 0 ∧
    elimVAdd (γ • l) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = C c * elimVAdd l f g := by
  obtain ⟨c, hc, h⟩ := cNeMul_3 γ l
  have := algebraMapIdentity_282 γ 1 (natDegreeNeEval (γ • l)) g f
  rw [h, mulEqAlgebraMap] at this
  simp only [Polynomial.algebraMap_eq] at this
  exact ⟨c, hc, by rw [elimVAddIdentity_2, elimVAddIdentity_2]; exact this.symm⟩

theorem stepBoundIdentity (a : ℕ) (b l : OnePoint k) {f g : k[X]} (h : IsCoprime f g) :
    stepBoundInProof_2 a b (γ • l) (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) = stepBoundInProof_2 a b l f g := by
  obtain ⟨c, hc, hl⟩ := cNeAdd γ l f g
  simp [stepBoundInProof_2, addIdentity_241 γ h, hl, vAddIdentity_12 _ _ hc, hc]

theorem addIdentity_192 {f g : k[X]} (h : IsCoprime f g) (s : OnePoint k) :
    onePoint_4 (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) s = γ • onePoint_4 f g s := by
  rw [matrixIdentityIdentity_3, matrixIdentityIdentity_3, addIdentity_241 γ h, aevalAevalEqAlgebraMap, aevalAevalEqAlgebraMap, matrixIdentityIdentity_24 γ (inftyPushNe h s)]

end ArithmeticProofFramework.ResidueGeometry.NatDegreeCMulLeOnePointTheory
