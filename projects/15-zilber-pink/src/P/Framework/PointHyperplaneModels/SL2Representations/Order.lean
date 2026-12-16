module
public import P.Framework.PointHyperplaneModels.SL2Representations.OnePointInfty

@[expose] public section

open Polynomial
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.InjOnInftyTheory

variable {k : Type} [Field k] {ι : Type}

structure mvPowerSeries_2 (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (D : ℕ) (x y : k[X]) : Prop where
  derivationRatFunc_2 : x.natDegree ≤ D
  valueEqZero_14 : y.natDegree ≤ D
  valuationBound_4 : ∀ v ∈ N, AevalNormCondition (b v) D (m v) (elimVAdd (l v) x y)

def elimInProof_115 (l : OnePoint k) (x y : k[X]) : k[X] := l.elim (-y) fun _ => x

private theorem elimVAddEqF_2 (f g : k[X]) : elimVAdd OnePoint.infty f g = f := rfl
private theorem elimVAddEqMul_2 (c : k) (f g : k[X]) : elimVAdd (c : OnePoint k) f g = g - C c * f := rfl

theorem mulIdentity_346 (l : OnePoint k) (c x y : k[X]) : elimVAdd l (c * x) (c * y) = c * elimVAdd l x y := by
  induction l using OnePoint.rec <;> simp [elimVAddEqF_2, elimVAddEqMul_2]
  ring

theorem subIdentity_78 (l : OnePoint k) (x y x' y' : k[X]) :
    elimVAdd l (x - x') (y - y') = elimVAdd l x y - elimVAdd l x' y' := by
  induction l using OnePoint.rec <;> simp [elimVAddEqF_2, elimVAddEqMul_2]
  ring

theorem natDegreeLeD_5 (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (elimVAdd l x y).natDegree ≤ D := by
  induction l using OnePoint.rec
  · simpa [elimVAddEqF_2] using hx
  · exact (natDegree_sub_le _ _).trans (max_le hy ((natDegree_C_mul_le _ _).trans hx))

theorem elimLeD (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (elimInProof_115 l x y).natDegree ≤ D := by
  induction l using OnePoint.rec <;> simpa [elimInProof_115]

theorem intermediateFieldIdentity_4 (l : OnePoint k) (x y x' y' : k[X]) :
    x * y' - y * x' = elimInProof_115 l x y * elimVAdd l x' y' - elimVAdd l x y * elimInProof_115 l x' y' := by
  induction l using OnePoint.rec <;> simp [elimVAddEqF_2, elimVAddEqMul_2, elimInProof_115] <;> ring

variable {m : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' : k[X]}

theorem mulIff_14 {n : ι → ℕ} : NatDegreeElimVAddCondition n N b l D x y ↔ mvPowerSeries_2 (fun v => 2 * n v) N b l D x y :=
  ⟨fun ⟨hx, hy, h⟩ => ⟨hx, hy, fun v hvImpl => (aevalIff_9 (natDegreeLeD_5 _ hx hy)).2 (h v hvImpl)⟩,
    fun h => ⟨h.derivationRatFunc_2, h.valueEqZero_14, fun v hvImpl => (aevalIff_9 (natDegreeLeD_5 _ h.derivationRatFunc_2 h.valueEqZero_14)).1 (h.valuationBound_4 v hvImpl)⟩⟩

theorem mvPowerSeries_2.matrixIdentity_10 (h : mvPowerSeries_2 m N b l D x y) (v : ι) : (elimVAdd (l v) x y).natDegree ≤ D :=
  natDegreeLeD_5 _ h.derivationRatFunc_2 h.valueEqZero_14

theorem mvPowerSeries_2.mul {m' : ι → ℕ} (h : mvPowerSeries_2 m N b l D x y) {E : ℕ} {c : k[X]} (hc : c.natDegree ≤ E) {e : ι → ℕ}
    (he : ∀ v ∈ N, AevalNormCondition (b v) E (e v) c) (hm : ∀ v ∈ N, m' v ≤ e v + m v) :
    mvPowerSeries_2 m' N b l (E + D) (c * x) (c * y) :=
  ⟨natDegree_mul_le_of_le hc h.derivationRatFunc_2, natDegree_mul_le_of_le hc h.valueEqZero_14, fun v hvImpl => by
    rw [mulIdentity_346]
    exact (AevalNormCondition.mul hc (h.matrixIdentity_10 v) (he v hvImpl) (h.valuationBound_4 v hvImpl)).mono (hm v hvImpl)⟩

theorem mvPowerSeries_2.polynomialNatAbs (h : mvPowerSeries_2 m N b l D x y) (a : k) : mvPowerSeries_2 m N b l D (C a * x) (C a * y) :=
  ⟨(natDegree_C_mul_le _ _).trans h.derivationRatFunc_2, (natDegree_C_mul_le _ _).trans h.valueEqZero_14, fun v hvImpl => by
    rw [mulIdentity_346]
    exact AevalNormCondition.polynomialNatAbs a (h.valuationBound_4 v hvImpl)⟩

theorem mvPowerSeries_2.intermediateFieldGt (h : mvPowerSeries_2 m N b l D x y) (h' : mvPowerSeries_2 m N b l D x' y') : mvPowerSeries_2 m N b l D (x - x') (y - y') :=
  ⟨(natDegree_sub_le _ _).trans (max_le h.derivationRatFunc_2 h'.derivationRatFunc_2), (natDegree_sub_le _ _).trans (max_le h.valueEqZero_14 h'.valueEqZero_14),
    fun v hvImpl => by rw [subIdentity_78]; exact AevalNormCondition.intermediateFieldGt (h.valuationBound_4 v hvImpl) (h'.valuationBound_4 v hvImpl)⟩

theorem mvPowerSeries_2.addEqNatDegree (hb : Set.InjOn b N) (h : mvPowerSeries_2 m N b l D x y) (h' : mvPowerSeries_2 m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∃ (e : ℕ) (r : k[X]), D + D' = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧
      x * y' - y * x' = onePoint_17 m N b * r := by
  refine dEqNatDegree_2 m b N hb hd ((natDegree_sub_le _ _).trans
    (max_le (natDegree_mul_le_of_le h.derivationRatFunc_2 h'.valueEqZero_14) (natDegree_mul_le_of_le h.valueEqZero_14 h'.derivationRatFunc_2))) fun v hvImpl => ?_
  rw [intermediateFieldIdentity_4 (l v) x y x' y']
  exact AevalNormCondition.intermediateFieldGt ((AevalNormCondition.mul (elimLeD _ h.derivationRatFunc_2 h.valueEqZero_14) (h'.matrixIdentity_10 v) (onePoint_18 _ _ _) (h'.valuationBound_4 v hvImpl)).mono (by omega))
    ((AevalNormCondition.mul (h.matrixIdentity_10 v) (elimLeD _ h'.derivationRatFunc_2 h'.valueEqZero_14) (h.valuationBound_4 v hvImpl) (onePoint_18 _ _ _)).mono (by omega))

theorem mvPowerSeries_2.infinitePlaceLeLogHeight (hb : Set.InjOn b N) (h : mvPowerSeries_2 m N b l D x y) (h' : mvPowerSeries_2 m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∑ v ∈ N, m v ≤ D + D' := by
  obtain ⟨e, _, he, -⟩ := h.addEqNatDegree hb h' hd
  omega

section Step
variable [DecidableEq ι] {v : ι}

theorem mvPowerSeries_2.totalDegreeInProof (h : mvPowerSeries_2 m N b l D x y) (hvImpl : AevalNormCondition (b v) D (m v + 1) (elimVAdd (l v) x y)) :
    mvPowerSeries_2 (m + Pi.single v 1) N b l D x y :=
  ⟨h.derivationRatFunc_2, h.valueEqZero_14, fun w hw => by
    rcases eq_or_ne w v with rfl | hNeInProof
    · simpa using hvImpl
    · simpa [hNeInProof] using h.valuationBound_4 w hw⟩

theorem mvPowerSeries_2.coeffEqConstantCoeff_4 (h : mvPowerSeries_2 m N b l D x y) (v : ι) :
    mvPowerSeries_2 (m + Pi.single v 1) N b l (1 + D) (natDegreeNeEval (b v) * x) (natDegreeNeEval (b v) * y) :=
  h.mul (natDegreeLeOne_3 _) (e := Pi.single v 1) (fun w _ => by
    rcases eq_or_ne w v with rfl | hNeInProof
    · simpa using onePoint_25 (b w) 1
    · simpa [hNeInProof] using onePoint_18 (b w) 1 (natDegreeNeEval (b v))) fun w _ => (add_comm (m w) _).le

theorem mvPowerSeries_2.polynomialIdentity_2 (h : mvPowerSeries_2 m N b l D x y) (h' : mvPowerSeries_2 m N b l D' x' y') (hD : D ≤ D') (hd : x * y' - y * x' ≠ 0)
    (hvImpl : v ∈ N) : ∃ (E E' : ℕ) (z w z' w' : k[X]), E + E' = D + D' + 1 ∧ mvPowerSeries_2 (m + Pi.single v 1) N b l E z w ∧
      mvPowerSeries_2 (m + Pi.single v 1) N b l E' z' w' ∧ z * w' - w * z' ≠ 0 := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hD
  have hl : natDegreeNeEval (b v) ≠ 0 := (monicInProof_12 _).ne_zero
  by_cases hp : AevalNormCondition (b v) D (m v + 1) (elimVAdd (l v) x y)
  · exact ⟨D, 1 + (e + D), x, y, _, _, by omega, h.totalDegreeInProof hp, h'.coeffEqConstantCoeff_4 v,
      fun h0 => mul_ne_zero hl hd (by linear_combination h0)⟩
  have hu := h.mul (natDegreeLeE (b v) e) (fun _ _ => onePoint_18 _ _ _) fun _ _ => (zero_add _).ge
  have hn : ¬ AevalNormCondition (b v) (e + D) (m v + 1) (elimVAdd (l v) (elimOnePoint (b v) e * x) (elimOnePoint (b v) e * y)) := by
    rwa [AevalNormCondition, mulIdentity_346, locInProof_23 _ (natDegreeLeE _ _) (h.matrixIdentity_10 v), detLogEqOne, one_mul]
  obtain ⟨a, ha⟩ := AevalNormCondition.existsCoeffHp (hu.valuationBound_4 v hvImpl) (h'.valuationBound_4 v hvImpl) hn
  refine ⟨1 + D, e + D, _, _, _, _, by omega, h.coeffEqConstantCoeff_4 v, (h'.intermediateFieldGt (hu.polynomialNatAbs a)).totalDegreeInProof ?_,
    fun h0 => mul_ne_zero hl hd (by linear_combination h0)⟩
  rwa [subIdentity_78, mulIdentity_346]

end Step

theorem mvPowerSeries_2.order (h : mvPowerSeries_2 m N b l D x y) (h' : mvPowerSeries_2 m N b l D' x' y') (hd : x * y' - y * x' ≠ 0) :
    ∃ (E E' : ℕ) (z w z' w' : k[X]), E ≤ E' ∧ E + E' = D + D' ∧ mvPowerSeries_2 m N b l E z w ∧ mvPowerSeries_2 m N b l E' z' w' ∧
      z * w' - w * z' ≠ 0 := by
  rcases le_total D D' with hD | hD
  · exact ⟨D, D', x, y, x', y', hD, rfl, h, h', hd⟩
  · exact ⟨D', D, x', y', x, y, hD, add_comm _ _, h', h, fun h0 => hd (by linear_combination -h0)⟩

theorem algebraMapEqMatrixDependent (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ mvPowerSeries_2 m N b l D x y ∧ mvPowerSeries_2 m N b l D' x' y' ∧
      x * y' - y * x' ≠ 0 := by
  classical
  obtain ⟨s, hs⟩ : ∃ s, ∑ v ∈ N, m v = s := ⟨_, rfl⟩
  induction s generalizing m with
  | zero =>
    have h0 (x y : k[X]) (hx : x.natDegree ≤ 0) (hy : y.natDegree ≤ 0) : mvPowerSeries_2 m N b l 0 x y :=
      ⟨hx, hy, fun v hvImpl => by rw [Finset.sum_eq_zero_iff.1 hs v hvImpl]; exact onePoint_18 _ _ _⟩
    exact ⟨0, 0, 1, 0, 0, 1, le_rfl, hs.symm, h0 _ _ (by simp) (by simp), h0 _ _ (by simp) (by simp), by simp⟩
  | succ s ih =>
    obtain ⟨v, hvImpl, hm⟩ : ∃ v ∈ N, m v ≠ 0 := by
      by_contra! H
      rw [Finset.sum_eq_zero H] at hs
      omega
    obtain ⟨m, rfl⟩ : ∃ m₀, m = m₀ + Pi.single v 1 := ⟨Function.update m v (m v - 1), funext fun w => by
      rcases eq_or_ne w v with rfl | hw
      · simp
        omega
      · simp [hw]⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', hvImpl, ite_true] at hs ⊢
    obtain ⟨D, D', x, y, x', y', hD, hDs, h, h', hd⟩ := ih m (by omega)
    obtain ⟨E, E', z, w, z', w', hE, hz, hz', distMvPolynomial⟩ := h.polynomialIdentity_2 h' hD hd hvImpl
    obtain ⟨F, F', p, q, p', q', hF, hFE, hp, hp', hpd⟩ := hz.order hz' distMvPolynomial
    exact ⟨F, F', p, q, p', q', hF, by omega, hp, hp', hpd⟩

theorem submoduleEqLinearMap (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (hb : Set.InjOn b N) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ mvPowerSeries_2 m N b l D x y ∧ mvPowerSeries_2 m N b l D' x' y' ∧
      x * y' - y * x' = onePoint_17 m N b := by
  obtain ⟨D, D', x, y, x', y', hD, hs, h, h', hd⟩ := algebraMapEqMatrixDependent m N b l
  obtain ⟨e, r, he, hr, hw⟩ := h.addEqNatDegree hb h' hd
  obtain rfl : e = 0 := by omega
  rw [eq_C_of_natDegree_le_zero hr] at hw
  have hc : r.coeff 0 ≠ 0 := fun h0 => hd (by rw [hw, h0, C_0, mul_zero])
  have hC : C (r.coeff 0)⁻¹ * C (r.coeff 0) = 1 := by rw [← C_mul, inv_mul_cancel₀ hc, C_1]
  exact ⟨D, D', _, _, x', y', hD, hs, h.polynomialNatAbs (r.coeff 0)⁻¹, h',
    by linear_combination C (r.coeff 0)⁻¹ * hw + onePoint_17 m N b * hC⟩

end ArithmeticProofFramework.ResidueGeometry.InjOnInftyTheory
