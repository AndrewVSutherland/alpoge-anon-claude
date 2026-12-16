import P.DiophantineApplications.DirectionalValuations.Local

noncomputable section

namespace Arithmetic.FourTermEighthPowers

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField

namespace mulLeOne_8

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem algebraMapEqOne_2 {u : Valuation F Γ} (hu : PlaceImpl K u) {c : K} (hc : c ≠ 0) :
    u (algebraMap K F c) = 1 := by
  have h0 : u (algebraMap K F c) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (map_ne_zero _).2 hc
  have hl := hu.1 (algebraMap K F c)
  have ho := hu.2 c
  obtain ⟨g, hg⟩ := WithZero.ne_zero_iff_exists.mp h0
  rw [← hg] at hl ho ⊢
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_inj]
  have h2 : ofLex (Multiplicative.toAdd g) = 0 := Prod.ext hl (by simpa using ho)
  have h3 : Multiplicative.toAdd g = 0 := by simpa using congrArg toLex h2
  simpa using congrArg Multiplicative.ofAdd h3

theorem oneBound_134 [CharZero K] {u : Valuation F Γ} (hu : PlaceImpl K u) {n : ℕ} (hn : n ≠ 0) :
    u (n : F) = 1 := by
  rw [← map_natCast (algebraMap K F)]
  exact algebraMapEqOne_2 hu (Nat.cast_ne_zero.2 hn)

variable (D : Derivation K F F)

theorem algebraMapIdentity_635 (c : K) (x : F) : D (algebraMap K F c * x) = algebraMap K F c * D x := by
  rw [Derivation.leibniz, D.map_algebraMap, smul_zero, add_zero, smul_eq_mul]

theorem powIdentity_1218 (x : F) : D (x ^ 8) = 8 * x ^ 7 * D x := by
  rw [Derivation.leibniz_pow]; simp [nsmul_eq_mul, smul_eq_mul]; ring

theorem powIdentity_531 (x : F) : D (x ^ 5) = 5 * x ^ 4 * D x := by
  rw [Derivation.leibniz_pow]; simp [nsmul_eq_mul, smul_eq_mul]; ring

theorem mulEqHasAntidiagonal (x y : F) : D (x * y) = x * D y + y * D x := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

theorem iooEqMul (hF : PairSpaceCondition D) {x y : F} (hx : x ≠ 0) (h : x * D y = y * D x) :
    ∃ r : K, y = algebraMap K F r * x := by
  have hD : D (y / x) = 0 := by
    have e : y = y / x * x := by field_simp
    have e2 := congrArg D e
    rw [mulEqHasAntidiagonal] at e2
    have : x * (y / x * D x + x * D (y / x) - D y) = 0 := by rw [← e2]; ring
    have e3Impl : x * (y / x) = y := by field_simp
    have h5 : x * x * D (y / x) = 0 := by linear_combination this + h - D x * e3Impl
    simpa [hx] using h5
  obtain ⟨r, hr⟩ := hF.ker _ hD
  exact ⟨r, by rw [← hr]; field_simp⟩

theorem charZeroInProof_6 [CharZero K] : CharZero F :=
  charZero_of_injective_algebraMap (algebraMap K F).injective

theorem aLeOne_2 {a b : Γ} (hb : b ≠ 0) (h : b * a ≤ b) : a ≤ 1 :=
  calc a = b⁻¹ * (b * a) := by rw [inv_mul_cancel_left₀ hb]
    _ ≤ b⁻¹ * b := mul_le_mul_of_nonneg_left h zero_le
    _ = 1 := inv_mul_cancel₀ hb

def existsMatrixTrace (g : K) (x y z : F) : F := (x * D y - y * D x) / (algebraMap K F g * z ^ 7)


theorem algebraMapEqZero_39 [CharZero K] {α β γ : K} {x y z : F}
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    algebraMap K F α * x ^ 7 * D x + algebraMap K F β * y ^ 7 * D y
      + algebraMap K F γ * z ^ 7 * D z = 0 := by
  have := charZeroInProof_6 (K := K) (F := F)
  have h1 := congrArg D h
  rw [map_zero, map_add, map_add, algebraMapIdentity_635, algebraMapIdentity_635, algebraMapIdentity_635, powIdentity_1218, powIdentity_1218, powIdentity_1218] at h1
  have h8Impl : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h8Impl
  linear_combination h1

theorem unfoldDivEqDivIffEq [CharZero K] {α β γ : K} (hα : α ≠ 0) (hγ : γ ≠ 0) {x y z : F} (hx : x ≠ 0)
    (hz : z ≠ 0)
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    existsMatrixTrace D γ x y z = existsMatrixTrace D α y z x := by
  have e1 := algebraMapEqZero_39 D h
  unfold existsMatrixTrace
  rw [div_eq_div_iff (mul_ne_zero ((map_ne_zero _).2 hγ) (pow_ne_zero _ hz))
    (mul_ne_zero ((map_ne_zero _).2 hα) (pow_ne_zero _ hx))]
  linear_combination (-y) * e1 + D y * h

theorem algebraMapEqZero_40 {α β γ : K} {x y z : F}
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 + algebraMap K F α * x ^ 8 = 0 := by
  linear_combination h

theorem mulEqPow_84 (g : K) {h : F} (hh : h ≠ 0) (x y z : F) :
    existsMatrixTrace D g (h * x) (h * y) (h * z) = existsMatrixTrace D g x y z / h ^ 5 := by
  unfold existsMatrixTrace
  rw [mulEqHasAntidiagonal, mulEqHasAntidiagonal]
  have e : h * x * (h * D y + y * D h) - h * y * (h * D x + x * D h)
      = h ^ 2 * (x * D y - y * D x) := by ring
  rw [e, mul_pow]
  field_simp

theorem lamBound_34 {u : Valuation F Γ} (hu : PlaceImpl K u) (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1)
    {g : K} (hg : g ≠ 0) {x y : F} (hx : u x ≤ 1) (hy : u y ≤ 1) : u (existsMatrixTrace D g x y 1) ≤ 1 := by
  unfold existsMatrixTrace
  rw [one_pow, mul_one, map_div₀, algebraMapEqOne_2 hu hg, div_one]
  apply Valuation.map_sub_le
  · rw [map_mul]; exact mul_le_one' hx (hreg y hy)
  · rw [map_mul]; exact mul_le_one' hy (hreg x hx)

theorem powBoundInProof_1172 {u : Valuation F Γ} (hu : PlaceImpl K u) (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1)
    {γ : K} (hγ : γ ≠ 0) {x y z : F} (hz : z ≠ 0) (hxz : u x ≤ u z) (hyz : u y ≤ u z) :
    u (existsMatrixTrace D γ x y z * x ^ 5) ≤ 1 ∧ u (existsMatrixTrace D γ x y z * y ^ 5) ≤ 1 ∧
      u (existsMatrixTrace D γ x y z * z ^ 5) ≤ 1 := by
  have hDistLeO : u z ≠ 0 := (Valuation.ne_zero_iff u).2 hz
  obtain ⟨x', rfl⟩ : ∃ x', x = z * x' := ⟨x / z, by field_simp⟩
  obtain ⟨y', rfl⟩ : ∃ y', y = z * y' := ⟨y / z, by field_simp⟩
  have hx1 : u x' ≤ 1 := aLeOne_2 hDistLeO (by rw [← map_mul]; exact hxz)
  have hy1 : u y' ≤ 1 := aLeOne_2 hDistLeO (by rw [← map_mul]; exact hyz)
  have maxWronskianRatio : existsMatrixTrace D γ (z * x') (z * y') z = existsMatrixTrace D γ x' y' 1 / z ^ 5 := by
    rw [← mulEqPow_84 D γ hz, mul_one]
  have hp := lamBound_34 D hu hreg hγ hx1 hy1
  have e5 : ∀ a c : F, a / z ^ 5 * (z * c) ^ 5 = a * c ^ 5 := by
    intro a c; rw [mul_pow]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · rw [maxWronskianRatio, e5, map_mul, map_pow]
    exact mul_le_one' hp (pow_le_one' hx1 _)
  · rw [maxWronskianRatio, e5, map_mul, map_pow]
    exact mul_le_one' hp (pow_le_one' hy1 _)
  · rw [maxWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero _ hz)]
    exact hp

theorem powBoundInProof_1249 [CharZero K] {u : Valuation F Γ} (hu : PlaceImpl K u)
    (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) {α β γ : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    u (existsMatrixTrace D γ x y z * x ^ 5) ≤ 1 ∧ u (existsMatrixTrace D γ x y z * y ^ 5) ≤ 1 ∧
      u (existsMatrixTrace D γ x y z * z ^ 5) ≤ 1 := by
  have c1 := unfoldDivEqDivIffEq D hα hγ hx hz h
  have c2 := unfoldDivEqDivIffEq D hβ hα hy hx (algebraMapEqZero_40 h)
  rcases le_total (u x) (u z) with hxz | hzx
  · rcases le_total (u y) (u z) with hyz | hzy
    · exact powBoundInProof_1172 D hu hreg hγ hz hxz hyz
    · have := powBoundInProof_1172 D hu hreg hβ hy hzy (hxz.trans hzy) (x := z) (y := x) (z := y)
      rw [c1, c2]; exact ⟨this.2.1, this.2.2, this.1⟩
  · rcases le_total (u y) (u x) with hyx | hxy
    · have := powBoundInProof_1172 D hu hreg hα hx hyx hzx (x := y) (y := z) (z := x)
      rw [c1]; exact ⟨this.2.2, this.1, this.2.1⟩
    · have := powBoundInProof_1172 D hu hreg hβ hy (hzx.trans hxy) hxy (x := z) (y := x) (z := y)
      rw [c1, c2]; exact ⟨this.2.1, this.2.2, this.1⟩

theorem aevalIdentity_8 [CharZero K] (hF : PairSpaceCondition D) {α β γ : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    {x y z : F} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (h : algebraMap K F α * x ^ 8 + algebraMap K F β * y ^ 8 + algebraMap K F γ * z ^ 8 = 0) :
    x * D y = y * D x ∧ y * D z = z * D y := by
  have := charZeroInProof_6 (K := K) (F := F)
  have key : existsMatrixTrace D γ x y z = 0 := by
    by_contra hNeInProof
    obtain ⟨k1Impl, hk1Impl⟩ := hF.const (existsMatrixTrace D γ x y z * x ^ 5)
      (fun u hu => (powBoundInProof_1249 D hu (hF.reg u hu) hα hβ hγ hx hy hz h).1)
    obtain ⟨k2Impl, hk2Impl⟩ := hF.const (existsMatrixTrace D γ x y z * y ^ 5)
      (fun u hu => (powBoundInProof_1249 D hu (hF.reg u hu) hα hβ hγ hx hy hz h).2.1)
    have e : algebraMap K F k1Impl * y ^ 5 = algebraMap K F k2Impl * x ^ 5 := by
      rw [← hk1Impl, ← hk2Impl]; ring
    have e' := congrArg D e
    rw [algebraMapIdentity_635, algebraMapIdentity_635, powIdentity_531, powIdentity_531] at e'
    have hk : algebraMap K F k1Impl ≠ 0 := by
      rw [← hk1Impl]; exact mul_ne_zero hNeInProof (pow_ne_zero _ hx)
    have h0 : (5 : F) * algebraMap K F k1Impl * y ^ 4 * (x * D y - y * D x) = 0 := by
      linear_combination x * e' - 5 * D x * e
    have h1 : x * D y - y * D x = 0 := by
      simpa [hk, hy] using h0
    exact hNeInProof (by unfold existsMatrixTrace; rw [h1, zero_div])
  have hd : ∀ (g : K) (a b c : F), g ≠ 0 → c ≠ 0 → existsMatrixTrace D g a b c = 0 → a * D b = b * D a := by
    intro g a b c hg hc hp
    unfold existsMatrixTrace at hp
    rw [div_eq_zero_iff, or_iff_left (mul_ne_zero ((map_ne_zero _).2 hg) (pow_ne_zero _ hc))] at hp
    exact sub_eq_zero.1 hp
  exact ⟨hd γ x y z hγ hz key, hd α y z x hα hx (by rw [← unfoldDivEqDivIffEq D hα hγ hx hz h]; exact key)⟩

def U (c : Fin 4 → K) (a : Fin 4 → F) (i : Fin 4) : F := algebraMap K F (c i) * a i ^ 8

theorem sMemEval [CharZero K] (hF : PairSpaceCondition D) (c : Fin 4 → K) (a : Fin 4 → F)
    (hc : ∀ i, c i ≠ 0 ∧ a i ≠ 0) (hoff : ∀ i j, i ≠ j → U c a i + U c a j ≠ 0)
    {i j k l : Fin 4} (hij : i ≠ j) (hcov : ∀ p, p = i ∨ p = j ∨ p = k ∨ p = l)
    (hsum : U c a i + U c a j + U c a k + U c a l = 0) (hplImpl : coordinateWronskian D a i j = 0) :
    ∀ p q, coordinateWronskian D a p q = 0 := by
  unfold coordinateWronskian at hplImpl
  obtain ⟨r, hr⟩ := iooEqMul D hF (hc i).2 (sub_eq_zero.1 hplImpl)
  have hNeInProof : c i + c j * r ^ 8 ≠ 0 := by
    intro h0
    apply hoff i j hij
    unfold U
    rw [hr, show c i = -(c j * r ^ 8) by linear_combination h0]
    simp only [map_neg, map_mul, map_pow]; ring
  have h3 : algebraMap K F (c i + c j * r ^ 8) * a i ^ 8 + algebraMap K F (c k) * a k ^ 8
      + algebraMap K F (c l) * a l ^ 8 = 0 := by
    unfold U at hsum
    rw [hr] at hsum
    simp only [map_add, map_mul, map_pow] at hsum ⊢
    linear_combination hsum
  have t1 := aevalIdentity_8 D hF hNeInProof (hc k).1 (hc l).1 (hc i).2 (hc k).2 (hc l).2 h3
  have t2 := aevalIdentity_8 D hF (hc l).1 hNeInProof (hc k).1 (hc l).2 (hc i).2 (hc k).2
    (by linear_combination h3)
  have hallImpl : ∀ p, a i * D (a p) = a p * D (a i) := by
    intro p
    rcases hcov p with rfl | rfl | rfl | rfl
    · rfl
    · rw [hr, algebraMapIdentity_635]; ring
    · exact t1.1
    · exact t2.1.symm
  intro p q
  unfold coordinateWronskian
  have h5 : a i * (a p * D (a q) - a q * D (a p)) = 0 := by
    linear_combination a p * hallImpl q - a q * hallImpl p
  simpa [(hc i).2] using h5

theorem valueEqZero_1000 [CharZero K] (hF : PairSpaceCondition D) (c : Fin 4 → K) (a : Fin 4 → F)
    (hc : ∀ i, c i ≠ 0 ∧ a i ≠ 0) (hoff : ∀ i j, i ≠ j → U c a i + U c a j ≠ 0)
    (hsum : ∑ i, U c a i = 0) {i j : Fin 4} (hij : i ≠ j) (hplImpl : coordinateWronskian D a i j = 0) :
    ∀ p q, coordinateWronskian D a p q = 0 := by
  rw [Fin.sum_univ_four] at hsum
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hplImpl hij ⊢ <;>
  first
    | exact absurd rfl hij
    | exact sMemEval D hF c a hc hoff (k := 0) (l := 1) (by decide) (by decide)
        (by linear_combination hsum) hplImpl
    | exact sMemEval D hF c a hc hoff (k := 0) (l := 2) (by decide) (by decide)
        (by linear_combination hsum) hplImpl
    | exact sMemEval D hF c a hc hoff (k := 0) (l := 3) (by decide) (by decide)
        (by linear_combination hsum) hplImpl
    | exact sMemEval D hF c a hc hoff (k := 1) (l := 2) (by decide) (by decide)
        (by linear_combination hsum) hplImpl
    | exact sMemEval D hF c a hc hoff (k := 1) (l := 3) (by decide) (by decide)
        (by linear_combination hsum) hplImpl
    | exact sMemEval D hF c a hc hoff (k := 2) (l := 3) (by decide) (by decide)
        (by linear_combination hsum) hplImpl

def pderivDivisibility (x y z : F) : F :=
  x * (D y * D (D z) - D z * D (D y)) - y * (D x * D (D z) - D z * D (D x)) +
    z * (D x * D (D y) - D y * D (D x))

def pairEqBase (t : F) : F := t * D t

def pairEqInt (t : F) : F := 7 * D t ^ 2 + t * D (D t)

def instValuationSubringMax (x y z : F) : F :=
  x ^ 2 * (pairEqBase D y * pairEqInt D z - pairEqBase D z * pairEqInt D y) - y ^ 2 * (pairEqBase D x * pairEqInt D z - pairEqBase D z * pairEqInt D x) +
    z ^ 2 * (pairEqBase D x * pairEqInt D y - pairEqBase D y * pairEqInt D x)

theorem powIdentity_1000 (x : F) : D (x ^ 7) = 7 * x ^ 6 * D x := by
  rw [Derivation.leibniz_pow]; simp [nsmul_eq_mul, smul_eq_mul]; ring

theorem algebraMapIdentity_345 (c : K) (x : F) :
    D (algebraMap K F c * x ^ 8) = algebraMap K F (8 * c) * (x ^ 7 * D x) := by
  rw [algebraMapIdentity_635, powIdentity_1218, map_mul, map_ofNat]; ring

theorem algebraMapIdentity_379 (c : K) (x : F) : D (algebraMap K F (8 * c) * (x ^ 7 * D x)) =
    algebraMap K F (8 * c) * (x ^ 7 * D (D x) + D x * (7 * x ^ 6 * D x)) := by
  rw [algebraMapIdentity_635, mulEqHasAntidiagonal, powIdentity_1000]

theorem pderivDivisibilityEqAlgebraMap_2 (ofRealIdentity subIffAsIdeal zeroLocusGt : K) (x y z : F) :
    pderivDivisibility D (algebraMap K F ofRealIdentity * x ^ 8) (algebraMap K F subIffAsIdeal * y ^ 8) (algebraMap K F zeroLocusGt * z ^ 8) =
      64 * algebraMap K F (ofRealIdentity * subIffAsIdeal * zeroLocusGt) * (x * y * z) ^ 6 * instValuationSubringMax D x y z := by
  unfold pderivDivisibility instValuationSubringMax pairEqBase pairEqInt
  rw [algebraMapIdentity_345, algebraMapIdentity_345, algebraMapIdentity_345, algebraMapIdentity_379, algebraMapIdentity_379, algebraMapIdentity_379]
  simp only [map_mul, map_ofNat]
  ring

theorem pderivDivisibilityIdentity_10 (x0 x1 x2Impl powBoundInProof_2 : F) (h : x0 + x1 + x2Impl + powBoundInProof_2 = 0) :
    pderivDivisibility D x0 x1 powBoundInProof_2 = -pderivDivisibility D x0 x1 x2Impl ∧ pderivDivisibility D x0 x2Impl powBoundInProof_2 = pderivDivisibility D x0 x1 x2Impl ∧
      pderivDivisibility D x1 x2Impl powBoundInProof_2 = -pderivDivisibility D x0 x1 x2Impl := by
  rw [show powBoundInProof_2 = -(x0 + x1 + x2Impl) by linear_combination h]
  unfold pderivDivisibility
  simp only [map_neg, map_add]
  refine ⟨by ring, by ring, by ring⟩

theorem mulEqPow_58 (h x y z : F) : instValuationSubringMax D (h * x) (h * y) (h * z) = h ^ 6 * instValuationSubringMax D x y z := by
  unfold instValuationSubringMax pairEqBase pairEqInt
  simp only [mulEqHasAntidiagonal, map_add]
  ring

theorem powIdentity_628 (x y z : F) : instValuationSubringMax D x y z =
    x ^ 2 * (pairEqBase D y * pairEqInt D z) + -(x ^ 2 * (pairEqBase D z * pairEqInt D y)) + -(y ^ 2 * (pairEqBase D x * pairEqInt D z)) +
      y ^ 2 * (pairEqBase D z * pairEqInt D x) + z ^ 2 * (pairEqBase D x * pairEqInt D y) + -(z ^ 2 * (pairEqBase D y * pairEqInt D x)) := by
  unfold instValuationSubringMax; ring

theorem addLeM (u : Valuation F Γ) {M : Γ} (t1 t2 t3Impl univPiFinset ltOfLeOfNeSubAddCancel powBoundInProof_10 : F) (h1 : u t1 ≤ M)
    (h2 : u t2 ≤ M) (h3 : u t3Impl ≤ M) (h4 : u univPiFinset ≤ M) (h5 : u ltOfLeOfNeSubAddCancel ≤ M) (h6Impl : u powBoundInProof_10 ≤ M) :
    u (t1 + -t2 + -t3Impl + univPiFinset + ltOfLeOfNeSubAddCancel + -powBoundInProof_10) ≤ M := by
  rw [← Valuation.map_neg u t2, ← Valuation.map_neg u t3Impl, ← Valuation.map_neg u powBoundInProof_10] at *
  exact u.map_add_le (u.map_add_le (u.map_add_le (u.map_add_le (u.map_add_le h1 h2) h3) h4) h5) h6Impl

theorem addLtM_3 (u : Valuation F Γ) {M : Γ} (t1 t2 t3Impl univPiFinset ltOfLeOfNeSubAddCancel powBoundInProof_10 : F) (h1 : u t1 < M)
    (h2 : u t2 < M) (h3 : u t3Impl < M) (h4 : u univPiFinset < M) (h5 : u ltOfLeOfNeSubAddCancel < M) (h6Impl : u powBoundInProof_10 < M) :
    u (t1 + -t2 + -t3Impl + univPiFinset + ltOfLeOfNeSubAddCancel + -powBoundInProof_10) < M := by
  rw [← Valuation.map_neg u t2, ← Valuation.map_neg u t3Impl, ← Valuation.map_neg u powBoundInProof_10] at *
  exact u.map_add_lt (u.map_add_lt (u.map_add_lt (u.map_add_lt (u.map_add_lt h1 h2) h3) h4) h5) h6Impl

theorem depBound_2 [CharZero K] {u : Valuation F Γ} (hu : PlaceImpl K u)
    (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) {p q r : F} (hp : u p ≤ 1) (hr : u r ≤ 1) :
    u (p ^ 2 * (pairEqBase D q * pairEqInt D r)) ≤ u p * (u q * u (D q)) := by
  have h2 : u (pairEqInt D r) ≤ 1 := by
    unfold pairEqInt
    apply u.map_add_le
    · have h7 : u (7 : F) = 1 := by
        have := oneBound_134 hu (n := 7) (by norm_num); simpa using this
      rw [map_mul, h7, one_mul, map_pow]
      exact pow_le_one' (hreg r hr) _
    · rw [map_mul]; exact mul_le_one' hr (hreg _ (hreg r hr))
  rw [map_mul, map_mul, map_pow]
  unfold pairEqBase
  rw [map_mul]
  calc u p ^ 2 * (u q * u (D q) * u (pairEqInt D r)) ≤ u p * (u q * u (D q) * 1) := by
        apply mul_le_mul' _ (mul_le_mul_of_nonneg_left h2 zero_le)
        rw [sq]; exact mul_le_of_le_one_right' hp
    _ = u p * (u q * u (D q)) := by rw [mul_one]

theorem mBound_49 [CharZero K] {u : Valuation F Γ} (hu : PlaceImpl K u)
    (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) {x y z : F} (hx : u x ≤ 1) (hy : u y ≤ 1)
    (hz : u z ≤ 1) {M : Γ} (h1 : u x * (u y * u (D y)) ≤ M) (h2 : u x * (u z * u (D z)) ≤ M)
    (h3 : u y * (u x * u (D x)) ≤ M) (h4 : u y * (u z * u (D z)) ≤ M)
    (h5 : u z * (u x * u (D x)) ≤ M) (h6Impl : u z * (u y * u (D y)) ≤ M) : u (instValuationSubringMax D x y z) ≤ M := by
  rw [powIdentity_628]
  exact addLeM u _ _ _ _ _ _ ((depBound_2 D hu hreg hx hz).trans h1)
    ((depBound_2 D hu hreg hx hy).trans h2) ((depBound_2 D hu hreg hy hz).trans h3)
    ((depBound_2 D hu hreg hy hx).trans h4) ((depBound_2 D hu hreg hz hy).trans h5)
    ((depBound_2 D hu hreg hz hx).trans h6Impl)

theorem mStrictBound_3 [CharZero K] {u : Valuation F Γ} (hu : PlaceImpl K u)
    (hreg : ∀ g, u g ≤ 1 → u (D g) ≤ 1) {x y z : F} (hx : u x ≤ 1) (hy : u y ≤ 1)
    (hz : u z ≤ 1) {M : Γ} (h1 : u x * (u y * u (D y)) < M) (h2 : u x * (u z * u (D z)) < M)
    (h3 : u y * (u x * u (D x)) < M) (h4 : u y * (u z * u (D z)) < M)
    (h5 : u z * (u x * u (D x)) < M) (h6Impl : u z * (u y * u (D y)) < M) : u (instValuationSubringMax D x y z) < M := by
  rw [powIdentity_628]
  exact addLtM_3 u _ _ _ _ _ _ ((depBound_2 D hu hreg hx hz).trans_lt h1)
    ((depBound_2 D hu hreg hx hy).trans_lt h2) ((depBound_2 D hu hreg hy hz).trans_lt h3)
    ((depBound_2 D hu hreg hy hx).trans_lt h4) ((depBound_2 D hu hreg hz hy).trans_lt h5)
    ((depBound_2 D hu hreg hz hx).trans_lt h6Impl)

theorem mulLtOne_26 {a b : Γ} (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left hb (zero_le (a := a))) ha

theorem mulLtOne_9 {a b : Γ} (ha : a ≤ 1) (hb : b < 1) : a * b < 1 := by
  rw [mul_comm]; exact mulLtOne_26 hb ha

theorem pderivDivisibilityIdentity_6 (h x y z : F) : pderivDivisibility D (h * x) (h * y) (h * z) = h ^ 3 * pderivDivisibility D x y z := by
  unfold pderivDivisibility
  simp only [mulEqHasAntidiagonal, map_add]
  ring

theorem mvPolynomialEqZero (hF : PairSpaceCondition D) {x y z : F} (hx : x ≠ 0) (hw : pderivDivisibility D x y z = 0) :
    (∃ l : K, y = algebraMap K F l * x) ∨
      ∃ k m : K, z = algebraMap K F k * y + algebraMap K F m * x := by
  set v1 := y / x
  set v2 := z / x
  have eyImpl : y = x * v1 := by simp only [v1]; field_simp
  have ez : z = x * v2 := by simp only [v2]; field_simp
  have hw2Impl : D v1 * D (D v2) - D v2 * D (D v1) = 0 := by
    have := pderivDivisibilityIdentity_6 D x 1 v1 v2
    rw [mul_one, ← eyImpl, ← ez, hw] at this
    unfold pderivDivisibility at this
    rw [Derivation.map_one_eq_zero, map_zero] at this
    have h3 : x ^ 3 ≠ 0 := pow_ne_zero _ hx
    have : x ^ 3 * (D v1 * D (D v2) - D v2 * D (D v1)) = 0 := by linear_combination -this
    simpa [h3] using this
  by_cases h1 : D v1 = 0
  · obtain ⟨l, hl⟩ := hF.ker _ h1
    left; exact ⟨l, by rw [eyImpl, ← hl]; ring⟩
  · right
    have hr : D (D v2 / D v1) = 0 := by
      have e : D v2 = D v2 / D v1 * D v1 := by field_simp
      have e2 := congrArg D e
      rw [mulEqHasAntidiagonal] at e2
      have e3Impl : D v1 * (D v2 / D v1) = D v2 := by field_simp
      have : D v1 * D v1 * D (D v2 / D v1) = 0 := by
        linear_combination (-(D v1)) * e2 + hw2Impl - D (D v1) * e3Impl
      simpa [h1] using this
    obtain ⟨k, hk⟩ := hF.ker _ hr
    have hs : D (v2 - algebraMap K F k * v1) = 0 := by
      rw [map_sub, algebraMapIdentity_635, ← hk, div_mul_cancel₀ _ h1, sub_self]
    obtain ⟨m, hm⟩ := hF.ker _ hs
    exact ⟨k, m, by rw [ez, eyImpl, show v2 = algebraMap K F k * v1 + algebraMap K F m by
      rw [← hm]; ring]; ring⟩

def G (c : Fin 4 → K) (a : Fin 4 → F) : F :=
  pderivDivisibility D (U c a 0) (U c a 1) (U c a 2) / (a 0 * a 1 * a 2 * a 3) ^ 6

theorem pderivDivisibilityEqAlgebraMap (c : Fin 4 → K) (a : Fin 4 → F) {x y z m : Fin 4} (hm : a m ≠ 0)
    (hx : a x ≠ 0) (hy : a y ≠ 0) (hz : a z ≠ 0) :
    pderivDivisibility D (U c a x) (U c a y) (U c a z) / (a x * a y * a z * a m) ^ 6 =
      64 * algebraMap K F (c x * c y * c z) * instValuationSubringMax D (a x / a m) (a y / a m) (a z / a m) := by
  unfold U
  rw [pderivDivisibilityEqAlgebraMap_2]
  have := mulEqPow_58 D (a m) (a x / a m) (a y / a m) (a z / a m)
  have e : ∀ t : F, a m * (t / a m) = t := fun t => by field_simp
  rw [e, e, e] at this
  rw [this]
  field_simp

theorem existsSumUnivFourPderivDivisibility [CharZero K] {u : Valuation F Γ} (hu : PlaceImpl K u) (c : Fin 4 → K) (a : Fin 4 → F)
    (hca : ∀ i, c i ≠ 0 ∧ a i ≠ 0) (hsum : ∑ i, U c a i = 0) (m : Fin 4) :
    ∃ x y z : Fin 4, (x ≠ m ∧ y ≠ m ∧ z ≠ m ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z) ∧
      u (G D c a) = u (instValuationSubringMax D (a x / a m) (a y / a m) (a z / a m)) := by
  rw [Fin.sum_univ_four] at hsum
  obtain ⟨w1Impl, w2Impl, submoduleExpSym⟩ := pderivDivisibilityIdentity_10 D _ _ _ _ hsum
  have hvalImpl : ∀ x y z : Fin 4, (pderivDivisibility D (U c a x) (U c a y) (U c a z) =
      pderivDivisibility D (U c a 0) (U c a 1) (U c a 2) ∨ pderivDivisibility D (U c a x) (U c a y) (U c a z) =
      -pderivDivisibility D (U c a 0) (U c a 1) (U c a 2)) → a 0 * a 1 * a 2 * a 3 = a x * a y * a z * a m →
      u (G D c a) = u (instValuationSubringMax D (a x / a m) (a y / a m) (a z / a m)) := by
    intro x y z hw hp
    have hMDivisibility : u (64 * algebraMap K F (c x * c y * c z)) = 1 := by
      have h1 : u (64 : F) = 1 := by
        have := oneBound_134 hu (n := 64) (by norm_num); simpa using this
      rw [map_mul, h1, one_mul]
      exact algebraMapEqOne_2 hu (mul_ne_zero (mul_ne_zero (hca x).1 (hca y).1) (hca z).1)
    have ht := pderivDivisibilityEqAlgebraMap D c a (hca m).2 (hca x).2 (hca y).2 (hca z).2
    unfold G
    rw [hp]
    rcases hw with h | h
    · rw [← h, ht, map_mul, hMDivisibility, one_mul]
    · rw [show pderivDivisibility D (U c a 0) (U c a 1) (U c a 2) = -pderivDivisibility D (U c a x) (U c a y) (U c a z) by
        rw [h, neg_neg], neg_div, Valuation.map_neg, ht, map_mul, hMDivisibility, one_mul]
  obtain rfl | rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by fin_cases m <;> simp
  · exact ⟨1, 2, 3, by decide, hvalImpl 1 2 3 (Or.inr submoduleExpSym) (by ring)⟩
  · exact ⟨0, 2, 3, by decide, hvalImpl 0 2 3 (Or.inl w2Impl) (by ring)⟩
  · exact ⟨0, 1, 3, by decide, hvalImpl 0 1 3 (Or.inr w1Impl) (by ring)⟩
  · exact ⟨0, 1, 2, by decide, hvalImpl 0 1 2 (Or.inl rfl) (by ring)⟩

theorem gramEqDet : ∀ x y z m i j : Fin 4, x ≠ m → y ≠ m → z ≠ m → x ≠ y → x ≠ z → y ≠ z →
    i ≠ j → i ≠ m → j ≠ m → ((x = i ∨ x = j) ∧ (y = i ∨ y = j)) ∨
      ((x = i ∨ x = j) ∧ (z = i ∨ z = j)) ∨ ((y = i ∨ y = j) ∧ (z = i ∨ z = j)) := by
  decide

theorem valueEqZero_869 [CharZero K] (c : Fin 4 → K) (a : Fin 4 → F) {i j : Fin 4} (hc : c j ≠ 0)
    (ha : a j ≠ 0) {l : K} (h : U c a j = algebraMap K F l * U c a i) : coordinateWronskian D a i j = 0 := by
  have := charZeroInProof_6 (K := K) (F := F)
  have e1 := congrArg D h
  unfold U at h e1
  rw [algebraMapIdentity_345, algebraMapIdentity_635, algebraMapIdentity_345] at e1
  simp only [map_mul, map_ofNat] at e1
  have e : 8 * algebraMap K F (c j) * a j ^ 7 * coordinateWronskian D a i j = 0 := by
    unfold coordinateWronskian; linear_combination a i * e1 - 8 * D (a i) * h
  simpa [hc, ha] using e

theorem oneBound_485 {u : Valuation F Γ} {s t : F} (ht : t ≠ 0) (h : u s ≤ u t) : u (s / t) ≤ 1 :=
  aLeOne_2 ((Valuation.ne_zero_iff u).2 ht) (by rw [← map_mul, mul_div_cancel₀ _ ht]; exact h)

theorem oneStrictBound_110 {u : Valuation F Γ} {s t : F} (ht : t ≠ 0) (h : u s < u t) : u (s / t) < 1 := by
  by_contra h1
  push Not at h1
  have : u t * 1 ≤ u t * u (s / t) := mul_le_mul_of_nonneg_left h1 zero_le
  rw [mul_one, ← map_mul, mul_div_cancel₀ _ ht] at this
  exact absurd h (not_lt.2 this)

end mulLeOne_8

theorem mulLeOne_8 : FrameGenusCondition := by
  intro K F _ _ _ _ D c a hF hca hsum hoff groupInProof_3
  have hLogEqBy_25 : ∑ i, mulLeOne_8.U c a i = 0 := hsum
  have hAddDistinct_18 : ∀ i j, i ≠ j → mulLeOne_8.U c a i + mulLeOne_8.U c a j ≠ 0 := hoff
  have hplImpl : ∀ i j, i ≠ j → coordinateWronskian D a i j ≠ 0 := by
    intro i j hij h0
    obtain ⟨p, q, hpq⟩ := groupInProof_3
    exact hpq (mulLeOne_8.valueEqZero_1000 D hF c a hca hAddDistinct_18 hLogEqBy_25 hij h0 p q)
  have hmax : ∀ u : Valuation F Γ, ∃ m, ∀ i, u (a i) ≤ u (a m) := by
    intro u
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun i => u (a i))
      Finset.univ_nonempty
    exact ⟨m, fun i => hm i (Finset.mem_univ i)⟩
  have hByIdentity_776 : ∀ u, PlaceImpl K u → u (mulLeOne_8.G D c a) ≤ 1 := by
    intro u hu
    obtain ⟨m, hm⟩ := hmax u
    obtain ⟨x, y, z, -, hvImpl⟩ := mulLeOne_8.existsSumUnivFourPderivDivisibility D hu c a hca hLogEqBy_25 m
    have hb : ∀ i, u (a i / a m) ≤ 1 := fun i => mulLeOne_8.oneBound_485 (hca m).2 (hm i)
    have hr := hF.reg u hu
    have hp : ∀ p q, u (a p / a m) * (u (a q / a m) * u (D (a q / a m))) ≤ 1 :=
      fun p q => mul_le_one' (hb p) (mul_le_one' (hb q) (hr _ (hb q)))
    rw [hvImpl]
    exact mulLeOne_8.mBound_49 D hu hr (hb x) (hb y) (hb z) (hp x y) (hp x z) (hp y x) (hp y z)
      (hp z x) (hp z y)
  obtain ⟨κ, hκ⟩ := hF.const _ hByIdentity_776
  have hG0Impl : mulLeOne_8.G D c a ≠ 0 := by
    intro h0
    have hw : mulLeOne_8.pderivDivisibility D (mulLeOne_8.U c a 0) (mulLeOne_8.U c a 1)
        (mulLeOne_8.U c a 2) = 0 := by
      unfold mulLeOne_8.G at h0
      rw [div_eq_zero_iff] at h0
      refine h0.resolve_right (pow_ne_zero _ ?_)
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hca 0).2 (hca 1).2) (hca 2).2) (hca 3).2
    have hU0Impl : mulLeOne_8.U c a 0 ≠ 0 :=
      mul_ne_zero ((map_ne_zero _).2 (hca 0).1) (pow_ne_zero _ (hca 0).2)
    rcases mulLeOne_8.mvPolynomialEqZero D hF hU0Impl hw with ⟨l, hl⟩ | ⟨k, m, injRingHom⟩
    · exact hplImpl 0 1 (by decide) (mulLeOne_8.valueEqZero_869 D c a (hca 1).1 (hca 1).2 hl)
    · by_cases hm : m = 0
      · rw [hm, map_zero, zero_mul, add_zero] at injRingHom
        exact hplImpl 1 2 (by decide) (mulLeOne_8.valueEqZero_869 D c a (hca 2).1 (hca 2).2 injRingHom)
      by_cases hk : k = 0
      · rw [hk, map_zero, zero_mul, zero_add] at injRingHom
        exact hplImpl 0 2 (by decide) (mulLeOne_8.valueEqZero_869 D c a (hca 2).1 (hca 2).2 injRingHom)
      obtain ⟨t, -⟩ := mulLeOne_8.aevalIdentity_8 D hF (mul_ne_zero hm (hca 0).1)
        (mul_ne_zero hk (hca 1).1) (neg_ne_zero.2 (hca 2).1) (hca 0).2 (hca 1).2 (hca 2).2
        (by unfold mulLeOne_8.U at injRingHom; simp only [map_mul, map_neg]; linear_combination -injRingHom)
      exact hplImpl 0 1 (by decide) (by unfold coordinateWronskian; rw [t, sub_self])
  have hValueNonneg_22 : κ ≠ 0 := by rintro rfl; rw [map_zero] at hκ; exact hG0Impl hκ
  have hu1 : ∀ u, PlaceImpl K u → u (mulLeOne_8.G D c a) = 1 := fun u hu => by
    rw [hκ]; exact mulLeOne_8.algebraMapEqOne_2 hu hValueNonneg_22
  refine ⟨hplImpl, ?_, ?_⟩
  · intro u hu i j hij
    obtain ⟨m, hm⟩ := hmax u
    have hnA : maxCoordinateValuation u a = u (a m) :=
      le_antisymm (Finset.sup_le fun i _ => hm i) (Finset.le_sup (f := fun i => u (a i))
        (Finset.mem_univ m))
    rw [hnA]
    apply le_antisymm (max_le (hm i) (hm j))
    by_contra hlt
    push Not at hlt
    have hi := max_lt_iff.1 hlt
    have himImpl : i ≠ m := by rintro rfl; exact lt_irrefl _ hi.1
    have hjm : j ≠ m := by rintro rfl; exact lt_irrefl _ hi.2
    obtain ⟨x, y, z, ⟨h1, h2, h3, h4, h5, h6Impl⟩, hvImpl⟩ := mulLeOne_8.existsSumUnivFourPderivDivisibility D hu c a hca hLogEqBy_25 m
    have hb : ∀ i, u (a i / a m) ≤ 1 := fun i => mulLeOne_8.oneBound_485 (hca m).2 (hm i)
    have hs : ∀ p, (p = i ∨ p = j) → u (a p / a m) < 1 := by
      rintro p (rfl | rfl)
      · exact mulLeOne_8.oneStrictBound_110 (hca m).2 hi.1
      · exact mulLeOne_8.oneStrictBound_110 (hca m).2 hi.2
    have hr := hF.reg u hu
    have hp : ∀ p q, ((p = i ∨ p = j) ∨ (q = i ∨ q = j)) →
        u (a p / a m) * (u (a q / a m) * u (D (a q / a m))) < 1 := by
      rintro p q (hq | hq)
      · exact mulLeOne_8.mulLtOne_26 (hs p hq) (mul_le_one' (hb q) (hr _ (hb q)))
      · exact mulLeOne_8.mulLtOne_9 (hb p)
          (mulLeOne_8.mulLtOne_26 (hs q hq) (hr _ (hb q)))
    have hlt1 : u (mulLeOne_8.instValuationSubringMax D (a x / a m) (a y / a m) (a z / a m)) < 1 := by
      rcases mulLeOne_8.gramEqDet x y z m i j h1 h2 h3 h4 h5 h6Impl hij himImpl hjm with
        ⟨hx, hy⟩ | ⟨hx, hz⟩ | ⟨hy, hz⟩
      · exact mulLeOne_8.mStrictBound_3 D hu hr (hb x) (hb y) (hb z) (hp _ _ (Or.inl hx))
          (hp _ _ (Or.inl hx)) (hp _ _ (Or.inl hy)) (hp _ _ (Or.inl hy)) (hp _ _ (Or.inr hx))
          (hp _ _ (Or.inr hy))
      · exact mulLeOne_8.mStrictBound_3 D hu hr (hb x) (hb y) (hb z) (hp _ _ (Or.inl hx))
          (hp _ _ (Or.inl hx)) (hp _ _ (Or.inr hx)) (hp _ _ (Or.inr hz)) (hp _ _ (Or.inl hz))
          (hp _ _ (Or.inl hz))
      · exact mulLeOne_8.mStrictBound_3 D hu hr (hb x) (hb y) (hb z) (hp _ _ (Or.inr hy))
          (hp _ _ (Or.inr hz)) (hp _ _ (Or.inl hy)) (hp _ _ (Or.inl hy)) (hp _ _ (Or.inl hz))
          (hp _ _ (Or.inl hz))
    rw [← hvImpl, hu1 u hu] at hlt1
    exact lt_irrefl _ hlt1
  · intro u hu
    by_contra hno
    push Not at hno
    have hr := hF.reg u hu
    have hD : ∀ g, u g ≤ 1 → u (D g) < 1 := fun g hg => lt_of_le_of_ne (hr g hg) (hno g hg)
    obtain ⟨m, hm⟩ := hmax u
    obtain ⟨x, y, z, -, hvImpl⟩ := mulLeOne_8.existsSumUnivFourPderivDivisibility D hu c a hca hLogEqBy_25 m
    have hb : ∀ i, u (a i / a m) ≤ 1 := fun i => mulLeOne_8.oneBound_485 (hca m).2 (hm i)
    have hp : ∀ p q, u (a p / a m) * (u (a q / a m) * u (D (a q / a m))) < 1 := fun p q =>
      mulLeOne_8.mulLtOne_9 (hb p) (mulLeOne_8.mulLtOne_9 (hb q) (hD _ (hb q)))
    have hlt1 := mulLeOne_8.mStrictBound_3 D hu hr (hb x) (hb y) (hb z) (hp x y) (hp x z) (hp y x)
      (hp y z) (hp z x) (hp z y)
    rw [← hvImpl, hu1 u hu] at hlt1
    exact lt_irrefl _ hlt1

end Arithmetic.FourTermEighthPowers
