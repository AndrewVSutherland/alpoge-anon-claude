import P.DiophantineApplications.DirectionalValuations.DirRatFunc

noncomputable section

namespace Arithmetic.LevelSeven

open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
open Classical

namespace subalgebraElim_2

theorem primrecSuccEqOfLex (x : Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [primrecSucc]

theorem primrecSuccEqZero : primrecSucc (0 : Γ) = 0 := by simp [primrecSucc]

theorem normRightCongrRight : primrecSucc (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, primrecSuccEqOfLex]; simp

theorem primrecSuccIdentity {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : primrecSucc (a * b) = primrecSucc a + primrecSucc b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul, primrecSuccEqOfLex, primrecSuccEqOfLex, primrecSuccEqOfLex, toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem primrecSuccIdentity_4 (a : Γ) : primrecSucc a⁻¹ = -primrecSucc a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [primrecSuccEqZero]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  rw [← WithZero.coe_inv, primrecSuccEqOfLex, primrecSuccEqOfLex]
  simp

theorem primrecSuccNonneg_3 {a b : Γ} (ha : 0 ≤ primrecSucc a) (hb : 0 ≤ primrecSucc b) : 0 ≤ primrecSucc (a * b) := by
  rcases eq_or_ne a 0 with rfl | h1
  · simp [primrecSuccEqZero]
  rcases eq_or_ne b 0 with rfl | h2
  · simp [primrecSuccEqZero]
  rw [primrecSuccIdentity h1 h2]; omega

theorem primrecSuccNonpos_4 {a b : Γ} (ha : primrecSucc a ≤ 0) (hb : primrecSucc b ≤ 0) : primrecSucc (a * b) ≤ 0 := by
  rcases eq_or_ne a 0 with rfl | h1
  · simp [primrecSuccEqZero]
  rcases eq_or_ne b 0 with rfl | h2
  · simp [primrecSuccEqZero]
  rw [primrecSuccIdentity h1 h2]; omega

theorem primrecSuccNonneg_2 {a : Γ} (ha : 0 ≤ primrecSucc a) (n : ℕ) : 0 ≤ primrecSucc (a ^ n) := by
  induction n with
  | zero => simp [normRightCongrRight]
  | succ n ih => rw [pow_succ]; exact primrecSuccNonneg_3 ih ha

theorem primrecSuccNonpos_5 {a : Γ} (ha : primrecSucc a ≤ 0) (n : ℕ) : primrecSucc (a ^ n) ≤ 0 := by
  induction n with
  | zero => simp [normRightCongrRight]
  | succ n ih => rw [pow_succ]; exact primrecSuccNonpos_4 ih ha

theorem primrecSuccNonneg_64 {a b : Γ} (ha : 0 ≤ primrecSucc a) (hb : primrecSucc b ≤ 0) : 0 ≤ primrecSucc (a / b) := by
  rw [div_eq_mul_inv]; exact primrecSuccNonneg_3 ha (by rw [primrecSuccIdentity_4]; omega)

theorem primrecSuccNonpos_7 {a b : Γ} (ha : primrecSucc a ≤ 0) (hb : 0 ≤ primrecSucc b) : primrecSucc (a / b) ≤ 0 := by
  rw [div_eq_mul_inv]; exact primrecSuccNonpos_4 ha (by rw [primrecSuccIdentity_4]; omega)

theorem primrecSuccNonneg_4 {a b : Γ} (ha : 0 ≤ primrecSucc a) (hb : 0 ≤ primrecSucc b) : 0 ≤ primrecSucc (max a b) := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem primrecSuccNonpos_2 {a b : Γ} (ha : primrecSucc a ≤ 0) (hb : primrecSucc b ≤ 0) : primrecSucc (max a b) ≤ 0 := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem primrecSuccNonneg_37 {a b : Γ} (ha : 0 ≤ primrecSucc a) (hb : 0 ≤ primrecSucc b) : 0 ≤ primrecSucc (min a b) := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem primrecSuccNonpos {a b : Γ} (ha : primrecSucc a ≤ 0) (hb : primrecSucc b ≤ 0) : primrecSucc (min a b) ≤ 0 := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

theorem botEqZero_6 : (⊥ : Γ) = 0 := le_antisymm bot_le zero_le

theorem primrecSuccNonneg_27 {ι : Type*} (s : Finset ι) (f : ι → Γ) (h : ∀ i, 0 ≤ primrecSucc (f i)) :
    0 ≤ primrecSucc (s.sup f) :=
  Finset.sup_induction (p := fun a => 0 ≤ primrecSucc a) (by rw [botEqZero_6]; simp [primrecSuccEqZero])
    (fun _ ha _ hb => primrecSuccNonneg_4 ha hb) (fun i _ => h i)

theorem primrecSuccNonpos_3 {ι : Type*} (s : Finset ι) (f : ι → Γ) (h : ∀ i, primrecSucc (f i) ≤ 0) :
    primrecSucc (s.sup f) ≤ 0 :=
  Finset.sup_induction (p := fun a => primrecSucc a ≤ 0) (by rw [botEqZero_6]; simp [primrecSuccEqZero])
    (fun _ ha _ hb => primrecSuccNonpos_2 ha hb) (fun i _ => h i)

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def U (R : Subalgebra K F) (x : F) : Prop := x ∈ R ∧ x⁻¹ ∈ R

variable {R : Subalgebra K F}

theorem mulMemMulInv {x y : F} (hx : U R x) (hy : U R y) : U R (x * y) :=
  ⟨mul_mem hx.1 hy.1, by rw [mul_inv]; exact mul_mem hx.2 hy.2⟩

theorem invInv {x : F} (hx : U R x) : U R x⁻¹ := ⟨hx.2, by rw [inv_inv]; exact hx.1⟩

theorem divEqMulInvInvInv {x y : F} (hx : U R x) (hy : U R y) : U R (x / y) := by
  rw [div_eq_mul_inv]; exact mulMemMulInv hx (invInv hy)

theorem smulNegNegZero {x : F} (hx : U R x) : U R (-x) :=
  ⟨neg_mem hx.1, by rw [inv_neg]; exact neg_mem hx.2⟩

theorem powMemInvPow {x : F} (hx : U R x) (n : ℕ) : U R (x ^ n) :=
  ⟨pow_mem hx.1 n, by rw [← inv_pow]; exact pow_mem hx.2 n⟩

theorem algebraMapMemMapOfNat : U R (2 : F) :=
  ⟨by have := R.algebraMap_mem (2 : K); rwa [map_ofNat] at this,
    by have := R.algebraMap_mem (2⁻¹ : K); rwa [map_inv₀, map_ofNat] at this⟩

def elimInProof_6 (R : Subalgebra K F) (v : Fin 4 → F) : Prop := ∀ i j, U R (v i) ∧ U R (v i + v j)

theorem elimInProof_166 {v : Fin 4 → F} (h : elimInProof_6 R v) (σ : Equiv.Perm (Fin 4)) : elimInProof_6 R (v ∘ σ) :=
  fun i j => h (σ i) (σ j)

theorem elimInProof_159 {v : Fin 4 → F} (h : elimInProof_6 R v) (i : Fin 3) : elimInProof_6 R (toFunInvFun i v) :=
  elimInProof_166 h _

theorem elimInProof_144 {v : Fin 4 → F} (h : elimInProof_6 R v) : elimInProof_6 R (existsFrameFlat v) := by
  have key : ∀ i, ∃ j, existsFrameFlat v i = v j := by
    intro i; fin_cases i
    exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  intro i j
  obtain ⟨a, ha⟩ := key i
  obtain ⟨b, hb⟩ := key j
  rw [ha, hb]; exact h a b

variable {D : Derivation K F F} {δ q : F → F}

theorem arithmeticMemR_4 (hD : ∀ g ∈ R, D g ∈ R) {g : F} (hg : U R g) : Arithmetic.LevelSeven.subringIdentity D g ∈ R := by
  unfold Arithmetic.LevelSeven.subringIdentity; rw [div_eq_mul_inv]; exact mul_mem (hD g hg.1) hg.2

theorem arithmeticMemR_2 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) {g h : F} (hg : U R g)
    (hh : U R h) : Arithmetic.LevelSeven.jjImpl D δ g h ∈ R := by
  unfold Arithmetic.LevelSeven.jjImpl Arithmetic.FourTermSeventhPowers.symbol
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_mem (mul_mem (sub_mem (mul_mem (hδ g hg.1) (hD h hh.1))
    (mul_mem (hδ h hh.1) (hD g hg.1))) (mulMemMulInv hg hh).2) algebraMapMemMapOfNat.2

theorem symbolGt (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    {g h : F} (hg : U R g) (hh : U R h) : Arithmetic.LevelSeven.natDegreeIdentity D δ q g h ∈ R := by
  unfold Arithmetic.LevelSeven.natDegreeIdentity
  have e1 : q g / g ^ 2 ∈ R := by rw [div_eq_mul_inv]; exact mul_mem (hq g hg.1) (powMemInvPow hg 2).2
  have e2 : q h / h ^ 2 ∈ R := by rw [div_eq_mul_inv]; exact mul_mem (hq h hh.1) (powMemInvPow hh 2).2
  have a := arithmeticMemR_2 hD hδ hg hh
  have b := arithmeticMemR_4 hD hg
  have c := arithmeticMemR_4 hD hh
  exact add_mem (add_mem (add_mem (pow_mem a 2) (mul_mem e1 (pow_mem c 2)))
    (mul_mem e2 (pow_mem b 2))) (mul_mem b c)

variable {w : Valuation F Γ}

theorem primrecSuccEqZero_166 (hw : ∀ g ∈ R, 0 ≤ primrecSucc (w g)) {x : F} (hx : U R x) : primrecSucc (w x) = 0 := by
  have h1 := hw x hx.1
  have h2 := hw _ hx.2
  rw [map_inv₀, primrecSuccIdentity_4] at h2; omega

end

end subalgebraElim_2

namespace subalgebraElim_2

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {R : Subalgebra K F}
  {D : Derivation K F F} {δ q : F → F} {w : Valuation F Γ} {v : Fin 4 → F}

theorem rMembership_22 {x y : F} (hx : x ∈ R) (hy : U R y) : x / y ∈ R := by
  rw [div_eq_mul_inv]; exact mul_mem hx hy.2

theorem primrecSuccEqZero_149 (hw : ∀ g ∈ R, 0 ≤ primrecSucc (w g)) (hvImpl : elimInProof_6 R v) : primrecSucc (maxCoordinateValuation w v) = 0 := by
  unfold Arithmetic.FourTermSeventhPowers.maxCoordinateValuation
  have h1 := primrecSuccNonneg_27 Finset.univ (fun i => w (v i)) fun i => (primrecSuccEqZero_166 hw (hvImpl i i).1).ge
  have h2 := primrecSuccNonpos_3 Finset.univ (fun i => w (v i)) fun i => (primrecSuccEqZero_166 hw (hvImpl i i).1).le
  omega

theorem primrecSuccEqZero_37 (hw : ∀ g ∈ R, 0 ≤ primrecSucc (w g)) (hvImpl : elimInProof_6 R v) : primrecSucc (smallerPairValuationRatio w v) = 0 := by
  unfold Arithmetic.FourTermSeventhPowers.smallerPairValuationRatio
  have a : ∀ i, primrecSucc (w (v i)) = 0 := fun i => primrecSuccEqZero_166 hw (hvImpl i i).1
  have n := primrecSuccEqZero_149 hw hvImpl
  have h1 := primrecSuccNonneg_64 (primrecSuccNonneg_37 (primrecSuccNonneg_4 (a 0).ge (a 1).ge) (primrecSuccNonneg_4 (a 2).ge (a 3).ge)) n.le
  have h2 := primrecSuccNonpos_7 (primrecSuccNonpos (primrecSuccNonpos_2 (a 0).le (a 1).le) (primrecSuccNonpos_2 (a 2).le (a 3).le)) n.ge
  omega

theorem primrecSuccNonneg_71 (hD : ∀ g ∈ R, D g ∈ R) (hw : ∀ g ∈ R, 0 ≤ primrecSucc (w g)) (hvImpl : elimInProof_6 R v) (i j : Fin 4) :
    0 ≤ primrecSucc (Arithmetic.LevelSeven.pp D w v i j) := by
  unfold Arithmetic.LevelSeven.pp
  exact primrecSuccNonneg_64 (hw _ (mul_mem (mul_mem (hvImpl i i).1.1 (hvImpl j j).1.1)
    (pow_mem (arithmeticMemR_4 hD (divEqMulInvInvInv (hvImpl i i).1 (hvImpl j j).1)) 7))) (primrecSuccNonpos_5 (primrecSuccEqZero_149 hw hvImpl).le 2)

theorem primrecSuccNonneg_22 (hD : ∀ g ∈ R, D g ∈ R) (hw : ∀ g ∈ R, 0 ≤ primrecSucc (w g)) (hvImpl : elimInProof_6 R v) :
    0 ≤ primrecSucc (Arithmetic.LevelSeven.maxWronskianRatio D w v) := by
  unfold Arithmetic.LevelSeven.maxWronskianRatio
  exact primrecSuccNonneg_27 _ _ fun c => primrecSuccNonneg_71 hD hw hvImpl c.1 c.2

theorem primrecSuccNonneg_9 (hD : ∀ g ∈ R, D g ∈ R) (hw : ∀ g ∈ R, 0 ≤ primrecSucc (w g)) (hvImpl : elimInProof_6 R v) :
    0 ≤ primrecSucc (Arithmetic.LevelSeven.pairedWronskianRatio D w v) := by
  unfold Arithmetic.LevelSeven.pairedWronskianRatio
  exact primrecSuccNonneg_4 (primrecSuccNonneg_71 hD hw hvImpl 0 1) (primrecSuccNonneg_71 hD hw hvImpl 2 3)

theorem primrecSuccNonneg_31 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ primrecSucc (w g))
    (hvImpl : elimInProof_6 R v) : 0 ≤ primrecSucc (Arithmetic.LevelSeven.matrixIdentityEqToP D w δ v) := by
  unfold Arithmetic.LevelSeven.matrixIdentityEqToP
  exact primrecSuccNonneg_64 (hw _ (mul_mem (prod_mem fun i _ => (hvImpl i i).1.1)
    (pow_mem (arithmeticMemR_2 hD hδ (divEqMulInvInvInv (hvImpl 1 1).1 (hvImpl 3 3).1) (divEqMulInvInvInv (hvImpl 2 2).1 (hvImpl 3 3).1)) 7)))
    (primrecSuccNonpos_5 (primrecSuccEqZero_149 hw hvImpl).le 4)

theorem arithmeticMemR_3 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hvImpl : elimInProof_6 R v) :
    Arithmetic.LevelSeven.nonnegativeMaxNonnegative D δ v ∈ R := by
  unfold Arithmetic.LevelSeven.nonnegativeMaxNonnegative
  exact rMembership_22 (mul_mem (hvImpl 0 1).2.1
    (arithmeticMemR_2 hD hδ (divEqMulInvInvInv (hvImpl 1 1).1 (hvImpl 3 3).1) (divEqMulInvInvInv (hvImpl 0 1).2 (hvImpl 3 3).1)))
    (mulMemMulInv (hvImpl 1 1).1 (hvImpl 3 3).1)

theorem primrecSuccNonneg_13 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ primrecSucc (w g))
    (hvImpl : elimInProof_6 R v) : 0 ≤ primrecSucc (Arithmetic.LevelSeven.maxNonnegative D w δ v) := by
  unfold Arithmetic.LevelSeven.maxNonnegative
  split_ifs
  · exact primrecSuccNonneg_3 (hw _ (mul_mem (prod_mem fun i _ => (hvImpl i i).1.1)
      (pow_mem (arithmeticMemR_3 hD hδ hvImpl) 7))) (primrecSuccNonneg_2 (primrecSuccEqZero_149 hw hvImpl).ge 3)
  · exact primrecSuccNonneg_31 hD hδ hw hvImpl
  · exact primrecSuccNonneg_31 hD hδ hw (elimInProof_144 hvImpl)

theorem primrecSuccNonneg_62 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ primrecSucc (w g))
    (hvImpl : elimInProof_6 R v) : 0 ≤ primrecSucc (Arithmetic.LevelSeven.maxNonnegative_2 D w δ v) := by
  unfold Arithmetic.LevelSeven.maxNonnegative_2
  have e := primrecSuccNonneg_22 hD hw hvImpl
  have n := primrecSuccNonneg_9 hD hw hvImpl
  have s := primrecSuccEqZero_37 hw hvImpl
  have j := primrecSuccNonneg_13 hD hδ hw hvImpl
  have a : primrecSucc (w (v 0 + v 1)) = 0 := primrecSuccEqZero_166 hw (hvImpl 0 1).2
  have m := primrecSuccEqZero_149 hw hvImpl
  exact primrecSuccNonneg_4 (primrecSuccNonneg_4 (primrecSuccNonneg_2 (primrecSuccNonneg_3 e n) 7)
    (primrecSuccNonneg_2 (primrecSuccNonneg_64 (primrecSuccNonneg_3 (primrecSuccNonneg_2 (primrecSuccNonneg_64 a.ge m.le) 7) (primrecSuccNonneg_2 e 2)) (primrecSuccNonpos_5 s.le 5)) 7))
    (primrecSuccNonneg_4 (primrecSuccNonneg_3 (primrecSuccNonneg_2 (primrecSuccNonneg_3 s.ge e) 6) (primrecSuccNonneg_2 j 8)) (primrecSuccNonneg_2 j 14))

theorem primrecSuccNonneg_50 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hw : ∀ g ∈ R, 0 ≤ primrecSucc (w g))
    (hvImpl : elimInProof_6 R v) : 0 ≤ primrecSucc (Arithmetic.LevelSeven.dEqAdd D w δ v) := by
  unfold Arithmetic.LevelSeven.dEqAdd
  split_ifs
  · exact primrecSuccNonneg_62 hD hδ hw (elimInProof_159 hvImpl _)
  · exact primrecSuccNonneg_2 (primrecSuccNonneg_4 (primrecSuccNonneg_22 hD hw hvImpl) (primrecSuccNonneg_27 _ _ fun _ => primrecSuccNonneg_31 hD hδ hw (elimInProof_166 hvImpl _))) 14

theorem arithmeticMemR (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    (hvImpl : elimInProof_6 R v) : Arithmetic.LevelSeven.prodMemF D δ q v ∈ R := by
  unfold Arithmetic.LevelSeven.prodMemF
  exact symbolGt hD hδ hq (divEqMulInvInvInv (smulNegNegZero (hvImpl 1 1).1) (hvImpl 3 3).1)
    (divEqMulInvInvInv (smulNegNegZero (hvImpl 2 2).1) (hvImpl 3 3).1)

theorem arithmeticMemR_6 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    (hvImpl : elimInProof_6 R v) (hs : v 0 + v 1 + v 2 + v 3 = 0) (h3 : v 3 ≠ 0) :
    Arithmetic.LevelSeven.gam_3 D δ q v ∈ R := by
  have hb : U R ((v 0 + v 1) / v 3) := divEqMulInvInvInv (hvImpl 0 1).2 (hvImpl 3 3).1
  have hU : U R (-v 1 / v 3) := divEqMulInvInvInv (smulNegNegZero (hvImpl 1 1).1) (hvImpl 3 3).1
  have e : 1 + (v 0 + v 1) / v 3 = -(v 2 / v 3) := by
    field_simp
    linear_combination hs
  have h1 : U R ((1 + (v 0 + v 1) / v 3) ^ 2) := by
    rw [e]; exact powMemInvPow (smulNegNegZero (divEqMulInvInvInv (hvImpl 2 2).1 (hvImpl 3 3).1)) 2
  dsimp only [Arithmetic.LevelSeven.gam_3]
  exact rMembership_22 (add_mem (mul_mem (pow_mem hb.1 2) (symbolGt hD hδ hq hU hb))
    (mul_mem (mul_mem hb.1 (arithmeticMemR_4 hD hU)) (sub_mem (arithmeticMemR_4 hD hb) (arithmeticMemR_4 hD hU)))) h1

theorem arithmeticMemR_5 (hD : ∀ g ∈ R, D g ∈ R) (hvImpl : elimInProof_6 R v) : Arithmetic.LevelSeven.gam D v ∈ R := by
  unfold Arithmetic.LevelSeven.gam
  exact add_mem (arithmeticMemR_4 hD (divEqMulInvInvInv (hvImpl 0 0).1 (hvImpl 1 1).1)) (arithmeticMemR_4 hD (divEqMulInvInvInv (hvImpl 2 2).1 (hvImpl 3 3).1))

theorem eMemR (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    (hvImpl : elimInProof_6 R v) (hs : v 0 + v 1 + v 2 + v 3 = 0) (h3 : v 3 ≠ 0) {E : F}
    (hE : Arithmetic.LevelSeven.GamEquivCondition D w δ q v E) : E ∈ R := by
  rcases hE with ⟨_, rfl⟩ | ⟨_, ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩⟩
  · exact rMembership_22 (arithmeticMemR_6 hD hδ hq hvImpl hs h3) (hvImpl 0 0).1
  · exact rMembership_22 (arithmeticMemR hD hδ hq hvImpl) (hvImpl 0 0).1
  · exact add_mem (rMembership_22 (mul_mem (hvImpl 0 0).1.1 (arithmeticMemR hD hδ hq (elimInProof_166 hvImpl _)))
      (powMemInvPow (hvImpl 2 2).1 2))
      (rMembership_22 (mul_mem (arithmeticMemR_4 hD (divEqMulInvInvInv (hvImpl 1 1).1 (hvImpl 3 3).1)) (arithmeticMemR_5 hD hvImpl)) (hvImpl 2 2).1)

theorem primrecSuccNonneg_14 (hD : ∀ g ∈ R, D g ∈ R) (hδ : ∀ g ∈ R, δ g ∈ R) (hq : ∀ g ∈ R, q g ∈ R)
    (hw : ∀ g ∈ R, 0 ≤ primrecSucc (w g)) {u : Fin 4 → F} (hu : elimInProof_6 R u) (hs : ∑ i, u i = 0)
    (hNeInProof : ∀ i, u i ≠ 0) (k : Fin 4) : 0 ≤ primrecSucc (Arithmetic.LevelSeven.normedFieldEqNorm D w δ q u k) := by
  unfold Arithmetic.LevelSeven.normedFieldEqNorm
  split_ifs with h
  · obtain ⟨_, hc⟩ := h.choose_spec
    have hvImpl := elimInProof_166 hu h.choose.1
    have hs' : (u ∘ h.choose.1) 0 + (u ∘ h.choose.1) 1 + (u ∘ h.choose.1) 2
        + (u ∘ h.choose.1) 3 = 0 := by
      rw [← Fin.sum_univ_four, ← hs]; exact Equiv.sum_comp h.choose.1 u
    have hE := eMemR hD hδ hq hvImpl hs' (hNeInProof _) hc
    unfold Arithmetic.LevelSeven.isUnitIffEval
    exact primrecSuccNonneg_2 (hw _ (rMembership_22 (mul_mem (pow_mem (prod_mem fun i _ => (hvImpl i i).1.1) 2)
      (pow_mem hE 7)) (hvImpl 0 0).1)) 7
  · simp [primrecSuccEqZero]

end

end subalgebraElim_2

theorem subalgebraElim_2 : ForAllDataValuationIdentityCondition := by
  intro K F _ _ _ _ _ D u aevalElim_16 S q0 q _ _ _ d B hB
  have hu : ∀ R : Subalgebra K F, (∀ g ∈ B, g ∈ R ∧ g⁻¹ ∈ R) → subalgebraElim_2.elimInProof_6 R u :=
    fun R hR i j => ⟨hR _ (hB (Or.inl ⟨i, rfl⟩)), hR _ (hB (Or.inr ⟨i, j, rfl⟩))⟩
  refine ⟨fun hF => ?_, fun hF k => ?_⟩
  · obtain ⟨R, hAlgebraMapMemO, hR⟩ := hF
    exact subalgebraElim_2.primrecSuccNonneg_50 (fun g hg => (hR g hg).1) (fun g hg => (hR g hg).2.1)
      (fun g hg => (hR g hg).2.2) (hu R hAlgebraMapMemO)
  · obtain ⟨R, hAlgebraMapMemO, hR⟩ := hF
    exact subalgebraElim_2.primrecSuccNonneg_14 (fun g hg => (hR g hg).1) (fun g hg => (hR g hg).2.1)
      (fun g hg => (hR g hg).2.2.1) (fun g hg => (hR g hg).2.2.2) (hu R hAlgebraMapMemO) aevalElim_16.eq aevalElim_16.ne k

end Arithmetic.LevelSeven
