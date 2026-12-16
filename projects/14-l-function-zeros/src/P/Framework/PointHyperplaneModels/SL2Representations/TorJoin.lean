module
public import P.Framework.PointHyperplaneModels.SL2Representations.StabOff

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open SubmoduleSystem Matrix
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

def MatrixInProof_2 (M : FiniteMassSubmoduleSystem.{0} K) : Type := ℤ → M.Sub Unit

instance : MulAction M.toSubmoduleSystem.subalgebraEndˣ (MatrixInProof_2 M) where
  smul g w i := (w i).subInProof_3 g.1
  one_smul w := funext fun i => Sub.aIdentity_4 (w i)
  mul_smul g g' w := funext fun i => Sub.mulIdentity_15 g.1 g'.1 (w i)

theorem MatrixInProof_2.mulIdentity_129 (g : M.toSubmoduleSystem.subalgebraEndˣ) (w : MatrixInProof_2 M) (i : ℤ) : (g • w) i = (w i).subInProof_3 g.1 := rfl

theorem MatrixInProof_2.smulEqMatrix {g : M.toSubmoduleSystem.subalgebraEndˣ} {w : MatrixInProof_2 M} (h : ∀ i, Stab g.1 (w i)) : g • w = w :=
  funext fun i => Stab.sIdentity_19 (h i)

namespace SubalgebraEndIdemSupportIdentityData_2
variable (G : SubalgebraEndIdemSupportIdentityData_2 M)

def w₀ : MatrixInProof_2 M := G.oneLeFinrank
def matrixInProof_587 : MatrixInProof_2 M := fun i => G.valuationStrictBound_2 (-i)

def tor (c : ℤ → ℤ) (t : Kˣ) : M.toSubmoduleSystem.subalgebraEndˣ where
  val := G.instMulIdentityCard fun i => (t : K) ^ c i
  inv := G.instMulIdentityCard fun i => (t : K) ^ (-c i)
  val_inv := by
    rw [← G.mulIdentity_91, ← G.oneIdentity_22]
    simp [Pi.mul_def, Pi.one_def, zpow_ne_zero]
  inv_val := by
    rw [← G.mulIdentity_91, ← G.oneIdentity_22]
    simp [Pi.mul_def, Pi.one_def, zpow_ne_zero]

theorem torEqPow (c : ℤ → ℤ) (t : Kˣ) : (G.tor c t).1 = G.instMulIdentityCard fun i => (t : K) ^ c i := rfl

theorem torIdentity_3 (c : ℤ → ℤ) (s t : Kˣ) : G.tor c (s * t) = G.tor c s * G.tor c t := by
  ext1
  simp [torEqPow, ← mulIdentity_91, mul_zpow, Pi.mul_def]

theorem torIdentity_6 (c d : ℤ → ℤ) (t : Kˣ) : G.tor (c + d) t = G.tor c t * G.tor d t := by
  ext1
  simp [torEqPow, ← mulIdentity_91, zpow_add₀ t.ne_zero, Pi.mul_def]

theorem torIdentity_5 (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.w₀ = G.w₀ :=
  MatrixInProof_2.smulEqMatrix fun i => by
    show Stab (G.instMulIdentityCard _) (G.oneLeFinrank i)
    rw [G.iciIdentity_3]
    exact G.stabInProof_13 _ _

theorem torEqMatrix (c : ℤ → ℤ) (t : Kˣ) : G.tor c t • G.matrixInProof_587 = G.matrixInProof_587 :=
  MatrixInProof_2.smulEqMatrix fun i => by
    show Stab (G.instMulIdentityCard _) (G.valuationStrictBound_2 (-i))
    rw [G.iioIdentity_2]
    exact G.stabInProof_13 _ _

variable {G} {n : M.toSubmoduleSystem.subalgebraEndˣ}

theorem mulIdentity_803 (h₀ : n • G.w₀ = G.matrixInProof_587) (h₁ : n • G.matrixInProof_587 = G.w₀) (b : ℤ) :
    n.1 * G.π b = G.π (-b - 1) * n.1 := by
  refine G.mulIdentity_271 (σ := fun b => -b - 1) (fun a c hac => ?_) (fun x y h => by simp only at h; omega) b
  have e₀ : (G.oneLeValuation (Set.Ici c)).subInProof_3 n.1 ≤ G.oneLeValuation (Set.Iio (-c)) := by
    rw [← G.iciIdentity_3, ← G.iioIdentity_2]; exact (congrFun h₀ c).le
  have e₁ : (G.oneLeValuation (Set.Iio (c + 1))).subInProof_3 n.1 ≤ G.oneLeValuation (Set.Ici (-c - 1)) := by
    rw [← G.iciIdentity_3, ← G.iioIdentity_2, show c + 1 = -(-c - 1) by ring]; exact (congrFun h₁ (-c - 1)).le
  rcases lt_or_ge a (-c) with h | h
  · exact G.mulIff_15.1 e₁ a (by simp only [Set.mem_Ici, not_le]; omega) c (by simp)
  · exact G.mulIff_15.1 e₀ a (by simp only [Set.mem_Iio, not_lt]; omega) c (by simp)

theorem torIdentity_7 (h₀ : n • G.w₀ = G.matrixInProof_587) (h₁ : n • G.matrixInProof_587 = G.w₀) (c : ℤ → ℤ) (t : Kˣ) :
    n * G.tor c t = G.tor (fun i => c (-i - 1)) t * n := by
  refine Units.ext (G.fEqG fun j => ?_)
  simp only [Units.val_mul, torEqPow, mul_assoc, mulIdentity_39, mul_smul_comm, mulIdentity_803 h₀ h₁]
  rw [← mul_assoc, mulIdentity_39, smul_mul_assoc, show -(-j - 1) - 1 = j by ring]
end SubalgebraEndIdemSupportIdentityData_2

namespace SubalgebraEndUZeroStabData
variable (S : SubalgebraEndUZeroStabData M)

def mvPolynomialEqDet (α : K) : M.toSubmoduleSystem.subalgebraEndˣ := S.signInl.mvPolynomialIdentity α
def morGt (β : K) : M.toSubmoduleSystem.subalgebraEndˣ := S.signInr.mvPolynomialIdentity β

theorem addEqMul_49 (α β : K) : S.mvPolynomialEqDet (α + β) = S.mvPolynomialEqDet α * S.mvPolynomialEqDet β := S.signInl.isUnitInProof_6 α β
theorem morGtIdentity_7 (α β : K) : S.morGt (α + β) = S.morGt α * S.morGt β := S.signInr.isUnitInProof_6 α β

theorem mulEqTor_3 (α : K) (t : Kˣ) : S.mvPolynomialEqDet (α * t) = (S.toSubalgebraEndIdemSupportIdentityData_2.tor id t)⁻¹ * S.mvPolynomialEqDet α * S.toSubalgebraEndIdemSupportIdentityData_2.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.signInl.mulIdentity_306 (fun i l => by simp [zpow_add₀ t.ne_zero]) α)

theorem morGtEqTor (β : K) (t : Kˣ) : S.morGt (β * (t : K)⁻¹) = (S.toSubalgebraEndIdemSupportIdentityData_2.tor id t)⁻¹ * S.morGt β * S.toSubalgebraEndIdemSupportIdentityData_2.tor id t := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  exact Units.ext (S.signInr.mulIdentity_306 (fun i l => by simp [zpow_add₀ t.ne_zero, _root_.zpow_neg, inv_pow]) β)

theorem submonoidInProof_25 (β : K) : S.toSubalgebraEndIdemSupportIdentityData_2.submonoidInProof_5 (S.v β) := fun a b hab => by
  rcases hab.lt_or_eq with h | rfl
  · rw [S.hMulEqZero β a b h, S.supportIdentity a b h.ne]
  · rw [S.signInr.wittVector_3, S.idem]

theorem matrixIdentity_542 (α : K) : S.mvPolynomialEqDet α • S.toSubalgebraEndIdemSupportIdentityData_2.matrixInProof_587 = S.toSubalgebraEndIdemSupportIdentityData_2.matrixInProof_587 :=
  MatrixInProof_2.smulEqMatrix fun i => by
    show (S.toSubalgebraEndIdemSupportIdentityData_2.valuationStrictBound_2 (-i)).subInProof_3 (S.u α) ≤ S.toSubalgebraEndIdemSupportIdentityData_2.valuationStrictBound_2 (-i)
    rw [S.toSubalgebraEndIdemSupportIdentityData_2.iioIdentity_2, S.toSubalgebraEndIdemSupportIdentityData_2.mulIff_15]
    exact fun a ha b hb => S.updateMembership α a b (by simp only [Set.mem_Iio, not_lt] at ha hb; omega)

theorem morGtIdentity_3 (β : K) : S.morGt β • S.toSubalgebraEndIdemSupportIdentityData_2.w₀ = S.toSubalgebraEndIdemSupportIdentityData_2.w₀ :=
  MatrixInProof_2.smulEqMatrix fun i => by
    show (S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank i).subInProof_3 (S.v β) ≤ S.toSubalgebraEndIdemSupportIdentityData_2.oneLeFinrank i
    rw [S.toSubalgebraEndIdemSupportIdentityData_2.iciIdentity_3, S.toSubalgebraEndIdemSupportIdentityData_2.mulIff_15]
    exact fun a ha b hb => S.hMulEqZero β a b (by simp only [Set.mem_Ici, not_le] at ha hb; omega)

theorem morGtIdentity_9 {s : K} (hs : s ≠ 0) : S.mvPolynomialEqDet s • S.toSubalgebraEndIdemSupportIdentityData_2.w₀ = S.morGt s⁻¹ • S.toSubalgebraEndIdemSupportIdentityData_2.matrixInProof_587 := by
  have hu := S.mulEqTor_3 1 (Units.mk0 s hs)
  have hvImpl := S.morGtEqTor 1 (Units.mk0 s hs)
  rw [one_mul, Units.val_mk0] at hu hvImpl
  simp only [hu, hvImpl, mul_smul, SubalgebraEndIdemSupportIdentityData_2.torIdentity_5, SubalgebraEndIdemSupportIdentityData_2.torEqMatrix]
  rw [show S.mvPolynomialEqDet 1 • S.toSubalgebraEndIdemSupportIdentityData_2.w₀ = S.morGt 1 • S.toSubalgebraEndIdemSupportIdentityData_2.matrixInProof_587 from funext S.join]

theorem morGtIdentity_6 {s : K} (hs : s ≠ 0) : S.morGt s • S.toSubalgebraEndIdemSupportIdentityData_2.matrixInProof_587 = S.mvPolynomialEqDet s⁻¹ • S.toSubalgebraEndIdemSupportIdentityData_2.w₀ := by
  rw [S.morGtIdentity_9 (inv_ne_zero hs), inv_inv]

theorem addIdentity_378 (α β : K) (w : MatrixInProof_2 M) : S.mvPolynomialEqDet α • S.mvPolynomialEqDet β • w = S.mvPolynomialEqDet (α + β) • w := by
  rw [← mul_smul, ← S.addEqMul_49]

theorem morGtIdentity_15 (α β : K) (w : MatrixInProof_2 M) : S.morGt α • S.morGt β • w = S.morGt (α + β) • w := by
  rw [← mul_smul, ← S.morGtIdentity_7]

theorem wIdentity_24 (w : MatrixInProof_2 M) : S.mvPolynomialEqDet 0 • w = w := by
  rw [show S.mvPolynomialEqDet 0 = 1 from S.signInl.oneIdentity_79, one_smul]

theorem morGtEqW (w : MatrixInProof_2 M) : S.morGt 0 • w = w := by
  rw [show S.morGt 0 = 1 from S.signInr.oneIdentity_79, one_smul]

theorem morGtIdentity_11 (t : K) (w : MatrixInProof_2 M) : addLeMax_2 S.mvPolynomialEqDet S.morGt t • w = S.mvPolynomialEqDet t • S.morGt (-t⁻¹) • S.mvPolynomialEqDet t • w := by
  rw [addLeMax_2, mul_smul, mul_smul]

theorem morGtEqMatrix {t : K} (ht : t ≠ 0) : addLeMax_2 S.mvPolynomialEqDet S.morGt t • S.toSubalgebraEndIdemSupportIdentityData_2.w₀ = S.toSubalgebraEndIdemSupportIdentityData_2.matrixInProof_587 := by
  rw [S.morGtIdentity_11, S.morGtIdentity_9 ht, S.morGtIdentity_15, neg_add_cancel, S.morGtEqW, S.matrixIdentity_542]

theorem morGtIdentity_18 {t : K} (ht : t ≠ 0) : addLeMax_2 S.mvPolynomialEqDet S.morGt t • S.toSubalgebraEndIdemSupportIdentityData_2.matrixInProof_587 = S.toSubalgebraEndIdemSupportIdentityData_2.w₀ := by
  rw [S.morGtIdentity_11, S.matrixIdentity_542, S.morGtIdentity_6 (neg_ne_zero.2 (inv_ne_zero ht)), inv_neg, inv_inv,
    S.addIdentity_378, add_neg_cancel, S.wIdentity_24]

theorem morGtIdentity_10 {t : K} (ht : t ≠ 0) (a : K) :
    addLeMax_2 S.mvPolynomialEqDet S.morGt t • S.mvPolynomialEqDet a • S.toSubalgebraEndIdemSupportIdentityData_2.w₀ = S.morGt (-a / t ^ 2) • S.toSubalgebraEndIdemSupportIdentityData_2.matrixInProof_587 := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [S.wIdentity_24, S.morGtEqMatrix ht, neg_zero, zero_div, S.morGtEqW]
  rw [S.morGtIdentity_11, S.addIdentity_378]
  rcases eq_or_ne (t + a) 0 with h | h
  · rw [h, S.wIdentity_24, S.morGtIdentity_3, S.morGtIdentity_9 ht, eq_neg_of_add_eq_zero_right h]
    field_simp
  have hc : -t⁻¹ + (t + a)⁻¹ = -a / (t * (t + a)) := by field_simp; ring
  have hx : t + (-a / (t * (t + a)))⁻¹ = (-a / t ^ 2)⁻¹ := by field_simp; ring
  rw [S.morGtIdentity_9 h, S.morGtIdentity_15, hc, S.morGtIdentity_6 (by simp [*]), S.addIdentity_378, hx,
    S.morGtIdentity_9 (by simp [*]), inv_inv]

theorem mulEqTor (t : Kˣ) :
    addLeMax_2 S.mvPolynomialEqDet S.morGt t * (addLeMax_2 S.mvPolynomialEqDet S.morGt 1)⁻¹ = S.toSubalgebraEndIdemSupportIdentityData_2.tor (fun i => -2 * i - 1) t := by
  have hu := S.mulEqTor_3 1 t
  have hvImpl := S.morGtEqTor (-1) t
  simp only [one_mul, neg_one_mul] at hu hvImpl
  have hs := SubalgebraEndIdemSupportIdentityData_2.torIdentity_7 (S.morGtEqMatrix one_ne_zero) (S.morGtIdentity_18 one_ne_zero) id t
  calc _ = (S.toSubalgebraEndIdemSupportIdentityData_2.tor id t)⁻¹ * (addLeMax_2 S.mvPolynomialEqDet S.morGt 1 * S.toSubalgebraEndIdemSupportIdentityData_2.tor id t) * (addLeMax_2 S.mvPolynomialEqDet S.morGt 1)⁻¹ := by
        simp only [addLeMax_2, inv_one, hu, hvImpl]
        group
    _ = _ := by
        rw [hs, ← mul_assoc, mul_inv_cancel_right, inv_mul_eq_iff_eq_mul, ← SubalgebraEndIdemSupportIdentityData_2.torIdentity_6]
        congr 1
        funext i
        simp only [id, Pi.add_apply]
        ring

theorem submonoidInProof_26 {n : M.toSubmoduleSystem.subalgebraEndˣ} (h₀ : n • S.toSubalgebraEndIdemSupportIdentityData_2.w₀ = S.toSubalgebraEndIdemSupportIdentityData_2.matrixInProof_587) (h₁ : n • S.toSubalgebraEndIdemSupportIdentityData_2.matrixInProof_587 = S.toSubalgebraEndIdemSupportIdentityData_2.w₀)
    (a : K) : S.toSubalgebraEndIdemSupportIdentityData_2.submonoidInProof_5 (n * S.mvPolynomialEqDet a * n⁻¹).1 := fun i j hij => by
  have hl : S.π i * n.1 = n.1 * S.π (-i - 1) := by rw [SubalgebraEndIdemSupportIdentityData_2.mulIdentity_803 h₀ h₁, show -(-i - 1) - 1 = i by ring]
  have hr := SubalgebraEndIdemSupportIdentityData_2.mulIdentity_803 (inv_smul_eq_iff.2 h₁.symm) (inv_smul_eq_iff.2 h₀.symm) j
  have e : S.π i * (n * S.mvPolynomialEqDet a * n⁻¹).1 * S.π j = n.1 * (S.π (-i - 1) * S.u a * S.π (-j - 1)) * (n⁻¹).1 := by
    show S.π i * (n.1 * S.u a * (n⁻¹).1) * S.π j = _
    simp only [← mul_assoc, hl]
    simp only [mul_assoc, hr]
  rcases hij.lt_or_eq with h | rfl
  · rw [e, S.updateMembership a _ _ (by omega), mul_zero, zero_mul, S.supportIdentity i j h.ne]
  · rw [e, S.signInl.wittVector_3, ← hl, mul_assoc, Units.mul_inv, mul_one, S.idem]

theorem morGtIdentity_17 {t : K} (ht : t ≠ 0) (a : K) :
    addLeMax_2 S.mvPolynomialEqDet S.morGt t * S.mvPolynomialEqDet a = S.morGt (-a / t ^ 2) * addLeMax_2 S.mvPolynomialEqDet S.morGt t := by
  have h₀ := S.morGtEqMatrix ht
  have fix : ((S.morGt (-a / t ^ 2))⁻¹ * (addLeMax_2 S.mvPolynomialEqDet S.morGt t * S.mvPolynomialEqDet a * (addLeMax_2 S.mvPolynomialEqDet S.morGt t)⁻¹)) • S.toSubalgebraEndIdemSupportIdentityData_2.matrixInProof_587 =
      S.toSubalgebraEndIdemSupportIdentityData_2.matrixInProof_587 := by
    simp only [mul_smul]
    rw [inv_smul_eq_iff.2 h₀.symm, S.morGtIdentity_10 ht, inv_smul_smul]
  rw [← mul_inv_eq_iff_eq_mul, eq_comm, ← inv_mul_eq_one]
  refine Units.ext <| SubalgebraEndIdemSupportIdentityData_2.submonoidInProof_5.cEqOne ((S.submonoidInProof_25 (-(-a / t ^ 2))).mul (S.submonoidInProof_26 h₀ (S.morGtIdentity_18 ht) a))
    fun k => ?_
  have e := congrFun fix (-k)
  change (S.toSubalgebraEndIdemSupportIdentityData_2.valuationStrictBound_2 (-(-k))).subInProof_3 _ = S.toSubalgebraEndIdemSupportIdentityData_2.valuationStrictBound_2 (-(-k)) at e
  rw [neg_neg] at e
  exact e.le

theorem morGtIdentity_13 {t : K} (ht : t ≠ 0) (b : K) :
    addLeMax_2 S.mvPolynomialEqDet S.morGt t * S.morGt b = S.mvPolynomialEqDet (-(t ^ 2 * b)) * addLeMax_2 S.mvPolynomialEqDet S.morGt t := by
  have hn : addLeMax_2 S.mvPolynomialEqDet S.morGt (-t) = (addLeMax_2 S.mvPolynomialEqDet S.morGt t)⁻¹ := by
    simp only [addLeMax_2, mvPolynomialEqDet, morGt, inv_neg, neg_neg, S.signInl.unitsEq, S.signInr.unitsEq]
    group
  have h := S.morGtIdentity_17 (neg_ne_zero.2 ht) (-(t ^ 2 * b))
  rw [hn, show -(-(t ^ 2 * b)) / (-t) ^ 2 = b by field_simp, inv_mul_eq_iff_eq_mul, ← mul_assoc,
    eq_mul_inv_iff_mul_eq] at h
  exact h.symm

theorem idealBound_2 : ∃ ρ : SpecialLinearGroup (Fin 2) K →* M.toSubmoduleSystem.subalgebraEndˣ, (∀ α, ρ (specialLinearGroup_3 α) = S.mvPolynomialEqDet α) ∧
    (∀ β, ρ (specialLinearGroup β) = S.morGt β) ∧ ∀ t : Kˣ, ρ (specialLinearGroup_2 t) = S.toSubalgebraEndIdemSupportIdentityData_2.tor (fun i => -2 * i - 1) t := by
  have e := fun x (hx : x ≠ 0) => S.mulEqTor (Units.mk0 x hx)
  simp only [Units.val_mk0] at e
  obtain ⟨ρ, hl, hu⟩ := existsSpecialLinearGroup S.mvPolynomialEqDet S.morGt S.addEqMul_49 S.morGtIdentity_7 (fun t ht a => S.morGtIdentity_17 ht a)
    (fun t ht b => S.morGtIdentity_13 ht b) fun s hs t ht => by
      rw [e s hs, e t ht, e (s * t) (mul_ne_zero hs ht), ← SubalgebraEndIdemSupportIdentityData_2.torIdentity_3]
      congr 1; ext; simp
  refine ⟨ρ, hl, hu, fun t => ?_⟩
  rw [← S.mulEqTor t, ← _root_.ArithmeticProofFramework.ResidueGeometry.mulEqTor t, map_mul, map_inv]
  simp only [addLeMax_2, map_mul, hl, hu]
end SubalgebraEndUZeroStabData
end ArithmeticProofFramework.ResidueGeometry
