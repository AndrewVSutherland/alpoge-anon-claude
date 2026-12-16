import P.PureShimuraVarieties.HermitianSymmetricDomains.EvalDistinctExpSymCondition
set_option autoImplicit false
noncomputable section
namespace PureShimura.ChevalleyGroups
open Matrix PureShimura.L
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {R : Type} [CommRing R]
variable {i j : Fin n} {m : ℤ} {ν : Fin l → ℤ}

theorem singleIdentity_128 (ν) (u : Rˣ) (i) : H.finrankEqSubmodule ν u * ad H.L R (Pi.single i 1) = ((u ^ (H.wt i ⬝ᵥ ν) : Rˣ) : R) • (ad H.L R (Pi.single i 1) * H.finrankEqSubmodule ν u) := by
  rw [derivativeEqCoeff]
  ext a b
  by_cases e : H.L.c i a b = 0
  · simp [SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, e]
  · simp [SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, H.grImpl _ _ _ e, _root_.zpow_add, mul_comm, mul_left_comm]
theorem aevalSingleIdentity (ν) (u : Rˣ) : MvPolynomialIsHomogeneousCondition H.L (H.finrankEqSubmodule ν u) := aevalInProof_4 fun i => by
  rw [singleIdentity_128, SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, diagonal_mulVec_single, ← smul_eq_mul _ (1 : R), Pi.single_smul, matrixMapSmulEq, smul_mul_assoc]
theorem ofIsomorphicEquiv (ν) (u v : Rˣ) : H.finrankEqSubmodule ν u * H.finrankEqSubmodule ν v = H.finrankEqSubmodule ν (u * v) := by simp [SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, _root_.mul_zpow]
theorem singleEqMul (ν μ) (u : Rˣ) : H.finrankEqSubmodule ν u * H.finrankEqSubmodule μ u = H.finrankEqSubmodule (ν + μ) u := by simp [SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, _root_.zpow_add]
theorem singleIdentity_10 (ν) : H.finrankEqSubmodule ν (1 : Rˣ) = 1 := by simp [SingleSubmoduleSpanCoprimeData.finrankEqSubmodule]
theorem mulIdentity_286 {g : FlipCondition n R} {c : R} (h : g * ad H.L R (Pi.single i 1) = c • (ad H.L R (Pi.single j 1) * g)) (a : R) : g * x H i a = x H j (c * a) * g := by
  simp only [x, pow_two, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc g, h, mul_assoc _ g,
    smul_smul, mul_assoc (ad H.L R (Pi.single j 1))]
  congr 2 <;> ring_nf
theorem mulEqPow_4 (ν) (u : Rˣ) (i) (a : R) : H.finrankEqSubmodule ν u * x H i a = x H i ((u ^ (H.wt i ⬝ᵥ ν) : Rˣ) * a) * H.finrankEqSubmodule ν u :=
  mulIdentity_286 (singleIdentity_128 ν u i) a

theorem isSl2TripleInProof {X Y : FlipCondition n R} {h μ a b u w : R} (hh : 2 * h = 1) (hu : u = 1 + μ * a * b)
    (hw : u * w = 1) {v : MatrixMvPolynomialCondition n R} (k : ℕ) (hk : k ≤ 2) (x0 : X *ᵥ v = 0) (x1 : X *ᵥ Y *ᵥ v = (k * μ) • v)
    (x2Impl : X *ᵥ Y *ᵥ Y *ᵥ v = ((2 * k - 2) * μ) • Y *ᵥ v) (y1Impl : k = 0 → Y *ᵥ v = 0) (y2 : k ≤ 1 → Y *ᵥ Y *ᵥ v = 0) :
    (1 + a • X + (h * a ^ 2) • X ^ 2) *ᵥ (1 + b • Y + (h * b ^ 2) • Y ^ 2) *ᵥ v =
      u ^ k • (1 + (b * w) • Y + (h * (b * w) ^ 2) • Y ^ 2) *ᵥ v := by
  simp only [pow_two X, pow_two Y, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_add,
    mulVec_smul, x0, x1, x2Impl, mulVec_zero, smul_zero, add_zero]
  interval_cases k
  · simp [y1Impl rfl]
  · simp only [y2 le_rfl]
    match_scalars <;> first | linear_combination -hu | linear_combination (-b) * hw
  · match_scalars
    · linear_combination (-u - 1 - μ * a * b) * hu + (μ * a * b) ^ 2 * (2 * h + 1) * hh
    · linear_combination (-b) * hu - b * u * hw + a * b ^ 2 * μ * hh
    · linear_combination (-h * b ^ 2 * (u * w + 1)) * hw
variable (H R ν) in
def submoduleInProof_3 (k : ℤ) : Submodule R (MatrixMvPolynomialCondition n R) := .pi {a | H.wt a ⬝ᵥ ν ≠ k} ⊥
theorem singleMemSubmodule_5 {k d : ℤ} {v : MatrixMvPolynomialCondition n R} (h : v ∈ submoduleInProof_3 H R ν k) (e : H.wt i ⬝ᵥ ν = d) : ad H.L R (Pi.single i 1) *ᵥ v ∈ submoduleInProof_3 H R ν (k + d) :=
  fun a ha => show _ ⬝ᵥ _ = (0 : R) from Finset.sum_eq_zero fun b _ => by
    by_cases c : H.wt b ⬝ᵥ ν = k
    · exact mul_eq_zero_of_left (singleMemSubmodule_2 (S := {H.wt i}) rfl a b fun f => ha (by
        rw [sub_eq_iff_eq_add.1 f, add_dotProduct, e, c, add_comm])) _
    · exact mul_eq_zero_of_right _ (h b c)
theorem diagonalIdentity_14 {k : ℤ} {v : MatrixMvPolynomialCondition n R} (h : v ∈ submoduleInProof_3 H R ν k) (f : ℤ → R) : (diagonal fun a => f (H.wt a ⬝ᵥ ν)) *ᵥ v = f k • v :=
  funext fun a => by
    by_cases c : H.wt a ⬝ᵥ ν = k
    · simp [mulVec_diagonal, c]
    · simp [mulVec_diagonal, show v a = 0 from h a c]
theorem singleEqZero_2 (i) : ad H.L R (Pi.single i 1) *ᵥ Pi.single i 1 = 0 := funext fun a => by
  have := H.L.alt i i a
  simp [derivativeEqCoeff, show H.L.c i a i = 0 by omega]
theorem singleMemSubmodule_4 (s) : Pi.single s (1 : R) ∈ submoduleInProof_3 H R ν (H.wt s ⬝ᵥ ν) := fun _ f => Pi.single_eq_of_ne (fun g => f (by rw [g])) _
theorem EvalDistinctExpSymCondition.existsCharZeroIsAlgClosed (c : EvalDistinctExpSymCondition H i j m ν) : H.wt j = -H.wt i := eq_neg_of_add_eq_zero_right c.topInProof
theorem EvalDistinctExpSymCondition.differentiableAtGtIntegral (c : EvalDistinctExpSymCondition H i j m ν) : H.wt i ≠ 0 := fun f => by simpa [f] using c.two
theorem EvalDistinctExpSymCondition.j2Impl (c : EvalDistinctExpSymCondition H i j m ν) : H.wt j ⬝ᵥ ν = -2 := by rw [c.existsCharZeroIsAlgClosed, neg_dotProduct, c.two]
theorem EvalDistinctExpSymCondition.valueNeZero_32 (c : EvalDistinctExpSymCondition H i j m ν) : H.wt j ≠ 0 := fun f => by simpa [f] using c.j2Impl
theorem EvalDistinctExpSymCondition.z (c : EvalDistinctExpSymCondition H i j m ν) {k v} (h : v ∈ submoduleInProof_3 H R ν k) (f : k < -2 ∨ 2 < k) : v = 0 := funext fun a => h a fun g => by
  have := c.valuationLePow a; omega
theorem EvalDistinctExpSymCondition.singleIdentity_5 (c : EvalDistinctExpSymCondition H i j m ν) (γ : TwoFamGenSymData H R) {μ : R} (prodEqMul : 2 * μ = m) {k v} (h : v ∈ submoduleInProof_3 H R ν k) :
    ad H.L R (Pi.single i 1) *ᵥ ad H.L R (Pi.single j 1) *ᵥ v = ad H.L R (Pi.single j 1) *ᵥ ad H.L R (Pi.single i 1) *ᵥ v + (k * μ) • v := by
  rw [← sub_eq_iff_eq_add', mulVec_mulVec, mulVec_mulVec, ← sub_mulVec, ← diagonalIdentity_14 h fun k => k * μ, derivativeEqCoeff, derivativeEqCoeff]
  congr 1
  ext s t
  have := congrArg (Int.cast : ℤ → R) (congrFun₂ c.colIdentity s t)
  refine γ.two.mul_left_cancel ?_
  by_cases f : s = t <;> simpa [f, Matrix.mul_apply, ← prodEqMul, mul_comm, mul_left_comm, mul_assoc, -zsmul_eq_mul] using this
theorem TwoFamGenSymData.relIndexIdentity (γ : TwoFamGenSymData H R) {a : R} (h : IsUnit a) : ∃ μ : R, 2 * μ = a ∧ IsUnit μ :=
  ⟨Ring.inverse 2 * a, by rw [← mul_assoc, Ring.mul_inverse_cancel _ γ.two, one_mul], γ.two.ringInverse.mul h⟩
theorem EvalDistinctExpSymCondition.ackMembership (c : EvalDistinctExpSymCondition H i j m ν) (γ : TwoFamGenSymData H R) (hm : IsUnit (m : R)) (a b : R) (u : Rˣ) (e : 2 * u.1 = 2 + m * a * b) :
    x H i a * x H j b = x H j (b * u⁻¹.1) * H.finrankEqSubmodule ν u * x H i (a * u⁻¹.1) := by
  have hh := Ring.mul_inverse_cancel _ γ.two
  have hi := c.differentiableAtGtIntegral
  have j2Impl := c.j2Impl
  have hj := c.valueNeZero_32
  obtain ⟨μ, prodEqMul, mu⟩ := γ.relIndexIdentity hm
  have z : ∀ {k v}, v ∈ submoduleInProof_3 H R ν k → k < -2 ∨ 2 < k → v = 0 := c.z
  have colIdentity : ∀ {k v}, v ∈ submoduleInProof_3 H R ν k → ad H.L R (Pi.single i 1) *ᵥ ad H.L R (Pi.single j 1) *ᵥ v = ad H.L R (Pi.single j 1) *ᵥ ad H.L R (Pi.single i 1) *ᵥ v + (k * μ) • v := c.singleIdentity_5 γ prodEqMul
  have top : ∀ (k : ℕ) {v}, k ≤ 2 → v ∈ submoduleInProof_3 H R ν k → ad H.L R (Pi.single i 1) *ᵥ v = 0 →
      (x H i a * x H j b) *ᵥ v = (x H j (b * u⁻¹.1) * H.finrankEqSubmodule ν u * x H i (a * u⁻¹.1)) *ᵥ v := fun k v hk h x0 => by
    have h1 := singleMemSubmodule_5 h j2Impl
    have x1 := colIdentity h
    have x2Impl := colIdentity h1
    rw [x0, mulVec_zero, zero_add] at x1
    rw [x1, mulVec_smul, ← add_smul] at x2Impl
    have y2 : k ≤ 1 → ad H.L R (Pi.single j 1) *ᵥ ad H.L R (Pi.single j 1) *ᵥ v = 0 := fun f => z (singleMemSubmodule_5 h1 j2Impl) (by omega)
    have := isSl2TripleInProof (X := ad H.L R (Pi.single i 1)) (Y := ad H.L R (Pi.single j 1)) (a := a) (b := b) hh
      (γ.two.mul_left_cancel (by rw [e, ← prodEqMul]; ring)) u.mul_inv k hk x0 (by simpa using x1)
      (x2Impl.trans (by congr 1; push_cast; ring)) (fun f => (γ.two.mul mu).neg.smul_eq_zero.1 (by
        rw [y2 (by omega), mulVec_zero, f] at x2Impl; rw [x2Impl]; congr 1; push_cast; ring)) y2
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, show x H i (a * u⁻¹.1) *ᵥ v = v by
      simp [x, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, x0], SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, diagonalIdentity_14 h fun k => ((u ^ k : Rˣ) : R), mulVec_smul]
    simpa only [x, zpow_natCast, Units.val_pow_eq_pow_val] using this
  have p1 := (γ.mulInverseCancelTwo hi a).mul (γ.mulInverseCancelTwo hj b)
  have p2 := ((γ.mulInverseCancelTwo hj (b * u⁻¹.1)).mul (aevalSingleIdentity ν u)).mul (γ.mulInverseCancelTwo hi (a * u⁻¹.1))
  have sg : ∀ s, Pi.single s (1 : R) ∈ submoduleInProof_3 H R ν (H.wt s ⬝ᵥ ν) := singleMemSubmodule_4
  have fj : (x H i a * x H j b) *ᵥ Pi.single j 1 = (x H j (b * u⁻¹.1) * H.finrankEqSubmodule ν u * x H i (a * u⁻¹.1)) *ᵥ Pi.single j 1 := by
    have s0 := j2Impl ▸ sg j
    have s1 := singleMemSubmodule_5 s0 c.two
    have s2 := singleMemSubmodule_5 s1 c.two
    have b0Impl := colIdentity s0
    have b1Impl := colIdentity s1
    rw [singleEqZero_2, mulVec_zero, eq_comm, add_eq_zero_iff_eq_neg] at b0Impl
    rw [b0Impl, mulVec_neg, mulVec_smul, eq_comm, ← eq_sub_iff_add_eq] at b1Impl
    have d := fun k v (h : v ∈ submoduleInProof_3 H R ν k) => diagonalIdentity_14 h fun k => ((u ^ k : Rˣ) : R)
    simp only [← mulVec_mulVec, x, add_mulVec, smul_mulVec, pow_two (ad _ _ _), one_mulVec, singleEqZero_2, mulVec_zero, smul_zero,
      add_zero, mulVec_add, mulVec_smul, SingleSubmoduleSpanCoprimeData.finrankEqSubmodule, d _ _ s0, d _ _ s1, d _ _ s2, b0Impl, b1Impl, mulVec_neg, mulVec_sub]
    have hw := u.mul_inv
    have hu : u.1 = 1 + μ * a * b := γ.two.mul_left_cancel (by rw [e, ← prodEqMul]; ring)
    norm_num only
    rw [zpow_zero, _root_.zpow_neg, zpow_ofNat, ← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_one]
    generalize u⁻¹.1 = w at *
    generalize Ring.inverse (2 : R) = h at *
    match_scalars <;> grind
  generalize x H i a * x H j b = P at *
  generalize x H j (b * u⁻¹.1) * H.finrankEqSubmodule ν u * x H i (a * u⁻¹.1) = Q at *
  have totalDegreeIffEval : ∀ {v}, P *ᵥ v = Q *ᵥ v → P *ᵥ ad H.L R (Pi.single j 1) *ᵥ v = Q *ᵥ ad H.L R (Pi.single j 1) *ᵥ v := fun h => by rw [p1.colIdentity, p2.colIdentity, fj, h]
  have cn : ∀ {t : R} {v}, IsUnit t → P *ᵥ t • v = Q *ᵥ t • v → P *ᵥ v = Q *ᵥ v := fun f h =>
    f.smul_left_cancel.1 (by rwa [mulVec_smul, mulVec_smul] at h)
  have t2 := fun v (h : v ∈ submoduleInProof_3 H R ν 2) => top 2 le_rfl h (z (singleMemSubmodule_5 h c.two) (by omega))
  have t1 := fun v (h : v ∈ submoduleInProof_3 H R ν 1) => top 1 one_le_two h (z (singleMemSubmodule_5 h c.two) (by omega))
  have t0 : ∀ v ∈ submoduleInProof_3 H R ν 0, P *ᵥ v = Q *ᵥ v := fun v h => by
    have h2 := singleMemSubmodule_5 h c.two
    have := top 0 zero_le_two (sub_mem (Submodule.smul_mem _ (2 * μ) h) (singleMemSubmodule_5 h2 j2Impl)) (by
      rw [mulVec_sub, colIdentity h2, z (singleMemSubmodule_5 h2 c.two) (by omega), mulVec_smul]; simp)
    rw [mulVec_sub, mulVec_sub, totalDegreeIffEval (t2 _ h2), sub_left_inj] at this
    exact cn (γ.two.mul mu) this
  have matrixInProof_26 : ∀ {k v}, v ∈ submoduleInProof_3 H R ν k → k < 0 → IsUnit ((k : R) * μ) → P *ᵥ ad H.L R (Pi.single i 1) *ᵥ v = Q *ᵥ ad H.L R (Pi.single i 1) *ᵥ v → P *ᵥ v = Q *ᵥ v :=
    fun h f g t => cn g (by
      have := colIdentity h
      rw [z (singleMemSubmodule_5 h j2Impl) (by omega), mulVec_zero, eq_comm, add_eq_zero_iff_neg_eq] at this
      rw [← this, mulVec_neg, mulVec_neg, totalDegreeIffEval t])
  refine Matrix.ext_of_mulVec_single fun s => ?_
  have h := sg s
  obtain ⟨l1, l2Impl⟩ := c.valuationLePow s
  generalize H.wt s ⬝ᵥ ν = k at *
  interval_cases k
  exacts [matrixInProof_26 h (by omega) (by simpa using (γ.two.mul mu).neg) (t0 _ (singleMemSubmodule_5 h c.two)),
    matrixInProof_26 h (by omega) (by simpa using mu) (t1 _ (singleMemSubmodule_5 h c.two)), t0 _ h, t1 _ h, t2 _ h]

end PureShimura.ChevalleyGroups
