import P.MixedShimuraVarieties.JacobiForms.Hat

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.JacobiForms
open Matrix Complex SiegelModularVarieties MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n : ℕ} {Γ : Subgroup (submoduleAddSubmonoid g)} {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))}

def subgroupRingAut {G : ℕ} {ι : Type} (e : ι → idealMvPowerSeries_2 G → ℤ) : Subgroup (submoduleAddSubmonoid G) where
  carrier := {γ | ∀ j, γ.1 *ᵥ e j = e j}
  one_mem' := fun _ => one_mulVec _
  mul_mem' := fun a b j => by rw [Submonoid.coe_mul, ← mulVec_mulVec, b j, a j]
  inv_mem' := fun {γ} a j => by
    conv_lhs => rw [← a j, mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel]
    exact one_mulVec _
def subgroupInProof_15 (H : LstSubgroupCondition) (Γ : Subgroup (submoduleAddSubmonoid g)) (n : ℕ) : Subgroup (submoduleAddSubmonoid (g + (n + 1))) :=
  hat H Γ (n + 1) ⊓ subgroupRingAut fun j : Fin n => Pi.single (e3Impl g (n + 1) (.inr (.inr j.succ))) 1
def toAffinePoint (T : Pt (g + (n + 1))) (y : Fin n → ℂ) : aevalIdentityFromCols g n := (rankLeMinpoly T, mapsToIdentity (rankLeMinpoly T) fun i => morGt T i 0, y)
def arithmeticActionDistBound (γ : submoduleAddSubmonoid (g + (n + 1))) (p : aevalIdentityFromCols g n) : aevalIdentityFromCols g n := toAffinePoint (arithmeticActionImpl γ.1 (mvPolynomialPolynomial_3 p)) p.2.2
def ofRealIdentity_6 (g n : ℕ) (t : ℂ) : Pt (g + (n + 1)) := distBound_6 g (t • single 0 0 1)

theorem singleSubalgebra {R : Type} [CommRing R] (t : R) : (t • single 0 0 1 : subalgebraInProof_3 (n + 1) R).IsSymm :=
  IsSymm.smul (transpose_single _ _ _) t
theorem singleIsSymm (y : Fin n → ℂ) (t : ℂ) : (logLeNatAbs y + t • single 0 0 1).IsSymm := (isSymm_diagonal _).add (singleSubalgebra t)
theorem matrixEqZero_141 (l : idealMvPowerSeries_2 g → ℤ) : (matrixInProof_81 (comapIffValuation n l))ᵀ * J (Fin g) ℚ * matrixInProof_81 (comapIffValuation n l) = 0 := by
  rw [matrixInProof_81, inrFIffSingleGt _ Int.cast_zero, Matrix.mul_assoc, mulIdentity_174, mulEqSingle]
  simp [J, dotProduct, mulVec, Fintype.sum_sum_type, one_apply, mul_comm]
theorem castInProof_22 (A : matrixSymplecticGroup g ℤ) (l : idealMvPowerSeries_2 g → ℤ) : toR (derivationInProof A) *ᵥ (fun i => (l i : ℝ)) = fun i => ((A *ᵥ l) i : ℝ) := by
  funext i; simp [toR, derivationInProof, mulVec, dotProduct]
theorem elimEqAdd (τ : Pt g) (v w : idealMvPowerSeries_2 g → ℝ) : mapsToIdentity τ v + mapsToIdentity τ w = mapsToIdentity τ (v + w) := by
  rw [mapsToIdentity, mapsToIdentity, mapsToIdentity, ← mulVec_add]; congr 1; funext i; simp
theorem submoduleMatrixIffSingle {S : Pt (n + 1)} : S ∈ submoduleMatrix_6 ℂ (subInProof_14 n) ↔ ∃ t : ℂ, t • single 0 0 1 = S := by
  have e : ∀ a : ℚ, (a • single 0 0 1 : subalgebraInProof_3 (n + 1) ℚ).map (Rat.cast : ℚ → ℂ) = (a : ℂ) • single 0 0 1 := fun a => by
    ext i j; simp [single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
  refine ⟨fun h => Submodule.mem_span_singleton.1 (Submodule.span_le.2 ?_ h), ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hA
    exact Submodule.mem_span_singleton.2 ⟨a, (e a).symm⟩
  · rintro ⟨t, rfl⟩
    exact Submodule.smul_mem _ t (Submodule.subset_span ⟨_, Submodule.mem_span_singleton.2 ⟨1, rfl⟩,
      (e 1).trans (by rw [Rat.cast_one, one_smul])⟩)
theorem isSymmInProof_7 : ∀ S ∈ subInProof_14 n, S.IsSymm := fun S h => by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
  exact singleSubalgebra a
theorem singleEqProd {μ : subalgebraInProof_3 (n + 1) ℚ} {α : Fin n → ℕ} (h : ∀ j, μ j.succ j.succ = α j / 2) {y : Fin n → ℂ}
    (hy : ∀ j, y j ≠ 0) (t : ℂ) : charPIsLocalRing μ (logLeNatAbs y + t • single 0 0 1) = eeImpl (μ 0 0 * t) * ∏ j, y j ^ α j := by
  have e : (μ.map (Rat.cast : ℚ → ℂ) * (logLeNatAbs y + t • single 0 0 1)).trace =
      μ 0 0 * t + ∑ j, α j / 2 * (log (y j) / (Real.pi * I)) := by
    rw [Matrix.mul_add, trace_add, Matrix.mul_smul, trace_smul, trace_mul_single, logLeNatAbs, add_comm]
    simp [trace, Fin.sum_univ_succ, h, mul_comm]
  rw [charPIsLocalRing, e, eeImpl, eeImpl, mul_add, exp_add, Finset.mul_sum, exp_sum]
  congr 2
  funext j
  have p : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [show 2 * (Real.pi : ℂ) * I * (α j / 2 * (log (y j) / (Real.pi * I))) = α j * log (y j) by field_simp,
    exp_nat_mul, exp_log (hy j)]

variable (H : LstSubgroupCondition) {γ δ : submoduleAddSubmonoid (g + (n + 1))} {p q : aevalIdentityFromCols g n} {T : Pt (g + (n + 1))}
theorem existsSingle (h : γ ∈ subgroupInProof_15 H Γ n) : ∃ γ₀ ∈ Γ, ∃ (l : idealMvPowerSeries_2 g → ℤ) (x : ℤ), ProjectiveVarietiesCondition_5 γ γ₀ (comapIffValuation n l) ((x : ℚ) • single 0 0 1) := by
  obtain ⟨⟨a, γ₀, h0, e⟩, f⟩ := h
  obtain ⟨γ₁, b, κ, d⟩ := H.mulEqSubring a
  obtain rfl : γ₀ = γ₁ := Subtype.ext (e.trans (H.coeffMembershipEqToBlocks d))
  have z : ∀ x (j : Fin n), x ≠ .inr (.inr j.succ) → γ.1 (e3Impl g _ x) (e3Impl g _ (.inr (.inr j.succ))) = 0 := fun x j hx => by
    simpa [hx] using congrFun (f j) (e3Impl g _ x)
  obtain ⟨l, rfl⟩ : ∃ l, b = comapIffValuation n l := ⟨fun i => b i 0, Matrix.ext fun i j =>
    Fin.cases rfl (fun j => (d.hb i _).trans (z _ j nofun)) j⟩
  have k := d.homogeneousComponentEqBind
  simp only [matrixEqZero_141, smul_zero, sub_zero] at k
  have k1Impl : ∀ i (j : Fin n), κ i j.succ = 0 := fun i j => by rw [k, z (.inr (.inl i)) j nofun, Int.cast_zero]
  refine ⟨γ₀, h0, l, γ.1 (e3Impl g _ (.inr (.inl 0))) (e3Impl g _ (.inr (.inr 0))), ?_⟩
  convert d
  clear * - k k1Impl d
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp [k]
    · rw [d.subIsSymm.apply, k1Impl]; simp [(Fin.succ_ne_zero i).symm]
  · rw [k1Impl]; simp [(Fin.succ_ne_zero j).symm]

theorem existsSingle_2 {γ₀ : submoduleAddSubmonoid g} (h : γ₀ ∈ Γ) (l : idealMvPowerSeries_2 g → ℤ) : ∃ γ ∈ subgroupInProof_15 H Γ n, ProjectiveVarietiesCondition_5 γ γ₀ (comapIffValuation n l) (((0 : ℤ) : ℚ) • single 0 0 1) := by
  obtain ⟨γ, d⟩ := H.intermediateFieldEqTrdeg γ₀ (comapIffValuation n l) (singleSubalgebra ((0 : ℤ) : ℚ)) fun i j => ⟨0, by simp [matrixEqZero_141]⟩
  refine ⟨γ, ⟨⟨d.baseVarInProof_4, γ₀, h, (H.coeffMembershipEqToBlocks d).symm⟩, fun j => funext fun x => Int.cast_injective (α := ℚ) ?_⟩, d⟩
  obtain ⟨x, rfl⟩ := (e3Impl g _).surjective x
  rw [mulVec_single_one]
  refine (congrFun (congrFun d.eq _) _).trans ?_
  rw [mulMembership, matrixEqZero_141]
  rcases x with i | i | i <;> simp [detEqFromCols, matrixInProof_81, comapIffValuation, Pi.single_apply, one_apply]

include H
theorem arithmeticActionIdentity_135 {γ₀ : submoduleAddSubmonoid g} {l : idealMvPowerSeries_2 g → ℤ} {x : ℤ} (d : ProjectiveVarietiesCondition_5 γ γ₀ (comapIffValuation n l) ((x : ℚ) • single 0 0 1)) {τ : Pt g}
    (hτ : τ ∈ pNeEval g) (v : idealMvPowerSeries_2 g → ℝ) {s : Pt (n + 1)} (hs : s.IsSymm) : arithmeticActionImpl γ.1 (mvPolynomialEqAeval τ (comapIffValuation n v) s) =
      mvPolynomialEqAeval (arithmeticActionImpl γ₀.1 τ) (comapIffValuation n (toR (derivationInProof γ₀.1) *ᵥ v + fun i => (l i : ℝ)))
        (s + ((x - subringIdentity (fun i => l i) (toR (derivationInProof γ₀.1) *ᵥ v) : ℝ) : ℂ) • single 0 0 1) := by
  have e : matrixInProof_4 (matrixInProof_81 (comapIffValuation n l)) = comapIffValuation n fun i => (l i : ℝ) := by
    rw [matrixInProof_81, inrFIffSingleGt _ Int.cast_zero, matrixInProof_4, inrFIffSingleGt _ Rat.cast_zero]; simp
  rw [H.mulMembershipEqToR hτ _ hs d, mvPolynomialPolynomial_2, e, mulIdentity_174, ← addIdentity_178, bkImpl, Matrix.mul_assoc, Matrix.mul_assoc, mulIdentity_174, mulEqSingle, mulIdentity_174, mulEqSingle,
    ← subringIdentity, ← subringIdentity, subringIdentityIdentity_3]
  clear * -
  congr 2
  ext i j
  simp only [matrixInProof_12, matrixInProof_4, map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, single_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

theorem singleSubalgebraEq {τ : Pt g} (hτ : τ ∈ pNeEval g) (v : idealMvPowerSeries_2 g → ℝ) {s : Pt (n + 1)} (hs : s.IsSymm) (y : Fin n → ℂ) :
    toAffinePoint (mvPolynomialEqAeval τ (comapIffValuation n v) s) y = (τ, mapsToIdentity τ v, y) := by rw [toAffinePoint, H.subIsSymmEq hτ _ hs, H.morGtEqV hτ _ hs]; rfl
theorem addIdentity_1079 (h : T ∈ detEqUniv g (n + 1)) (t : ℂ) (y : Fin n → ℂ) : toAffinePoint (T + ofRealIdentity_6 g n t) y = toAffinePoint T y := by
  rw [toAffinePoint, ofRealIdentity_6, (H.arithmeticActionIdentity_3 h (singleSubalgebra t)).2.1, H.morGtIdentity_12 h (singleSubalgebra t), toAffinePoint]
theorem addMembership_7 (h : T ∈ detEqUniv g (n + 1)) (t : ℂ) : T + ofRealIdentity_6 g n t ∈ detEqUniv g (n + 1) := (H.arithmeticActionIdentity_3 h (singleSubalgebra t)).1
theorem arithmeticActionIdentity_72 (a : baseVarInProof γ) (h : T ∈ detEqUniv g (n + 1)) (t : ℂ) : arithmeticActionImpl γ.1 (T + ofRealIdentity_6 g n t) = arithmeticActionImpl γ.1 T + ofRealIdentity_6 g n t :=
  ((H.arithmeticActionIdentity_3 h (singleSubalgebra t)).2.2.2 γ a).1
theorem addIdentity_314 (h : T ∈ detEqUniv g (n + 1)) (t u : ℂ) : T + ofRealIdentity_6 g n t + ofRealIdentity_6 g n u = T + ofRealIdentity_6 g n (t + u) := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep h
  rw [ofRealIdentity_6, ofRealIdentity_6, ofRealIdentity_6, ← H.addIdentity_49 hτ v hs, ← H.addIdentity_49 hτ v hs, ← H.addIdentity_49 hτ v (hs.add (singleSubalgebra t)), add_smul, add_assoc]
theorem arithmeticActionIdentity_100 {γ₀ : submoduleAddSubmonoid g} {l : idealMvPowerSeries_2 g → ℤ} {x : ℤ} (d : ProjectiveVarietiesCondition_5 γ γ₀ (comapIffValuation n l) ((x : ℚ) • single 0 0 1)) {τ : Pt g}
    (hτ : τ ∈ pNeEval g) (v : idealMvPowerSeries_2 g → ℝ) (y : Fin n → ℂ) : arithmeticActionDistBound γ (τ, mapsToIdentity τ v, y) =
      (arithmeticActionImpl γ₀.1 τ, mapsToIdentity (arithmeticActionImpl γ₀.1 τ) (toR (derivationInProof γ₀.1) *ᵥ v + fun i => (l i : ℝ)), y) := by
  rw [arithmeticActionDistBound, inrFIffIdentity, arithmeticActionIdentity_135 H d hτ v (singleIsSymm y _), singleSubalgebraEq H (colIdentityMemValuationSubring.arithmeticActionMembership H.l2Impl γ₀ hτ) _ ((singleIsSymm y _).add (singleSubalgebra _))]
theorem singleIdentity_68 (b1Impl : B1Impl) {τ : Pt g} (hτ : τ ∈ pNeEval g) (v : idealMvPowerSeries_2 g → ℝ) {y : Fin n → ℂ} (hy : ∀ j, y j ≠ 0) (t : ℂ)
    (j : Fin n) (x : toLexInProof g M) : co M (mvPolynomialEqAeval τ (comapIffValuation n v) (logLeNatAbs y + t • single 0 0 1)) (some ⟨(j.succ, j.succ), le_rfl⟩, x) =
      co M (mvPolynomialEqAeval τ (comapIffValuation n v) (logLeNatAbs y + t • single 0 0 1)) (none, x) * y j := by
  have m := H.zModIff hτ (comapIffValuation n v) (singleIsSymm y t)
  rw [addIdentity_11 b1Impl m, addIdentity_11 b1Impl m, H.morGtEqV hτ _ (singleIsSymm y t), H.sIdentity_12 hτ _ (singleIsSymm y t),
    singleEqProd (α := Pi.single j 1) (fun i => by simp [evalGtIdentity, inlIdentity, Pi.single_apply]) hy,
    singleEqProd (α := 0) (fun i => by simp [evalGtIdentity, inlIdentity]) hy,
    show (comapIffValuation n v *ᵥ fun i => (inlIdentity (some ⟨(j.succ, j.succ), le_rfl⟩) i : ℝ)) = comapIffValuation n v *ᵥ fun i => (inlIdentity none i : ℝ) by
      funext i; simp [mulVec, dotProduct, comapIffValuation, inlIdentity, Fin.sum_univ_succ, (Fin.succ_ne_zero j).symm]]
  simp [evalGtIdentity, inlIdentity, eeImpl, (Fin.succ_ne_zero j).symm, Pi.single_apply, pow_ite]

theorem subgroupIff (sizeInProof : LieIntegralBoundCondition) (D : distLeAdd g (n + 1) M (subInProof_14 n)) (h : T ∈ detEqUniv g (n + 1)) {T'} (h' : T' ∈ detEqUniv g (n + 1)) :
    IdealIndRenameBindData (D.θ T) (D.θ T') ↔ ∃ δ ∈ subgroupInProof_5 g (n + 1) M, ∃ t, T' = arithmeticActionImpl δ.1 (T + ofRealIdentity_6 g n t) := by
  refine (D.sep T h T' h').trans (exists_congr fun δ => and_congr_right fun _ => ?_)
  rw [(((sizeInProof g _).2.2 T h).2.2.2.2.2 _ isSymmInProof_7).2.2.2]
  exact ⟨fun ⟨_, ⟨_, a, b⟩, e⟩ => (submoduleMatrixIffSingle.1 a).imp fun t f => by rw [e, b, ← f, ofRealIdentity_6],
    fun ⟨t, e⟩ => ⟨_, ⟨_, submoduleMatrixIffSingle.2 ⟨t, rfl⟩, rfl⟩, e⟩⟩

variable (generalPositionGt : SurjectiveDenSubgroupCondition)
include generalPositionGt
omit H in
theorem existsAevalIdentity_2 (h : p ∈ aevalIdentity_23 g n) : ∃ τ ∈ pNeEval g, ∃ v y, (∀ j, y j ≠ 0) ∧ p = (τ, mapsToIdentity τ v, y) := by
  obtain ⟨v, e⟩ := ((generalPositionGt g).1 _ h.1).1 p.2.1
  exact ⟨_, h.1, v, _, h.2, by rw [e]⟩
theorem addEqP (h : p ∈ aevalIdentity_23 g n) : mvPolynomialPolynomial_3 p ∈ detEqUniv g (n + 1) ∧ toAffinePoint (mvPolynomialPolynomial_3 p) p.2.2 = p := by
  obtain ⟨τ, hτ, v, y, -, rfl⟩ := existsAevalIdentity_2 generalPositionGt h
  rw [inrFIffIdentity]
  exact ⟨H.zModIff hτ _ (singleIsSymm y _), singleSubalgebraEq H hτ v (singleIsSymm y _) y⟩
theorem aevalIdentityEqArithmeticAction (a : γ ∈ subgroupInProof_15 H Γ n) (h : p ∈ aevalIdentity_23 g n) : arithmeticActionDistBound γ p ∈ aevalIdentity_23 g n ∧ ∃ t, mvPolynomialPolynomial_3 (arithmeticActionDistBound γ p) = arithmeticActionImpl γ.1 (mvPolynomialPolynomial_3 p + ofRealIdentity_6 g n t) := by
  obtain ⟨τ, hτ, v, y, hy, rfl⟩ := existsAevalIdentity_2 generalPositionGt h
  obtain ⟨γ₀, -, l, x, d⟩ := existsSingle H a
  rw [arithmeticActionIdentity_100 H d hτ, inrFIffIdentity, inrFIffIdentity]
  refine ⟨⟨colIdentityMemValuationSubring.arithmeticActionMembership H.l2Impl γ₀ hτ, hy⟩, inrFIff (arithmeticActionImpl γ₀.1 τ) (toR (derivationInProof γ₀.1) *ᵥ v + fun i => (l i : ℝ)) - inrFIff τ v -
    ((x - subringIdentity (fun i => l i) (toR (derivationInProof γ₀.1) *ᵥ v) : ℝ) : ℂ), ?_⟩
  rw [ofRealIdentity_6, ← H.addIdentity_49 hτ _ (singleIsSymm y _), arithmeticActionIdentity_135 H d hτ v ((singleIsSymm y _).add (singleSubalgebra _))]
  congr 1
  module
theorem mulIdentity_419 (a : γ ∈ subgroupInProof_15 H Γ n) (b : δ ∈ subgroupInProof_15 H Γ n) (h : p ∈ aevalIdentity_23 g n) : arithmeticActionDistBound (δ * γ) p = arithmeticActionDistBound δ (arithmeticActionDistBound γ p) := by
  obtain ⟨t, e⟩ := (aevalIdentityEqArithmeticAction H generalPositionGt a h).2
  have m := (addEqP H generalPositionGt h).1
  rw [arithmeticActionDistBound.eq_1 δ, e, ← H.addMemIsUnitNonsingInvIff a.1.1 b.1.1 (addMembership_7 H m t), arithmeticActionIdentity_72 H (baseVarInProof.mul b.1.1 a.1.1) m,
    addIdentity_1079 H (H.aevalMemO (baseVarInProof.mul b.1.1 a.1.1) m)]
  rfl
theorem subgroupIff_2 (h : p ∈ aevalIdentity_23 g n) : ArithmeticActionDenSubgroupCondition Γ p q ↔ ∃ γ ∈ subgroupInProof_15 H Γ n, q = arithmeticActionDistBound γ p := by
  obtain ⟨τ, hτ, v, y, -, rfl⟩ := existsAevalIdentity_2 generalPositionGt h
  simp only [ArithmeticActionDenSubgroupCondition, elimEqAdd, ((generalPositionGt g).1 τ hτ).2, mulVec_add, castInProof_22]
  constructor
  · rintro ⟨γ₀, a, l, rfl⟩
    obtain ⟨γ, b, d⟩ := existsSingle_2 (n := n) H a (γ₀.1 *ᵥ l)
    exact ⟨γ, b, (arithmeticActionIdentity_100 H d hτ v y).symm⟩
  · rintro ⟨γ, a, rfl⟩
    obtain ⟨γ₀, b, l, x, d⟩ := existsSingle H a
    refine ⟨γ₀, b, γ₀⁻¹.1 *ᵥ l, ?_⟩
    rw [arithmeticActionIdentity_100 H d hτ, mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one, one_mulVec]

end OptimalSubvarieties.JacobiForms
