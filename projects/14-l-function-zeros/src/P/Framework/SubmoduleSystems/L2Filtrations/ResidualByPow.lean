module
public import P.Framework.SubmoduleSystems.L2Filtrations.OnePointDrop

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
namespace MulIInfOfNeTendstoCofiniteTheory
open RealValuedLattice
variable {K : Type} [Field K] {Λ : Frobenius K} {M N : FiniteMassSubmoduleSystem.{0} K}

section Hom
variable (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem) (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A)
include hφ

theorem appIdentity_18 (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) : (𝔟.hom φ).at Λ f s = φ.app Unit (𝔟.at Λ f s) :=
  𝔟.appIdentity_5 φ hφ _

theorem appAppIdentity {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SaturatedFamily M} {ε : ℝ} (h : CondSuccCondition Λ x f 𝔟 ε) :
    CondSuccCondition Λ (M := N) (fun s => φ.app Unit (x s)) f (𝔟.hom φ) ε := by
  refine ⟨(𝔟.iffAlgebraMapISupCongr φ hφ).2.1.2 h.1, fun s => ?_⟩
  rw [appIdentity_18 φ hφ]
  exact (subBound_4 (OrderHomClass.mono (φ.app Unit)) hφ _ _).trans (h.2 s)

theorem coneIdentity_19 (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.hom φ).submonoidEndSupportMonomial Λ f s (FiniteMassSubmoduleSystem.mapFiltration φ hφ z) = 𝔟.submonoidEndSupportMonomial Λ f s z := by
  have e : Λ.Q f • FiniteMassSubmoduleSystem.mapFiltration φ hφ z = FiniteMassSubmoduleSystem.mapFiltration φ hφ (Λ.Q f • z) := (L2Filtration.lipschitzWithMkOneEq _ _ _ _ _).symm
  simp only [SaturatedFamily.submonoidEndSupportMonomial, e]
  rw [SaturatedFamily.monotoneZeroLeOneEq (by rw [matrixEqOne_2]; exact one_ne_zero) 𝔟 φ hφ]
end Hom

section monotoneInProof_97
variable [DecidableEq K]

theorem onePointEqMatrix_3 (ψ : K →+* K) (γ : GL (Fin 2) K) (s : OnePoint K) :
    OnePoint.map ψ (γ • s) = Matrix.GeneralLinearGroup.map ψ γ • OnePoint.map ψ s :=
  OnePoint.map_smul ψ γ s

def residualByPow (Λ : Frobenius K) (f : ℕ) (γ : GL (Fin 2) K) : GL (Fin 2) K :=
  Matrix.GeneralLinearGroup.map ((Λ.φ.symm : K →+* K) ^ f) γ

omit [DecidableEq K] in
private theorem onePointIdentity_29 (f : ℕ) (s : OnePoint K) :
    Λ.down f s = OnePoint.map (((Λ.φ.symm : K →+* K) ^ f : K →+* K)) s := by
  rw [Frobenius.down, RingHom.coe_pow]; rfl

theorem residualByPowIdentity_3 (f : ℕ) (γ : GL (Fin 2) K) (s : OnePoint K) :
    Λ.down f (γ • s) = residualByPow Λ f γ • Λ.down f s := by
  rw [onePointIdentity_29, onePointIdentity_29]
  exact OnePoint.map_smul _ γ s

theorem algebraMapIdentity_88 (γ : GL (Fin 2) K) (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) :
    (𝔟.algebraMapInProof_7 (residualByPow Λ f γ)).at Λ f s = 𝔟.at Λ f (γ • s) := by
  obtain ⟨c, hc, e⟩ := depIdentityEq (residualByPow Λ f γ) (Λ.down f s)
  simp only [SaturatedFamily.at]
  rw [SaturatedFamily.algebraMapEqAdd, e, SaturatedFamily.matrixMatrixIdentityEq _ _ hc, residualByPowIdentity_3]

theorem algebraMapGt_4 (γ : GL (Fin 2) K) {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SaturatedFamily M} {ε : ℝ}
    (h : CondSuccCondition Λ x f 𝔟 ε) : CondSuccCondition Λ (fun s => x (γ • s)) f (𝔟.algebraMapInProof_7 (residualByPow Λ f γ)) ε :=
  ⟨(𝔟.algebraMapIdentity_32 _).2.1.2 h.1, fun s => by rw [algebraMapIdentity_88]; exact h.2 _⟩

omit [DecidableEq K] in
theorem rIdentity_8 {r : Fin 2 → K} {s : OnePoint K} (h : r 0 * (homogeneousCoords s).1 + r 1 * (homogeneousCoords s).2 = 0) :
    ∃ a : K, r = a • toZeroMatrix s 0 := by
  induction s using OnePoint.rec
  · refine ⟨r 1, funext fun i => ?_⟩
    simp [homogeneousCoords] at h
    fin_cases i <;> simp [toZeroMatrix, h]
  · refine ⟨r 0, funext fun i => ?_⟩
    simp [homogeneousCoords] at h
    fin_cases i <;> simp [toZeroMatrix]
    linear_combination h

theorem algebraMapIdentity_152 (γ : GL (Fin 2) K) (𝔟 : SaturatedFamily M) (s : OnePoint K) (z : M.F) :
    (𝔟.algebraMapInProof_7 γ).isIntegralToSubring (toZeroMatrix s) z = 𝔟.isIntegralToSubring (toZeroMatrix (γ • s)) z := by
  obtain ⟨c, -, e⟩ := depIdentityEq γ s
  simp only [Prod.ext_iff, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e
  have z₀ := (matrixIff_5 (γ • s) (γ • s)).2 rfl
  have hn : ∀ t : OnePoint K, (toZeroMatrix t).det ≠ 0 := fun t => by simp [matrixEqOne_2]
  obtain ⟨a, ha⟩ := rIdentity_8 (r := (toZeroMatrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0) (s := s) (by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination toZeroMatrix (γ • s) 0 0 * e.1 + toZeroMatrix (γ • s) 0 1 * e.2 + c * z₀)
  have hd : (toZeroMatrix (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)).det ≠ 0 := by
    rw [Matrix.det_mul, matrixEqOne_2, one_mul]; exact γ.det_ne_zero
  rw [← SaturatedFamily.addIdentityHgEq (hn s) _ hd ha, SaturatedFamily.algebraMapIdentity_34 (hn _)]

theorem algebraMapIdentity_91 (γ : GL (Fin 2) K) (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.algebraMapInProof_7 (residualByPow Λ f γ)).submonoidEndSupportMonomial Λ f s z = 𝔟.submonoidEndSupportMonomial Λ f (γ • s) z := by
  simp only [SaturatedFamily.submonoidEndSupportMonomial]
  rw [algebraMapIdentity_152, residualByPowIdentity_3]
end monotoneInProof_97

theorem pullIdentity_12 (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) : (𝔟.pull Λ).at Λ f s = 𝔟.at Λ f (Λ.up 1 s) := by
  simp only [SaturatedFamily.at]
  rw [SaturatedFamily.pullIdentity_3 _ _ _ (valueNeZero_4 _), ← Frobenius.supportMonomialEq_2, Frobenius.inftyCommuteEq]

theorem addIdentity_377 (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) : 𝔟.at Λ (f + 1) s = 𝔟.at Λ f (Λ.down 1 s) := by
  rcases s with _ | a <;> rfl

theorem matrixLow {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SaturatedFamily M} {ε : ℝ} (h : CondSuccCondition Λ x f 𝔟 ε) :
    CondSuccCondition Λ (fun s => x (Λ.up 1 s)) f (𝔟.pull Λ) ε :=
  ⟨(𝔟.pullIdentity_2 Λ).2.1.2 h.1, fun s => by rw [pullIdentity_12]; exact h.2 _⟩

theorem unfoldInl_2 {x : OnePoint K → M.Sub Unit} {f : ℕ} {𝔟 : SaturatedFamily M} {ε : ℝ} (h : CondSuccCondition Λ x f 𝔟 ε) :
    CondSuccCondition Λ (fun s => x (Λ.down 1 s)) (f + 1) 𝔟 ε :=
  ⟨h.1, fun s => by rw [addIdentity_377]; exact h.2 _⟩

theorem pullIdentity_7 (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).submonoidEndSupportMonomial Λ f s ((Λ.q : ℝ≥0) • z) = Λ.q * 𝔟.submonoidEndSupportMonomial Λ f (Λ.up 1 s) z := by
  simp only [SaturatedFamily.submonoidEndSupportMonomial]
  rw [smul_comm (Λ.Q f) (Λ.q : ℝ≥0) z, SaturatedFamily.pullEqMul, ← Frobenius.inftyCommuteEq, mul_div_assoc]

theorem addIdentity_221 (D : ℝ) (f : ℕ) : Λ.q * (D / Λ.Q (f + 1)) = D / Λ.Q f := by
  have hq : (0 : ℝ) < Λ.q := by exact_mod_cast Λ.q_pos
  simp only [Frobenius.Q, pow_succ, Nat.cast_mul, Nat.cast_pow, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast]
  field_simp

theorem mulBoundInProof_72 {x : submonoidEnd_2 Λ M} {y : submonoidEnd_2 Λ N} {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ ε f 𝔟, CondSuccCondition Λ x.1 f 𝔟 ε → ∃ g 𝔠, CondSuccCondition Λ y.1 g 𝔠 ε ∧ a * (𝔠.degree / Λ.Q g) ≤ b * (𝔟.degree / Λ.Q f)) :
    a * y.ringHomEqSupport ≤ b * x.ringHomEqSupport := by
  have hb' : (b : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb
  unfold submonoidEnd_2.ringHomEqSupport
  simp only [ENNReal.mul_iSup]
  refine iSup₂_le fun ε hε => le_iSup₂_of_le ε hε ?_
  simp only [ENNReal.mul_iInf_of_ne hb' (ENNReal.natCast_ne_top b)]
  refine le_iInf fun f => le_iInf fun 𝔟 => le_iInf fun hx => ?_
  obtain ⟨g, 𝔠, hy, hle⟩ := h ε f 𝔟 hx
  refine (mul_le_mul' le_rfl ((iInf₂_le g 𝔠).trans (iInf_le _ hy))).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast b, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hle

theorem curBound {x : submonoidEnd_2 Λ M} {y : submonoidEnd_2 Λ N}
    (h : ∀ ε f 𝔟, CondSuccCondition Λ x.1 f 𝔟 ε → ∃ 𝔠, CondSuccCondition Λ y.1 f 𝔠 ε ∧ 𝔠.degree ≤ 𝔟.degree) : y.ringHomEqSupport ≤ x.ringHomEqSupport := by
  simpa using mulBoundInProof_72 (a := 1) (b := 1) one_ne_zero one_ne_zero fun ε f 𝔟 hx =>
    let ⟨𝔠, hy, hle⟩ := h ε f 𝔟 hx
    ⟨f, 𝔠, hy, by simpa using div_le_div_of_nonneg_right hle (Λ.Q f).2⟩

variable [Infinite K]

theorem isClosedLeClosureSubsetLe {c c' : submonoidEnd_2 Λ M → ℝ} {A A' : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hc : ∀ x y, c x - c y ≤ A * √(rankDistance x y)) (hc' : ∀ x y, c' x - c' y ≤ A' * √(rankDistance x y))
    (h : ∀ f 𝔟 h, c (submonoidEnd_2.gen Λ f 𝔟 h) ≤ c' (submonoidEnd_2.gen Λ f 𝔟 h)) (x : submonoidEnd_2 Λ M) : c x ≤ c' x := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hB : 0 < A + A' + 1 := by positivity
  obtain ⟨f, 𝔞, -, ha, -, hx, -⟩ := submonoidEnd_2.genBound_4 x x (pow_pos (div_pos hε hB) 2)
  have hr := (Real.sqrt_le_sqrt hx).trans_eq (Real.sqrt_sq (div_pos hε hB).le)
  have h₂ := hc' (submonoidEnd_2.gen Λ f 𝔞 ha) x
  rw [supCommInfCommEq] at h₂
  have h₄ : (A + A') * (ε / (A + A' + 1)) ≤ ε := by
    rw [mul_div_assoc']; exact (div_le_iff₀ hB).2 (by nlinarith)
  nlinarith [hc x (submonoidEnd_2.gen Λ f 𝔞 ha), h f 𝔞 ha, mul_le_mul_of_nonneg_left hr hA,
    mul_le_mul_of_nonneg_left hr hA']

theorem submonoidEndIdentity_4 {F : submonoidEnd_2 Λ M → submonoidEnd_2 Λ N} (hF : Monotone F) (hvImpl : ∀ x, val (F x) = val x) {k : ℝ} (hk : 0 ≤ k)
    {s s' : OnePoint K} {z : M.F} {z' : N.F}
    (h : ∀ f 𝔟 h, submonoidEnd_2.isIntegralToSubring s' z' (F (submonoidEnd_2.gen Λ f 𝔟 h)) = k * 𝔟.submonoidEndSupportMonomial Λ f s z) (x : submonoidEnd_2 Λ M) :
    submonoidEnd_2.isIntegralToSubring s' z' (F x) = k * submonoidEnd_2.isIntegralToSubring s z x := by
  have l₁ : ∀ x y, submonoidEnd_2.isIntegralToSubring s' z' (F x) - submonoidEnd_2.isIntegralToSubring s' z' (F y) ≤ radius z' * √(rankDistance x y) := fun x y =>
    (submonoidEnd_2.subLeMatrix s' z' _ _).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (subBound_4 hF hvImpl x y)) (valueNonneg _))
  have l₂ : ∀ x y : submonoidEnd_2 Λ M, k * submonoidEnd_2.isIntegralToSubring s z x - k * submonoidEnd_2.isIntegralToSubring s z y ≤ k * radius z * √(rankDistance x y) := fun x y => by
    rw [← mul_sub, mul_assoc]; exact mul_le_mul_of_nonneg_left (submonoidEnd_2.subLeMatrix s z x y) hk
  have e : ∀ f 𝔟 h, submonoidEnd_2.isIntegralToSubring s' z' (F (submonoidEnd_2.gen Λ f 𝔟 h)) = k * submonoidEnd_2.isIntegralToSubring s z (submonoidEnd_2.gen Λ f 𝔟 h) := fun f 𝔟 h' => by
    rw [h, submonoidEnd_2.genIdentity_4]
  have n₁ := valueNonneg z'
  have n₂ := mul_nonneg hk (valueNonneg z)
  exact le_antisymm (isClosedLeClosureSubsetLe n₁ n₂ l₁ l₂ (fun f 𝔟 h' => (e f 𝔟 h').le) x)
    (isClosedLeClosureSubsetLe n₂ n₁ l₂ l₁ (fun f 𝔟 h' => (e f 𝔟 h').ge) x)

section LaxHom
variable (d : FiniteMassSubmoduleSystem.LaxHom M N)

omit [Infinite K] in
theorem subBoundSubLe (A B : M.Sub Unit) : rankDistance (d.app Unit A) (d.app Unit B) ≤ rankDistance A B :=
  subBound_4 (d.app Unit).monotone (d.rank_app Unit) A B

omit [Infinite K] in
private theorem injectiveInProof_24 (f : ℕ) : Function.Injective (Λ.down f) :=
  Option.map_injective (Λ.φ.symm.injective.iterate f)

theorem tendstoGtCofinite_7 {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (f : ℕ) :
    Tendsto (fun s => rankDistance ((𝔟.valueNonnegPolynomialLe d).at Λ f s) (d.app Unit (𝔟.at Λ f s))) cofinite (𝓝 0) :=
  (𝔟.tendstoIdentity_2 d h).2.2.2.comp (injectiveInProof_24 f).tendsto_cofinite

theorem tendstoGtCofinite_2 (x : submonoidEnd_2 Λ M) :
    ∃ c : submonoidEnd_2 Λ N, Tendsto (fun s => rankDistance (c.1 s) (d.app Unit (x.1 s))) cofinite (𝓝 0) := by
  refine submonoidEnd_2.ncardEqAlgebraMap fun ε hε => ?_
  obtain ⟨f, 𝔟, hn⟩ := x.2 (ε / 2) (half_pos hε)
  refine ⟨submonoidEnd_2.gen Λ f (𝔟.valueNonnegPolynomialLe d) (𝔟.tendstoIdentity_2 d hn.1).1, ?_⟩
  filter_upwards [(tendsto_order.1 (tendstoGtCofinite_7 (Λ := Λ) d hn.1 f)).2 _ (half_pos hε)] with s hs
  have h₁ := subBoundSubLe d (𝔟.at Λ f s) (x.1 s)
  have h₂ := hn.2 s
  rw [supCommInfCommEq] at h₂
  calc rankDistance ((𝔟.valueNonnegPolynomialLe d).at Λ f s) (d.app Unit (x.1 s)) ≤ _ := relBound_4 _ (d.app Unit (𝔟.at Λ f s)) _
    _ ≤ ε := by linarith
end LaxHom

section FilterCondition
variable {x y : submonoidEnd_2 Λ M} {g g' : OnePoint K → M.Sub Unit}

theorem xLeY_6 (hx : Tendsto (fun s => rankDistance (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s => rankDistance (y.1 s) (g' s)) cofinite (𝓝 0)) (h : ∀ s, g s ≤ g' s) : x ≤ y := by
  have t : Tendsto (fun s => rankDistance (x.1 s) (g s) + rankDistance (y.1 s) (g' s)) cofinite (𝓝 0) := by
    simpa using hx.add hy
  refine submonoidEnd_2.xLeY_3 (squeeze_zero (fun s => relNonneg _ _) (fun s => ?_) t)
  show _ ≤ rankDistance (x.1 s) (g s) + rankDistance (y.1 s) (g' s)
  linarith [relBound_2 (x.1 s) (g s) (y.1 s), relBound_2 (g s) (g' s) (y.1 s), relEqZero (h s),
    relIdentity_2 (x.1 s) (g s), relNonneg (g s) (x.1 s), relIdentity_2 (y.1 s) (g' s), relNonneg (y.1 s) (g' s)]

theorem hEqSpec (hx : Tendsto (fun s => rankDistance (x.1 s) (g s)) cofinite (𝓝 0))
    (hy : Tendsto (fun s => rankDistance (y.1 s) (g s)) cofinite (𝓝 0)) : x = y :=
  le_antisymm (xLeY_6 hx hy fun _ => le_rfl) (xLeY_6 hy hx fun _ => le_rfl)

theorem rIdentity_2 (hx : Tendsto (fun s => rankDistance (x.1 s) (g s)) cofinite (𝓝 0)) {r : ℝ} (h : ∀ s, val (g s) = r) :
    val x = r := by
  have : |val x - r| ≤ 0 := ge_of_tendsto' hx fun s => by
    rw [← submonoidEnd_2.aevalEqEval_2 s x, ← h s]; exact subBound _ _
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm this (abs_nonneg _)))
end FilterCondition

end MulIInfOfNeTendstoCofiniteTheory
end BinaryForms
end ArithmeticProofFramework
