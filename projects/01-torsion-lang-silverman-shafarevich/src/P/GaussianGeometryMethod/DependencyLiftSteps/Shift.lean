import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound
import P.GaussianGeometryMethod.RandomIntegerVariables.ArithmeticElimInr2

open scoped NNReal BigOperators
open Matrix

noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction NumberField modularFormCard
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 ZModCondition)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity)

namespace CardCondition_9

theorem linearIndependentInProof_13 {K σ σ' 𝒜 ι : Type} [Field K] [Finite σ] [Fintype σ']
    [Finite 𝒜] [Finite ι] [DecidableEq ι] [DecidableEq σ'] (u : σ ⊕ σ' → 𝒜 → K)
    (M : Matrix σ' σ' K)
    (r : σ ⊕ ι × σ' → 𝒜 ⊕ ι × σ' → K) (hu : LinearIndependent K u) (hM : M.det ≠ 0)
    (h1 : ∀ α l, r (.inl α) (.inl l) = u (.inl α) l) (h2 : ∀ α m, r (.inl α) (.inr m) = 0)
    (h3 : ∀ i β l, r (.inr (i, β)) (.inl l) = u (.inr β) l)
    (h4 : ∀ i β i' β', r (.inr (i, β)) (.inr (i', β')) = if i' = i then M β β' else 0) :
    LinearIndependent K r := by
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite 𝒜
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff] at hu ⊢
  intro g hg
  have col : ∀ m, ∑ α, g α * r α m = 0 := fun m => by
    simpa using congrFun hg m
  have hinr : ∀ i β, g (.inr (i, β)) = 0 := by
    intro i
    have hvImpl : (fun β => g (.inr (i, β))) ᵥ* M = 0 := by
      funext β'
      have e := col (.inr (i, β'))
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at e
      simp only [h2, h4, mul_zero, Finset.sum_const_zero, zero_add, mul_ite] at e
      simpa [Matrix.vecMul, dotProduct] using e
    intro β
    exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hM hvImpl) β
  have hinl : ∀ α, g (.inl α) = 0 := by
    have key := hu (Sum.elim (fun α => g (.inl α)) 0) ?_
    · intro α
      simpa using key (.inl α)
    funext l
    have e := col (.inl l)
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at e
    simp only [h1, h3, hinr, zero_mul, Finset.sum_const_zero, add_zero] at e
    simpa [Fintype.sum_sum_type] using e
  rintro (α | ⟨i, β⟩)
  exacts [hinl α, hinr i β]

variable {R 𝒜 σ σ' ι : Type} [CommRing R] [Fintype 𝒜] [Fintype σ'] [DecidableEq ι]

def inlInr_103 (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ) :
    σ ⊕ ι × σ' → 𝒜 ⊕ ι × σ' → R
  | .inl α, .inl l => w α l
  | .inl _, .inr _ => 0
  | .inr (_, β), .inl l => w' β l
  | .inr (i, β), .inr (i', β') => if i' = i then natDegreeIdentity w' β (k β') else 0

def shift (k : σ' → 𝒜 → ℤ) (i : ι) (v : 𝒜 ⊕ ι × σ' → ℤ) : 𝒜 → ℤ :=
  fun l => v (.inl l) + ∑ β, v (.inr (i, β)) * k β l

omit [DecidableEq ι] in
theorem shiftEqInl (u : σ → 𝒜 → R) (k : σ' → 𝒜 → ℤ) (i : ι) (α : σ) (v : 𝒜 ⊕ ι × σ' → ℤ) :
    natDegreeIdentity u α (shift k i v) =
      ∑ l, u α l * (v (.inl l) : R) + ∑ β, (v (.inr (i, β)) : R) * natDegreeIdentity u α (k β) := by
  simp only [natDegreeIdentity, shift, Int.cast_add, Int.cast_sum, Int.cast_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun l _ => by ring


theorem shiftGt_3 [Fintype ι] (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ)
    (hk : ∀ α β, natDegreeIdentity w α (k β) = 0) (i : ι) :
    TopBotCondition (shift k i) (Sum.elim w w') fun α => inlInr_103 w w' k (Sum.map id (Prod.mk i) α) := by
  refine ⟨⟨fun v v' => ?_, fun u => ⟨Sum.elim u 0, ?_⟩⟩, ?_⟩
  · funext l
    simp only [shift, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  · funext l
    simp [shift]
  · rintro (α | β) v
    · have hk' : ∀ β, natDegreeIdentity (Sum.elim w w') (.inl α) (k β) = 0 := fun β => hk α β
      rw [shiftEqInl]
      simp only [hk', mul_zero, Finset.sum_const_zero, add_zero]
      simp [natDegreeIdentity, Fintype.sum_sum_type, inlInr_103]
    · rw [shiftEqInl]
      simp [natDegreeIdentity, Fintype.sum_sum_type, Fintype.sum_prod_type, inlInr_103, mul_comm]

theorem matrixConditionInlInr {A : SubmoduleMaskElimMaskData} (P : A.PrImpl) [Finite σ] [Finite ι] [DecidableEq σ']
    (w : σ → 𝒜 → A.idealMvPowerSeries) (w' : σ' → 𝒜 → A.idealMvPowerSeries) (k : σ' → 𝒜 → ℤ) (hw : MatrixCondition_2 P (Sum.elim w w'))
    (hu : IsUnit (P.2 (Matrix.of fun β β' => natDegreeIdentity w' β (k β')).det)) :
    MatrixCondition_2 P (inlInr_103 (ι := ι) w w' k) := by
  set f : A.idealMvPowerSeries →+* ResidueGeometry.PrimeFieldClosure P.1 := WittVector.constantCoeff.comp P.2 with hf
  have hdetImpl : (Matrix.of fun β β' => f (natDegreeIdentity w' β (k β'))).det ≠ 0 := by
    have e := f.map_det (Matrix.of fun β β' => natDegreeIdentity w' β (k β'))
    have e' : f.mapMatrix (Matrix.of fun β β' => natDegreeIdentity w' β (k β')) =
        Matrix.of fun β β' => f (natDegreeIdentity w' β (k β')) := by
      ext β β'
      simp
    rw [e', hf] at e
    rw [← e]
    exact (hu.map WittVector.constantCoeff).ne_zero
  refine linearIndependentInProof_13 (fun α l => (P.2 (Sum.elim w w' α l)).coeff 0) _ _ hw hdetImpl
    (fun α l => rfl) (fun α m => ?_) (fun i β l => rfl) (fun i β i' β' => ?_)
  · simp [inlInr_103]
  · simp only [Matrix.of_apply, inlInr_103, hf, RingHom.comp_apply, WittVector.constantCoeff_apply]
    split_ifs <;> simp

variable {n : ℕ}

def inlInr_93 (a : (σ ⊕ σ') × Fin n → ℝ≥0) (i : ι) : (σ ⊕ ι × σ') × Fin n → ℝ≥0
  | (.inl α, j) => a (.inl α, j)
  | (.inr (i', β), j) => if i' = i then a (.inr β, j) else 0

def inlInr_108 (N : ℝ≥0) (a : (σ ⊕ σ') × Fin n → ℝ≥0) : (σ ⊕ ι × σ') × Fin n → ℝ≥0
  | (.inl α, j) => N * a (.inl α, j)
  | (.inr _, _) => 0

theorem inlInr_95 {A : SubmoduleMaskElimMaskData} (S : SubReadSurjReadData A n) [Fintype σ] [DecidableEq σ] [DecidableEq σ']
    (hG : ArithmeticAllDegreesFormCondition_12) (N : ℕ) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (s : ℝ) (hs : ∑ x, (a x : ℝ) ≤ s) :
    valuationLtOne S (∑ i : Fin N, inlInr_93 a i) (inlInr_108 (ι := Fin N) (N : ℝ≥0) a) ^ 2 ≤
      n * S.κ * (N * s ^ 2) := by
  refine (hG S _ _).1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg n.cast_nonneg S.hValueNonneg_3))
  set t : σ' → ℝ := fun β => ∑ j, (a (.inr β, j) : ℝ)
  have t0 : ∀ β, 0 ≤ t β := fun β => Finset.sum_nonneg fun j _ => (a _).2
  have tsum : ∑ β, t β ≤ s := by
    refine le_trans ?_ hs
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun j _ => (a _).2)
  have sq : ∑ β, t β ^ 2 ≤ s ^ 2 := by
    calc ∑ β, t β ^ 2 ≤ ∑ β, t β * ∑ β', t β' := Finset.sum_le_sum fun β _ => by
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun β' _ => t0 β') (Finset.mem_univ β)) (t0 β)
      _ = (∑ β, t β) ^ 2 := by rw [← Finset.sum_mul, sq]
      _ ≤ s ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun β _ => t0 β) tsum 2
  have h1 : ∀ α j, ((∑ i : Fin N, inlInr_93 a i) (.inl α, j) : ℝ) -
      inlInr_108 (ι := Fin N) (N : ℝ≥0) a (.inl α, j) = 0 := by
    intro α j
    simp [Finset.sum_apply, inlInr_93, inlInr_108]
  have h2 : ∀ i β j, |((∑ i' : Fin N, inlInr_93 a i') (.inr (i, β), j) : ℝ) -
      inlInr_108 (ι := Fin N) (N : ℝ≥0) a (.inr (i, β), j)| = a (.inr β, j) := by
    intro i β j
    simp [Finset.sum_apply, inlInr_93, inlInr_108]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [h1, h2, abs_zero, Finset.sum_const_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left sq N.cast_nonneg

theorem elimGt_14 [Fintype ι] (w : σ → 𝒜 → R) (w' : σ' → 𝒜 → R) (k : σ' → 𝒜 → ℤ) :
    TopBotCondition (fun (v : 𝒜 ⊕ ι × σ' → ℤ) l => v (.inl l)) w (inlInr_103 (ι := ι) w w' k ∘ Sum.inl) :=
  ⟨⟨fun _ _ => rfl, fun u => ⟨Sum.elim u 0, rfl⟩⟩, fun α v => by
    simp [natDegreeIdentity, Fintype.sum_sum_type, inlInr_103]⟩

theorem botInProof (arithmeticElimInr_2 : Arithmetic.E.NeZeroSubmoduleCondition_2) {A : SubmoduleMaskElimMaskData} {n : ℕ} {S : SubReadSurjReadData A n} {P : A.PrImpl}
    {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {Z : 𝒜 → submoduleInProof_16} {w : σ → 𝒜 → A.idealMvPowerSeries}
    {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e e' p p' : ℝ} (h : S.MatrixConditionZModCondition P Z w a y e p) (he : e ≤ e') (hp : p' ≤ p) :
    S.MatrixConditionZModCondition P Z w a y e' p' :=
  ⟨h.1, fun E hE => (h.2 E (arithmeticElimInr_2 _ _ _ _ _ hE hp)).trans he⟩

theorem topEqLam {A : SubmoduleMaskElimMaskData} {n : ℕ} {L : LiftData A n} (hL : L.FieldIdentitySubmatrixCondition) :
    100 ≤ L.ε ∧ L.S.lamBinEntropy ≤ L.h ∧ L.top = (L.U : ℝ) ^ 4 * L.h ∧ 0 ≤ L.h ∧
    (L.U : ℝ) ^ 14 * L.ε = (L.U : ℝ) ^ 9 * L.S.lam ∧ 25 * (n * L.S.κ) ≤ L.U * (L.S.lam : ℝ) ^ 2 ∧
    2 * L.J ^ 2 + (L.U : ℝ) ^ 14 * L.S.lamBinEntropy_2 ≤ L.μ₁ := by
  obtain ⟨⟨hU, hn0Impl, hnU⟩, ⟨hlam, -, realInProof_51⟩, -, hZeroLeLogHeight, ⟨hByIdentity_2, -, hJ2, -⟩, -,
    ⟨hsize, -, hH, hUx⟩⟩ := hL
  have U1Impl : (100 : ℝ) ≤ L.U := by exact_mod_cast hU
  have U0Impl : (0 : ℝ) < L.U := by linarith
  have instIsUltrametricDistMatrix : 10 * (n : ℝ) ≤ L.U := by exact_mod_cast hnU
  have lamEqInl : (L.U : ℝ) ^ 6 ≤ L.S.lam := (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hlam
  have primrecInProof_3 : (100 : ℝ) * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 6 := by
    rw [pow_succ]; nlinarith [pow_pos U0Impl 5]
  have J0Impl : 0 ≤ L.J := by
    have : 0 ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) := mul_nonneg (by positivity) (by linarith)
    linarith
  have c0 := L.S.bGt.nonneg
  have hOneLeIdentity : (1 : ℝ) ≤ L.S.ratFuncSubmodule := by exact_mod_cast L.S.one_le
  have hMap_41 := pow_pos U0Impl 5
  have submonoidInProof_8 := pow_pos U0Impl 3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [LiftData.ε, le_div_iff₀ hMap_41]
    linarith
  · have hmgImpl : L.S.lamBinEntropy * (L.U : ℝ) ^ 3 ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
      have e1 : L.S.lamBinEntropy ≤ 2 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) := by
        rw [SubReadSurjReadData.lamBinEntropy]
        have : (L.S.ratFuncSubmodule : ℝ) ^ 2 ≤ (L.S.ratFuncSubmodule : ℝ) ^ 3 := pow_le_pow_right₀ hOneLeIdentity (by norm_num)
        nlinarith
      have e2 : (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have getInProof_2 : (L.U : ℝ) ≤ L.S.lam := (le_self_pow₀ (by linarith) (by norm_num)).trans lamEqInl
      have e3Impl : (2 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 := by nlinarith
      have e4 : 0 ≤ L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3 := by positivity
      have e5 : 0 ≤ L.S.lamBinEntropy := by rw [SubReadSurjReadData.lamBinEntropy]; positivity
      calc L.S.lamBinEntropy * (L.U : ℝ) ^ 3 ≤ 2 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) * (L.U : ℝ) ^ 60 :=
            mul_le_mul e1 e2 submonoidInProof_8.le (by positivity)
        _ = 2 * ((L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3)) := by ring
        _ ≤ 2 * L.J := by linarith
        _ ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_le_mul_of_nonneg_right e3Impl J0Impl
    rw [LiftData.h, le_div_iff₀ submonoidInProof_8]
    exact hmgImpl
  · rw [LiftData.top, LiftData.h]
    field_simp
  · rw [LiftData.h]
    positivity
  · rw [LiftData.ε]
    field_simp
  · nlinarith
  · have szpiro_3 : (4 : ℝ) ≤ (L.U : ℝ) ^ 15 := by
      nlinarith [one_le_pow₀ (M₀ := ℝ) (a := (L.U : ℝ)) (n := 14) (by linarith),
        pow_succ (L.U : ℝ) 14]
    have e : (L.U : ℝ) ^ 15 = (L.U : ℝ) ^ 14 * L.U := pow_succ _ 14
    have hMap_56 := pow_pos U0Impl 14
    have NumberFieldIsCMCondition := sq_nonneg L.J
    have a1 : 4 * L.J ^ 2 ≤ L.μ₁ := (mul_le_mul_of_nonneg_right szpiro_3 NumberFieldIsCMCondition).trans hJ2
    rcases le_or_gt L.S.lamBinEntropy_2 0 with h | h
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hMap_56.le h]
    · have a2 : 2 * ((L.U : ℝ) ^ 14 * L.S.lamBinEntropy_2) ≤ (L.U : ℝ) ^ 15 * L.S.lamBinEntropy_2 := by
        rw [e]
        nlinarith [mul_pos hMap_56 h]
      nlinarith

theorem expBound_94 {A : SubmoduleMaskElimMaskData} {n : ℕ} {L : LiftData A n} (hL : L.FieldIdentitySubmatrixCondition) {m : ℕ}
    (hm : m ≤ L.N + L.U ^ 15) :
    2 * (m : ℝ) * Real.exp (n * L.S.memOfValuationLeOne - L.x) ≤ L.π ∧ 2 * (m : ℝ) * Real.exp (-L.x) ≤ L.π := by
  obtain ⟨⟨hU, -, -⟩, -, -, -, -, ⟨-, -, hπ, hValueNonneg_30, hN, -⟩, -⟩ := hL
  have U1Impl : (100 : ℝ) ≤ L.U := by exact_mod_cast hU
  have submoduleMatrix : (1 : ℝ) ≤ L.N := by exact_mod_cast hN
  have hm' : (m : ℝ) ≤ L.N + (L.U : ℝ) ^ 15 := by exact_mod_cast hm
  have szpiro_3 : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  have hMap_41 : (4 : ℝ) ≤ (L.U : ℝ) ^ 5 :=
    le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have hPowEqBy_312 : 4 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 20 := by
    rw [show (L.U : ℝ) ^ 20 = (L.U : ℝ) ^ 15 * (L.U : ℝ) ^ 5 by ring]
    nlinarith
  have key : 2 * (m : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
  have E := Real.exp_pos (n * L.S.memOfValuationLeOne - L.x)
  have first : 2 * (m : ℝ) * Real.exp (n * L.S.memOfValuationLeOne - L.x) ≤ L.π :=
    (mul_le_mul_of_nonneg_right key E.le).trans hπ
  have e0 : Real.exp (-L.x) ≤ Real.exp (n * L.S.memOfValuationLeOne - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hValueNonneg_30])
  exact ⟨first, (mul_le_mul_of_nonneg_left e0 (by positivity)).trans first⟩

theorem existsSubgroupEquivSubmodule {A : SubmoduleMaskElimMaskData} {n : ℕ} {L : LiftData A n} (hL : L.FieldIdentitySubmatrixCondition) (shiftInProof_6 : SubmoduleFamCondition)
    (unfoldLeTrans : Arithmetic.E.SubmoduleCondition_30) {𝒜 σ' : Type} [Fintype 𝒜] [Fintype σ'] {N : ℕ}
    (z : 𝒜 → ℝ) (k : σ' → 𝒜 → ℤ) (Z : 𝒜 → submoduleInProof_16) (V : Fin N × σ' → submoduleInProof_16)
    (elimInProof_171 : LocMeasureCondition (Sum.elim Z V) (Sum.elim z fun _ => L.x) 0) (hσ' : Fintype.card σ' ≤ L.U)
    (hk : ∀ β l, |(k β l : ℝ)| * Real.exp (3 * L.x) ≤ Real.exp (z l)) (i : Fin N) :
    ∃ g : subgroupEquiv, subalgebraMvPolynomial (submoduleInProof_21 g Z) (eNNRealIdentity (shift k i) (Sum.elim Z V))
      (2 * (Fintype.card (𝒜 ⊕ Fin N × σ') : ℝ) * Real.exp (-L.x)) := by
  classical
  have hCardEqBy_63 : (Fintype.card σ' : ℝ) ≤ Real.exp L.x := by
    have : (Fintype.card σ' : ℝ) ≤ L.U := by exact_mod_cast hσ'
    linarith [hL.size.2.2.2, Real.add_one_le_exp L.x]
  refine (fun ⟨g, hg⟩ => ⟨g, unfoldLeTrans _ _ _ hg fun l v => v (.inl l)⟩)
    ((shiftInProof_6 (Sum.elim Z V) (Sum.elim z fun _ => L.x) L.x elimInProof_171).2 (Set.range Sum.inl)
    (fun v => Sum.elim (fun l => ∑ β, v (.inr (i, β)) * k β l) 0) (fun α => ?_) (fun v α hα => ?_)
    (fun v hvImpl α => ?_))
  · rcases α with l | m
    · intro v v' h
      exact Finset.sum_congr rfl fun β _ => by rw [h (.inr (i, β)) (by simp)]
    · intro v v' _
      rfl
  · rcases α with l | m
    · exact absurd ⟨l, rfl⟩ hα
    · rfl
  · rcases α with l | m
    · have hb : ∀ β, |((v (.inr (i, β)) * k β l : ℤ) : ℝ)| ≤ Real.exp (z l - 2 * L.x) := by
        intro β
        have h1 : |(v (.inr (i, β)) : ℝ)| ≤ Real.exp L.x := hvImpl _
        have h2 : |(k β l : ℝ)| ≤ Real.exp (z l) / Real.exp (3 * L.x) :=
          (le_div_iff₀ (Real.exp_pos _)).2 (hk β l)
        have e3Impl : Real.exp (z l - 2 * L.x) =
            Real.exp L.x * (Real.exp (z l) / Real.exp (3 * L.x)) := by
          rw [← Real.exp_sub, ← Real.exp_add]
          ring_nf
        rw [Int.cast_mul, abs_mul, e3Impl]
        exact mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le
      calc |((Sum.elim (fun l => ∑ β, v (.inr (i, β)) * k β l) 0 (.inl l) : ℤ) : ℝ)|
          = |∑ β, ((v (.inr (i, β)) * k β l : ℤ) : ℝ)| := by simp
        _ ≤ ∑ β, |((v (.inr (i, β)) * k β l : ℤ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _β : σ', Real.exp (z l - 2 * L.x) := Finset.sum_le_sum fun β _ => hb β
        _ = Fintype.card σ' * Real.exp (z l - 2 * L.x) := by simp
        _ ≤ Real.exp L.x * Real.exp (z l - 2 * L.x) :=
          mul_le_mul_of_nonneg_right hCardEqBy_63 (Real.exp_pos _).le
        _ = Real.exp (Sum.elim z (fun _ => L.x) (.inl l) - L.x) := by
          rw [← Real.exp_add]
          simp only [Sum.elim_inl]
          ring_nf
    · simp

theorem elimInlInr (typCondition_2 : TypCondition_2) (lamInProof_85 : SubmoduleDecCondition) {A : SubmoduleMaskElimMaskData} {n : ℕ} {S : SubReadSurjReadData A n}
    {P : A.PrImpl} (hP : P ∈ S.W) {𝒜 σ σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    [Fintype σ'] [DecidableEq σ'] {N : ℕ} {Z : 𝒜 → submoduleInProof_16} (hZImpl : ∀ l, ResidueGeometry.Loc (Z l))
    (V : Fin N × σ' → submoduleInProof_16) (w : σ → 𝒜 → A.idealMvPowerSeries) (w' : σ' → 𝒜 → A.idealMvPowerSeries) (k : σ' → 𝒜 → ℤ)
    (hkerImpl : ∀ α β, natDegreeIdentity w α (k β) = 0) (a : (σ ⊕ σ') × Fin n → ℝ≥0) (y : A.M.F) (e p p' : ℝ)
    (i : Fin N) (g : subgroupEquiv) (hrep : S.MatrixConditionZModCondition P Z (Sum.elim w w') a y e p)
    (hu : IsUnit (P.2 (Matrix.of fun β β' => natDegreeIdentity w' β (k β')).det))
    (hoff : subalgebraMvPolynomial (submoduleInProof_21 g Z) (eNNRealIdentity (shift k i) (Sum.elim Z V)) p') :
    S.MatrixConditionZModCondition P (Sum.elim Z V) (inlInr_103 w w' k) (inlInr_93 a i) (g • y) e (p - p') := by
  classical
  have hfr : MatrixCondition_2 P (inlInr_103 (ι := Fin N) w w' k) := matrixConditionInlInr P w w' k hrep.1 hu
  refine ⟨hfr, fun E hE => ?_⟩
  have hc := (lamInProof_85 S P Z (Sum.elim w w') a y e p hP hrep).carry (Sum.elim Z V) (shift k i) _ g
    p' hZImpl hoff (shiftGt_3 w w' k hkerImpl i)
  have hs := ((typCondition_2 S P (inlInr_103 w w' k) E hP hfr hE.1).sub (Sum.map id (Prod.mk i))
    (inlInr_93 a i) a (Sum.map_injective.2 ⟨Function.injective_id, Prod.mk_right_injective i⟩)
    (fun β j => ?_) (fun x hx => ?_)).2
  · rw [hs]
    exact hc.2 E hE
  · rcases β with α | β
    · rfl
    · simp [inlInr_93]
  · rcases x with ⟨α | ⟨i', β⟩, j⟩
    · exact absurd ⟨.inl α, rfl⟩ hx
    · have : i' ≠ i := fun e => hx ⟨.inr β, by simp [e]⟩
      simp [inlInr_93, this]

theorem inlInrInl_2 (typCondition_2 : TypCondition_2) (arithmeticElimInr_2 : Arithmetic.E.NeZeroSubmoduleCondition_2) {A : SubmoduleMaskElimMaskData} {n : ℕ}
    {S : SubReadSurjReadData A n} {P : A.PrImpl} (hP : P ∈ S.W) {𝒜 σ σ' : Type} [Fintype 𝒜] [DecidableEq 𝒜]
    [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {N : ℕ}
    (Z : 𝒜 ⊕ Fin N × σ' → submoduleInProof_16) (w : σ → 𝒜 → A.idealMvPowerSeries) (w' : σ' → 𝒜 → A.idealMvPowerSeries) (k : σ' → 𝒜 → ℤ)
    (a : (σ ⊕ σ') × Fin n → ℝ≥0) (x : A.M.F) (e δ p p' : ℝ)
    (hrep : S.MatrixConditionZModCondition P Z (inlInr_103 w w' k) (∑ i : Fin N, inlInr_93 a i) x e p)
    (hgd : valuationLtOne S (∑ i : Fin N, inlInr_93 a i) (inlInr_108 (ι := Fin N) (N : ℝ≥0) a) ≤ δ)
    (hp : p' ≤ p) :
    S.MatrixConditionZModCondition P Z (inlInr_103 (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2)) x (e + δ) p' := by
  refine ⟨hrep.1.comp Sum.inl Sum.inl_injective, fun E hE => ?_⟩
  have hEImpl := arithmeticElimInr_2 _ _ _ _ _ hE hp
  have bGt := typCondition_2 S P (inlInr_103 (ι := Fin N) w w' k) E hP hrep.1 hE.1
  have hs : S.mvPolynomialEqAeval (inlInr_103 (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2)) P E =
      S.mvPolynomialEqAeval (inlInr_103 w w' k) (inlInr_108 (N : ℝ≥0) a) P E :=
    (bGt.sub (τ := σ) Sum.inl (inlInr_108 (N : ℝ≥0) a)
      ((N : ℝ≥0) • fun q : σ × Fin n => a (.inl q.1, q.2))
      Sum.inl_injective (fun β j => by simp [inlInr_108]) fun x hx => ?_).2.symm
  · rw [hs]
    calc dist (A.resInProof P x) (S.mvPolynomialEqAeval (inlInr_103 w w' k) (inlInr_108 (N : ℝ≥0) a) P E)
        ≤ dist (A.resInProof P x) (S.mvPolynomialEqAeval (inlInr_103 w w' k) (∑ i, inlInr_93 a i) P E) +
          dist (S.mvPolynomialEqAeval (inlInr_103 w w' k) (∑ i, inlInr_93 a i) P E)
            (S.mvPolynomialEqAeval (inlInr_103 w w' k) (inlInr_108 (N : ℝ≥0) a) P E) := dist_triangle _ _ _
      _ ≤ e + δ := add_le_add (hrep.2 E hEImpl) (by rw [(bGt.metric _ _).1]; exact hgd)
  · rcases x with ⟨α | m, j⟩
    · exact absurd ⟨α, rfl⟩ hx
    · rfl

end CardCondition_9

open CardCondition_9 in
theorem cardCondition_10 : TypConditionCardConditionCondition_3 := by
  intro parInProof_21 fderivInProof_19 typCondition_2 lamInProof_85 shiftInProof_6 hclosedInProof onePointData A n L hL 𝒜 σ _ _ _ _ σ' _ _ z w w' a k D c epInProof_3 hσ'
    hkerImpl hdetImpl hDetIdentity_2 hk liftInProof_39 Z hZImpl
  obtain ⟨y, hShift_5, hShift_7⟩ := liftInProof_39 Z hZImpl
  obtain ⟨-, -, -, -, unfoldLeTrans, -, -, hShift_4, derivationDetLaw, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, arithmeticElimInr_2, -, arithmeticInProof_377, -, -⟩ := Arithmetic.E.arithmeticElimInr
  obtain ⟨hε, hmgImpl, htop, hh, hMulNonnegIdentity_2, hκ, hμ⟩ := topEqLam hL
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithmeticAllDegreesFormLe.1
  have htrImpl : L.S.algebraicIndependentEqZero ≤ 1 := hL.low.2.2.1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = L.U ^ 14 := ⟨_, rfl⟩
  have inlInr : 0 < N := hN ▸ pow_pos (by have := hL.arithmeticAllDegreesFormLe.1; omega) _
  have realInProof_33 : (N : ℝ) = (L.U : ℝ) ^ 14 := by rw [hN]; push_cast; ring
  choose mvPolynomialInProof_205 hIndepEqMono_2 using hZImpl.1
  have submoduleSize_26 : ∀ l, DependsOn (Z l) ((Finset.univ.biUnion mvPolynomialInProof_205 : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := fun l =>
    (hIndepEqMono_2 l).mono (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem mvPolynomialInProof_205 (Finset.mem_univ l)))
  obtain ⟨V, I', disjointInProof_23, hV⟩ := hShift_4 (τ := Fin N × σ') (Finset.univ.biUnion mvPolynomialInProof_205) fun _ => L.x
  have elimInProof_171 : LocMeasureCondition (Sum.elim Z V) (Sum.elim z fun _ => L.x) 0 := by
    have h := derivationDetLaw Z z 0 0 V 0 (fun _ => L.x) 0 _ I' hV disjointInProof_23 (fun _ _ _ _ => rfl) submoduleSize_26 hZImpl
      (fun _ => le_rfl) (ResidueGeometry.ExportDependsOnTheory.valueEqZero_26 fun ω ⟨β, hβ⟩ => by simp at hβ).le
    have e : (fun β ω => V β ω + (0 : Fin N × σ' → submoduleInProof_16) β ω) = V := by
      funext β ω
      simp
    rw [e] at h
    exact arithmeticInProof_377 _ _ _ _ h (by simp)
  have hcard : Fintype.card (𝒜 ⊕ Fin N × σ') ≤ L.N + L.U ^ 15 := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hN, pow_succ]
    exact Nat.add_le_add epInProof_3.card (Nat.mul_le_mul_left _ hσ')
  obtain ⟨hExpBoundHcard, matrixInProof_956⟩ := expBound_94 hL hcard
  have hfam := (shiftInProof_6 (Sum.elim Z V) (Sum.elim z fun _ => L.x) L.x elimInProof_171).1 L.S
    (by rintro (l | m); exacts [epInProof_3.factorialBound l, le_rfl])
  choose g hoff using existsSubgroupEquivSubmodule hL shiftInProof_6 unfoldLeTrans z k Z V elimInProof_171 hσ' hk
  have hunit := (parInProof_21 L.S).unit _ (L.J ^ 2) hdetImpl hDetIdentity_2
  have hgood : L.S.EvalGtNcardCondition (c * L.μ₁ + 2 * L.J ^ 2) fun P => MatrixCondition_2 P (inlInr_103 (ι := Fin N) w w' k) ∧
      ∀ i, L.S.MatrixConditionZModCondition P (Sum.elim Z V) (inlInr_103 w w' k) (inlInr_93 a i) (g i • y) (c * L.ε)
        (100 * L.π - 2 * (Fintype.card (𝒜 ⊕ Fin N × σ') : ℝ) * Real.exp (-L.x)) := by
    refine (parInProof_21 L.S).mono ((parInProof_21 L.S).and hShift_7 hunit) le_rfl fun P hP ⟨hrep, hu⟩ =>
      ⟨matrixConditionInlInr P w w' k hrep.1 hu, fun i => ?_⟩
    exact elimInlInr typCondition_2 lamInProof_85 hP hZImpl.1 V w w' k hkerImpl a y _ _ _ i (g i) hrep hu (hoff i)
  have hAddIdentity_114 : ∀ i, A.FamIsClosedIInterData L.ρ (D + c * L.h) (g i • y) := fun i =>
    ⟨hShift_5.1.valuationStrictBound _, TransIsBigOCeilLtAddOneTheory.mapTopMapBot hShift_5.2.1 _, (A.actNatAbsEq _ hShift_5.1).trans_le hShift_5.2.2⟩
  have hUnivEqHcard : Fintype.card (Fin N) * L.ρ ≤ L.S.ratFuncSubmodule := by
    rw [Fintype.card_fin, hN]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := hL.arithmeticAllDegreesFormLe.1; omega)
      (by norm_num))) hL.low.1
  have hstepImpl : D + c * L.h + L.S.lamBinEntropy ≤ L.top := by
    have hc : (c : ℝ) ≤ L.U := by exact_mod_cast epInProof_3.logLeFinrank
    have hU2Impl : 4 * (L.U : ℝ) ≤ (L.U : ℝ) ^ 2 := by nlinarith
    have hPowEqPowLePowRight_110 : (L.U : ℝ) ^ 2 ≤ (L.U : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h1 := mul_le_mul_of_nonneg_right hc hh
    have h2 : 2 * ((L.U : ℝ) + 1) * L.h ≤ (L.U : ℝ) ^ 4 * L.h :=
      mul_le_mul_of_nonneg_right (by linarith) hh
    have := epInProof_3.ht
    rw [htop] at this ⊢
    nlinarith
  have hTopEqPosOfNeZero : 0 ≤ L.top := by rw [htop]; positivity
  have hDEqRange : ∑ _i : Fin N, (D + c * L.h + L.S.lamBinEntropy) ≤ L.S.TrdegOverCondition := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, realInProof_33]
    have hPowEqPowLePowRight_20 : (L.U : ℝ) ^ 14 ≤ (L.U : ℝ) ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc (L.U : ℝ) ^ 14 * (D + c * L.h + L.S.lamBinEntropy) ≤ (L.U : ℝ) ^ 14 * L.top :=
          mul_le_mul_of_nonneg_left hstepImpl (by positivity)
      _ ≤ (L.U : ℝ) ^ 16 * L.top := mul_le_mul_of_nonneg_right hPowEqPowLePowRight_20 hTopEqPosOfNeZero
      _ ≤ L.S.TrdegOverCondition := hL.low.2.1
  obtain ⟨x, hElimInlInr, hElimInlInr_2⟩ := hclosedInProof L.S (Sum.elim Z V) (inlInr_103 w w' k) (inlInr_93 a)
    (fun i => g i • y) L.ρ (fun _ => D + c * L.h) (fun _ => c * L.ε) _ _ hAddIdentity_114 hUnivEqHcard hDEqRange hgood
  have hgd : valuationLtOne L.S (∑ i : Fin N, inlInr_93 a i) (inlInr_108 (ι := Fin N) (N : ℝ≥0) a) ≤
      N * (L.ε / 5) := by
    have h := inlInr_95 L.S fderivInProof_19 N a L.U (by exact_mod_cast epInProof_3.sum)
    have h0 : 0 ≤ valuationLtOne L.S (∑ i : Fin N, inlInr_93 a i) (inlInr_108 (ι := Fin N) (N : ℝ≥0) a) :=
      Real.sqrt_nonneg _
    have h1 : (n : ℝ) * L.S.κ * (N * (L.U : ℝ) ^ 2) ≤ (N * (L.ε / 5)) ^ 2 := by
      have e : (N * (L.ε / 5)) ^ 2 = (L.U : ℝ) ^ 18 * (L.S.lam : ℝ) ^ 2 / 25 := by
        rw [realInProof_33, mul_div_assoc', hMulNonnegIdentity_2]
        ring
      rw [e, realInProof_33]
      have hMap_42 : (0 : ℝ) ≤ (L.U : ℝ) ^ 16 := by positivity
      have U1Impl : (L.U : ℝ) ^ 17 ≤ (L.U : ℝ) ^ 18 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith [mul_le_mul_of_nonneg_left hκ hMap_42, sq_nonneg (L.S.lam : ℝ)]
    nlinarith [h.trans h1, mul_pos (show (0 : ℝ) < N by exact_mod_cast inlInr)
      (show 0 < L.ε / 5 by linarith)]
  have spanUniv_33 : L.S.SubmoduleFinrankBoundCondition (Sum.elim Z V) (inlInr_103 (ι := Fin N) w w' k ∘ Sum.inl)
      ((N : ℝ≥0) • fun q => a (.inl q.1, q.2)) x ((N : ℝ≥0) * (c * L.ε + L.S.algebraicIndependentEqZero + L.ε / 5))
      (90 * L.π) (c * L.μ₁ + 2 * L.J ^ 2 + N * L.S.lamBinEntropy_2) := by
    refine (parInProof_21 L.S).mono hElimInlInr_2 (by simp) fun P hP hrep => ?_
    have h := inlInrInl_2 typCondition_2 arithmeticElimInr_2 hP _ w w' k a x _ _ _ (90 * L.π) hrep hgd
      (by linarith [matrixInProof_956, hL.arithmeticOrder.1])
    refine botInProof arithmeticElimInr_2 h (le_of_eq ?_) le_rfl
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_natCast]
    ring
  have hD : A.D x ≤ ((N : ℝ≥0) : ℝ) * (D + ((c + 1 : ℕ) : ℝ) * L.h) := by
    have h1 : A.D x ≤ ∑ _i : Fin N, (D + c * L.h + L.S.lamBinEntropy) := hElimInlInr.2.2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    rw [NNReal.coe_natCast]
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    push_cast
    linarith
  have hCardEqBy_49 : L.S.FamImpl (Sum.elim Z V) L.π := by
    intro P hP
    obtain ⟨E, hE⟩ := hfam P hP
    exact ⟨E, arithmeticElimInr_2 _ _ _ _ _ hE hExpBoundHcard⟩
  have hsum : ∑ q : σ × Fin n, (a (.inl q.1, q.2) : ℝ) ≤ L.U := by
    have := epInProof_3.sum
    rw [Fintype.sum_prod_type, Fintype.sum_sum_type] at this
    rw [Fintype.sum_prod_type]
    have h0 : 0 ≤ ∑ β : σ', ∑ j, (a (.inr β, j) : ℝ) := by positivity
    linarith
  obtain ⟨y', hElimInl, hElimInl_2⟩ := onePointData L hL (Sum.elim Z V) Z (fun v l => v (.inl l))
    (inlInr_103 (ι := Fin N) w w' k ∘ Sum.inl) w (fun q => a (.inl q.1, q.2)) x 1 (N : ℝ≥0)
    (D + ((c + 1 : ℕ) : ℝ) * L.h) (c * L.ε + L.S.algebraicIndependentEqZero + L.ε / 5)
    (c * L.μ₁ + 2 * L.J ^ 2 + N * L.S.lamBinEntropy_2) (by exact_mod_cast inlInr) hElimInlInr.1 hD spanUniv_33 hCardEqBy_49 elimInProof_171.1
    ((ResidueGeometry.ExportDependsOnTheory.valueEqZero_26 fun ω ⟨α, h⟩ => h rfl).le.trans hL.arithmeticOrder.1.le)
    (elimGt_14 w w' k) epInProof_3.card hsum
  have hErrBound : c * L.ε + L.S.algebraicIndependentEqZero + L.ε / 5 + L.ε / 2 ≤ ((c + 1 : ℕ) : ℝ) * L.ε := by
    push_cast
    linarith
  have hm : c * L.μ₁ + 2 * L.J ^ 2 + N * L.S.lamBinEntropy_2 ≤ ((c + 1 : ℕ) : ℝ) * L.μ₁ := by
    rw [realInProof_33]
    push_cast
    linarith
  exact ⟨y', hElimInl, (parInProof_21 L.S).mono hElimInl_2 hm fun P _ h => botInProof arithmeticElimInr_2 h hErrBound le_rfl⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
