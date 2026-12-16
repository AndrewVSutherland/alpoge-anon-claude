import P.SiegelModularVarieties.AnalyticGerms.CastAddNatAdd

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.subringConditionYPairCondition
open Matrix Filter Topology SiegelModularVarieties.CountImpl MvPolynomial

variable {g r K : ℕ}

def mvPolynomialEqDet (M : ℕ) (kkImpl : Fin g → ℤ) (m : Fin r → ℤ) (n : Fin g → ℤ) : Fin (g + r) → ℂ :=
  Fin.addCases (fun i => (n i : ℂ) - kkImpl i / M) fun j => (m j : ℂ)

def ExpCondition_25 (M : ℕ) (φ : subalgebraInProof_3 (g + r) → ℂ) : Prop :=
  ∃ (kkImpl : Fin g → ℤ) (m : Fin r → ℤ) (co : (Fin g → ℤ) → ℂ), (∀ j, m j = 0 ∨ m j = 1) ∧ (∀ n, ‖co n‖ ≤ 1) ∧
    ∀ T, φ T = ∑' n, co n * Complex.exp (2 * Real.pi * Complex.I * ((mvPolynomialEqDet M kkImpl m n ⬝ᵥ T *ᵥ mvPolynomialEqDet M kkImpl m n) / 2))

theorem expMemClosure (ha : SummableAnalyticAtCondition) (M : ℕ) (hM : 0 < M) (w : Fin K → Fin (g + r) → ℤ)
    (hw : ∀ j a, ((2 * M : ℕ) : ℤ) ∣ w j a) (kkImpl : Fin g → ℤ) (m : Fin r → ℤ) (co : (Fin g → ℤ) → ℂ)
    (hcoImpl : ∀ n, ‖co n‖ ≤ 1) (c : ℝ) (hc : 0 < c) :
    ∃ F : (Fin K → ℂ) → ℂ, (∀ ζ, F (ofRealIdentity_5 ζ) = ∑' n, co n * Complex.exp
      (2 * Real.pi * Complex.I * ((mvPolynomialEqDet M kkImpl m n ⬝ᵥ rankLeMinpoly w ζ *ᵥ mvPolynomialEqDet M kkImpl m n) / 2))) ∧
      ∀ q ∈ closure (ofRealIdentity_5 '' {ζ | SubmoduleCondition c (rankLeMinpoly w ζ)}), AnalyticAt ℂ F q := by
  classical
  obtain ⟨F, h1, h2⟩ := subgroupInProof_8.algebraicIndependentIdentity ha M hM w hw (Fin.addCases kkImpl fun _ => 0)
    (fun n => if (fun j => n (Fin.natAdd g j)) = m then co fun i => n (Fin.castAdd r i) else 0)
    (fun n => by split_ifs; exacts [hcoImpl _, by simp]) c hc
  refine ⟨F, fun ζ => (h1 ζ).trans ?_, h2⟩
  have inj : Function.Injective fun n : Fin g → ℤ => (Fin.addCases n m : Fin (g + r) → ℤ) := fun n n' e =>
    funext fun i => by simpa using congrFun e (Fin.castAdd r i)
  rw [← inj.tsum_eq]
  · refine tsum_congr fun n => ?_
    have : (fun a => (((Fin.addCases n m : Fin (g + r) → ℤ) a : ℤ) : ℂ) -
        ((Fin.addCases kkImpl fun _ => 0 : Fin (g + r) → ℤ) a : ℤ) / M) = mvPolynomialEqDet M kkImpl m n := by
      funext a
      induction a using Fin.addCases <;> simp [mvPolynomialEqDet]
    rw [this]
    simp
  · intro n hn
    have : (fun j => n (Fin.natAdd g j)) = m := by
      by_contra k
      exact hn (by simp [k])
    refine ⟨fun i => n (Fin.castAdd r i), funext fun a => ?_⟩
    induction a using Fin.addCases <;> simp [← this]

def ixImpl (K : ℕ) (p : Fin r × Fin r) : Fin (K + r * r) := Fin.natAdd K (finProdFinEquiv p)
def mvPolynomialPolynomial_3 (b : Bool) : ℤ := cond b 1 (-1)
def submoduleInProof (s : Fin r × Fin r → Bool) (ζ : Fin (K + r * r) → ℂ) : subalgebraInProof_3 r :=
  Matrix.of fun a b => (mvPolynomialPolynomial_3 (s (a, b)) : ℂ) * ζ (ixImpl K (a, b))
def finiteDimensionalAdjoin (ζ : Fin (K + r * r) → ℂ) : Fin K → ℂ := fun j => ζ (Fin.castAdd _ j)
def submoduleInProof_19 (w : Fin K → Fin (g + r) → ℤ) (s : Fin r × Fin r → Bool) (ζ : Fin (K + r * r) → ℂ) : subalgebraInProof_3 (g + r) :=
  rankLeMinpoly w (finiteDimensionalAdjoin ζ) + distBound_5 g (submoduleInProof s ζ + (submoduleInProof s ζ)ᵀ)
def MaskCondition (k : ℕ) (w : Fin K → Fin (g + r) → ℤ) (s : Fin r × Fin r → Bool) (ζ : Fin (K + r * r) → ℂ) : Prop :=
  (∀ i j, rankLeMinpoly w (finiteDimensionalAdjoin ζ) (Fin.natAdd g i) (Fin.natAdd g j) = if i = j then aevalEqPolynomial_2 k (rankLeMinpoly w (finiteDimensionalAdjoin ζ)) else 0) ∧
    (submoduleInProof s ζ).IsSymm

theorem mulEqOne_58 (b : Bool) : (mvPolynomialPolynomial_3 b : ℂ) * mvPolynomialPolynomial_3 b = 1 := by cases b <;> simp [mvPolynomialPolynomial_3]

theorem sumGtUnivGt (w : Fin K → Fin (g + r) → ℤ) (a b : Fin (g + r)) :
    CastAddCondition_2 fun ζ : Fin (K + r * r) → ℂ => rankLeMinpoly w (finiteDimensionalAdjoin ζ) a b := by
  have := sumGt_19 Finset.univ _ fun j => (singleSingleApplyGt (K := K + r * r) (Fin.castAdd _ j)).mul (w j a * w j b)
  simpa [rankLeMinpoly, finiteDimensionalAdjoin, mul_comm] using this

theorem submoduleGt_75 (s : Fin r × Fin r → Bool) (a b : Fin r) : CastAddCondition_2 fun ζ : Fin (K + r * r) → ℂ => submoduleInProof s ζ a b :=
  (singleSingleApplyGt _).mul _

theorem univSupLe (h0 : ClosureAnalyticAtCondition) (ha : SummableAnalyticAtCondition) (M : ℕ) (hM : 0 < M) (δ : ℕ) (ι L κ β : Type) [Fintype ι] [Fintype L]
    [Fintype κ] [Fintype β] {α : Type} [Fintype α] (θ : subalgebraInProof_3 (g + r) → α → ℂ) (hθ : ∀ k, ExpCondition_25 M fun T => θ T k)
    {ε : ℝ} (hε : 0 < ε) (w : Fin K → Fin (g + r) → ℤ) (hw : ∀ j a, ((2 * M : ℕ) : ℤ) ∣ w j a)
    (hi : Function.Injective (rankLeMinpoly w)) (s : Fin r × Fin r → Bool) (k : ℕ) {c : ℝ} (hc : 0 < c) (B : ℝ) :
    NormedAddCommGroupNormedSpace_2 δ ι L κ β θ ε (submoduleInProof_19 w s '' {ζ | MaskCondition k w s ζ ∧ SubmoduleCondition c (rankLeMinpoly w (finiteDimensionalAdjoin ζ)) ∧
      ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ B}) := by
  have l1 : ∀ p : Fin (g + r) × Fin (g + r), CastAddCondition_2 fun ζ => padicIntIffValuation (submoduleInProof_19 w s ζ) p := by
    rintro ⟨a, b⟩
    refine (sumGtUnivGt w a b).add (ψ := fun ζ => distBound_5 g (submoduleInProof s ζ + (submoduleInProof s ζ)ᵀ) a b) ?_
    induction a using Fin.addCases with
    | left a => simpa only [distBoundEqZero] using zeroGt_3
    | right i =>
      induction b using Fin.addCases with
      | left b => simpa only [distBoundEqZero_2] using zeroGt_3
      | right j =>
        simp only [distBoundIdentity_10]
        exact (submoduleGt_75 s i j).add (submoduleGt_75 s j i)
  choose BoundedDegreeCondition_3 hB using l1
  choose C1 hcomapImpl using fun p : Fin r × Fin r => (sumGtUnivGt w (Fin.natAdd g p.1) (Fin.natAdd g p.2)).intermediateFieldGt
    ((sumGt_19 Finset.univ _ fun a : Fin g => sumGtUnivGt w (Fin.castAdd r a) (Fin.castAdd r a)).mul
      (if p.1 = p.2 then k else 0))
  choose C2Impl submoduleMatrix_8 using fun p : Fin r × Fin r => (submoduleGt_75 (K := K) s p.2 p.1).intermediateFieldGt (submoduleGt_75 s p.1 p.2)
  have con : ∀ ζ, natDegreeNeEval (Sum.elim C1 C2Impl) ζ =
      Sum.elim (fun p : Fin r × Fin r => if p.1 = p.2 then k * Complex.I else 0) 0 ↔ MaskCondition k w s ζ := by
    intro ζ
    rw [funext_iff, Sum.forall, MaskCondition, Matrix.IsSymm.ext_iff, Prod.forall, Prod.forall]
    refine and_congr (forall₂_congr fun i j => ?_) (forall₂_congr fun i j => ?_)
    · simp only [natDegreeNeEval, Sum.elim_inl, ← hcomapImpl, aevalEqPolynomial_2]
      split_ifs
      · push_cast
        constructor <;> intro h <;> linear_combination h
      · simp
    · simp only [natDegreeNeEval, Sum.elim_inr, ← submoduleMatrix_8, Pi.zero_apply, sub_eq_zero]
  have subIsSymm : ∀ ζ, (submoduleInProof_19 w s ζ).IsSymm := fun ζ => by
    refine (symIsSymm _ _).add (Matrix.IsSymm.ext fun a b => ?_)
    induction a using Fin.addCases with
    | left a => rw [distBoundEqZero, distBoundEqZero_2]
    | right i =>
      induction b using Fin.addCases with
      | left b => rw [distBoundEqZero, distBoundEqZero_2]
      | right j => simp [distBoundIdentity_10, add_comm]
  refine iicFinsupp h0 δ L κ β θ hε (submoduleInProof_19 w s) BoundedDegreeCondition_3 (Sum.elim C1 C2Impl) _ (fun ζ => funext fun p => hB p ζ) subIsSymm
    (fun ζ a ζ' b e => ?_) _ B (fun ζ h => ⟨(con ζ).2 h.1, h.2.2⟩) (fun x => ∏ p, x (ixImpl K p))
    (fun q => Finset.analyticAt_fun_prod _ fun p _ =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (ixImpl K p)).analyticAt q)
    (fun ζ => Finset.prod_ne_zero_iff.2 fun _ _ => Complex.exp_ne_zero _) fun j => ?_
  · obtain ⟨a1, a2⟩ := (con ζ).1 a
    obtain ⟨b1Impl, b2Impl⟩ := (con ζ').1 b
    have e1 : ∀ a b, rankLeMinpoly w (finiteDimensionalAdjoin ζ) (Fin.castAdd r a) b = rankLeMinpoly w (finiteDimensionalAdjoin ζ') (Fin.castAdd r a) b := fun a b => by
      simpa [submoduleInProof_19, distBoundEqZero] using congrFun (congrFun e (Fin.castAdd r a)) b
    have e2 : rankLeMinpoly w (finiteDimensionalAdjoin ζ) = rankLeMinpoly w (finiteDimensionalAdjoin ζ') := by
      ext a b
      induction a using Fin.addCases with
      | left a => exact e1 a b
      | right i =>
        induction b using Fin.addCases with
        | left b => simpa [submoduleInProof_19, distBoundEqZero_2] using congrFun (congrFun e (Fin.natAdd g i)) (Fin.castAdd r b)
        | right j => simp only [a1, b1Impl, aevalEqPolynomial_2, e1]
    funext j
    induction j using Fin.addCases with
    | left j => exact congrFun (hi e2) j
    | right j =>
      obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective j
      have e3Impl := congrFun (congrFun e (Fin.natAdd g i)) (Fin.natAdd g j)
      simp only [submoduleInProof_19, e2, a2.eq, b2Impl.eq, Matrix.add_apply, distBoundIdentity_10] at e3Impl
      simp only [submoduleInProof, Matrix.of_apply] at e3Impl
      show ζ (ixImpl K (i, j)) = ζ' (ixImpl K (i, j))
      linear_combination (mvPolynomialPolynomial_3 (s (i, j)) : ℂ) / 2 * e3Impl - (ζ (ixImpl K (i, j)) - ζ' (ixImpl K (i, j))) * mulEqOne_58 (s (i, j))
  · obtain ⟨kkImpl, m, co, m1, c1, hT⟩ := hθ j
    obtain ⟨F, f1, f2⟩ := expMemClosure ha M hM w hw kkImpl m co c1 c hc
    have : ∀ p : Fin r × Fin r, ∃ n : ℕ, (n : ℂ) = 1 + m p.1 * m p.2 * mvPolynomialPolynomial_3 (s p) := fun p => by
      rcases m1 p.1 with a | a <;> rcases m1 p.2 with b | b <;> rw [a, b]
      · exact ⟨1, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨1, by simp⟩
      · cases s p
        · exact ⟨0, by simp [mvPolynomialPolynomial_3]⟩
        · exact ⟨2, by simp [mvPolynomialPolynomial_3]; norm_num⟩
    choose n hn using this
    have pf : ∀ q, AnalyticAt ℂ (finiteDimensionalAdjoin : (Fin (K + r * r) → ℂ) → _) q := fun q => AnalyticAt.pi fun j =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (Fin.castAdd _ j)).analyticAt q
    refine ⟨fun x => F (finiteDimensionalAdjoin x) * ∏ p, x (ixImpl K p) ^ n p, fun ζ => ?_, fun q hq => AnalyticAt.fun_mul
      ((f2 _ (map_mem_closure (continuous_iff_continuousAt.2 fun q => (pf q).continuousAt) hq ?_)).comp (pf q))
      (Finset.analyticAt_fun_prod _ fun p _ =>
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (ixImpl K p)).analyticAt q).fun_pow _)⟩
    · show F (ofRealIdentity_5 (finiteDimensionalAdjoin ζ)) * _ = _
      rw [f1, show θ (submoduleInProof_19 w s ζ) j = _ from hT _, ← tsum_mul_right, ← tsum_mul_right]
      refine tsum_congr fun a => ?_
      simp only [ofRealIdentity_5, ← Complex.exp_nat_mul, ← Complex.exp_sum, mul_assoc (co a), ← Complex.exp_add, hn, submoduleInProof_19,
        add_mulVec, dotProduct_add, distBoundEqNatAdd]
      congr 2
      have e : ∑ i, ∑ j, mvPolynomialEqDet M kkImpl m a (Fin.natAdd g i) * (submoduleInProof s ζ + (submoduleInProof s ζ)ᵀ) i j * mvPolynomialEqDet M kkImpl m a (Fin.natAdd g j) =
          2 * ∑ p : Fin r × Fin r, m p.1 * m p.2 * mvPolynomialPolynomial_3 (s p) * ζ (ixImpl K p) := by
        simp only [mvPolynomialEqDet, Fin.addCases_right, Matrix.add_apply, transpose_apply, mul_add, add_mul,
          Finset.sum_add_distrib, submoduleInProof, Matrix.of_apply, Fintype.sum_prod_type, two_mul]
        congr 1
        · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [e, add_div, mul_add, add_assoc, mul_div_cancel_left₀ _ two_ne_zero, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by ring
    · rintro _ ⟨ζ, h, rfl⟩
      exact ⟨finiteDimensionalAdjoin ζ, h.2.1, rfl⟩

theorem existsNatGeMin (h0 : ClosureAnalyticAtCondition) (hch : ValuationSubringOverCondition_4) (ha : SummableAnalyticAtCondition) (M : ℕ) (hM : 0 < M) (δ : ℕ) (ι L κ β : Type)
    [Fintype ι] [Fintype L] [Fintype κ] [Fintype β] {α : Type} [Fintype α] (θ : subalgebraInProof_3 (g + r) → α → ℂ)
    (hθ : ∀ k, ExpCondition_25 M fun T => θ T k) {ε : ℝ} (hε : 0 < ε) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) :
    NormedAddCommGroupNormedSpace_2 δ ι L κ β θ ε {T | IdealInrInlCondition c B T} := by
  obtain ⟨k, hk⟩ := exists_nat_ge (2 * (g * r) / c + 1 : ℝ)
  have c1 : 0 < min (c / 2) 1 := by positivity
  have c2 : 0 < min c 1 := by positivity
  obtain ⟨n, K, w, B₁, h1, h2, h3⟩ := hch (g + r) (2 * M) _ ((g + 1) / c + k) (by omega) c1
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = B + k * (g * B) + 1 := ⟨_, rfl⟩
  have p1 : 0 ≤ k * (g * B) := by positivity
  have D0Impl : 0 < D := by linarith
  refine wSubsetZ _ (fun x : Fin n × (Fin r × Fin r → Bool) => univSupLe h0 ha M hM δ ι L κ β θ hθ hε (w x.1)
    (h1 x.1) (h2 x.1) x.2 k (mul_pos c1 c2) (max (D * B₁) D)) _ fun T hT => ?_
  have hT : IdealInrInlCondition c B T := hT
  let Ω : subalgebraInProof_3 r := Matrix.of fun i j =>
    (T (Fin.natAdd g i) (Fin.natAdd g j) - if i = j then aevalEqPolynomial_2 k T else 0) / 2
  have hIsSymmEqMatrix_2 : Ω.IsSymm := Matrix.IsSymm.ext fun i j => by simp [Ω, hT.subIsSymm.apply, eq_comm]
  let T' := T - distBound_5 g (Ω + Ωᵀ)
  have t1 : ∀ a b, T' (Fin.castAdd r a) b = T (Fin.castAdd r a) b := fun a b => by simp [T', distBoundEqZero]
  have t2 : ∀ a b, T' a (Fin.castAdd r b) = T a (Fin.castAdd r b) := fun a b => by simp [T', distBoundEqZero_2]
  have t3Impl : aevalEqPolynomial_2 k T' = aevalEqPolynomial_2 k T := by simp only [aevalEqPolynomial_2, t1]
  have univPiFinset : ∀ i j, T' (Fin.natAdd g i) (Fin.natAdd g j) = if i = j then aevalEqPolynomial_2 k T' else 0 := fun i j => by
    rw [t3Impl]
    simp only [T', hIsSymmEqMatrix_2.eq, Matrix.sub_apply, distBoundIdentity_10, Matrix.add_apply]
    simp [Ω]
  have ltOfLeOfNeSubAddCancel : matrixInProof_43 T' = matrixInProof_43 T := by simp only [matrixInProof_43, t1]
  have powBoundInProof_10 : ∀ i j : Fin r, |(if i = j then aevalEqPolynomial_2 k T else 0).re| ≤ k * (g * B) := fun i j => by
    split_ifs
    · have : (aevalEqPolynomial_2 k T).re = k * ∑ a, (T (Fin.castAdd r a) (Fin.castAdd r a)).re := by simp [aevalEqPolynomial_2]
      rw [this, abs_mul, Nat.abs_cast]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg k)
      simpa using Finset.sum_le_sum (s := Finset.univ) fun (a : Fin g) _ => hT.re (Fin.castAdd r a) (Fin.castAdd r a)
    · simpa using p1
  have lamBinEntropy : IdealInrInlCondition c D T' := by
    refine ⟨Matrix.IsSymm.ext fun a b => ?_, fun a b => ?_, ltOfLeOfNeSubAddCancel ▸ hT.lo, ltOfLeOfNeSubAddCancel ▸ hT.off, ltOfLeOfNeSubAddCancel ▸ hT.q, by
      simpa only [ltOfLeOfNeSubAddCancel, t1] using hT.v⟩
    · induction a using Fin.addCases with
      | left a => rw [t1, t2, hT.subIsSymm.apply]
      | right i =>
        induction b using Fin.addCases with
        | left b => rw [t1, t2, hT.subIsSymm.apply]
        | right j => simp only [univPiFinset, eq_comm]
    · induction a using Fin.addCases with
      | left a => rw [t1]; linarith [hT.re (Fin.castAdd r a) b]
      | right i =>
        induction b using Fin.addCases with
        | left b => rw [t2]; linarith [hT.re (Fin.natAdd g i) (Fin.castAdd r b)]
        | right j => rw [univPiFinset, t3Impl]; linarith [powBoundInProof_10 i j]
  obtain ⟨y, y1Impl, y2, hRLeY⟩ := minLeSum hc k hk T' lamBinEntropy univPiFinset
  have i0 := inv_pos.2 D0Impl
  obtain ⟨i, ζ, z1Impl, z2Impl⟩ := h3 (((D⁻¹ : ℝ) : ℂ) • T') (fun a => D⁻¹ * y a) (lamBinEntropy.subIsSymm.smul _)
    (fun a => mul_pos i0 (c2.trans_le (y1Impl a)))
    (fun a b => by
      rw [Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, abs_mul, abs_of_pos i0, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (y2 a b) i0.le)
    (fun a b => by
      rw [Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, abs_mul, abs_of_pos i0, inv_mul_le_iff₀ D0Impl, mul_one]
      exact lamBinEntropy.re a b)
    (fun m => by
      have := mul_le_mul_of_nonneg_left (hRLeY m) i0.le
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, Finset.mul_sum] at this ⊢
      convert this using 2 with a _ a _
      · ring
      · exact Finset.sum_congr rfl fun b _ => by ring)
  let s : Fin r × Fin r → Bool := fun p => decide (0 ≤ (Ω p.1 p.2).im)
  let ξ : Fin (K i + r * r) → ℂ := Fin.addCases (fun j => D * ζ j) fun j =>
    mvPolynomialPolynomial_3 (s (finProdFinEquiv.symm j)) * Ω (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  have x1 : rankLeMinpoly (w i) (finiteDimensionalAdjoin ξ) = T' := by
    ext a b
    have := congrFun (congrFun z1Impl a) b
    have D1 : (D : ℂ) ≠ 0 := by exact_mod_cast D0Impl.ne'
    simp only [rankLeMinpoly, finiteDimensionalAdjoin, ξ, Fin.addCases_left, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, Complex.ofReal_inv] at this ⊢
    rw [this, mul_inv_cancel_left₀ D1]
  have x2Impl : submoduleInProof s ξ = Ω := by
    ext a b
    simp only [submoduleInProof, ξ, ixImpl, Fin.addCases_right, Matrix.of_apply, Equiv.symm_apply_apply, ← mul_assoc, mulEqOne_58, one_mul]
  refine ⟨(i, s), ξ, ⟨⟨x1 ▸ univPiFinset, x2Impl ▸ hIsSymmEqMatrix_2⟩, fun m => ?_, fun j => ?_⟩, by simp only [submoduleInProof_19, x1, x2Impl, T', sub_add_cancel]⟩
  · rw [x1, mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ c1.le) ((hRLeY m).trans_eq ?_)
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (y1Impl a) (sq_nonneg _)
    · simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum, mul_assoc]
  · induction j using Fin.addCases with
    | left j =>
      simp only [ξ, Fin.addCases_left, Complex.im_ofReal_mul, Complex.re_ofReal_mul, abs_mul, abs_of_pos D0Impl]
      exact ⟨mul_nonneg D0Impl.le (z2Impl j).1, le_max_of_le_left (mul_le_mul_of_nonneg_left (z2Impl j).2 D0Impl.le)⟩
    | right j =>
      simp only [ξ, Fin.addCases_right]
      generalize finProdFinEquiv.symm j = p
      have b : |(Ω p.1 p.2).re| ≤ max (D * B₁) D := by
        refine le_max_of_le_right ?_
        have b1Impl := abs_le.1 (hT.re (Fin.natAdd g p.1) (Fin.natAdd g p.2))
        have b2Impl := abs_le.1 (powBoundInProof_10 p.1 p.2)
        simp only [Ω, Matrix.of_apply, Complex.div_ofNat_re, Complex.sub_re]
        rw [abs_le]
        constructor <;> linarith [b1Impl.1, b1Impl.2, b2Impl.1, b2Impl.2]
      by_cases h : 0 ≤ (Ω p.1 p.2).im
      · have : mvPolynomialPolynomial_3 (s p) = 1 := by simp [s, mvPolynomialPolynomial_3, h]
        rw [this, Int.cast_one, one_mul]
        exact ⟨h, b⟩
      · have : mvPolynomialPolynomial_3 (s p) = -1 := by simp [s, mvPolynomialPolynomial_3, h]
        rw [this, Int.cast_neg, Int.cast_one, neg_one_mul, Complex.neg_im, Complex.neg_re, abs_neg]
        exact ⟨by linarith, b⟩

end OptimalSubvarieties.subringConditionYPairCondition
