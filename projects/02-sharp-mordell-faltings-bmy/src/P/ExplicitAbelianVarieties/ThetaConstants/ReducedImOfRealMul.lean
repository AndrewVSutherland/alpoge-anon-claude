import P.ExplicitAbelianVarieties.ThetaConstants.PhaseTerm
import P.ExplicitAbelianVarieties.ThetaConstants.InrInl

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Complex Arithmetic.AbelianHeights

variable {g M : ℕ}

def inlInr_13 (e : Bool) (x : Fin g → ℂ) : IsRightCarrier g → ℂ
  | .inl (.inl e') => if e' = e then 1 else 0
  | .inl (.inr j) => if e then x j else 0
  | .inr p => x p.1.1 * x p.1.2

noncomputable def inlInrTerm (e : Bool) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g →
    ℂ) (b : FinInProof (Fin g))
    (t : IsRightCarrier g) : ℂ :=
  ∑' l, inlInr_13 e (mvPolynomialPolynomial_4 b l) t * (expInProof_3 (2 * (mvPolynomialPolynomial_4 b l ⬝ᵥ z)) * term Ω b l)

def FromBlocksDetCondition (c : ℂ) (B : Matrix (IsRightCarrier g) (IsRightCarrier g) ℂ) : Prop :=
  ∃ X A Y Z, B = fromBlocks (fromBlocks 1 X 0 A) Y 0 Z ∧ A.det ^ 4 = c ^ 8 ∧
    Z.det ^ 4 = c ^ (8 * (g + 1))

@[ext] structure PhaseSurjectiveRelBoundPhaseData (g M : ℕ) where
  left : FactorialCarrier (Fin g) M → FactorialCarrier (Fin g) M
  right : FactorialCarrier (Fin g) M → FactorialCarrier (Fin g) M
  phase : IsRightCarrier_2 g M → ℂ
  surjectiveInProof_4 : Function.Surjective left
  surjectiveInProof_5 : Function.Surjective right
  powEqOne : ∀ r, phase r ^ (4 * M ^ 2) = 1
  relBound_6 : ∀ χ, PhaseCondition χ → PhaseCondition (left ∘ χ)

namespace PhaseSurjectiveRelBoundPhaseData

variable (s : PhaseSurjectiveRelBoundPhaseData g M)

noncomputable def mvPolynomialIffEval (P : MatrixCarrier g) (r : IsRightCarrier_2 g M) : IsRightCarrier g → ℂ :=
  s.phase r • inlIsRight M P (r.map s.left s.right)

def IsRightCondition (c d : ℂ) (P Q : MatrixCarrier g) : Prop := ∃ B, FromBlocksDetCondition c B ∧
  ∀ r, inlIsRight M P r = (if r.isRight then d else c) • s.mvPolynomialIffEval Q r ᵥ* B

def NullCondition (P Q : MatrixCarrier g) : Prop := ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ s.IsRightCondition c d P Q

def NullConditionCondition : Prop :=
  (∀ P, IsSymmPosDefCondition P.1 → ∃ Q, IsSymmPosDefCondition Q.1 ∧ s.NullCondition P Q) ∧ ∀ Q, IsSymmPosDefCondition Q.1 →
    ∃ P, IsSymmPosDefCondition P.1 ∧ s.NullCondition P Q

end PhaseSurjectiveRelBoundPhaseData

noncomputable def hermiteInProof_6 (P : MatrixCarrier g) (x : Fin g → ℝ) : ℝ :=
  hermiteInProof_2 P.1 x + 2 * ∑ i, x i * (P.2 i).im

structure MatrixCarrierReducedPhaseData (M : ℕ) (P : MatrixCarrier g) : Prop where
  reduced : MatrixIsSymmHermiteHermiteData P.1
  hLe_34 : ∀ i, |(P.2 i).re| ≤ 1
  nonneg : ∀ l : Fin g → ℤ, 0 ≤ hermiteInProof_6 P fun i => l i / M

structure MatrixCarrierPhaseData (M R : ℕ) (P : MatrixCarrier g) : Prop where
  phaseInProof_3 : PhaseCondition_2 (1 / R) P.1
  le : ∀ l : Fin g → ℤ, (∑ i, ((l i : ℝ) / M) ^ 2) / R - R ≤ hermiteInProof_6 P fun i => l i / M

noncomputable def matrixCarrier (M : ℕ) (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) : MatrixCarrier g :=
  (matrixInProof_94 M (ξ ∘ .inl) + diagonal fun i => M ^ 2 * ξ (.inr i), fun i => M ^ 2 * ξ (.inr i))

noncomputable def finsuppEquivFunOnFinite_2 (g M : ℕ) : Sym2 (Fin g) ⊕ Fin g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim 0 fun _ => M ^ 2)

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Complex Arithmetic.AbelianHeights

variable {g M : ℕ} {ξ : Sym2 (Fin g) ⊕ Fin g → ℂ}

theorem matrixCarrierIdentity (ξ v : Sym2 (Fin g) ⊕ Fin g → ℂ) (t : ℂ) :
    matrixCarrier M (ξ + t • v) = matrixCarrier M ξ + t • matrixCarrier M v := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · change matrixInProof_94 M (ξ ∘ .inl + t • v ∘ .inl) + _ = _
    rw [matrixIdentity_105]
    ext i j
    simp only [matrixCarrier, Prod.fst_add, Prod.smul_fst, Matrix.add_apply, Matrix.smul_apply,
      diagonal_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  · simp only [matrixCarrier, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem matrixCarrierIsSymm (ξ : Sym2 (Fin g) ⊕ Fin g → ℂ) : (matrixCarrier M ξ).1.IsSymm := by
  exact (matrixIsSymm_2 _).add (isSymm_diagonal _)

private noncomputable def matrixCarrier_3 (g M : ℕ) :
    (Sym2 (Fin g) ⊕ Fin g → ℂ) →ₗ[ℂ] MatrixCarrier g where
  toFun := matrixCarrier M
  map_add' ξ v := by simpa using matrixCarrierIdentity ξ v 1
  map_smul' t v := by
    have h0 : matrixCarrier M (0 : Sym2 (Fin g) ⊕ Fin g → ℂ) = 0 := by
      ext <;> simp [matrixCarrier, matrixInProof_94]
    simpa [h0] using matrixCarrierIdentity (M := M) 0 v t

private theorem matrixCarrierPos :
    IsSymmPosDefCondition (matrixCarrier M ξ).1 ↔ ∀ x : Fin g → ℝ, x ≠ 0 →
      0 < hermiteInProof_2 (matrixCarrier M ξ).1 x := by
  refine ⟨fun h x hx => by
    simpa [hermiteInProof_2] using h.2.dotProduct_mulVec_pos hx, fun h => ⟨matrixCarrierIsSymm ξ, ?_⟩⟩
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => by simpa [hermiteInProof_2] using h x hx
  exact isHermitian_iff_isSymm.2 ((matrixCarrierIsSymm ξ).map _)

private theorem matrixCarrierIdentity_3 (t : ℂ) (x : Fin g → ℝ) :
    hermiteInProof_2 (matrixCarrier M fun j => ξ j + t).1 x = hermiteInProof_2 (matrixCarrier M ξ).1 x +
      t.im * (M ^ 2 * ((∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x))) := by
  have e : (matrixCarrier M fun j => ξ j + t).1.map Complex.im = (matrixCarrier M ξ).1.map Complex.im
    +
      (t.im * M ^ 2) • (of (fun _ _ => 1) + ((g : ℝ) + 3) • (1 : Matrix (Fin g) (Fin g) ℝ)) := by
    have hM : (M : ℂ) ^ 2 = (((M : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    ext i j
    simp only [matrixCarrier, matrixInProof_94, map_apply, of_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply,
      diagonal_apply, Function.comp_apply, smul_eq_mul, hM, Complex.add_im, Complex.im_ofReal_mul,
      Finset.sum_add_distrib]
    split_ifs
    · rw [Complex.im_ofReal_mul, Complex.im_ofReal_mul]
      simp
      ring
    · simp
      ring
  have e1 : x ⬝ᵥ (of fun _ _ => (1 : ℝ)) *ᵥ x = (∑ i, x i) ^ 2 := by
    simp [dotProduct, mulVec, sq, Finset.sum_mul]
  rw [hermiteInProof_2, hermiteInProof_2, e, add_mulVec, smul_mulVec, add_mulVec, smul_mulVec, one_mulVec,
    dotProduct_add,
    dotProduct_smul, dotProduct_add, dotProduct_smul, e1]
  simp only [smul_eq_mul]
  ring

private theorem matrixCarrierIdentity_2 (t : ℂ) (x : Fin g → ℝ) :
    hermiteInProof_6 (matrixCarrier M fun j => ξ j + t) x = hermiteInProof_6 (matrixCarrier M ξ) x +
      t.im * (M ^ 2 * ((∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x) + 2 * ∑ i, x i)) := by
  have hM : (M : ℂ) ^ 2 = (((M : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [hermiteInProof_6, hermiteInProof_6, matrixCarrierIdentity_3]
  simp only [matrixCarrier, hM, Complex.im_ofReal_mul, Complex.add_im, mul_add,
    Finset.sum_add_distrib,
    ← Finset.sum_mul]
  ring

theorem valueEqZero_150 (hM : M ≠ 0) (h : matrixCarrier M ξ = 0) : ξ = 0 := by
  have h2 : ∀ i, ξ (.inr i) = 0 :=
    fun i => by simpa [matrixCarrier, hM] using congrFun (congrArg Prod.snd h) i
  have h1 : matrixInProof_94 M (ξ ∘ .inl) = 0 := by simpa [matrixCarrier, h2] using congrArg Prod.fst h
  funext j
  rcases j with j | i
  · exact congrFun (valueEqZero_80 hM h1) j
  · exact h2 i

theorem matrixCarrierEqP (hM : M ≠ 0) {P : MatrixCarrier g} (h : P.1.IsSymm) :
    ∃ ξ, matrixCarrier M ξ = P := by
  have hM' : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  obtain ⟨η, hη⟩ := matrixIdentity_89 hM (h.sub (isSymm_diagonal P.2))
  refine ⟨Sum.elim η fun i => P.2 i / M ^ 2, ?_⟩
  simp only [matrixCarrier, Sum.elim_comp_inl, Sum.elim_inr, mul_div_cancel₀ _ hM', hη,
    sub_add_cancel]

theorem isOpenMatrixCarrier :
    IsOpen {ξ : Sym2 (Fin g) ⊕ Fin g → ℂ | IsSymmPosDefCondition (matrixCarrier M ξ).1} := by
  refine isOpen_iff_eventually.2 fun ξ h => ?_
  have hc : Continuous fun z : (Sym2 (Fin g) ⊕ Fin g → ℂ) × (Fin g → ℝ) =>
    hermiteInProof_2 (matrixCarrier M z.1).1 z.2 := by
    have h1 : Continuous fun z : (Sym2 (Fin g) ⊕ Fin g → ℂ) × (Fin g → ℝ) =>
      (matrixCarrier M z.1).1 :=
      ((matrixCarrier_3 g M).continuous_of_finiteDimensional.comp continuous_fst).fst
    exact continuous_snd.dotProduct ((h1.matrix_map Complex.continuous_im).matrix_mulVec
      continuous_snd)
  have h2 := (isCompact_sphere (0 : Fin g → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := ξ)
    (P := fun η x => 0 < hermiteInProof_2 (matrixCarrier M η).1 x) fun x hx =>
      hc.continuousAt.eventually (lt_mem_nhds (matrixCarrierPos.1 h x (by
        rintro rfl; simp at hx)))
  filter_upwards [h2] with η hη
  refine matrixCarrierPos.2 fun x hx => ?_
  have tendstoGtAtTop : 0 < ‖x‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hx)
  have h3 := hη (‖x‖⁻¹ • x) (by simp [norm_smul, hx])
  simp only [hermiteInProof_2, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h3
  exact (mul_pos_iff_of_pos_left tendstoGtAtTop).1 ((mul_pos_iff_of_pos_left tendstoGtAtTop).1 h3)

theorem isPreconnectedMatrixCarrier :
    IsPreconnected {ξ : Sym2 (Fin g) ⊕ Fin g → ℂ | IsSymmPosDefCondition (matrixCarrier M ξ).1} := by
  refine Convex.isPreconnected fun ξ hξ η hη a b ha hb hab => matrixCarrierPos.2 fun x hx => ?_
  have e : (matrixCarrier M (a • ξ + b • η)).1.map Complex.im =
      a • (matrixCarrier M ξ).1.map Complex.im + b • (matrixCarrier M η).1.map Complex.im := by
    have e1 : matrixCarrier M (a • ξ + b • η) = (a : ℂ) • matrixCarrier M ξ +
      (b : ℂ) • matrixCarrier M η := by
      have := (matrixCarrier_3 g M).map_add ((a : ℂ) • ξ) ((b : ℂ) • η)
      rwa [map_smul, map_smul] at this
    rw [e1]
    ext i j
    simp
  rw [hermiteInProof_2, e, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul]
  exact (convex_Ioi (0 : ℝ)) (matrixCarrierPos.1 hξ x hx) (matrixCarrierPos.1 hη x hx) ha hb
    hab

theorem isCompactMembership (hM : M ≠ 0) {K : Set (MatrixCarrier g)} (hK : IsCompact K) :
    IsCompact {ξ | matrixCarrier M ξ ∈ K} := by
  exact ((matrixCarrier_3 g M).isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot'.2 fun _ h => valueEqZero_150 hM h)).isCompact_preimage hK

theorem matrixCarrierGtAdd (h : IsSymmPosDefCondition (matrixCarrier M ξ).1) {t : ℂ} (ht : 0 ≤ t.im) :
    IsSymmPosDefCondition (matrixCarrier M fun j => ξ j + t).1 := by
  refine matrixCarrierPos.2 fun x hx => ?_
  rw [matrixCarrierIdentity_3]
  have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  exact add_pos_of_pos_of_nonneg (matrixCarrierPos.1 h x hx) (by positivity)

theorem MatrixCarrierPhaseData.mvPolynomialPolynomial_3 {R : ℕ} (hR : R ≠ 0) (h : MatrixCarrierPhaseData M R (matrixCarrier M ξ)) :
    IsSymmPosDefCondition (matrixCarrier M ξ).1 := by
  have hR' : (0 : ℝ) < 1 / R := one_div_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hR))
  refine matrixCarrierPos.2 fun x hx => lt_of_lt_of_le (mul_pos hR' ?_) (h.phaseInProof_3 x)
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
    fun e => hx (dotProduct_self_eq_zero.1 e.symm)

theorem MatrixCarrierPhaseData.adjoinIdentity_2 {R : ℕ} (hR : R ≠ 0) {P : MatrixCarrier g} (h : MatrixCarrierPhaseData M R P) :
    MatrixCarrierPhaseData M (2 * R) P := by
  have hR' : (0 : ℝ) < R := Nat.cast_pos.2 (Nat.pos_of_ne_zero hR)
  refine ⟨fun x => le_trans ?_ (h.phaseInProof_3 x), fun l => le_trans ?_ (h.le l)⟩
  · have h1 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    push_cast
    gcongr
    linarith
  · push_cast
    gcongr <;> linarith

theorem MatrixCarrierPhaseData.shift {R B : ℕ} (hR : R ≠ 0) (hB : M ^ 2 * (4 * g + 8) * R ≤ B)
    (h : MatrixCarrierPhaseData M R (matrixCarrier M ξ))
    {t : ℂ} (ht : t.im = -1 / B) : MatrixCarrierPhaseData M (2 * R) (matrixCarrier M fun j => ξ j + t) := by
  have hR1 : (1 : ℝ) ≤ R := Nat.one_le_cast.2 (Nat.pos_of_ne_zero hR)
  have hR' : (0 : ℝ) < R := one_pos.trans_le hR1
  have h3 : (M : ℝ) ^ 2 / B ≤ 1 / ((4 * g + 8) * R) := by
    rcases Nat.eq_zero_or_pos B with rfl | h0
    · simp only [Nat.cast_zero, div_zero]
      positivity
    · rw [div_le_div_iff₀ (Nat.cast_pos.2 h0) (by positivity), one_mul, ← mul_assoc]
      exact_mod_cast hB
  have h4 : ∀ {s q c : ℝ}, 0 ≤ s → 0 ≤ c → q ≤ (2 * g + 4) * (s + c) →
      -((s + c) / (2 * R)) ≤ t.im * (M ^ 2 * q) := fun {s q c} hs hc hq => by
    have h5 : (M : ℝ) ^ 2 / B * q ≤ (s + c) / (2 * R) :=
      calc _ ≤ (M : ℝ) ^ 2 / B * ((2 * g + 4) * (s + c)) := by gcongr
        _ ≤ 1 / ((4 * g + 8) * R) * ((2 * g + 4) * (s + c)) := by gcongr
        _ = _ := by
          field_simp
          ring
    rw [ht]
    calc _ ≤ -((M : ℝ) ^ 2 / B * q) := neg_le_neg h5
      _ = _ := by ring
  have h1 : ∀ x : Fin g → ℝ, 0 ≤ x ⬝ᵥ x :=
    fun x => Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have h2 : ∀ x : Fin g → ℝ, (∑ i, x i) ^ 2 ≤ g * (x ⬝ᵥ x) := fun x => by
    simpa [dotProduct, sq] using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
  have hExpBound_9 : ∀ s : ℝ, s / R = s / (2 * R) + s / (2 * R) := fun s => by
    field_simp
    ring
  refine ⟨fun x => ?_, fun l => ?_⟩
  · have h6Impl := h4 (q := (∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x)) (h1 x) le_rfl (by
      linarith [h1 x, h2 x])
    have h7 : 1 / (R : ℝ) * (x ⬝ᵥ x) ≤ hermiteInProof_2 (matrixCarrier M ξ).1 x := h.phaseInProof_3 x
    change _ ≤ hermiteInProof_2 _ x
    rw [matrixCarrierIdentity_3]
    rw [one_div_mul_eq_div, hExpBound_9] at h7
    rw [add_zero] at h6Impl
    rw [one_div_mul_eq_div]
    push_cast
    linarith
  · have h7 := h.le l
    generalize hx : (fun i => (l i : ℝ) / M) = x at h7 ⊢
    have e : ∑ i, ((l i : ℝ) / M) ^ 2 = x ⬝ᵥ x := by simp [← hx, dotProduct, sq]
    have h8Impl : 2 * ∑ i, x i ≤ x ⬝ᵥ x + g := by
      have : ∑ i, 2 * x i ≤ ∑ i, (x i * x i + 1) := Finset.sum_le_sum fun i _ => by
        nlinarith [sq_nonneg (x i - 1)]
      simpa [← Finset.mul_sum, Finset.sum_add_distrib, dotProduct] using this
    have h6Impl := h4 (q := (∑ i, x i) ^ 2 + (g + 3) * (x ⬝ᵥ x) + 2 * ∑ i, x i) (h1 x) zero_le_one
      (by linarith [h2 x, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
    have h9Impl : 1 / (2 * (R : ℝ)) ≤ R := (div_le_one (by positivity)).2 (by linarith) |>.trans hR1
    rw [e, hExpBound_9] at h7
    rw [add_div] at h6Impl
    rw [e, matrixCarrierIdentity_2]
    push_cast
    linarith

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Complex Arithmetic.AbelianHeights

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : MatrixCarrier g} {s : PhaseSurjectiveRelBoundPhaseData g M}
    {c d : ℂ}

private theorem elimEqDet (X : Fin g → ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    (of fun j k : Option (Fin g) => j.elim (k.elim 1 X) fun j => k.elim 0 (A j)).det = A.det := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} (Fin g))]
  convert det_fromBlocks_zero₁₂ A (of fun (_ : PUnit.{1}) k => X k) 1 using 2
  · ext (i | i) (j | j) <;> simp
  · simp

theorem PhaseSurjectiveRelBoundPhaseData.IsRightCondition.valueImpl (h : s.IsRightCondition c d P Q) (r : IsRightCarrier_2 g M)
    (e : Bool) :
    inlIsRight M P r (.inl (.inl e)) = (if r.isRight then d else c) * s.mvPolynomialIffEval Q r (.inl (.inl e)) := by
  obtain ⟨_, ⟨X, A, Y, Z, rfl, -, -⟩, h⟩ := h
  rw [h r, Pi.smul_apply, smul_eq_mul]
  congr 1
  cases e <;> simp [vecMul, dotProduct, Fintype.sum_sum_type]

theorem PhaseSurjectiveRelBoundPhaseData.IsRightCondition.detLogIff (h : s.IsRightCondition c d P Q) (f : Option (Fin g) →
    FactorialCarrier (Fin g) M) :
    inrInl_10 M f P ^ 4 = c ^ 8 * d ^ (4 * (g + 1)) *
      (of fun i t : Option (Fin g) =>
        s.mvPolynomialIffEval Q (.inr (f i)) (.inl (t.elim (.inl true) .inr))).det ^ 4 := by
  obtain ⟨_, ⟨X, A, Y, Z, rfl, hA, -⟩, h⟩ := h
  have e : (of fun i t : Option (Fin g) =>
    inlIsRight M P (.inr (f i)) (.inl (t.elim (.inl true) .inr))) =
      d • ((of fun i t : Option (Fin g) => s.mvPolynomialIffEval Q (.inr (f i)) (.inl (t.elim (.inl true) .inr))) *
        of fun j k : Option (Fin g) => j.elim (k.elim 1 (X true)) fun j => k.elim 0 (A j)) := by
    ext i t
    have zero : s.mvPolynomialIffEval Q (.inr (f i)) (.inl (.inl false)) = 0 := by
      simp [PhaseSurjectiveRelBoundPhaseData.mvPolynomialIffEval, inlIsRight]
    rw [of_apply, h]
    cases t <;> simp [vecMul, dotProduct, Fintype.sum_sum_type, Matrix.mul_apply,
      Fintype.sum_option, zero]
  rw [inrInl_10, e, det_smul, det_mul, elimEqDet, mul_pow, mul_pow, hA,
    Fintype.card_option, Fintype.card_fin]
  ring

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix Complex Arithmetic.AbelianHeights

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : MatrixCarrier g}

private theorem addEqSum_8 (h : Ω.IsSymm) (v x : Fin g → ℝ) :
    hermiteInProof_2 Ω (v + x) = hermiteInProof_2 Ω v + 2 * ∑ j, x j * (Ω.map im *ᵥ v) j + hermiteInProof_2 Ω x := by
  have hs : v ⬝ᵥ Ω.map im *ᵥ x = x ⬝ᵥ Ω.map im *ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.map im).eq, dotProduct_comm]
  simp only [hermiteInProof_2, mulVec_add, add_dotProduct, dotProduct_add, hs]
  rw [two_mul, dotProduct.eq_1 x (Ω.map im *ᵥ v)]
  ring

private theorem MatrixIsSymmHermiteHermiteData.mulVecDotProduct_4 (h : MatrixIsSymmHermiteHermiteData Ω) {v : Fin g → ℝ} {r : ℝ} (hvImpl : ∀ i,
    |v i| ≤ r) (j : Fin g) :
    |(Ω.map im *ᵥ v) j| ≤ g ^ 2 * r * (Ω j j).im := by
  rw [mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (g * (Ω j j).im * r) fun i _ => ?_).trans_eq ?_)
  · have h₁ : |(Ω i j).im| ≤ g * (Ω j j).im := h.hermite.size i j
    rw [abs_mul, map_apply, ← h.symm.apply j i]
    exact mul_le_mul h₁ (hvImpl i) (abs_nonneg _) ((abs_nonneg _).trans h₁)
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

private theorem powStrictBound_22 {L : ℝ} (hL : 1 ≤ L) (u : Fin g → ℝ) :
    ∃ k ≤ g, ∀ i, L ^ k < u i → L ^ (k + 1) < u i := by
  by_contra! n
  choose f h₁ h₂ using fun k : Fin (g + 1) => n k (Nat.lt_succ_iff.1 k.2)
  have key (k k' : Fin (g + 1)) (e : f k = f k') : k ≤ k' := not_lt.1 fun l =>
    ((h₁ k).trans_le (e ▸ h₂ k')).not_ge (pow_le_pow_right₀ hL l)
  simpa using Fintype.card_le_of_injective f fun k k' e =>
    le_antisymm (key k k' e) (key k' k e.symm)

theorem factorialBound_5 (g : ℕ) : ∀ Ω : Matrix (Fin g) (Fin g) ℂ, MatrixIsSymmHermiteHermiteData Ω → ∀ u : Fin g → ℝ,
    ∃ n : Fin g → ℤ,
    (∀ i, |u i - n i| ≤ (4 * (g + 1).factorial * g ^ 2 + 1) ^ g) ∧
      (hermiteInProof_2 Ω fun i => u i - n i) + (∑ i,
        (n i : ℝ) ^ 2) / (4 * (g + 1).factorial) ≤ hermiteInProof_2 Ω u := by
  let K : ℝ := (g + 1).factorial
  have K₀ : 0 < K := Nat.cast_pos.2 (g + 1).factorial_pos
  have L₁ : 1 ≤ 4 * K * g ^ 2 + 1 := le_add_of_nonneg_left (by positivity)
  intro Ω h u
  obtain ⟨k, hk, hu⟩ := powStrictBound_22 L₁ fun i => |u i|
  have r₁ := one_le_pow₀ (n := k) L₁
  have r₂ := pow_le_pow_right₀ L₁ hk
  simp only [pow_succ _ k] at hu
  generalize (4 * K * g ^ 2 + 1) ^ k = r at hu r₁ r₂
  let n : Fin g → ℤ := fun i => if r < |u i| then ⌊u i⌋ else 0
  have hn (i) : |u i - n i| ≤ r ∧ 4 * K * g ^ 2 * r * |(n i : ℝ)| ≤ (n i : ℝ) ^ 2 := by
    simp only [n]
    split_ifs with c
    · have e : |u i - ⌊u i⌋| ≤ 1 := Int.abs_fract.trans_le (Int.fract_lt_one _).le
      have e' := (abs_sub_abs_le_abs_sub _ _).trans e
      refine ⟨e.trans r₁, ?_⟩
      rw [← sq_abs (⌊u i⌋ : ℝ), sq |_|]
      exact mul_le_mul_of_nonneg_right (by linarith [hu i c]) (abs_nonneg _)
    · simpa using c
  refine ⟨n, fun i => (hn i).1.trans r₂, ?_⟩
  have e := addEqSum_8 h.symm (fun i => u i - n i) fun i => n i
  rw [show ((fun i => u i - n i) + fun i => (n i : ℝ)) = u from funext fun i =>
    sub_add_cancel _ _] at e
  have form : ∑ i, (Ω i i).im * (n i : ℝ) ^ 2 ≤ K * hermiteInProof_2 Ω fun i => n i := h.hermite.form _
  have mulMemOfReal : ∑ i, (n i : ℝ) ^ 2 ≤ 2 * ∑ i, (Ω i i).im * (n i : ℝ) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by nlinarith [h.addLeTop i, sq_nonneg (n i : ℝ)]
  have cross : -∑ i, (Ω i i).im * (n i : ℝ) ^ 2 ≤ 4 * K * ∑ j, n j * (Ω.map im *ᵥ fun i =>
    u i - n i) j := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have a := mul_le_mul_of_nonneg_left (h.mulVecDotProduct_4 (fun i => (hn i).1) j)
      (abs_nonneg (n j : ℝ))
    have b := mul_le_mul_of_nonneg_left (hn j).2 (le_trans (by norm_num) (h.addLeTop j))
    rw [← abs_mul] at a
    have c := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans a) (show 0 ≤ 4 * K by positivity)
    linarith
  rw [e, add_assoc, add_le_add_iff_left, div_le_iff₀ (by positivity)]
  change _ ≤ _ * (4 * K)
  linarith

theorem factorialInProof_81 (g : ℕ) : factorialInProof_24 g ≠ 0 ∧
    ∀ M ≠ 0, ∀ P : MatrixCarrier g, MatrixCarrierReducedPhaseData M P → MatrixCarrierPhaseData M (factorialInProof_24 g) P := by
  have hρ := factorialBound_5 g
  have hR : 8 * ((g + 1).factorial : ℝ) + 8 * g * ((4 * (g + 1).factorial * g ^ 2 + 1) ^ g) ^ 2 ≤
    factorialInProof_24 g := by
    exact_mod_cast le_rfl
  generalize ((4 * (g + 1).factorial * g ^ 2 + 1) ^ g : ℝ) = ρ at hρ hR
  generalize factorialInProof_24 g = R at hR ⊢
  let K : ℝ := (g + 1).factorial
  have K₁ : 1 ≤ K := Nat.one_le_cast.2 (g + 1).factorial_pos
  change 8 * K + _ ≤ _ at hR
  have ρ₀ : 0 ≤ 8 * g * ρ ^ 2 := by positivity
  have R₀ : (0 : ℝ) < R := by linarith
  refine ⟨(Nat.cast_pos.1 R₀).ne', fun M hM P h => ⟨fun x => ?_, fun l => ?_⟩⟩
  · have a := h.reduced.aevalEqZero_3 x
    have b : 0 ≤ hermiteInProof_2 P.1 x := h.reduced.pNeEval.2.posSemidef.dotProduct_mulVec_nonneg x
    push_cast at a
    rw [one_div, inv_mul_le_iff₀ R₀, dotProduct]
    simp only [← sq]
    exact a.trans (mul_le_mul_of_nonneg_right (by linarith) b)
  have M₀ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  obtain ⟨a, ha⟩ := mulVec_surjective_iff_isUnit.2 h.reduced.pNeEval.2.isUnit fun i => (P.2 i).im
  have form (x) : hermiteInProof_6 P x = hermiteInProof_2 P.1 (a + x) - hermiteInProof_2 P.1 a := by
    rw [addEqSum_8 h.reduced.symm, ha, hermiteInProof_6]
    ring
  have completionIdentity (l : Fin g → ℤ) : ∃ n : Fin g → ℤ, (∀ i, |a i + l i / M - n i| ≤ ρ) ∧
      (∑ i, (n i : ℝ) ^ 2) / (4 * K) ≤ hermiteInProof_6 P fun i => l i / M := by
    obtain ⟨n, h₁, h₂⟩ := hρ P.1 h.reduced (a + fun i => (l i : ℝ) / M)
    have h₃ := h.nonneg fun i => l i - M * n i
    rw [form, show (a + fun i => ((l i - M * n i : ℤ) : ℝ) / M) = fun i =>
      (a + fun i => (l i : ℝ) / M) i - n i by
      funext i
      simp only [Pi.add_apply]
      push_cast
      field_simp
      ring] at h₃
    exact ⟨n, h₁, by rw [form]; linarith⟩
  have small (i) : |a i| ≤ ρ := by
    obtain ⟨n, h₁, h₂⟩ := completionIdentity 0
    have z : (n i : ℝ) ^ 2 ≤ 0 :=
      (Finset.single_le_sum (f := fun i => (n i : ℝ) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans (by
        simpa [hermiteInProof_6, hermiteInProof_2, dotProduct, div_le_iff₀ (show 0 < 4 * K by positivity)] using h₂)
    simpa [eq_zero_of_pow_eq_zero (le_antisymm z (sq_nonneg _))] using h₁ i
  obtain ⟨n, h₁, h₂⟩ := completionIdentity l
  have sum : ∑ i, ((l i : ℝ) / M) ^ 2 ≤ 2 * ∑ i, (n i : ℝ) ^ 2 + 8 * g * ρ ^ 2 := by
    calc _ ≤ ∑ i, (2 * (n i : ℝ) ^ 2 + 8 * ρ ^ 2) := Finset.sum_le_sum fun i _ => by
          have u := abs_le.1 (h₁ i)
          have v := abs_le.1 (small i)
          have w : ((l i : ℝ) / M - n i) ^ 2 ≤ (2 * ρ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
          nlinarith [sq_nonneg ((l i : ℝ) / M - 2 * n i)]
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin,
            nsmul_eq_mul]
          ring
  refine le_trans ?_ h₂
  have n₀ : 0 ≤ (∑ i, (n i : ℝ) ^ 2) / (4 * K) := by positivity
  have n₁ := div_mul_cancel₀ (∑ i, (n i : ℝ) ^ 2) (show 4 * K ≠ 0 by positivity)
  rw [sub_le_iff_le_add, div_le_iff₀ R₀]
  generalize (∑ i, (n i : ℝ) ^ 2) / (4 * K) = q at n₀ n₁
  nlinarith [mul_le_mul_of_nonneg_left (show 8 * K ≤ R by linarith) n₀]

theorem pMemK (hM : M ≠ 0) (r : ℝ) : ∃ K : Set (MatrixCarrier g), IsCompact K ∧
    (∀ P ∈ K, IsSymmPosDefCondition P.1) ∧ ∀ P, MatrixCarrierReducedPhaseData M P → hermiteInProof P.1 ≤ r → P ∈ K := by
  refine ⟨_, (isCompactBound g r).prod (isCompact_closedBall (0 : Fin g → ℂ) (1 + |r|)),
    fun P hP => hP.1.1.pNeEval, fun P h hr => ⟨⟨h.reduced, hr⟩, ?_⟩⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have M₀ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have key (ε : ℤ) : 0 ≤ ε * (P.1 i i).im * ε + 2 * (ε * (P.2 i).im) := by
    have e := h.nonneg (Pi.single i (ε * M))
    rw [show (fun j => ((Pi.single i (ε * M) : Fin g → ℤ) j : ℝ) / M) = Pi.single i (ε : ℝ) by
      funext j
      by_cases c : j = i <;> simp [c, M₀]] at e
    simpa [hermiteInProof_6, hermiteInProof_2, Pi.single_apply] using e
  have h₁ := key 1
  have h₂ := key (-1)
  have h₃ : (P.1 i i).im ≤ r := (Finset.single_le_sum (f := fun i => (P.1 i i).im)
    (fun i _ => le_trans (by norm_num) (h.reduced.addLeTop i)) (Finset.mem_univ i)).trans hr
  have h₄ := h.reduced.addLeTop i
  have h₅ := le_abs_self r
  push_cast at h₁ h₂
  exact (norm_le_abs_re_add_abs_im _).trans (add_le_add (h.hLe_34 i) (abs_le.2 ⟨by
    linarith, by linarith⟩))

end ExplicitAbelianVarieties

end
